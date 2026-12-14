import Target
import Mathlib

open Finset SimpleGraph

private theorem cubicThreeRemovableMatchingIsEmpty {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : graphCubic G) (M : Finset (Sym2 (Fin n))) (hM : graphRemovable G 3 M) :
    M = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  induction e using Sym2.inductionOn with
  | _ u v =>
    have heG : G.Adj u v := G.mem_edgeSet.mp (hM.1.1 he)
    let H := G.deleteEdges (M : Set (Sym2 (Fin n)))
    let S := H.neighborFinset u
    have hvnot : v ∉ S := by
      intro hv
      have h := (H.mem_neighborFinset u v).mp hv
      exact (deleteEdges_adj.mp h).2 he
    have hunot : u ∉ S := fun hu => H.loopless.irrefl u ((H.mem_neighborFinset u u).mp hu)
    have hsubset : S ⊆ G.neighborFinset u := fun w hw =>
      (G.mem_neighborFinset u w).mpr (deleteEdges_adj.mp ((H.mem_neighborFinset u w).mp hw)).1
    have hproper : S ⊂ G.neighborFinset u := Finset.ssubset_iff_subset_ne.mpr
      ⟨hsubset, fun h => hvnot (h.symm ▸ (G.mem_neighborFinset u v).mpr heG)⟩
    have hS : S.card < 3 := by
      have hcard := Finset.card_lt_card hproper
      have hdeg : G.degree u = 3 := by simpa using hG u
      change S.card < G.degree u at hcard
      simpa only [hdeg] using hcard
    let X := ((S : Set (Fin n))ᶜ)
    have hc : (H.induce X).Connected := hM.2.2 S hS
    let xu : X := ⟨u, hunot⟩
    let xv : X := ⟨v, hvnot⟩
    have hreach : (H.induce X).Reachable xu xv := hc xu xv
    have hne : xu ≠ xv := fun h => heG.ne (congrArg Subtype.val h)
    obtain ⟨w, hw⟩ := hreach.nonempty_neighborSet_left hne
    have hHw : H.Adj u w.val := hw
    exact w.property ((H.mem_neighborFinset u w.val).mpr hHw)

theorem wishpool_solution : wishpool_target_prop := by
  intro n G cubic _ M removable
  exact cubicThreeRemovableMatchingIsEmpty G cubic M removable
