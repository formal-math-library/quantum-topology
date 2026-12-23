/-
The reducible differential over a circle of flat connections.
-/
import Canon.Lemmas.MonopoleFloer.Reducible.OppositeSigns

/-!
# Entries which are zero or units

If the perturbation is a cosine on a circle of flat connections, two rigid reducible trajectories
between the same stable classes have opposite signs.  So there are at most two of them, and they
cancel.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.integralRigidReducible_eq_zero_or_isUnit`: the entries of
  the reducible differential.
-/

open scoped Manifold ContDiff
open Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
  {h : D.Slice → Fin 3 → ℝ} (hh : IsCosineAt D.isLocalFrameOn D.perturbation h)
  {a b : D.BlownUpClass} (ha : a ∈ stableClasses _ _ _) (hb : b ∈ stableClasses _ _ _)
  (hf : HasFlatConnection D.isLocalFrameOn D.field) (d : D.OrientationData)
include hD hh ha hb hf

/-- **The entries of the reducible differential are zero or units.** -/
theorem integralRigidReducible_eq_zero_or_isUnit :
    integralRigidReducible d a b = 0 ∨ IsUnit (integralRigidReducible d a b) := by
  have ha' := notMem_unstableClasses D.contMDiff_field D.field_ne_zero D.isTame ha
  have hb' := notMem_unstableClasses D.contMDiff_field D.field_ne_zero D.isTame hb
  rw [integralRigidReducible, if_neg fun h => hb' h.2, if_neg fun h => ha' h.1, if_neg ha']
  set S := rigidReducibleTrajectories D.isLocalFrameOn D.field D.perturbation a b
  have h1 {P} (hP : P ∈ S) :=
    (existsUnique_isSignOf_of_mem_rigidReducibleTrajectories D.isTame hD d hP).2.2
      (iff_of_true ha hb)
  have h2 {P} (hP : P ∈ S) : IsUnit (h1 hP).choose := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hs, h, _⟩ := (h1 hP).choose_spec.1
    exact hs ▸ (isUnit_one.neg.pow _).mul h
  have h3 {P P'} (hP : P ∈ S) (hP' : P' ∈ S) (hne : P ≠ P') :
      (h1 hP').choose = -(h1 hP).choose :=
    isSignOf_eq_neg hD hh ha hb hf d hP hP' hne (h1 hP).choose_spec.1 (h1 hP').choose_spec.1
  simp only [signedCount]
  split_ifs with hS
  swap
  · exact .inl rfl
  rcases S.eq_empty_or_nonempty with h4 | ⟨P, hP⟩
  · exact .inl (by rw [h4, finsum_mem_empty])
  rcases eq_singleton_or_nontrivial hP with h4 | h4
  · rw [h4, finsum_mem_singleton, dif_pos (h1 hP)]
    exact .inr (h2 hP)
  · obtain ⟨P', hP', hne⟩ := h4.exists_ne P
    have h5 : S = {P, P'} := by
      refine Subset.antisymm (fun Q hQ => ?_) (pair_subset hP hP')
      by_contra h5
      obtain ⟨h5, h6⟩ := not_or.1 h5
      have h7 := h3 hP hP' hne.symm
      have h8 := h3 hP hQ (Ne.symm h5)
      have h9 := h3 hP' hQ (Ne.symm h6)
      exact (h2 hP).ne_zero (by omega)
    rw [h5, finsum_mem_pair hne.symm, dif_pos (h1 hP), dif_pos (h1 hP'), h3 hP hP' hne.symm]
    exact .inl (add_neg_cancel _)

end FurtherProofs.MonopoleKnot.SliceDatum
