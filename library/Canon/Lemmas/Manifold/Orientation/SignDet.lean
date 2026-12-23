import Canon.Lemmas.Manifold.Orientation.Descent

/-!
# Carrying orientations and the sign of the determinant

For an endomorphism of a finite-dimensional real vector space and orientations read against a
reference orientation, carrying one orientation to another is a condition on the sign of the
determinant.
-/

open Module

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open scoped Classical in
/-- Let `ω` be a reference orientation of a finite-dimensional real vector space `E`, and give an
orientation the sign `1` if it is `ω` and `-1` if not. A continuous linear map `L : E → E` is an
isomorphism carrying the orientation `w` to the orientation `w'` exactly when the sign of `w'` is
the sign of `w` times the sign of the determinant of `L`. -/
theorem carriesOrientation_iff_sign_det (ω w w' : _root_.Orientation ℝ E (Fin (finrank ℝ E)))
    (L : E →L[ℝ] E) :
    CarriesOrientation w w' L ↔
      (if w' = ω then (1 : SignType) else -1) =
        (if w = ω then 1 else -1) * SignType.sign (LinearMap.det (L : E →ₗ[ℝ] E)) := by
  have hc : Fintype.card (Fin (finrank ℝ E)) = finrank ℝ E := Fintype.card_fin _
  have hne : -ω ≠ ω := fun h => Module.Ray.ne_neg_self ω h.symm
  constructor
  · rintro ⟨A, hA, h⟩
    have hL : (L : E →ₗ[ℝ] E) = (A : E →ₗ[ℝ] E) := LinearMap.ext fun v => (hA v).symm
    rw [hL]
    rcases _root_.Orientation.eq_or_eq_neg w ω hc with hw | hw <;>
      rcases _root_.Orientation.eq_or_eq_neg w' ω hc with hw' | hw' <;> subst w w'
    · have hd := (Orientation.PreservesAt.reindex_map_eq_self_iff A A.finrank_eq ω).1 h
      simp [sign_pos hd]
    · have hd := (Orientation.PreservesAt.reindex_map_eq_neg_iff A A.finrank_eq ω).1 h
      simp [hne, sign_neg hd]
    · have hd := (Orientation.PreservesAt.reindex_map_eq_neg_iff A A.finrank_eq ω).1
        ((Orientation.PreservesAt.reindex_map_neg_eq_iff A A.finrank_eq ω ω).1 h)
      simp [hne, sign_neg hd]
    · have hd := (Orientation.PreservesAt.reindex_map_eq_self_iff A A.finrank_eq ω).1
        ((Orientation.PreservesAt.reindex_map_neg_eq_neg_iff A A.finrank_eq ω ω).1 h)
      simp [hne, sign_pos hd]
  · intro h
    have hd : LinearMap.det (L : E →ₗ[ℝ] E) ≠ 0 := by
      intro h0
      rw [h0, sign_zero, mul_zero] at h
      split_ifs at h
    let A : E ≃ₗ[ℝ] E := LinearMap.equivOfDetNeZero _ hd
    have hA : LinearMap.det (A : E →ₗ[ℝ] E) = LinearMap.det (L : E →ₗ[ℝ] E) := rfl
    refine ⟨A, fun v => rfl, ?_⟩
    rcases lt_or_gt_of_ne hd with hneg | hpos
    · rw [sign_neg hneg] at h
      rcases _root_.Orientation.eq_or_eq_neg w ω hc with hw | hw <;>
        rcases _root_.Orientation.eq_or_eq_neg w' ω hc with hw' | hw' <;> subst w w'
      · simp at h
      · exact (Orientation.PreservesAt.reindex_map_eq_neg_iff A A.finrank_eq ω).2 (hA ▸ hneg)
      · exact (Orientation.PreservesAt.reindex_map_neg_eq_iff A A.finrank_eq ω ω).2
          ((Orientation.PreservesAt.reindex_map_eq_neg_iff A A.finrank_eq ω).2 (hA ▸ hneg))
      · simp [hne] at h
    · rw [sign_pos hpos] at h
      rcases _root_.Orientation.eq_or_eq_neg w ω hc with hw | hw <;>
        rcases _root_.Orientation.eq_or_eq_neg w' ω hc with hw' | hw' <;> subst w w'
      · exact (Orientation.PreservesAt.reindex_map_eq_self_iff A A.finrank_eq ω).2 (hA ▸ hpos)
      · simp [hne] at h
      · simp [hne] at h
      · exact (Orientation.PreservesAt.reindex_map_neg_eq_neg_iff A A.finrank_eq ω ω).2
          ((Orientation.PreservesAt.reindex_map_eq_self_iff A A.finrank_eq ω).2 (hA ▸ hpos))

open scoped Classical in
/-- Against a reference orientation `ω`, the opposite orientation has the opposite sign. -/
theorem ite_neg_eq_orientation (ω w : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    (if -w = ω then (1 : SignType) else -1) = -(if w = ω then 1 else -1) := by
  have hne : -ω ≠ ω := fun h => Module.Ray.ne_neg_self ω h.symm
  rcases _root_.Orientation.eq_or_eq_neg w ω (Fintype.card_fin _) with hw | hw <;> subst w
  · rw [if_neg hne, if_pos rfl]
  · rw [if_pos (_root_.neg_neg ω), if_neg hne]
    rfl

open scoped Classical in
/-- Two orientations with the same sign against a reference orientation `ω` are equal. -/
theorem eq_of_ite_orientation_eq (ω w w' : _root_.Orientation ℝ E (Fin (finrank ℝ E)))
    (h : (if w = ω then (1 : SignType) else -1) = if w' = ω then 1 else -1) : w = w' := by
  have hne : -ω ≠ ω := fun h => Module.Ray.ne_neg_self ω h.symm
  rcases _root_.Orientation.eq_or_eq_neg w ω (Fintype.card_fin _) with hw | hw <;>
    rcases _root_.Orientation.eq_or_eq_neg w' ω (Fintype.card_fin _) with hw' | hw' <;>
    subst w w'
  · rfl
  · rw [if_pos rfl, if_neg hne] at h
    exact absurd h (by decide)
  · rw [if_neg hne, if_pos rfl] at h
    exact absurd h (by decide)
  · rfl

end Manifold
