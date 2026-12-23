/-
Maps of surfaces that preserve the orientations of complex structures.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.ComplexOrientation

/-!
# Maps that preserve the orientations of complex structures

A map of surfaces that preserves the orientations of two complex structures respects these up to
orientation.

## Main results

* `StatementNotions.OpenModuli.IsComplexOrientation.exists_eq`
-/

open Function Manifold Module

noncomputable section

namespace StatementNotions.OpenModuli

section Plane

variable {J J' L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}

/-- An isomorphism of the plane whose determinant has the right sign respects two complex structures
up to orientation. -/
theorem exists_eq_of_complexSign (hJ : ∀ v, J (J v) = -v) (hJ' : ∀ v, J' (J' v) = -v)
    (h : 0 < complexSign J * complexSign J' * L.det) (hL : Injective L)
    (v : EuclideanSpace ℝ (Fin 2)) :
    ∃ s t : ℝ, 0 < t ∧ L (J v) = s • L v + t • J' (L v) := by
  rcases eq_or_ne v 0 with rfl | hv
  · exact ⟨0, 1, one_pos, by simp⟩
  have h1 := complexSign_mul_area_pos hJ hv
  have h2 := complexSign_mul_area_pos hJ' ((map_ne_zero_iff L hL).2 hv)
  have h3 := area_map (L := L) (J v) v
  have h4 : area (J' (L v)) (L v) ≠ 0 := fun h => by simp [h] at h2
  refine ⟨area (J' (L v)) (L (J v)) / area (J' (L v)) (L v),
    area (L (J v)) (L v) / area (J' (L v)) (L v), ?_, ?_⟩
  · rw [h3]
    refine pos_of_mul_pos_left
      (b := (complexSign J * complexSign J' * area (J' (L v)) (L v)) ^ 2) ?_ (sq_nonneg _)
    have h5 : L.det * area (J v) v / area (J' (L v)) (L v) *
        (complexSign J * complexSign J' * area (J' (L v)) (L v)) ^ 2 =
          complexSign J * complexSign J' * L.det * (complexSign J * area (J v) v) *
            (complexSign J' * area (J' (L v)) (L v)) := by
      field_simp
    rw [h5]
    positivity
  · have h6 : area (J' (L v)) (L v) • L (J v) =
        area (J' (L v)) (L (J v)) • L v + area (L (J v)) (L v) • J' (L v) := by
      ext i
      fin_cases i <;> simp [area] <;> ring
    rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_add, ← h6, inv_smul_smul₀ h4]

/-- The coefficient of a complex structure is not zero. -/
theorem complexSign_ne_zero (hJ : ∀ v, J (J v) = -v) : complexSign J ≠ 0 := fun h => by
  have h' := complexSign_mul_area_pos hJ (v := EuclideanSpace.single 1 1) (by simp)
  rw [h, zero_mul] at h'
  exact h'.false

/-- The sign of the determinant of an isomorphism that carries the orientations of two signs to each
other. -/
theorem mul_pos_of_carriesOrientation {w : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))} {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : CarriesOrientation (if 0 < a then w else -w) (if 0 < b then w else -w) L) :
    0 < a * b * L.det := by
  have hw : -w ≠ w := fun h => Module.Ray.ne_neg_self w h.symm
  have hd : LinearMap.det (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = L.det :=
    rfl
  rw [carriesOrientation_iff_sign_det w, hd] at h
  rcases ha.lt_or_gt with ha | ha <;> rcases hb.lt_or_gt with hb | hb
  · simp only [ha.not_gt, hb.not_gt, if_false, hw] at h
    exact mul_pos (mul_pos_of_neg_of_neg ha hb) (sign_eq_one_iff.1 (by simpa using h.symm))
  · simp only [ha.not_gt, hb, if_false, if_true, hw] at h
    exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos ha hb)
      (sign_eq_neg_one_iff.1 (by simpa using congrArg Neg.neg h.symm))
  · simp only [ha, hb.not_gt, if_false, if_true, hw] at h
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg ha hb)
      (sign_eq_neg_one_iff.1 (by simpa using h.symm))
  · simp only [ha, hb, if_true] at h
    exact mul_pos (mul_pos ha hb) (sign_eq_one_iff.1 (by simpa using h.symm))

end Plane

variable {S T : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) 1 S] {J : ∀ x : S, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x}
  [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
  [IsManifold (𝓡∂ 2) 1 T] {J' : ∀ x : T, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x}

/-- Maps that preserve the orientations of two complex structures respect these up to
orientation. -/
theorem IsComplexOrientation.exists_eq {o : Manifold.Orientation (𝓡∂ 2) S}
    {o' : Manifold.Orientation (𝓡∂ 2) T} (ho : IsComplexOrientation o J)
    (ho' : IsComplexOrientation o' J') (hJ : ∀ x v, J x (J x v) = -v)
    (hJ' : ∀ x v, J' x (J' x v) = -v) {f : S → T} {x : S} (hf : o.PreservesAt o' f x)
    (v : TangentSpace (𝓡∂ 2) x) :
    ∃ s t : ℝ, 0 < t ∧ mfderiv (𝓡∂ 2) (𝓡∂ 2) f x (J x v) =
      s • mfderiv (𝓡∂ 2) (𝓡∂ 2) f x v + t • J' (f x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) f x v) := by
  have h := (congrArg₂ (fun a b => CarriesOrientation (E := EuclideanSpace ℝ (Fin 2))
    (E' := EuclideanSpace ℝ (Fin 2)) a b (mfderiv (𝓡∂ 2) (𝓡∂ 2) f x)) (ho x) (ho' (f x))).mp hf
  have hi : Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) f x) := by
    obtain ⟨A, hA, -⟩ := hf
    exact (funext hA : ⇑A = _) ▸ A.injective
  refine exists_eq_of_complexSign (J := J x) (J' := J' (f x)) (hJ x) (hJ' (f x)) ?_ hi v
  exact mul_pos_of_carriesOrientation (complexSign_ne_zero (hJ x))
    (complexSign_ne_zero (hJ' (f x))) h

end StatementNotions.OpenModuli
