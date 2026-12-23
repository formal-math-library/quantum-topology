import Canon.Lemmas.ClassicalLanglands.Coherent.Projective.ProjectiveSpaceChart

/-!
# Affine space in projective space

The chart of projective space on which the first coordinate does not vanish is affine space.

## Main results

* `AlgebraicGeometry.exists_isOpenImmersion_projectiveSpace`
-/

open CategoryTheory HomogeneousLocalization MvPolynomial

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace AlgebraicGeometry

variable (n : ℕ) (A : Type u) [CommRing A]

/-- The map from polynomials in the coordinates `X (j + 1) / X 0` to the functions on their
domain. -/
private def chartHom : MvPolynomial (Fin n) A →+* Away (grading n A) (X 0) :=
  eval₂Hom ((fromZeroRingHom (grading n A) _).comp (algebraMap A (grading n A 0)))
    fun j => coordinateFraction n A 0 j.succ

private theorem bijective_chartHom : Function.Bijective (chartHom n A) := by
  constructor
  · let e : MvPolynomial (Fin (n + 1)) A →+* MvPolynomial (Fin n) A :=
      (aeval (R := A) (Fin.cons 1 X : Fin (n + 1) → MvPolynomial (Fin n) A)).toRingHom
    have he : e (X 0) * 1 = 1 := by simp [e]
    let L : Away (grading n A) (X 0) →+* MvPolynomial (Fin n) A :=
      (Localization.awayLift e (X 0) (isUnit_iff_exists_inv.mpr ⟨1, he⟩)).comp
        (algebraMap _ (Localization.Away (X 0 : MvPolynomial (Fin (n + 1)) A)))
    have hL : L.comp (chartHom n A) = RingHom.id _ := by
      refine MvPolynomial.ringHom_ext (fun a => ?_) fun j => ?_
      · simp only [L, chartHom, RingHom.comp_apply, eval₂Hom_C]
        change Localization.awayLift e (X 0) _ (Localization.mk (C a) 1) = C a
        rw [Localization.mk_one_eq_algebraMap, Localization.awayLift, IsLocalization.Away.lift,
          IsLocalization.lift_eq]
        simp [e]
      · simp only [L, chartHom, RingHom.comp_apply, eval₂Hom_X', RingHom.id_apply,
          HomogeneousLocalization.algebraMap_apply, val_coordinateFraction]
        have := Localization.awayLift_mk e (X 0) (X j.succ) 1 he 1
        simp only [pow_one] at this
        exact this.trans (by simp [e])
    exact Function.LeftInverse.injective (g := L) fun p => DFunLike.congr_fun hL p
  · rw [← RingHom.range_eq_top, ← top_le_iff, ← closure_coordinateFraction n A 0,
      Subring.closure_le]
    rintro _ (⟨a, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨C a, eval₂Hom_C _ _ a⟩
    · refine Fin.cases ⟨1, (map_one _).trans (HomogeneousLocalization.val_injective _ ?_)⟩
        (fun j => ⟨X j, eval₂Hom_X' _ _ _⟩) j
      rw [HomogeneousLocalization.val_one, val_coordinateFraction]
      exact (Localization.mk_self ⟨X 0, Submonoid.mem_powers _⟩).symm

/-- **Affine space is an open part of projective space.** -/
theorem exists_isOpenImmersion_projectiveSpace :
    ∃ f : Spec (.of (MvPolynomial (Fin n) A)) ⟶ projectiveSpaceRing n A, IsOpenImmersion f ∧
      f ≫ projectiveSpaceToBase n A =
        Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin n) A))) := by
  let e := RingEquiv.ofBijective _ (bijective_chartHom n A)
  refine ⟨Spec.map e.symm.toCommRingCatIso.hom ≫
    Proj.awayι (grading n A) (X 0) (coordinate_mem n A 0) one_pos, inferInstance, ?_⟩
  rw [projectiveSpaceToBase, Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp,
    ← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
  change e.symm _ = _
  rw [RingEquiv.symm_apply_eq]
  exact (eval₂Hom_C _ _ a).symm

end AlgebraicGeometry
