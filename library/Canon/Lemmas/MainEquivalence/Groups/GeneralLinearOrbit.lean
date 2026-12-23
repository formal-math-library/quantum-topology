import Canon.Lemmas.AffineGroup.AdjointDeterminant
import Canon.MainEquivalence.GeneralLinear
import Canon.Lemmas.MainEquivalence.Reducible.OrbitMap
import Mathlib.RingTheory.HopfAlgebra.GroupLike

/-!
# Invertible matrices are an open orbit

Homomorphisms from an affine group to the general linear group are its representations by matrices.
Under the action of pairs of invertible matrices on matrices from both sides, the invertible
matrices are the orbit of the unit matrix, whose stabiliser is the diagonal.

## Main results

* `MainEquivalence.IsGeneralLinear.exists_bialgHom`: homomorphisms to the general linear group.
* `MainEquivalence.IsGeneralLinear.isOpenOrbit`: the orbit of the unit matrix.
-/

noncomputable section

universe u

open FDComod HopfAlgebra SatakeTheory.DerivedFoundations TensorProduct

namespace MainEquivalence.IsGeneralLinear

variable {k C : Type u} [Field k] [CommRing C] [HopfAlgebra k C] {n : ℕ} {u : Fin n → Fin n → C}
  (hu : IsGeneralLinear (k := k) u)

include hu

/-- Points of the general linear group are determined by their matrices. -/
theorem algHom_ext {A : Type u} [CommRing A] [Algebra k A] {f g : C →ₐ[k] A}
    (h : ∀ i j, f (u i j) = g (u i j)) : f = g := by
  have hf : IsUnit ((Matrix.of u).map f) := by
    refine (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse
      (B := .of fun i j => f (antipode k (u i j))) ?_)
    ext i j
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, ← map_mul, ← map_sum,
      hu.isComatrix.sum_mul_antipode, Matrix.one_apply, apply_ite f, map_one, map_zero]
  exact (hu.existsUnique_map hf).unique rfl (Matrix.ext fun i j => (h i j).symm)

/-- **Representations by matrices are homomorphisms to the general linear group.** -/
theorem exists_bialgHom {H : Type u} [CommRing H] [HopfAlgebra k H] {v : Fin n → Fin n → H}
    (hv : IsComatrix (k := k) v) : ∃ φ : C →ₐc[k] H, ∀ i j, φ (u i j) = v i j := by
  have h : IsUnit (Matrix.of v) := by
    refine (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse
      (B := .of fun i j => antipode k (v i j)) ?_)
    ext i j
    simp [Matrix.mul_apply, hv.sum_mul_antipode, Matrix.one_apply]
  obtain ⟨φ, hφ, -⟩ := hu.existsUnique_map h
  have hφ' (i j : Fin n) : φ (u i j) = v i j := congrFun (congrFun hφ i) j
  refine ⟨.ofAlgHom φ (hu.algHom_ext fun i j => ?_) (hu.algHom_ext fun i j => ?_), hφ'⟩
  · simp [hφ', hv.2, hu.isComatrix.2]
  · simp [hφ', hv.1, hu.isComatrix.1]

/-- The ratio of the determinants is a character. -/
theorem isGroupLikeElem_determinantRatio : IsGroupLikeElem k (determinantRatio k u) := by
  have h := isGroupLikeElem_det hu.isComatrix
  have e : determinantRatio k u = includeLeftBialgHom k C C (Matrix.of u).det *
      includeRightBialgHom k C C (antipode k (Matrix.of u).det) := by
    refine Eq.trans ?_ (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).symm
    rw [mul_one, one_mul]
    rfl
  exact e ▸ (h.map (includeLeftBialgHom k C C)).mul (h.antipode.map (includeRightBialgHom k C C))

omit hu in
/-- The inverse of the second entry of a pair. -/
theorem includeLeft_mul_antipode (a b : C) : includeLeftBialgHom k C C a *
    antipode k (includeRightBialgHom k C C b) = a ⊗ₜ antipode k b := by
  change (a ⊗ₜ 1) * (antipode k (1 : C) ⊗ₜ antipode k b) = _
  rw [antipode_one, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- The determinant is multiplied by the ratio of the determinants. -/
theorem coaction_det : hu.coaction.coact (Matrix.mvPolynomialX (Fin n) (Fin n) k).det =
    determinantRatio k u ⊗ₜ (Matrix.mvPolynomialX (Fin n) (Fin n) k).det := by
  refine (matrixCoaction_det _ _).trans (congrArg (· ⊗ₜ _) ?_)
  refine Eq.trans ?_ (includeLeft_mul_antipode (Matrix.of u).det _)
  exact congrArg₂ (fun x y => x * antipode k y)
    ((includeLeftBialgHom k C C : C →ₐ[k] C ⊗[k] C).map_det (.of u)).symm
    ((includeRightBialgHom k C C : C →ₐ[k] C ⊗[k] C).map_det (.of u)).symm

/-- The pair `(g, h)` takes the unit matrix to `g h⁻¹`. -/
theorem orbitMap_X (i j : Fin n) : orbitMap hu.coaction
    (MvPolynomial.aeval fun p => if p.1 = p.2 then 1 else 0) (MvPolynomial.X (i, j)) =
      ∑ l, u i l ⊗ₜ antipode k (u l j) := by
  simp only [← includeLeft_mul_antipode]
  simp [orbitMap, translate, coaction, matrixCoaction, Fintype.sum_prod_type]

/-- The stabiliser of the unit matrix is the diagonal. -/
theorem isStabiliser : IsStabiliser hu.coaction
    (MvPolynomial.aeval fun p => if p.1 = p.2 then 1 else 0) (Bialgebra.mulBialgHom k C) where
  surjective c := ⟨c ⊗ₜ 1, by simp⟩
  comp_orbitMap := by
    refine MvPolynomial.algHom_ext fun p => ?_
    rw [AlgHom.comp_apply, hu.orbitMap_X]
    simp [hu.isComatrix.sum_mul_antipode]
  exists_comp_eq {A} _ _ g hg := by
    let g₁ := g.comp (Algebra.TensorProduct.includeLeft : C →ₐ[k] C ⊗[k] C)
    let g₂ := g.comp (Algebra.TensorProduct.includeRight : C →ₐ[k] C ⊗[k] C)
    let N : Matrix (Fin n) (Fin n) A := .of fun i j => g₂ (antipode k (u i j))
    have h₁ : (Matrix.of u).map g₁ * N = 1 := by
      ext i j
      have h := DFunLike.congr_fun hg (MvPolynomial.X (i, j))
      rw [AlgHom.comp_apply, hu.orbitMap_X, map_sum] at h
      refine (Finset.sum_congr rfl fun l _ => ?_).trans (h.trans ?_)
      · simp only [N, g₁, g₂, Matrix.map_apply, Matrix.of_apply, AlgHom.comp_apply, ← map_mul,
          Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      · simp [Matrix.one_apply]
    have h₂ : N * (Matrix.of u).map g₂ = 1 := by
      ext i j
      simp only [N, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, ← map_mul, ← map_sum,
        hu.isComatrix.sum_antipode_mul, Matrix.one_apply, apply_ite g₂, map_one, map_zero]
    have h : g₁ = g₂ := hu.algHom_ext fun i j => congr($(left_inv_eq_right_inv h₁ h₂) i j)
    refine ⟨g₁, Algebra.TensorProduct.ext (AlgHom.ext fun a => ?_) (AlgHom.ext fun a => ?_)⟩
    · simp [g₁]
    · exact Eq.trans (by simp) (DFunLike.congr_fun h a)

/-- **Invertible matrices are an open orbit**, and the stabiliser of the unit matrix is the
diagonal. -/
theorem isOpenOrbit : IsOpenOrbit hu.coaction
    (MvPolynomial.aeval fun p => if p.1 = p.2 then 1 else 0) (Bialgebra.mulBialgHom k C)
      (Ideal.span {(Matrix.mvPolynomialX (Fin n) (Fin n) k).det}) := by
  refine .of_exists_section hu.isStabiliser (fun {r} hr => ?_) ?_ fun {q} hq => ?_
  · obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hr
    have h (d : MvPolynomial (Fin n × Fin n) k) : determinantRatio k u ⊗ₜ[k] d =
        (determinantRatio k u ⊗ₜ[k] 1) * (1 ⊗ₜ[k] d) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [map_mul, hu.coaction_det, h]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _
      (Ideal.mem_map_of_mem Algebra.TensorProduct.includeRight (Ideal.mem_span_singleton_self _)))
  · rw [Ideal.map_span, Set.image_singleton, AlgHom.map_det, Ideal.span_singleton_eq_top]
    refine (congrArg IsUnit (Eq.trans (congrArg Matrix.det (Matrix.ext fun i j => ?_))
      Matrix.det_one)).mpr isUnit_one
    simp [Matrix.one_apply]
  · let d := (Matrix.mvPolynomialX (Fin n) (Fin n) k).det
    let ι := IsScalarTower.toAlgHom k (MvPolynomial (Fin n × Fin n) k) (Localization.Away d)
    have hX : IsUnit ((Matrix.mvPolynomialX (Fin n) (Fin n) k).map ι) :=
      (Matrix.isUnit_iff_isUnit_det _).2 (ι.map_det (Matrix.mvPolynomialX (Fin n) (Fin n) k) ▸
        IsLocalization.Away.algebraMap_isUnit d)
    obtain ⟨g, hg, -⟩ := hu.existsUnique_map hX
    refine ⟨d, fun h => hq ((Ideal.span_singleton_le_iff_mem _).2 h),
      Algebra.TensorProduct.productMap g ((Algebra.ofId k _).comp (Bialgebra.counitAlgHom k C)),
      MvPolynomial.algHom_ext fun p => ?_⟩
    rw [AlgHom.comp_apply, hu.orbitMap_X]
    refine Eq.trans ?_ congr($hg p.1 p.2)
    simp [HopfAlgebra.counit_antipode, hu.isComatrix.2]

end MainEquivalence.IsGeneralLinear

end
