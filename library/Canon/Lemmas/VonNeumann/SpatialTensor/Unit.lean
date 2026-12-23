/-
The spatial tensor product with scalars.
-/
import Canon.Lemmas.VonNeumann.SpatialTensor.Algebra
import Canon.Lemmas.VonNeumann.SpatialTensor.Normal
import Canon.Lemmas.VonNeumann.NormalHom.Range
import Canon.Lemmas.VonNeumann.ScalarBimodule

/-!
# The spatial tensor product with scalars

If every element of `N` is a multiple of the unit, `x ↦ x ⊗ 1` identifies `M` with `M ⊗̄ N`,
and likewise on the other side.

## Main definitions

* `VonNeumannAlgebra.leftFactorHom`, `VonNeumannAlgebra.rightFactorHom`: the two factors as
  normal homomorphisms.
-/

universe u

open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra

open HilbertTensor

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The amplification `x ↦ x ⊗ 1` as a representation. -/
def leftAmpHom (M : VonNeumannAlgebra H) (K : Type u) [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] :
    M.toStarSubalgebra →⋆ₐ[ℂ] (HilbertTensor H K →L[ℂ] HilbertTensor H K) where
  toFun x := leftAmp x.1
  map_one' := by rw [leftAmp_eq_map]; exact HilbertTensor.map_one
  map_mul' x y := by
    simp only [leftAmp_eq_map]
    rw [← HilbertTensor.map_mul, one_mul]
    rfl
  map_zero' := by
    simp only [leftAmp_eq_map]
    simpa using map_smul_left (0 : ℂ) (0 : H →L[ℂ] H) (1 : K →L[ℂ] K)
  map_add' x y := by simp only [leftAmp_eq_map]; exact map_add_left _ _ _
  commutes' c := by ext; simp [Algebra.algebraMap_eq_smul_one, smul_tensorVector]
  map_star' x := by
    simp only [leftAmp_eq_map]
    rw [star_map, star_one]
    rfl

/-- The amplification `y ↦ 1 ⊗ y` as a representation. -/
def rightAmpHom (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : VonNeumannAlgebra K) :
    N.toStarSubalgebra →⋆ₐ[ℂ] (HilbertTensor H K →L[ℂ] HilbertTensor H K) where
  toFun y := rightAmp y.1
  map_one' := by rw [rightAmp_eq_map]; exact HilbertTensor.map_one
  map_mul' x y := by
    simp only [rightAmp_eq_map]
    rw [← HilbertTensor.map_mul, one_mul]
    rfl
  map_zero' := by
    simp only [rightAmp_eq_map]
    simpa using map_smul_right (0 : ℂ) (1 : H →L[ℂ] H) (0 : K →L[ℂ] K)
  map_add' x y := by simp only [rightAmp_eq_map]; exact map_add_right _ _ _
  commutes' c := by ext; simp [Algebra.algebraMap_eq_smul_one, tensorVector_smul]
  map_star' x := by
    simp only [rightAmp_eq_map]
    rw [star_map, star_one]
    rfl

variable (M : VonNeumannAlgebra H) (N : VonNeumannAlgebra K)

/-- The map `x ↦ x ⊗ 1` into the tensor product. -/
def leftFactorHom : NormalStarAlgHom M (spatialTensor M N) :=
  .ofRep (leftAmpHom M K) (isNormalMap_leftAmp M) fun x => leftAmp_mem_spatialTensor x.2

/-- The map `y ↦ 1 ⊗ y` into the tensor product. -/
def rightFactorHom : NormalStarAlgHom N (spatialTensor M N) :=
  .ofRep (rightAmpHom H N) (isNormalMap_rightAmp N) fun y => rightAmp_mem_spatialTensor y.2

/-- The left map is the left factor. -/
theorem leftFactorHom_apply (x : M.toStarSubalgebra) : leftFactorHom M N x = leftFactor N x := rfl

/-- The right map is the right factor. -/
theorem rightFactorHom_apply (y : N.toStarSubalgebra) : rightFactorHom M N y = rightFactor M y := rfl

variable {M N}

/-- With scalars on the right nothing is added. -/
theorem surjective_leftFactorHom (hN : IsScalar N) : Function.Surjective (leftFactorHom M N) := by
  rintro ⟨z, hz⟩
  have hle : spatialTensor M N ≤
      IsNormalMap.range (leftAmpHom M K) (isNormalMap_leftAmp M) := by
    refine generated_le ?_
    rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact IsNormalMap.mem_range.2 ⟨⟨x, hx⟩, rfl⟩
    · obtain ⟨c, hc⟩ := hN ⟨y, hy⟩
      refine IsNormalMap.mem_range.2 ⟨c • 1, ?_⟩
      rw [show y = c • (1 : K →L[ℂ] K) from congrArg Subtype.val hc]
      show leftAmp (c • (1 : H →L[ℂ] H)) = rightAmp (c • (1 : K →L[ℂ] K))
      ext
      simp [smul_tensorVector, tensorVector_smul]
  obtain ⟨x, hx⟩ := IsNormalMap.mem_range.1 (hle hz)
  exact ⟨x, Subtype.ext hx⟩

/-- With scalars on the left nothing is added. -/
theorem surjective_rightFactorHom (hM : IsScalar M) : Function.Surjective (rightFactorHom M N) := by
  rintro ⟨z, hz⟩
  have hle : spatialTensor M N ≤
      IsNormalMap.range (rightAmpHom H N) (isNormalMap_rightAmp N) := by
    refine generated_le ?_
    rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    · obtain ⟨c, hc⟩ := hM ⟨x, hx⟩
      refine IsNormalMap.mem_range.2 ⟨c • 1, ?_⟩
      rw [show x = c • (1 : H →L[ℂ] H) from congrArg Subtype.val hc]
      show rightAmp (c • (1 : K →L[ℂ] K)) = leftAmp (c • (1 : H →L[ℂ] H))
      ext
      simp [smul_tensorVector, tensorVector_smul]
    · exact IsNormalMap.mem_range.2 ⟨⟨y, hy⟩, rfl⟩
  obtain ⟨y, hy⟩ := IsNormalMap.mem_range.1 (hle hz)
  exact ⟨y, Subtype.ext hy⟩

/-- The left map is injective when the right space is nonzero. -/
theorem injective_leftFactorHom [Nontrivial K] : Function.Injective (leftFactorHom M N) := by
  intro x y h
  obtain ⟨v, hv⟩ := exists_ne (0 : K)
  refine Subtype.ext (ContinuousLinearMap.ext fun ξ => ext_inner_left ℂ fun w => ?_)
  have h' := congrArg (fun z : (spatialTensor M N).toStarSubalgebra =>
    ⟪tensorVector w v, (z : HilbertTensor H K →L[ℂ] HilbertTensor H K) (tensorVector ξ v)⟫_ℂ) h
  simpa [leftFactorHom_apply, leftFactor, hv] using h'

/-- The right map is injective when the left space is nonzero. -/
theorem injective_rightFactorHom [Nontrivial H] : Function.Injective (rightFactorHom M N) := by
  intro x y h
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  refine Subtype.ext (ContinuousLinearMap.ext fun ξ => ext_inner_left ℂ fun w => ?_)
  have h' := congrArg (fun z : (spatialTensor M N).toStarSubalgebra =>
    ⟪tensorVector v w, (z : HilbertTensor H K →L[ℂ] HilbertTensor H K) (tensorVector v ξ)⟫_ℂ) h
  simpa [rightFactorHom_apply, rightFactor, hv] using h'

end VonNeumannAlgebra
