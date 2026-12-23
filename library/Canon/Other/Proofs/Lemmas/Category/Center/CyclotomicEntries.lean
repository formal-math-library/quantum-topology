import Canon.Other.Proofs.Lemmas.Category.Center.Exponent
import Canon.Other.Proofs.Lemmas.Category.Modular.EntryField

/-!
# The field of the modular data of the centre

For a spherical fusion category over the complex numbers with Frobenius–Schur exponent `N` the
dimensions and double braidings of the simple objects of the centre lie in every subfield with
the `N`-th roots of unity.
-/

open CategoryTheory MonoidalCategory

namespace Canon.DrinfeldCenter

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategory C]
  [IsSpherical C] [IsFusionCategory ℂ C] [IsFusionCategory ℂ (DrinfeldCenter C)]

/-- With its ribbon structure the centre of a spherical fusion category over the complex numbers
has an invertible S-matrix. -/
theorem isUnit_sMatrix_center [Finite (SimpleClass (DrinfeldCenter C))] :
    letI := ribbonCategory (isNondegenerateSpherical_of_isFusionCategory ℂ (C := C))
    letI : PivotalCategory (DrinfeldCenter C) := RibbonCategory.pivotalCategory
    IsUnit (sMatrix ℂ (DrinfeldCenter C)) := by
  let R := ribbonCategory (isNondegenerateSpherical_of_isFusionCategory ℂ (C := C))
  have hP := ribbonCategory_pivotalCategory
    (isNondegenerateSpherical_of_isFusionCategory ℂ (C := C))
  have hne : globalDim ℂ (DrinfeldCenter C) ≠ 0 := by
    rw [globalDim_eq_sq (k := ℂ) (C := C)]
    exact pow_ne_zero 2 (globalDim_ne_zero_of_charZero ℂ)
  let P : PivotalCategory (DrinfeldCenter C) := RibbonCategory.pivotalCategory
  have : IsSpherical (DrinfeldCenter C) := RibbonCategory.isSpherical
  exact (isUnit_sMatrix_iff ℂ).2 ⟨by rwa [← globalDim_eq_sum_qdim_sq],
    hasTrivialMuegerCentre (k := ℂ)⟩

variable (K : Subfield ℂ) (hK : ∀ μ : ℂ, μ ^ fsExponent ℂ C = 1 → μ ∈ K)

include hK in
/-- The balancings of the simple objects of the centre lie in the field of roots of unity of the
order of the exponent. -/
theorem endScalar_balancing_mem_of_fsExponent (W : SimpleClass (DrinfeldCenter C)) :
    endScalar ℂ (balancing W.rep).hom ∈ K :=
  hK _ (endScalar_balancing_pow_fsExponent W)

include hK in
/-- The dimensions of the simple objects of the centre lie in the field of roots of unity of the
order of the exponent. -/
theorem qdim_fst_mem_of_fsExponent (W : SimpleClass (DrinfeldCenter C)) :
    qdim ℂ W.rep.1 ∈ K := by
  let R := ribbonCategory (isNondegenerateSpherical_of_isFusionCategory ℂ (C := C))
  have hP := ribbonCategory_pivotalCategory
    (isNondegenerateSpherical_of_isFusionCategory ℂ (C := C))
  have := IsMultifusionCategory.finite_simpleClass (k := ℂ) (C := DrinfeldCenter C)
  let P : PivotalCategory (DrinfeldCenter C) := RibbonCategory.pivotalCategory
  have hS : IsUnit (sMatrix ℂ (DrinfeldCenter C)) := isUnit_sMatrix_center
  have h := qdim_mem_of_twistScalar_pow_eq_one hS K fsExponent_pos
    endScalar_balancing_pow_fsExponent hK W.rep
  convert h using 1
  rw [hP]
  exact (qdim_center W.rep).symm

include hK in
/-- The double braidings of the simple objects of the centre lie in the field of roots of unity
of the order of the exponent. -/
theorem hopfLinkScalar_mem_of_fsExponent (X Y : SimpleClass (DrinfeldCenter C)) :
    hopfLinkScalar ℂ X.rep Y.rep ∈ K := by
  let R := ribbonCategory (isNondegenerateSpherical_of_isFusionCategory ℂ (C := C))
  have hP := ribbonCategory_pivotalCategory
    (isNondegenerateSpherical_of_isFusionCategory ℂ (C := C))
  have := IsMultifusionCategory.finite_simpleClass (k := ℂ) (C := DrinfeldCenter C)
  let P : PivotalCategory (DrinfeldCenter C) := RibbonCategory.pivotalCategory
  have hS : IsUnit (sMatrix ℂ (DrinfeldCenter C)) := isUnit_sMatrix_center
  have h : hopfLinkScalar ℂ X.rep Y.rep ∈ K :=
    sMatrix_mem_of_pow_eq_one hS K fsExponent_pos endScalar_balancing_pow_fsExponent hK X Y
  have hP' : P = pivotalCategory := hP
  convert h using 1
  congr 1
  exact hP'.symm

end Canon.DrinfeldCenter
