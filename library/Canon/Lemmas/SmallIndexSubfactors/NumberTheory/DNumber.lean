import Canon.Lemmas.SmallIndexSubfactors.NumberTheory.FPdimCyclotomic
import Canon.Lemmas.TensorCat.FPdimCatIntegral
import Canon.Lemmas.TensorCat.FPdimCatLowerBound
import Canon.Lemmas.TensorCat.ModularRep

/-!
# The Frobenius–Perron dimension of a fusion category is a d-number

Each Galois conjugate of the Frobenius–Perron dimension `F` of a fusion category over `ℂ`
divides it in the algebraic integers (Ostrik). In a modular category `F` is `D / d x ^ 2` for the
row `x` of the S-matrix that gives the Frobenius–Perron dimensions, and an automorphism `σ` of
`ℂ` takes the dimensions `d` to the row of some class `z`; then `F = FPdim z ^ 2 * σ F`. A
general fusion category has the centre of its spherical cover, of dimension `(2 F) ^ 2`.

## Main results

* `SmallIndexSubfactors.eq_sq_mul_map_of_character`: the statement on matrices.
* `SmallIndexSubfactors.isIntegral_FPdimCat_div_map`: the quotient by a conjugate is integral.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u

namespace SmallIndexSubfactors

open TensorCat

/-- **Conjugates of a formal codegree.** For modular data `S`, `d`, `N` with
`∑ a, S x a * S (dual a) y = D * δ x y`, a character `φ` of the fusion rules invariant under
`dual`, and an automorphism `σ`, the sum `∑ a, φ a ^ 2` is a squared value of `φ` times its
conjugate. -/
theorem eq_sq_mul_map_of_character {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    {S : Matrix ι ι K} {d φ : ι → K} {N : ι → ι → ι → ℕ} {dual : ι → ι} {one : ι} {D : K}
    (hdet : IsUnit S.det) (hd : ∀ x, d x ≠ 0) (hsymm : ∀ x y, S x y = S y x)
    (hone : ∀ x, S x one = d x) (hd1 : d one = 1)
    (hS : ∀ x y z, S x y * S x z = d x * ∑ w, (N y z w : K) * S x w)
    (hort : ∀ x, ∑ a, S x a * S (dual a) x = D)
    (hφ : ∀ y z, φ y * φ z = ∑ w, (N y z w : K) * φ w) (hφ0 : φ ≠ 0)
    (hdual : ∀ a, φ (dual a) = φ a) (σ : K →+* K) :
    ∃ z, ∑ a, φ a ^ 2 = φ z ^ 2 * σ (∑ a, φ a ^ 2) := by
  obtain ⟨x, hx⟩ := exists_eq_div_of_character hdet hd hS hφ hφ0
  have hdone : ∀ a, S one a = d a := fun a => by rw [hsymm, hone]
  obtain ⟨z, hz⟩ := exists_eq_div_of_character (χ := fun a => σ (d a)) hdet hd hS
    (fun y z => by
      have h := hS one y z
      simp only [hdone, hd1, one_mul] at h
      rw [← map_mul, h, map_sum]
      simp)
    (fun h => hd one ((map_eq_zero σ).1 (congrFun h one)))
  have key : ∀ y, ∑ a, S y a / d y * (S y (dual a) / d y) = D / d y ^ 2 := fun y => by
    rw [← hort y, Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ => by rw [hsymm y (dual a)]; ring
  have hF : ∑ a, φ a ^ 2 = D / d x ^ 2 := by
    rw [← key x]
    exact Finset.sum_congr rfl fun a _ => by rw [← hx, ← hx, hdual, sq]
  have hσD : σ D = D / d z ^ 2 := by
    have hD := key one
    simp only [hdone, hd1, div_one, one_pow] at hD
    rw [← key z, ← hD, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_mul, hz, hz]
  have hzx : S z x ≠ 0 := fun h => hd x ((map_eq_zero σ).1 (by rw [hz x, h, zero_div]))
  refine ⟨z, ?_⟩
  rw [hF, map_div₀, map_pow, hσD, hz x, hx z, hsymm x z]
  field_simp [hd x, hd z, hzx]

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]

/-- In a modular category the Frobenius–Perron dimension is the squared dimension of a class
times any of its conjugates. -/
theorem exists_FPdimCat_eq_sq_mul_map_of_isModular [BraidedCategory C] [RightRigidCategory C]
    [IsFusion ℂ C]
    {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular ℂ θ) (σ : ℂ →+* ℂ) :
    ∃ z : SimpleClass C, (FPdimCat ℂ C : ℂ) = (FPdim z.out : ℂ) ^ 2 * σ (FPdimCat ℂ C : ℂ) := by
  classical
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hF : (FPdimCat ℂ C : ℂ) = ∑ a : SimpleClass C, (FPdim a.out : ℂ) ^ 2 := by
    rw [FPdimCat, finsum_eq_sum_of_fintype]
    simp
  have hort : ∀ x : SimpleClass C,
      ∑ a, sMatrix ℂ θ x a * sMatrix ℂ θ (SimpleClass.dual ℂ a) x = premodularDim ℂ θ := by
    intro x
    have h1 := congrFun (congrFun (h.sMatrix_mul_dualSMatrix ℂ) x) x
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun a _ => by rw [dualSMatrix_apply_eq_sMatrix]
  rw [hF]
  refine eq_sq_mul_map_of_character (S := sMatrix ℂ θ)
    (d := fun x => ribbonScalarDim ℂ θ x.out) (one := SimpleClass.unit ℂ C)
    (φ := fun a : SimpleClass C => (FPdim a.out : ℂ))
    (N := fun y z w : SimpleClass C => fusionCoeff ℂ y.out z.out w.out)
    (h.isUnit_det_sMatrix ℂ) (fun x => ribbonScalarDim_ne_zero ℂ θ x.out) (sMatrix_symm ℂ θ)
    (sMatrix_unit_right ℂ θ) (ribbonScalarDim_unit_out ℂ θ h.1.2.1)
    (sMatrix_mul_sMatrix ℂ θ h.1.2.1) hort (fun y z => ?_) (fun h0 => ?_)
    (fun a => by rw [FrobeniusPerron.FPdim_dual_out]) σ
  · rw [← Complex.ofReal_mul, FrobeniusPerron.FPdim_out_mul_out ℂ y z, Complex.ofReal_sum]
    simp
  · have h1 : (FPdim (SimpleClass.unit ℂ C).out : ℂ) = 0 := congrFun h0 _
    have h2 := FrobeniusPerron.one_le_FPdim ℂ (SimpleClass.unit ℂ C).out (Simple.not_isZero _)
    rw [Complex.ofReal_eq_zero.1 h1] at h2
    linarith

section Spherical

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C]

/-- The Drinfeld centre has the square of the dimension. -/
theorem FPdimCat_drinfeldCenter_eq_sq [IsFusion ℂ (DrinfeldCenter C)] :
    FPdimCat ℂ (DrinfeldCenter C) = FPdimCat ℂ C ^ 2 := by
  have hfinC : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ _
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hfinZ : Finite (SimpleClass (DrinfeldCenter C)) :=
    SimpleClass.finite_of_isFiniteAbelian ℂ _
  let _ : Fintype (SimpleClass (DrinfeldCenter C)) := Fintype.ofFinite _
  simp only [FPdimCat, finsum_eq_sum_of_fintype]
  calc ∑ z : SimpleClass (DrinfeldCenter C), FPdim z.out ^ 2
      = ∑ y : SimpleClass C,
          (∑ z, (CenterInduction.forgetMult ℂ z y : ℝ) * FPdim z.out) * FPdim y.out := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [sq]
        conv_lhs => rw [FPdim_out_eq_sum_forgetMult z, Finset.sum_mul]
        exact Finset.sum_congr rfl fun y _ => by rw [FPdim_out_eq_sum_forgetMult z]; ring
    _ = (∑ t : SimpleClass C, FPdim t.out ^ 2) ^ 2 := by
        simp_rw [sum_forgetMult_mul_FPdim, mul_assoc, ← sq, ← Finset.mul_sum]
        rw [← sq]

end Spherical

/-- **The Frobenius–Perron dimension of a fusion category is a d-number**: its quotient by any
conjugate is an algebraic integer. -/
theorem isIntegral_FPdimCat_div_map [IsFusion ℂ C] (σ : ℂ →+* ℂ) :
    IsIntegral ℤ ((FPdimCat ℂ C : ℂ) / σ (FPdimCat ℂ C : ℂ)) := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  let _ := IsMultitensor.rigidCategory ℂ C
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  have hP : IsFusion ℂ (SphericalCover C) := SphericalCover.isFusion ℂ h2
  have hdim : PivotalCategoryB.categoryDim ℂ
      (fun a : SimpleClass (SphericalCover C) => a.out) ≠ 0 :=
    PivotalCategoryB.categoryDim_out_ne_zero ℂ
  have hZ := DrinfeldCenter.isFusion_of_isFusion ℂ hP hdim
  obtain ⟨z, hz⟩ := exists_FPdimCat_eq_sq_mul_map_of_isModular
    (DrinfeldCenter.isModular_pivotalTwist ℂ hP hdim) σ
  set F : ℂ := (FPdimCat ℂ C : ℂ)
  have hF0 : σ F ≠ 0 := (map_ne_zero σ).2 (Complex.ofReal_ne_zero.2
    (zero_lt_one.trans_le (one_le_FPdimCat_of_isFusion ℂ C)).ne')
  rw [FPdimCat_drinfeldCenter_eq_sq, SphericalCover.FPdimCat_eq_two_mul ℂ h2] at hz
  push_cast at hz
  rw [map_pow, map_mul, map_ofNat] at hz
  refine IsIntegral.of_pow two_pos ?_
  have e : (F / σ F) ^ 2 = (FPdim z.out : ℂ) ^ 2 := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hF0)]
    linear_combination hz / 4
  rw [e]
  exact ((isIntegral_FPdim ℂ z.out).map (Complex.ofRealHom.toIntAlgHom)).pow 2

end SmallIndexSubfactors
