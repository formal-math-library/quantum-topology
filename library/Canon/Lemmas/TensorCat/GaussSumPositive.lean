import Canon.Lemmas.ModularData.Unitary
import Canon.Lemmas.TensorCat.DeligneGaussSum
import Canon.Lemmas.TensorCat.GaussSum
import Canon.Lemmas.TensorCat.ModularGaussSum
import Canon.Lemmas.TensorCat.PositiveDimension

/-!
# Positivity of the dimension of a pre-modular category

For a pre-modular category `C` over an algebraically closed field `k` and a homomorphism
`φ : k →+* ℂ`, the images under `φ` of the dimensions of the simple objects are real numbers and
the image of `dim C`, the sum of their squares, is a positive real number
(Etingof–Nikshych–Ostrik, Theorem 2.3 and Proposition 2.9, in the pre-modular case; the
dimension of `C` is totally positive).  The proof is the numerical one of
`Canon.Lemmas.ModularData.Unitary`: the dimensions are a character of the fusion rules, and
such a character takes complex conjugate values on dual classes.

Consequently the multiplicative central charge of a modular category is a root of unity with
square `τ⁺ / τ⁻`, for every homomorphism `φ`, without any hypothesis of positivity of the
twist.

## Main results

* `TensorCat.IsPremodular.exists_real_map_ribbonScalarDim`: `φ (dim X)` is real.
* `TensorCat.IsPremodular.centralCharge_mul_sqrt`: `ξ(C) √(φ (dim C)) = φ (τ⁺)`.
* `TensorCat.IsModular.centralCharge_sq_eq`: `ξ(C)^2 = φ (τ⁺ / τ⁻)`.
* `TensorCat.IsModular.isOfFinOrder_centralCharge_map`: `ξ(C)` is a root of unity.
* `TensorCat.IsModular.normalized_sMatrix_mul_tMatrix_pow_three`: `(s t)^3 = ξ(C)⁻¹ s^2` for
  `s = S / √(dim C)` and `t = T`.
* `TensorCat.IsPremodular.sum_twistScalar_mul_ribbonScalarDim_mul_sMatrix`,
  `TensorCat.IsModular.sum_inv_twistScalar_mul_ribbonScalarDim_mul_sMatrix`: Lemma 8.15.3 and
  Corollary 8.15.5 of Etingof–Gelaki–Nikshych–Ostrik.
* `TensorCat.centralCharge_eq_mul_of_isDeligneProduct`,
  `TensorCat.additiveCentralCharge_eq_add_of_isDeligneProduct`: the central charges of a Deligne
  product.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace TensorCat

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- In a pre-modular category over an algebraically closed field, every homomorphism from the
field to `ℂ` maps the dimension of a simple object to a real number. -/
theorem IsPremodular.exists_real_map_ribbonScalarDim (h : IsPremodular k θ) (φ : k →+* ℂ)
    (a : SimpleClass C) : ∃ r : ℝ, φ (ribbonScalarDim k θ a.out) = (r : ℂ) := by
  classical
  have := h.1
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (SimpleClass C)
  have hr := h.2
  have hc := ModularData.conj_dim
    (N := fun x y z : SimpleClass C => fusionCoeff k x.out y.out z.out)
    (dual := SimpleClass.dual k) (one := SimpleClass.unit k C)
    (S := (sMatrix k θ).map φ) (d := fun x => φ (ribbonScalarDim k θ x.out))
    (SimpleClass.dual_involutive k) (SimpleClass.fusionCoeff_dual_frobenius k)
    (fun x y z => fusionCoeff_comm k x.out y.out z.out)
    (fun x y z => by
      simp only [Matrix.map_apply]
      rw [← map_mul, sMatrix_mul_sMatrix k θ hr.1 x y z, map_mul, map_sum]
      congr 1
      exact Finset.sum_congr rfl fun w _ => by rw [map_mul, map_natCast])
    (fun x y => by simp only [Matrix.map_apply]; rw [sMatrix_symm k θ x y])
    (fun x => by simp only [Matrix.map_apply]; rw [sMatrix_unit_right k θ x])
    (fun x => by rw [hr.ribbonScalarDim_dual_out k x])
    (by rw [ribbonScalarDim_unit_out k θ hr.1, map_one]) a
  exact ⟨_, (Complex.conj_eq_iff_re.mp hc).symm⟩

/-- In a pre-modular category over an algebraically closed field the square root in the
multiplicative central charge is that of a positive real number: `φ (dim C) = r > 0` and
`ξ(C) √r = φ (τ⁺)`. -/
theorem IsPremodular.centralCharge_mul_sqrt (h : IsPremodular k θ) (φ : k →+* ℂ) :
    ∃ r : ℝ, 0 < r ∧ φ (premodularDim k θ) = (r : ℂ) ∧
      centralCharge φ θ * (Real.sqrt r : ℝ) = φ (gaussSum k θ 1) := by
  obtain ⟨r, hr, hD⟩ := h.exists_pos_map_premodularDim φ
  have h0 : ((Real.sqrt r : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; exact (Real.sqrt_pos.2 hr).ne'
  exact ⟨r, hr, hD, by rw [centralCharge_eq, hD, Complex.ofReal_re, div_mul_cancel₀ _ h0]⟩

/-- In a modular category over an algebraically closed field, `ξ(C)^2 = τ⁺(C) / τ⁻(C)` for
every homomorphism from the field to `ℂ`. -/
theorem IsModular.centralCharge_sq_eq (h : IsModular k θ) (φ : k →+* ℂ) :
    centralCharge φ θ ^ 2 = φ (gaussSum k θ 1 / gaussSum k θ (-1)) := by
  obtain ⟨r, hr, hD, hξ⟩ := h.1.centralCharge_mul_sqrt φ
  have h0 : ((Real.sqrt r : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; exact (Real.sqrt_pos.2 hr).ne'
  have hprod := congrArg φ (h.gaussSum_mul_gaussSum k)
  rw [map_mul, hD] at hprod
  have hs2 : ((Real.sqrt r : ℝ) : ℂ) ^ 2 = φ (gaussSum k θ 1) * φ (gaussSum k θ (-1)) := by
    rw [hprod, ← Complex.ofReal_pow, Real.sq_sqrt hr.le]
  have h2 : φ (gaussSum k θ (-1)) ≠ 0 := fun h0' => by
    rw [h0', mul_zero] at hs2
    exact pow_ne_zero 2 h0 hs2
  rw [map_div₀, eq_div_iff h2]
  refine mul_right_cancel₀ (pow_ne_zero 2 h0) ?_
  calc centralCharge φ θ ^ 2 * φ (gaussSum k θ (-1)) * ((Real.sqrt r : ℝ) : ℂ) ^ 2
      = (centralCharge φ θ * (Real.sqrt r : ℝ)) ^ 2 * φ (gaussSum k θ (-1)) := by ring
    _ = φ (gaussSum k θ 1) * (φ (gaussSum k θ 1) * φ (gaussSum k θ (-1))) := by rw [hξ]; ring
    _ = φ (gaussSum k θ 1) * ((Real.sqrt r : ℝ) : ℂ) ^ 2 := by rw [hs2]

/-- The multiplicative central charge of a modular category over an algebraically closed field
of characteristic zero is a root of unity, for every homomorphism from the field to `ℂ`. -/
theorem IsModular.isOfFinOrder_centralCharge_map [CharZero k] (h : IsModular k θ)
    (φ : k →+* ℂ) : IsOfFinOrder (centralCharge φ θ) := by
  have h2 : IsOfFinOrder (centralCharge φ θ ^ 2) := by
    rw [h.centralCharge_sq_eq φ]
    exact (φ : k →* ℂ).isOfFinOrder (h.isOfFinOrder_gaussSum_div_gaussSum k)
  exact IsOfFinOrder.of_pow h2 two_ne_zero

/-- When the dimension of the category is the square of a natural number `n`, the
multiplicative central charge is the image of `τ⁺ / n`: it depends on the homomorphism to `ℂ`
only through the image of an element of the field. -/
theorem centralCharge_of_premodularDim_eq_sq {k : Type w} [Field k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] (φ : k →+* ℂ) (θ : 𝟭 C ≅ 𝟭 C) (n : ℕ)
    (h : premodularDim k θ = (n : k) ^ 2) : centralCharge φ θ = φ (gaussSum k θ 1 / n) := by
  have h1 : (φ (premodularDim k θ)).re = (n : ℝ) ^ 2 := by
    rw [h, map_pow, map_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
      Complex.ofReal_re]
  rw [centralCharge_eq, h1, Real.sqrt_sq (Nat.cast_nonneg n), map_div₀, map_natCast,
    Complex.ofReal_natCast]

end TensorCat

namespace TensorCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- In a modular category over `ℂ` the additive central charge `c` satisfies
`exp(2πi c/8) = ξ(C)`: the multiplicative central charge is a root of unity, so the default
value of `c` is not used. -/
theorem IsModular.chargePhase_additiveCentralCharge_eq (h : IsModular ℂ θ) :
    chargePhase (additiveCentralCharge θ) = centralCharge (RingHom.id ℂ) θ := by
  obtain ⟨n, hn, hx⟩ :=
    isOfFinOrder_iff_pow_eq_one.mp (h.isOfFinOrder_centralCharge_map (RingHom.id ℂ))
  exact TensorCat.chargePhase_additiveCentralCharge θ hn.ne' hx

end TensorCat

namespace TensorCat

section Relations

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [Fintype (SimpleClass C)] {θ : 𝟭 C ≅ 𝟭 C}

/-- Lemma 8.15.3 of Etingof–Gelaki–Nikshych–Ostrik, formula (8.58): in a pre-modular category
`∑_X θ_X dim(X) s_{XY} = dim(Y) θ_Y⁻¹ τ⁺(C)`. -/
theorem IsPremodular.sum_twistScalar_mul_ribbonScalarDim_mul_sMatrix (h : IsPremodular k θ)
    (y : SimpleClass C) :
    ∑ x : SimpleClass C, twistScalar k θ x.out * ribbonScalarDim k θ x.out * sMatrix k θ x y =
      ribbonScalarDim k θ y.out * (twistScalar k θ y.out)⁻¹ * gaussSum k θ 1 := by
  have := h.1
  have hr := h.2
  have key := ModularData.theta_mul_sum_theta_dim_S
    (N := fun x y z : SimpleClass C => fusionCoeff k x.out y.out z.out)
    (dual := SimpleClass.dual k) (one := SimpleClass.unit k C) (S := sMatrix k θ)
    (d := fun x => ribbonScalarDim k θ x.out) (θ := fun x => twistScalar k θ x.out)
    (SimpleClass.fusionCoeff_dual_frobenius k) (sMatrix_mul_sMatrix k θ hr.1) (sMatrix_symm k θ)
    (sMatrix_unit_right k θ) (hr.ribbonScalarDim_dual_out k) (ribbonScalarDim_unit_out k θ hr.1)
    (hr.1.twistScalar_mul_twistScalar_mul_sMatrix k) y
  have hτ : gaussSum k θ 1 =
      ∑ a : SimpleClass C, twistScalar k θ a.out * ribbonScalarDim k θ a.out ^ 2 := by
    rw [h.gaussSum_eq_sum k]
    simp
  have hy := twistScalar_out_ne_zero k θ y
  rw [hτ, eq_comm, mul_right_comm, mul_inv_eq_iff_eq_mul₀ hy, ← key, mul_comm]

variable [DecidableEq (SimpleClass C)]

/-- Corollary 8.15.5 of Etingof–Gelaki–Nikshych–Ostrik, formula (8.61): in a modular category
`∑_X θ_X⁻¹ dim(X) s_{XY} = dim(Y) θ_Y τ⁻(C)`. -/
theorem IsModular.sum_inv_twistScalar_mul_ribbonScalarDim_mul_sMatrix (h : IsModular k θ)
    (y : SimpleClass C) :
    ∑ x : SimpleClass C, (twistScalar k θ x.out)⁻¹ * ribbonScalarDim k θ x.out * sMatrix k θ x y =
      ribbonScalarDim k θ y.out * twistScalar k θ y.out * gaussSum k θ (-1) := by
  have := h.1.1
  have hr := h.1.2
  have hτ : gaussSum k θ (-1) =
      ∑ a : SimpleClass C, (twistScalar k θ a.out)⁻¹ * ribbonScalarDim k θ a.out ^ 2 := by
    rw [h.1.gaussSum_eq_sum k]
    simp
  rw [hτ]
  exact ModularData.sum_inv_theta_dim_S (N := fun x y z : SimpleClass C =>
      fusionCoeff k x.out y.out z.out) (dual := SimpleClass.dual k) (one := SimpleClass.unit k C)
    (d := fun x => ribbonScalarDim k θ x.out) (θ := fun x => twistScalar k θ x.out)
    (h.isUnit_det_sMatrix k) (SimpleClass.dual_involutive k) (SimpleClass.fusionCoeff_dual_unit k)
    (SimpleClass.fusionCoeff_dual_frobenius k) (fun x y z => fusionCoeff_comm k x.out y.out z.out)
    (sMatrix_mul_sMatrix k θ hr.1) (sMatrix_symm k θ) (sMatrix_unit_right k θ)
    (hr.sMatrix_dual_dual k) (fun x => ribbonScalarDim_ne_zero k θ x.out)
    (hr.ribbonScalarDim_dual_out k) (ribbonScalarDim_unit_out k θ hr.1)
    (hr.1.twistScalar_mul_twistScalar_mul_sMatrix k) (hr.twistScalar_dual_out k)
    (hr.1.twistScalar_unit_out k) (twistScalar_out_ne_zero k θ) y

/-- Formula (8.66) of Etingof–Gelaki–Nikshych–Ostrik: in a modular category the matrices
`s = S / √(dim C)` and `t = T`, transported along a homomorphism `φ` from the field to `ℂ`,
satisfy `(s t)^3 = ξ(C)⁻¹ s^2`, where `√(dim C)` is the positive square root of the positive
real number `φ (dim C)`. -/
theorem IsModular.normalized_sMatrix_mul_tMatrix_pow_three (h : IsModular k θ) (φ : k →+* ℂ) :
    ∃ r : ℝ, 0 < r ∧ φ (premodularDim k θ) = (r : ℂ) ∧
      ((((Real.sqrt r : ℝ) : ℂ)⁻¹ • φ.mapMatrix (sMatrix k θ)) * φ.mapMatrix (tMatrix k θ)) ^ 3 =
        (centralCharge φ θ)⁻¹ • (((Real.sqrt r : ℝ) : ℂ)⁻¹ • φ.mapMatrix (sMatrix k θ)) ^ 2 := by
  obtain ⟨r, hr, hD, hξ⟩ := h.1.centralCharge_mul_sqrt φ
  refine ⟨r, hr, hD, ?_⟩
  have h0 : ((Real.sqrt r : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; exact (Real.sqrt_pos.2 hr).ne'
  have hprod := congrArg φ (h.gaussSum_mul_gaussSum k)
  rw [map_mul, hD] at hprod
  have hs2 : ((Real.sqrt r : ℝ) : ℂ) ^ 2 = φ (gaussSum k θ 1) * φ (gaussSum k θ (-1)) := by
    rw [hprod, ← Complex.ofReal_pow, Real.sq_sqrt hr.le]
  have h1 : φ (gaussSum k θ 1) ≠ 0 := fun h0' => by
    rw [h0', zero_mul] at hs2
    exact pow_ne_zero 2 h0 hs2
  have hξ' : centralCharge φ θ = φ (gaussSum k θ 1) / ((Real.sqrt r : ℝ) : ℂ) :=
    eq_div_of_mul_eq h0 hξ
  have h3 : (φ.mapMatrix (sMatrix k θ) * φ.mapMatrix (tMatrix k θ)) ^ 3 =
      φ (gaussSum k θ (-1)) • φ.mapMatrix (sMatrix k θ) ^ 2 := by
    rw [← map_mul, ← map_pow, h.sMatrix_mul_tMatrix_pow_three k, ← map_pow]
    ext i j
    simp [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply]
  rw [smul_mul_assoc, smul_pow, smul_pow, h3, smul_smul, smul_smul, hξ']
  congr 1
  field_simp
  rw [hs2]
  ring

end Relations

section DeligneProduct

universe u₁ u₂ u₃

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] [RightRigidCategory E]
  {T : C × D ⥤ E} [T.Monoidal] {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D} {θE : 𝟭 E ≅ 𝟭 E}

/-- **The central charge of a Deligne product.**  Let `C`, `D` and `E` be pre-modular categories
over an algebraically closed field, and let a monoidal functor `T : C × D ⥤ E` exhibit `E` as
the Deligne product of `C` and `D`, compatibly with the braidings and with the twists.  Then
`ξ(E) = ξ(C) ξ(D)`, for every homomorphism from the field to `ℂ`. -/
theorem centralCharge_eq_mul_of_isDeligneProduct (hC : IsPremodular k θ)
    (hD : IsPremodular k θ') (hE : IsPremodular k θE) (hT : IsDeligneProduct k T)
    (hb : IsProdBraided T)
    (hθ : ∀ (X : C) (Y : D),
      θE.hom.app (T.obj (X, Y)) = T.map (Prod.mkHom (θ.hom.app X) (θ'.hom.app Y)))
    (φ : k →+* ℂ) : centralCharge φ θE = centralCharge φ θ * centralCharge φ θ' := by
  obtain ⟨r, hr, hr'⟩ := hC.exists_pos_map_premodularDim φ
  obtain ⟨s, hs, hs'⟩ := hD.exists_pos_map_premodularDim φ
  rw [centralCharge_eq, centralCharge_eq φ θ, centralCharge_eq φ θ',
    gaussSum_eq_mul_of_isDeligneProduct hC hD hE hT hb hθ,
    premodularDim_eq_mul_of_isDeligneProduct hC hD hE hT hb hθ, map_mul, map_mul, hr', hs',
    ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_re,
    Real.sqrt_mul hr.le, Complex.ofReal_mul, mul_div_mul_comm]

end DeligneProduct

section DeligneProductComplex

universe u₁ u₂ u₃

variable {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
  [BraidedCategory E] [RightRigidCategory E]
  {T : C × D ⥤ E} [T.Monoidal] {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D} {θE : 𝟭 E ≅ 𝟭 E}

/-- The phase of a sum of classes is the product of the phases. -/
theorem chargePhase_add (c c' : AddCircle (8 : ℚ)) :
    chargePhase (c + c') = chargePhase c * chargePhase c' := by
  simp [chargePhase, AddCircle.toCircle_add]

/-- **The additive central charge of a Deligne product.**  Let `C` and `D` be modular categories
over `ℂ` and `E` a pre-modular category, and let a monoidal functor `T : C × D ⥤ E` exhibit `E`
as the Deligne product of `C` and `D`, compatibly with the braidings and with the twists.  Then
`c(E) = c(C) + c(D)` in `ℚ/8ℤ`. -/
theorem additiveCentralCharge_eq_add_of_isDeligneProduct (hC : IsModular ℂ θ)
    (hD : IsModular ℂ θ') (hE : IsPremodular ℂ θE) (hT : IsDeligneProduct ℂ T)
    (hb : IsProdBraided T)
    (hθ : ∀ (X : C) (Y : D),
      θE.hom.app (T.obj (X, Y)) = T.map (Prod.mkHom (θ.hom.app X) (θ'.hom.app Y))) :
    additiveCentralCharge θE = additiveCentralCharge θ + additiveCentralCharge θ' := by
  refine additiveCentralCharge_eq_of_chargePhase_eq θE ?_
  rw [chargePhase_add, hC.chargePhase_additiveCentralCharge_eq,
    hD.chargePhase_additiveCentralCharge_eq,
    centralCharge_eq_mul_of_isDeligneProduct hC.1 hD.1 hE hT hb hθ]

end DeligneProductComplex

end TensorCat
