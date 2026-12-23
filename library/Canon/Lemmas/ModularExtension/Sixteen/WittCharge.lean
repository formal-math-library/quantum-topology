/-
Witt equivalent modular extensions have the same central charge.
-/
import Canon.Lemmas.ModularExtension.Mext.Torsor
import Canon.Lemmas.TensorCat.FPGauss.Center
import Canon.Lemmas.TensorCat.FPGauss.Deligne
import Canon.Lemmas.TensorCat.FPGauss.PositiveTwist
import Canon.Lemmas.TensorCat.WittBraidedEquivalent
import Canon.Lemmas.TensorCat.WittDimension
import Canon.TensorCat.Witt

/-!
# The central charge of a modular extension is a Witt invariant

The Frobenius–Perron Gauss sum `TensorCat.fpGaussSum` of a braided fusion category over `ℂ` is
an invariant of braided equivalence, is multiplicative on Deligne products, and is a positive
real number, the global dimension of `A`, on the Drinfeld centre of a fusion category `A`. For
a modular category whose simple objects have positive dimensions it is the Gauss sum `τ⁻`, the
quotient of the positive square root of the dimension by the multiplicative central charge.
Hence two such categories that are Witt equivalent have central charges whose quotient is a
positive real number; the central charges are roots of unity, so they are equal.

* `TensorCat.IsProductWithCenter.fpGaussSum_eq`: the Frobenius–Perron Gauss sum of a product
  with a centre.
* `TensorCat.centralCharge_eq_of_isWittEquivalent`: the central charge is a Witt invariant.
* `TensorCat.ModularExtension.charge_eq_of_isWittEquivalent`: modular extensions with Witt
  equivalent carriers have the same charge.
* `TensorCat.ModularExtension.mk_eq_mk_iff_isWittEquivalent`: two modular extensions of the
  category of super vector spaces have the same class exactly when their carriers are Witt
  equivalent.
-/

universe v u₁ u₂ u₃

open CategoryTheory MonoidalCategory

namespace TensorCat

section Product

variable {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]

/-- The Frobenius–Perron Gauss sum of a product `P` of a braided fusion category `C` over `ℂ`
with the Drinfeld centre of a fusion category is that of `C` times a positive real number, the
global dimension of the fusion category. -/
theorem IsProductWithCenter.fpGaussSum_eq [IsFusion ℂ C]
    {P : Type u₃} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
    [BraidedCategory P] [RightRigidCategory P] (h : IsProductWithCenter ℂ C P) :
    ∃ a : ℝ, 0 < a ∧ fpGaussSum P = fpGaussSum C * (a : ℂ) := by
  obtain ⟨A, _, _, _, _, _, _, hA, pA, lA, hI, T, _, hT, hb⟩ := h
  obtain rfl := hI.preadditive_eq
  obtain rfl := hI.linear_eq
  have hZ : IsFusion ℂ (DrinfeldCenter A) := DrinfeldCenter.isFusion_of_isFusion_of_charZero ℂ
  let _ : RigidCategory A := IsMultitensor.rigidCategory ℂ A
  let _ : RigidCategory (DrinfeldCenter A) := IsMultitensor.rigidCategory ℂ (DrinfeldCenter A)
  obtain ⟨r, hr, e⟩ := isTotallyPositive_globalDim ℂ A (globalDim ℂ A) (minpoly.aeval ℚ _)
  exact ⟨r, hr, by
    rw [fpGaussSum_eq_mul_of_isDeligneProduct hT hb, fpGaussSum_drinfeldCenter A, e]⟩

end Product

section Charge

variable {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D]

/-- In a modular category over `ℂ` whose simple objects have positive dimensions, the
multiplicative central charge times the Frobenius–Perron Gauss sum is a positive real number,
the square root of the dimension of the category. -/
theorem IsModular.exists_centralCharge_mul_fpGaussSum_eq {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular ℂ θ)
    (hpos : IsPositiveTwist (RingHom.id ℂ) θ) :
    ∃ s : ℝ, 0 < s ∧ centralCharge (RingHom.id ℂ) θ * fpGaussSum C = (s : ℂ) := by
  have := h.1.1
  obtain ⟨hfin, -⟩ := h.2
  have : Nonempty (SimpleClass C) := ⟨SimpleClass.unit ℂ C⟩
  obtain ⟨r, hr, hD⟩ := hpos.exists_premodularDim_eq
  have h0 : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
  have hs : ((Real.sqrt r : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; exact h0.ne'
  have hs2 : ((Real.sqrt r : ℝ) : ℂ) ^ 2 = premodularDim ℂ θ := by
    rw [hD, ← Complex.ofReal_pow, Real.sq_sqrt hr.le]
  refine ⟨Real.sqrt r, h0, ?_⟩
  rw [hpos.fpGaussSum_eq, centralCharge_id, hD, Complex.ofReal_re, div_mul_eq_mul_div,
    h.gaussSum_mul_gaussSum ℂ, ← hs2, sq, mul_div_assoc, div_self hs, mul_one]

/-- **The central charge is a Witt invariant.** Two modular categories over `ℂ` whose simple
objects have positive dimensions and which are Witt equivalent have the same multiplicative
central charge. -/
theorem centralCharge_eq_of_isWittEquivalent {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D}
    (hM : IsModular ℂ θ) (hM' : IsModular ℂ θ') (hθ : IsPositiveTwist (RingHom.id ℂ) θ)
    (hθ' : IsPositiveTwist (RingHom.id ℂ) θ') (h : IsWittEquivalent ℂ C D) :
    centralCharge (RingHom.id ℂ) θ = centralCharge (RingHom.id ℂ) θ' := by
  obtain ⟨hC, hD, P₁, _, _, _, _, _, _, _, P₂, _, _, _, _, _, _, _, h₁, h₂, F, hB, hF, hE⟩ := h
  obtain ⟨hP₁, -⟩ := h₁.isFusion_and_globalDim
  obtain ⟨hP₂, -⟩ := h₂.isFusion_and_globalDim
  let _ : RigidCategory P₁ := IsMultitensor.rigidCategory ℂ P₁
  let _ : RigidCategory P₂ := IsMultitensor.rigidCategory ℂ P₂
  have := hF.1
  have := hF.2.1
  obtain ⟨a, ha, ea⟩ := h₁.fpGaussSum_eq
  obtain ⟨b, hb, eb⟩ := h₂.fpGaussSum_eq
  have e : fpGaussSum C * (a : ℂ) = fpGaussSum D * (b : ℂ) := by
    rw [← ea, ← eb, fpGaussSum_eq_of_equivalence F]
  obtain ⟨s, hs, es⟩ := hM.exists_centralCharge_mul_fpGaussSum_eq hθ
  obtain ⟨t, ht, et⟩ := hM'.exists_centralCharge_mul_fpGaussSum_eq hθ'
  have key : centralCharge (RingHom.id ℂ) θ' * ((s * a : ℝ) : ℂ) =
      centralCharge (RingHom.id ℂ) θ * ((t * b : ℝ) : ℂ) := by
    push_cast
    rw [← es, ← et]
    linear_combination (centralCharge (RingHom.id ℂ) θ * centralCharge (RingHom.id ℂ) θ') * e
  have hξ : ‖centralCharge (RingHom.id ℂ) θ‖ = 1 :=
    (hM.isOfFinOrder_centralCharge hθ).norm_eq_one
  have hξ' : ‖centralCharge (RingHom.id ℂ) θ'‖ = 1 :=
    (hM'.isOfFinOrder_centralCharge hθ').norm_eq_one
  have hn := congrArg norm key
  rw [norm_mul, norm_mul, hξ, hξ', one_mul, one_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (mul_pos hs ha).le, Real.norm_of_nonneg (mul_pos ht hb).le] at hn
  rw [hn] at key
  have hne : ((t * b : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; exact (mul_pos ht hb).ne'
  exact (mul_right_cancel₀ hne key).symm

end Charge

namespace ModularExtension

variable {B : Type u₁} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B]
  {B' : Type u₂} [Category.{v} B'] [Preadditive B'] [Linear ℂ B'] [MonoidalCategory B']
  [BraidedCategory B']

/-- **Witt equivalent modular extensions have the same charge.** If the carriers of two
modular extensions are Witt equivalent, the extensions have the same multiplicative central
charge. -/
theorem charge_eq_of_isWittEquivalent (E : ModularExtension B) (E' : ModularExtension B')
    (h : IsWittEquivalent ℂ E.carrier E'.carrier) : E.charge = E'.charge := by
  let r : RightRigidCategory E.carrier :=
    (IsMultitensor.rigidCategory ℂ E.carrier).toRightRigidCategory
  let r' : RightRigidCategory E'.carrier :=
    (IsMultitensor.rigidCategory ℂ E'.carrier).toRightRigidCategory
  obtain ⟨θ, hθ⟩ := E.exists_isPositiveTwist
  obtain ⟨θ', hθ'⟩ := E'.exists_isPositiveTwist
  rw [E.charge_eq hθ, E'.charge_eq hθ']
  exact centralCharge_eq_of_isWittEquivalent
    (hθ.isModular E.isMinimalExtension.hasTrivialMugerCenter)
    (hθ'.isModular E'.isMinimalExtension.hasTrivialMugerCenter) hθ hθ' h

/-- **Classes of modular extensions of `sVec` and Witt classes.** Two modular extensions of
the category of super vector spaces have the same class in `Mext(sVec)` exactly when their
carriers are Witt equivalent: equivalent extensions have braided equivalent carriers, and
Witt equivalent carriers have the same charge, which for an extension of `sVec` is its
braiding invariant. -/
theorem mk_eq_mk_iff_isWittEquivalent (E E' : ModularExtension SVec.1) :
    Mext.mk E = Mext.mk E' ↔ IsWittEquivalent ℂ E.carrier E'.carrier :=
  ⟨fun h => (isBraidedEquivalent_of_mk_eq h).isWittEquivalent,
    fun h => (Sixteen.mk_eq_mk_iff_invariant_eq E E').2 (by
      rw [← E.charge_eq_invariant, ← E'.charge_eq_invariant]
      exact charge_eq_of_isWittEquivalent E E' h)⟩

end ModularExtension

end TensorCat
