import Canon.NumberTheory.NumberField.Order.Quadratic
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integral
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.AdjoinRoot

noncomputable section

open IsLocalRing

namespace Subalgebra

section Order

variable {A F E : Type*} [CommRing A] [Field F] [CommRing E] [Algebra A F] [Algebra F E]
  [Algebra A E] [IsScalarTower A F E]

/-- `O_E` (the integral closure of `O_F` in `E`) is an order of `E`, when `F` is the
fraction field of `O_F` and `E/F` is algebraic.
Catalogue: nt-def-order-in-a-quadratic-extension. -/
theorem isOrder_integralClosure [IsDomain A] [IsFractionRing A F] [Algebra.IsAlgebraic F E] :
    (integralClosure A E).IsOrder F where
  le_integralClosure := le_rfl
  span_eq_top := by
    refine Submodule.eq_top_iff'.2 fun x => ?_
    obtain ⟨y, hy, hint⟩ := ((IsFractionRing.isAlgebraic_iff A F E).2
      (Algebra.IsAlgebraic.isAlgebraic x)).exists_integral_multiple
    have hy' : algebraMap A F y ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A F)).2 hy
    have hx : x = (algebraMap A F y)⁻¹ • (y • x) := by
      rw [← algebraMap_smul F y x, smul_smul, inv_mul_cancel₀ hy', one_smul]
    rw [hx]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hint)

/-- Non-instance: `O_F` alone is not an order of a quadratic extension `E/F` (its `F`-span is the
line `F·1`).
Catalogue: nt-def-order-in-a-quadratic-extension. -/
theorem not_isOrder_bot (h : Module.finrank F E = 2) : ¬ (⊥ : Subalgebra A E).IsOrder F := by
  intro hR
  have : FiniteDimensional F E := Module.finite_of_finrank_eq_succ h
  have hle : Submodule.span F ((⊥ : Subalgebra A E) : Set E) ≤ Submodule.span F {(1 : E)} := by
    rw [Submodule.span_le, Algebra.coe_bot]
    rintro _ ⟨a, rfl⟩
    exact Submodule.mem_span_singleton.2 ⟨algebraMap A F a, by
      rw [Algebra.smul_def, mul_one, ← IsScalarTower.algebraMap_apply]⟩
  rw [hR.span_eq_top] at hle
  have h1 := Submodule.finrank_mono hle
  have h2 := finrank_span_le_card (R := F) ({(1 : E)} : Set E)
  rw [finrank_top, h] at h1
  simp only [Set.toFinset_singleton, Finset.card_singleton] at h2
  omega

/-- Non-instance: a subring not contained in `O_E` is not an order, even if it spans: all of `ℚ`
is not an order of `ℚ` over `ℤ`, since `1/2` is not integral over `ℤ`.
Catalogue: nt-def-order-in-a-quadratic-extension. -/
theorem not_isOrder_top_rat : ¬ (⊤ : Subalgebra ℤ ℚ).IsOrder ℚ := by
  intro hR
  have hint : IsIntegral ℤ (1 / 2 : ℚ) :=
    hR.le_integralClosure (Algebra.mem_top (x := (1 / 2 : ℚ)))
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  have h2 : ((y * 2 : ℤ) : ℚ) = 1 := by
    rw [Int.cast_mul, ← eq_intCast (algebraMap ℤ ℚ), hy]
    norm_num
  have h3 : y * 2 = 1 := by exact_mod_cast h2
  omega

end Order

section Conductor

variable {A E : Type*} [CommRing A] [CommRing E] [Algebra A E]

/-- Characterisation, easiest instance: the order of conductor `O_E` (`I = A`) is `O_E`.
Catalogue: nt-def-conductor-level-of-an-order-in-a-quadratic-extension. -/
theorem orderOfConductor_top : orderOfConductor A E ⊤ = integralClosure A E := by
  rw [orderOfConductor, Submodule.top_smul, Subalgebra.coe_toSubmodule, Algebra.adjoin_eq]

/-- Every `O_F + I·O_E` lies in `O_E`.
Catalogue: nt-def-conductor-level-of-an-order-in-a-quadratic-extension. -/
theorem orderOfConductor_le_integralClosure (I : Ideal A) :
    orderOfConductor A E I ≤ integralClosure A E :=
  Algebra.adjoin_le fun _ hx => Submodule.smul_le_right hx

/-- The `A`-subalgebra `{(x, y) | x - y ∈ I}` of the split algebra `A × A`.
Catalogue: nt-def-conductor-level-of-an-order-in-a-quadratic-extension. -/
def prodCongr (A : Type*) [CommRing A] (I : Ideal A) : Subalgebra A (A × A) where
  carrier := {x | x.1 - x.2 ∈ I}
  mul_mem' {a b} ha hb := by
    have h : (a * b).1 - (a * b).2 = (a.1 - a.2) * b.1 + a.2 * (b.1 - b.2) := by
      simp only [Prod.fst_mul, Prod.snd_mul]; ring
    change (a * b).1 - (a * b).2 ∈ I
    rw [h]
    exact add_mem (I.mul_mem_right _ ha) (I.mul_mem_left _ hb)
  add_mem' {a b} ha hb := by
    have h : (a + b).1 - (a + b).2 = (a.1 - a.2) + (b.1 - b.2) := by
      simp only [Prod.fst_add, Prod.snd_add]; ring
    change (a + b).1 - (a + b).2 ∈ I
    rw [h]
    exact add_mem ha hb
  algebraMap_mem' r := by
    simp only [Prod.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      Set.mem_ofPred_eq, sub_self, zero_mem]

variable [IsLocalRing A]

/-- `ω(O_E) = 0`.
Catalogue: nt-def-conductor-level-of-an-order-in-a-quadratic-extension. -/
theorem conductorExponent_integralClosure : (integralClosure A E).conductorExponent = 0 := by
  refine le_antisymm ((iInf₂_le 0 ?_).trans (by simp only [CharP.cast_eq_zero, Std.le_refl]))
    bot_le
  rw [pow_zero, Ideal.one_eq_top, orderOfConductor_top]

/-- Degenerate case: a subring not contained in `O_E` has `ω = ⊤` (it is of no form
`O_F + 𝔭^n·O_E`).
Catalogue: nt-def-conductor-level-of-an-order-in-a-quadratic-extension. -/
theorem conductorExponent_eq_top_of_not_le {R : Subalgebra A E}
    (h : ¬ R ≤ integralClosure A E) : R.conductorExponent = ⊤ := by
  simp only [conductorExponent, iInf_eq_top]
  intro n hn
  exact absurd (hn ▸ orderOfConductor_le_integralClosure _) h

/-- Test, split case: in `E = A × A` the order `O_F + 𝔭·O_E = {(x, y) | x ≡ y mod 𝔭}` has
`ω = 1` (it is not `O_E`, since `(1, 0)` is not in it).
Catalogue: nt-def-conductor-level-of-an-order-in-a-quadratic-extension. -/
theorem conductorExponent_orderOfConductor_maximalIdeal_prod :
    (orderOfConductor A (A × A) (maximalIdeal A)).conductorExponent = 1 := by
  apply le_antisymm ((iInf₂_le 1 (by rw [pow_one])).trans
    (by simp only [Nat.cast_one, Std.le_refl]))
  refine le_iInf₂ fun n hn => ?_
  rcases n with _ | n
  · exfalso
    rw [pow_zero, Ideal.one_eq_top, orderOfConductor_top] at hn
    have hle : orderOfConductor A (A × A) (maximalIdeal A) ≤ prodCongr A (maximalIdeal A) := by
      refine Algebra.adjoin_le fun x hx => ?_
      have hx' : x ∈ Submodule.prod (maximalIdeal A) (maximalIdeal A) :=
        Submodule.smul_le.2 (fun r hr y _ => Submodule.mem_prod.2
          ⟨(Ideal.mul_mem_right y.1 _ hr : r * y.1 ∈ maximalIdeal A),
           (Ideal.mul_mem_right y.2 _ hr : r * y.2 ∈ maximalIdeal A)⟩) hx
      exact sub_mem (Submodule.mem_prod.1 hx').1 (Submodule.mem_prod.1 hx').2
    have h10 : ((1, 0) : A × A) ∈ orderOfConductor A (A × A) (maximalIdeal A) := by
      rw [hn]; exact _root_.IsIntegral.of_finite A _
    have h1 : (1 : A) - 0 ∈ maximalIdeal A := hle h10
    rw [sub_zero] at h1
    exact (maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).2 h1)
  · exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)

end Conductor

end Subalgebra

namespace Algebra

variable {A : Type*} [CommRing A] [IsLocalRing A]

/-- Test, split case: `γ = (1, 0)` generates `O_E = A × A` (the idempotent plays the role of
JL's unit `ε`), so `ω(γ) = 0`.
Catalogue: nt-def-the-order-r-and-the-invariant. -/
theorem adjoinConductorExponent_prod_one_zero :
    adjoinConductorExponent A ((1, 0) : A × A) = 0 := by
  have h : Algebra.adjoin A {((1, 0) : A × A)} = integralClosure A (A × A) := by
    refine le_antisymm (fun x _ => _root_.IsIntegral.of_finite A x) fun x _ => ?_
    have hx : x = x.2 • (1 : A × A) + (x.1 - x.2) • ((1, 0) : A × A) := by
      ext <;> simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.fst_add,
        Prod.smul_fst, Prod.fst_one, add_sub_cancel, Prod.snd_add, Prod.smul_snd, Prod.snd_one,
        add_zero]
    rw [hx]
    exact add_mem (Subalgebra.smul_mem _ (one_mem _) _)
      (Subalgebra.smul_mem _ (self_mem_adjoin_singleton A _) _)
  rw [adjoinConductorExponent, h, Subalgebra.conductorExponent_integralClosure]

/-- Characterisation instance, split case: for a uniformiser `ϖ` (`𝔭 = (ϖ)`) and any `a ∈ O_F`,
the order `R((a + ϖ, a)) = O_F[(a + ϖ, a)]` is `O_F + 𝔭·O_E`, so `ω((a + ϖ, a)) = 1`: `R(γ)`
depends on `γ` only modulo `O_F` (unlike `O_F + γ·O_E`, which is `O_E` for `a = 1`).
Catalogue: nt-def-the-order-r-and-the-invariant. -/
theorem adjoinConductorExponent_prod_uniformizer {ϖ : A}
    (hϖ : maximalIdeal A = Ideal.span {ϖ}) (a : A) :
    adjoinConductorExponent A ((a + ϖ, a) : A × A) = 1 := by
  have hmem : ((ϖ, 0) : A × A) ∈ Subalgebra.orderOfConductor A (A × A) (maximalIdeal A) := by
    refine subset_adjoin ?_
    have he : ((ϖ, 0) : A × A) = ϖ • ((1, 0) : A × A) := by
      ext <;> simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero]
    rw [SetLike.mem_coe, he]
    exact Submodule.smul_mem_smul (hϖ ▸ Ideal.mem_span_singleton_self ϖ : ϖ ∈ maximalIdeal A)
      (show ((1, 0) : A × A) ∈ Subalgebra.toSubmodule (integralClosure A (A × A)) from
        _root_.IsIntegral.of_finite A _)
  have h : Algebra.adjoin A {((a + ϖ, a) : A × A)} =
      Subalgebra.orderOfConductor A (A × A) (maximalIdeal A) := by
    apply le_antisymm
    · refine adjoin_le (Set.singleton_subset_iff.2 ?_)
      have he : ((a + ϖ, a) : A × A) = a • (1 : A × A) + ((ϖ, 0) : A × A) := by
        ext <;> simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_one, smul_eq_mul, mul_one,
          Prod.snd_add, Prod.smul_snd, Prod.snd_one, add_zero]
      rw [SetLike.mem_coe, he]
      exact add_mem (Subalgebra.smul_mem _ (one_mem _) _) hmem
    · refine adjoin_le fun x hx => ?_
      refine (Submodule.smul_le
        (P := Subalgebra.toSubmodule (Algebra.adjoin A {((a + ϖ, a) : A × A)}))).2
        (fun r hr y _ => ?_) hx
      rw [hϖ] at hr
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hr
      have hy : (c * ϖ) • y = (c * ϖ * y.2 - c * (y.1 - y.2) * a) • (1 : A × A) +
          (c * (y.1 - y.2)) • ((a + ϖ, a) : A × A) := by
        ext
        · simp only [Prod.smul_fst, Prod.fst_add, Prod.fst_one, smul_eq_mul]; ring
        · simp only [Prod.smul_snd, Prod.snd_add, Prod.snd_one, smul_eq_mul]; ring
      rw [hy]
      exact add_mem (Subalgebra.smul_mem _ (one_mem _) _)
        (Subalgebra.smul_mem _ (self_mem_adjoin_singleton A _) _)
  rw [adjoinConductorExponent, h,
    Subalgebra.conductorExponent_orderOfConductor_maximalIdeal_prod]

/-- Degenerate case, split case: for `O_F = A` a local domain that is not a field (e.g. a discrete
valuation ring such as `ℤ_[p]`) and `E = A × A`, every `γ ∈ O_F` has `ω(γ) = ⊤`, the case JL
exclude. `R(γ) = O_F` is of no form `O_F + 𝔭^n·O_E`: `(b, 0)` lies in `O_F + 𝔭^n·O_E` for any
`0 ≠ b ∈ 𝔭^n`, but not on the diagonal `O_F`.
Catalogue: nt-def-the-order-r-and-the-invariant. -/
theorem adjoinConductorExponent_algebraMap_prod [IsDomain A] (hA : ¬ IsField A) (a : A) :
    adjoinConductorExponent A (algebraMap A (A × A) a) = ⊤ := by
  rw [adjoinConductorExponent, adjoin_singleton_algebraMap]
  simp only [Subalgebra.conductorExponent, iInf_eq_top]
  intro n hn
  have hm : maximalIdeal A ≠ ⊥ := fun h => hA (isField_iff_maximalIdeal_eq.2 h)
  obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (pow_ne_zero n hm)
  have hmem : ((b, 0) : A × A) ∈
      Subalgebra.orderOfConductor A (A × A) (maximalIdeal A ^ n) := by
    refine subset_adjoin ?_
    have he : ((b, 0) : A × A) = b • ((1, 0) : A × A) := by
      ext <;> simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero]
    rw [SetLike.mem_coe, he]
    exact Submodule.smul_mem_smul hb
      (show ((1, 0) : A × A) ∈ Subalgebra.toSubmodule (integralClosure A (A × A)) from
        _root_.IsIntegral.of_finite A _)
  rw [← hn] at hmem
  obtain ⟨c, hc⟩ := mem_bot.1 hmem
  simp only [Prod.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    Prod.mk.injEq] at hc
  exact absurd (hc.1.symm.trans hc.2) hb0

end Algebra

namespace Subalgebra.SqrtTwoPrep

open Polynomial

/-- The quadratic extension `ℚ_[2](√2) = ℚ_[2][X]/(X² - 2)` of `ℚ_[2]`. -/
abbrev QpTwoSqrtTwo : Type := AdjoinRoot (X ^ 2 - C (2 : ℚ_[2]))

instance finite_qpTwoSqrtTwo_prep : Module.Finite ℚ_[2] QpTwoSqrtTwo :=
  (AdjoinRoot.powerBasis (X_pow_sub_C_ne_zero two_pos 2)).finite

/-- `ℚ_[2](√2)` is quadratic over `ℚ_[2]`. -/
theorem finrank_qpTwoSqrtTwo_prep : Module.finrank ℚ_[2] QpTwoSqrtTwo = 2 := by
  rw [(AdjoinRoot.powerBasis (X_pow_sub_C_ne_zero two_pos 2)).finrank,
    AdjoinRoot.powerBasis_dim, natDegree_X_pow_sub_C]

/-- The maximal order `O_E` (the integral closure of `O_F = ℤ_[2]`) of the quadratic extension
`E = ℚ_[2](√2)` of the non-archimedean local field `F = ℚ_[2]` is an order of `E`
(Jacquet–Langlands, Automorphic Forms on GL(2), §7, p. 124). Non-degenerate: `E` has dimension
`2` over `F`, and `O_F` alone is not an order of it (`not_isOrder_bot_qpTwoSqrtTwo_prep`).
Catalogue: nt-def-order-in-a-quadratic-extension. -/
theorem ordSqrt2_prepWitness :
    (integralClosure ℤ_[2] QpTwoSqrtTwo).IsOrder ℚ_[2] :=
  Subalgebra.isOrder_integralClosure

/-- Non-instance in the model: `O_F = ℤ_[2]` alone is not an order of `ℚ_[2](√2)`, so the order
`O_E` of `ordSqrt2_prepWitness` is strictly larger than `O_F`.
Catalogue: nt-def-order-in-a-quadratic-extension. -/
theorem not_isOrder_bot_qpTwoSqrtTwo_prep :
    ¬ (⊥ : Subalgebra ℤ_[2] QpTwoSqrtTwo).IsOrder ℚ_[2] :=
  Subalgebra.not_isOrder_bot finrank_qpTwoSqrtTwo_prep

end Subalgebra.SqrtTwoPrep

end
