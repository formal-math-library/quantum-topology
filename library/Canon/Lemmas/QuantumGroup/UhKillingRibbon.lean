/-
The ribbon Hopf algebra laws of the Drinfeld–Jimbo algebra, and the Killing normalisation.
-/
import Canon.Lemmas.QuantumGroup.UhCentralGroupLike
import Canon.Lemmas.QuantumGroup.UhKillingFirstOrder
import Canon.Lemmas.QuantumGroup.UhRootKComul
import Canon.Lemmas.QuantumGroup.HadicPBW.ClassicalLimit
import Canon.Lemmas.Hadic.BalancedRibbon
import Canon.Lemmas.Lie.Split.KillingCoroot
import Canon.Lemmas.QuantumInvariant.WeightForm
import Canon.Hadic.Core

/-!
# The ribbon Hopf algebra laws of `U_h(𝔤)`

Let `U_h(𝔤)` be the algebra `QuantumGroup.UhB K C t` of a Cartan datum `C` of finite type.

## Main results

* `QuantumGroup.UhB.KillingRibbon.rootK_neg_twoRho_mul`: `K_{-2ρ} x = S²(x) K_{-2ρ}`.
* `QuantumGroup.UhB.KillingRibbon.isRibbonElement_ribbonElement_rMatrixOp`: at a constant
  parameter `c ≠ 0`, the element `∑ S(α) K_{-2ρ} β` is a ribbon element for the universal
  R-matrix `R = ∑ α ⊗ β` along a reduced word of the longest element.
* `QuantumGroup.UhB.KillingRibbon.d_mul_killingForm_eq`: for Chevalley generators with an
  indecomposable Cartan datum, the number `d_i κ(h_i, h_i)` does not depend on `i`.
* `QuantumGroup.UhB.KillingRibbon.exists_algEquiv_formalSeries_comm_mul_eq_inv_smul`: at the
  parameter `a / (d_i κ(h_i, h_i))`, `a ≠ 0`, the first-order term of `R₂₁ R` is the Casimir
  tensor of the multiple `a⁻¹ κ` of the Killing form.
-/

open PowerSeries

namespace QuantumGroup

namespace UhB

namespace KillingRibbon

section Balanced

variable {I : Type*} (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧)

/-- `[H_γ, E_j] = (γ, α_j) E_j` for `γ` in the root lattice, with
`(γ, α_j) = ∑ i, γ i * (α_i, α_j)`. -/
theorem rootH_mul_E_sub (γ : I →₀ ℤ) (j : I) :
    rootH k C t γ * E k C t j - E k C t j * rootH k C t γ =
      (γ.sum fun i n => n * C.pairing i j) • E k C t j := by
  rw [rootH_eq_sum_zsmul_H]
  unfold Finsupp.sum
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, H_mul_E_sub, smul_smul, mul_assoc]
  rfl

/-- `[H_γ, F_j] = -(γ, α_j) F_j` for `γ` in the root lattice. -/
theorem rootH_mul_F_sub (γ : I →₀ ℤ) (j : I) :
    rootH k C t γ * F k C t j - F k C t j * rootH k C t γ =
      (-(γ.sum fun i n => n * C.pairing i j)) • F k C t j := by
  rw [rootH_eq_sum_zsmul_H]
  unfold Finsupp.sum
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, neg_smul, Finset.sum_smul,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, H_mul_F_sub, smul_neg, smul_smul, mul_assoc]
  rfl

/-- `K_γ E_j = q^(γ, α_j) E_j K_γ` for `γ` in the root lattice. -/
theorem rootK_mul_E (γ : I →₀ ℤ) (j : I) :
    (rootK k C t γ : UhB k C t) * E k C t j =
      ((q k t ^ (γ.sum fun i n => n * C.pairing i j) : (k⟦X⟧)ˣ) : k⟦X⟧) •
        (E k C t j * rootK k C t γ) := by
  rw [rootK_eq_cartanEval, q_zpow_val]
  exact cartanEval_exp_mul_of_sub_eq_zsmul t (rootH_mul_E_sub k C t γ j)

/-- `K_γ F_j = q^(-(γ, α_j)) F_j K_γ` for `γ` in the root lattice. -/
theorem rootK_mul_F (γ : I →₀ ℤ) (j : I) :
    (rootK k C t γ : UhB k C t) * F k C t j =
      ((q k t ^ (-(γ.sum fun i n => n * C.pairing i j)) : (k⟦X⟧)ˣ) : k⟦X⟧) •
        (F k C t j * rootK k C t γ) := by
  rw [rootK_eq_cartanEval, q_zpow_val]
  exact cartanEval_exp_mul_of_sub_eq_zsmul t (rootH_mul_F_sub k C t γ j)

/-- The elements `H_γ` of the root lattice commute with the generators `H_j`. -/
theorem rootH_commute_H (γ : I →₀ ℤ) (j : I) : Commute (rootH k C t γ) (H k C t j) := by
  rw [rootH_eq_sum_zsmul_H]
  unfold Finsupp.sum
  exact Commute.sum_left _ _ _ fun i _ =>
    (show Commute (H k C t i) (H k C t j) from H_mul_H k C t i j).smul_left _

/-- The elements `H_γ` of the root lattice commute with each other. -/
theorem rootH_commute (γ δ : I →₀ ℤ) : Commute (rootH k C t γ) (rootH k C t δ) := by
  conv_rhs => rw [rootH_eq_sum_zsmul_H]
  unfold Finsupp.sum
  exact Commute.sum_right _ _ _ fun i _ => (rootH_commute_H k C t γ i).smul_right _

/-- `K_γ K_{-γ} = 1` for `γ` in the root lattice. -/
theorem rootK_mul_rootK_neg (γ : I →₀ ℤ) :
    (rootK k C t γ : UhB k C t) * (rootK k C t (-γ) : UhB k C t) = 1 := by
  have hadd : rootH k C t γ + rootH k C t (-γ) = 0 := by
    rw [rootH_eq_sum_zsmul_H, rootH_eq_sum_zsmul_H,
      ← Finsupp.sum_add_index' (fun i => by rw [zero_mul, zero_smul])
        fun i m n => by rw [add_mul, add_smul],
      add_neg_cancel, Finsupp.sum_zero_index]
  rw [rootK_eq_cartanEval, rootK_eq_cartanEval,
    ← cartanEval_add_exp t (rootH_commute k C t γ (-γ)), hadd, cartanEval_zero_exp]

/-- `K_{-γ} = K_γ⁻¹` for `γ` in the root lattice. -/
theorem rootK_neg (γ : I →₀ ℤ) : rootK k C t (-γ) = (rootK k C t γ)⁻¹ :=
  eq_inv_of_mul_eq_one_right (Units.ext (rootK_mul_rootK_neg k C t γ))

variable [Fintype I] [DecidableEq I]

/-- **The balanced element.**  In finite type `K_{-2ρ} x = S²(x) K_{-2ρ}` for all `x`, at every
parameter. -/
theorem rootK_neg_twoRho_mul (hC : C.IsFiniteType) (x : UhB k C t) :
    (rootK k C t (-C.twoRho) : UhB k C t) * x =
      antipode k C t (antipode k C t x) * (rootK k C t (-C.twoRho) : UhB k C t) := by
  have hsum : ∀ j, (C.twoRho.sum fun i n => n * C.pairing i j) = (C.d j : ℤ) * 2 := by
    intro j
    rw [Finsupp.sum_fintype _ _ (by simp), mul_comm]
    exact hC.form_twoRho_simpleRoot j
  have h := antipode_antipode_eq_conj k C t (rootK k C t C.twoRho)
    (fun i => by rw [rootK_mul_E, hsum, zpow_mul, zpow_natCast])
    (fun i => by rw [rootK_mul_F, hsum, ← zpow_natCast, ← zpow_mul, mul_neg])
    (fun i => by
      rw [rootK_eq_cartanEval]
      exact (cartanEval_commute (rootH_commute_H k C t C.twoRho i) _).eq) x
  rw [rootK_neg, h, mul_assoc, mul_assoc, Units.mul_inv, mul_one]

omit [DecidableEq I] in
/-- `K_{-2ρ}` is `1` modulo `h`. -/
theorem exists_rootK_neg_twoRho_eq :
    ∃ y : UhB k C t, (rootK k C t (-C.twoRho) : UhB k C t) = 1 + (X : k⟦X⟧) • y := by
  have h : toModH k C t (rootK k C t (-C.twoRho) : UhB k C t) = toModH k C t 1 := by
    rw [toModH_rootK, map_one]
  obtain ⟨y, hy⟩ := toModH_eq_iff.mp h
  exact ⟨y, by rw [← hy]; abel⟩

end Balanced

section Laws

variable {I : Type*} [Fintype I] [DecidableEq I] {K : Type*} [Field K] [Algebra ℚ K]
  {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra K 𝔤] [FiniteDimensional K 𝔤] {𝔥 : LieSubalgebra K 𝔤}
  (b : LieAlgebra.Basis I 𝔥) (C : CartanDatum I) (hb : ∀ i j, b.A i j = C.cartan j i)
  (hC : C.IsFiniteType) {w : List I} (hw : C.IsLongestWord w) {c : K} (hc : c ≠ 0)

include b hb hw hc in
/-- **The ribbon element of `U_h(𝔤)`.**  At a constant parameter `c ≠ 0`, the element
`∑ S(α) K_{-2ρ} β` is a ribbon element for the universal R-matrix `R = ∑ α ⊗ β` along a reduced
word of the longest element of the Weyl group: it is central, with `v² = u S(u)`, `S(v) = v`,
`ε(v) = 1` and `R₂₁ R Δ(v) = v ⊗̂ v`. -/
theorem isRibbonElement_ribbonElement_rMatrixOp :
    Hadic.IsRibbonElement K (comul K C (PowerSeries.C c)) (counit K C (PowerSeries.C c))
      (antipode K C (PowerSeries.C c)) (rMatrixOp K C (PowerSeries.C c) hC w)
      (Hadic.ribbonFormula K (antipode K C (PowerSeries.C c))
        (rMatrixOp K C (PowerSeries.C c) hC w)
        (rootK K C (PowerSeries.C c) (-C.twoRho))) := by
  have : CharZero K := algebraRat.charZero K
  have hR : Hadic.IsUniversalRMatrix K (comul K C (PowerSeries.C c))
      (rMatrixOp K C (PowerSeries.C c) hC w) :=
    isUniversalRMatrix_rMatrixOp_C K C hC (isUnit_iff_ne_zero.mpr hc) hw
  have ht : constantCoeff (PowerSeries.C c : K⟦X⟧) ≠ 0 := by
    rw [constantCoeff_C]
    exact hc
  have hS := isAntipode_antipode K C (PowerSeries.C c)
  have hbal := rootK_neg_twoRho_mul K C (PowerSeries.C c) hC
  have hv := hS.completionLinearLift_antipode_mul_mul K hbal
    (rMatrixOp K C (PowerSeries.C c) hC w)
  have hsq := mul_mul_antipode_drinfeldElement K C _ b hC ht w hw hb hR
    (exists_rMatrixOp_eq_one_add_X_smul K C _ hC w) (comul_rootK K C _ _) hbal
    (exists_rootK_neg_twoRho_eq K C _)
  rw [Hadic.ribbonFormula, hv]
  exact hR.isRibbonElement_antipode_drinfeldElement_mul K hS (Units.isUnit _)
    (comul_rootK K C _ _) hbal hsq

end Laws

section Killing

variable {I : Type*} [Fintype I] {K : Type*} [Field K] [Algebra ℚ K]
  {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra K 𝔤] {𝔥 : LieSubalgebra K 𝔤}
  (b : LieAlgebra.Basis I 𝔥) (C : CartanDatum I) (hb : ∀ i j, b.A i j = C.cartan j i)

omit [Algebra ℚ K] in
/-- The Killing form on the coroots: `κ(h_j, h_l) = α_j(h_l) κ(e_j, f_j)`. -/
theorem killingForm_h_h (j l : I) :
    killingForm K 𝔤 (b.h j) (b.h l) = (b.A j l : K) * killingForm K 𝔤 (b.e j) (b.f j) := by
  have h1 : ⁅b.f j, b.h l⁆ = b.A j l • b.f j := by
    rw [← lie_skew, b.lie_h_f, neg_smul, neg_neg]
  rw [← (b.sl2 j).lie_e_f, killingForm, LieModule.traceForm_apply_lie_apply, h1, map_zsmul,
    zsmul_eq_mul]

include hb in
/-- The number `d_j κ(h_j, h_j)` is the same for two indices joined in the Dynkin diagram. -/
theorem d_mul_killingForm_eq_of_cartan_ne_zero {j l : I} (h : C.cartan j l ≠ 0) :
    (C.d j : K) * killingForm K 𝔤 (b.h j) (b.h j) =
      (C.d l : K) * killingForm K 𝔤 (b.h l) (b.h l) := by
  have : CharZero K := algebraRat.charZero K
  have h1 := killingForm_h_h (K := K) b j l
  have h2 := killingForm_h_h (K := K) b l j
  have h3 : killingForm K 𝔤 (b.h j) (b.h l) = killingForm K 𝔤 (b.h l) (b.h j) :=
    LieModule.traceForm_comm K 𝔤 𝔤 _ _
  have hjj := killingForm_h_h (K := K) b j j
  have hll := killingForm_h_h (K := K) b l l
  rw [hb, C.cartan_diag] at hjj hll
  rw [hb] at h1 h2
  have hs : ((C.d j : ℤ) : K) * ((C.cartan j l : ℤ) : K) =
      ((C.d l : ℤ) : K) * ((C.cartan l j : ℤ) : K) := by
    exact_mod_cast congrArg (Int.cast : ℤ → K) (C.symm j l)
  have ha : ((C.cartan j l : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr h
  rw [hjj, hll]
  have e : ((C.cartan j l : ℤ) : K) * ((C.d j : K) * killingForm K 𝔤 (b.e j) (b.f j)) =
      ((C.cartan j l : ℤ) : K) * ((C.d l : K) * killingForm K 𝔤 (b.e l) (b.f l)) := by
    have h4 : ((C.cartan l j : ℤ) : K) * killingForm K 𝔤 (b.e j) (b.f j) =
        ((C.cartan j l : ℤ) : K) * killingForm K 𝔤 (b.e l) (b.f l) := by
      rw [← h1, ← h2, h3]
    have hs' : (C.d j : K) * ((C.cartan j l : ℤ) : K) =
        (C.d l : K) * ((C.cartan l j : ℤ) : K) := by
      simpa using hs
    linear_combination (killingForm K 𝔤 (b.e j) (b.f j)) * hs' + (C.d l : K) * h4
  have e' := mul_left_cancel₀ ha e
  push_cast
  linear_combination (2 : K) * e'

include hb in
/-- **The Killing normalisation does not depend on the index.**  For Chevalley generators whose
Cartan matrix is that of an indecomposable Cartan datum, the number `d_i κ(h_i, h_i)` is the
same for all `i`. -/
theorem d_mul_killingForm_eq (hC : C.IsIndecomposable) (i j : I) :
    (C.d j : K) * killingForm K 𝔤 (b.h j) (b.h j) =
      (C.d i : K) * killingForm K 𝔤 (b.h i) (b.h i) := by
  classical
  have hS := hC.2 (Finset.univ.filter fun l => (C.d l : K) * killingForm K 𝔤 (b.h l) (b.h l) =
    (C.d i : K) * killingForm K 𝔤 (b.h i) (b.h i)) ⟨i, by simp⟩ (fun l hl m hm => by
      by_contra hne
      apply hm
      rw [Finset.mem_filter] at hl ⊢
      exact ⟨Finset.mem_univ _,
        (d_mul_killingForm_eq_of_cartan_ne_zero b C hb hne).symm.trans hl.2⟩)
  have hl : j ∈ Finset.univ.filter fun l => (C.d l : K) * killingForm K 𝔤 (b.h l) (b.h l) =
      (C.d i : K) * killingForm K 𝔤 (b.h i) (b.h i) := by
    rw [hS]
    exact Finset.mem_univ _
  exact (Finset.mem_filter.mp hl).2

/-- In finite dimension `κ(h_i, h_i) ≠ 0`, and the number `1 / (d_i κ(h_i, h_i))` is not zero. -/
theorem inv_d_mul_killingForm_ne_zero [FiniteDimensional K 𝔤] (i : I) :
    ((C.d i : K) * killingForm K 𝔤 (b.h i) (b.h i))⁻¹ ≠ 0 := by
  have : CharZero K := algebraRat.charZero K
  have hd : (C.d i : K) ≠ 0 := Nat.cast_ne_zero.mpr (C.d_pos i).ne'
  exact inv_ne_zero (mul_ne_zero hd (b.killingForm_h_h_ne_zero i))

include hb in
/-- **The Killing normalisation.**  For Chevalley generators of a Lie algebra of finite
dimension whose Cartan matrix is that of an indecomposable Cartan datum, the number
`c = 1 / (d_i κ(h_i, h_i))` satisfies `κ(h_j, h_j) c d_j = 1` for every `j`. -/
theorem killingForm_mul_inv_mul_d [FiniteDimensional K 𝔤] (hC : C.IsIndecomposable) (i j : I) :
    killingForm K 𝔤 (b.h j) (b.h j) *
      (((C.d i : K) * killingForm K 𝔤 (b.h i) (b.h i))⁻¹ * C.d j) = 1 := by
  have : CharZero K := algebraRat.charZero K
  rw [← d_mul_killingForm_eq b C hb hC i j]
  have hd : (C.d j : K) ≠ 0 := Nat.cast_ne_zero.mpr (C.d_pos j).ne'
  have h0 := b.killingForm_h_h_ne_zero (K := K) j
  field_simp

end Killing

section Multiple

universe u

variable {I : Type} [Fintype I] [DecidableEq I] {K : Type u} [Field K] [Algebra ℚ K]
  {𝔤 : Type u} [LieRing 𝔤] [LieAlgebra K 𝔤] [FiniteDimensional K 𝔤] {𝔥 : LieSubalgebra K 𝔤}
  (b : LieAlgebra.Basis I 𝔥) (C : CartanDatum I) (hb : ∀ i j, b.A i j = C.cartan j i)

omit [DecidableEq I] in
/-- For `a ≠ 0` the number `a / (d_i κ(h_i, h_i))` is not zero. -/
theorem mul_inv_d_mul_killingForm_ne_zero {a : K} (ha : a ≠ 0) (i : I) :
    a * ((C.d i : K) * killingForm K 𝔤 (b.h i) (b.h i))⁻¹ ≠ 0 :=
  mul_ne_zero ha (inv_d_mul_killingForm_ne_zero b C i)

include hb in
/-- **The first-order term at a multiple of the Killing parameter.**  For Chevalley generators
`b` of a Lie algebra of finite dimension whose Cartan matrix is that of an indecomposable
Cartan datum `C` of finite type, and a scalar `a ≠ 0`, at the parameter `a / (d_i κ(h_i, h_i))`
there is an isomorphism `ψ` of `U_h(𝔤)` onto `U(𝔤)⟦h⟧`, the identity on the generators modulo
`h`, such that `ψ ⊗̂ ψ` carries `R₂₁ R` to `1 + h τ'` modulo `h²`, where `τ'` is the Casimir
tensor of the multiple `a⁻¹ κ` of the Killing form `κ`: it is `a τ` for the Casimir tensor `τ`
of `κ`. -/
theorem exists_algEquiv_formalSeries_comm_mul_eq_inv_smul (hC : C.IsFiniteType)
    (hC' : C.IsIndecomposable) {w : List I} (hw : C.IsLongestWord w) {a : K} (ha : a ≠ 0)
    (i : I) :
    ∃ (ψ : UhB K C (PowerSeries.C (a * ((C.d i : K) * killingForm K 𝔤 (b.h i) (b.h i))⁻¹))
          ≃ₐ[K⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra K 𝔤))
      (Y : PowerSeries (PiTensorProduct K fun _ : Fin 2 => UniversalEnvelopingAlgebra K 𝔤)),
      Hadic.FormalSeries.toPowerSeries
          (Hadic.FormalSeries.tensorSquare K (UniversalEnvelopingAlgebra K 𝔤)
            (Hadic.completedTensorMap K ψ.toAlgHom ψ.toAlgHom
              (Hadic.completedTensorComm K _ _ (rMatrixOp K C
                  (PowerSeries.C (a * ((C.d i : K) * killingForm K 𝔤 (b.h i) (b.h i))⁻¹)) hC w) *
                rMatrixOp K C
                  (PowerSeries.C (a * ((C.d i : K) * killingForm K 𝔤 (b.h i) (b.h i))⁻¹)) hC w))) =
        1 + PowerSeries.X *
          (PowerSeries.C (UniversalEnvelopingAlgebra.legPair K 𝔤 2 0 1
            (LieAlgebra.casimirTensor (a⁻¹ • killingForm K 𝔤))) + PowerSeries.X * Y) ∧
      (∀ j, constantCoeff (Hadic.FormalSeries.toPowerSeries (ψ (UhB.E K C
          (PowerSeries.C (a * ((C.d i : K) * killingForm K 𝔤 (b.h i) (b.h i))⁻¹)) j))) =
        UniversalEnvelopingAlgebra.ι K (b.e j)) ∧
      (∀ j, constantCoeff (Hadic.FormalSeries.toPowerSeries (ψ (UhB.F K C
          (PowerSeries.C (a * ((C.d i : K) * killingForm K 𝔤 (b.h i) (b.h i))⁻¹)) j))) =
        UniversalEnvelopingAlgebra.ι K (b.f j)) ∧
      ∀ j, constantCoeff (Hadic.FormalSeries.toPowerSeries (ψ (UhB.H K C
          (PowerSeries.C (a * ((C.d i : K) * killingForm K 𝔤 (b.h i) (b.h i))⁻¹)) j))) =
        UniversalEnvelopingAlgebra.ι K (b.h j) := by
  have hc0 := mul_inv_d_mul_killingForm_ne_zero b C ha i
  have hc1 : ∀ j, (a⁻¹ • killingForm K 𝔤) (b.h j) (b.h j) *
      (a * ((C.d i : K) * killingForm K 𝔤 (b.h i) (b.h i))⁻¹ * C.d j) = 1 := fun j => by
    have h := killingForm_mul_inv_mul_d b C hb hC' i j
    rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]
    calc a⁻¹ * killingForm K 𝔤 (b.h j) (b.h j) *
          (a * ((C.d i : K) * killingForm K 𝔤 (b.h i) (b.h i))⁻¹ * C.d j)
        = a⁻¹ * a * (killingForm K 𝔤 (b.h j) (b.h j) *
            (((C.d i : K) * killingForm K 𝔤 (b.h i) (b.h i))⁻¹ * C.d j)) := by ring
      _ = 1 := by rw [inv_mul_cancel₀ ha, h, one_mul]
  generalize a * ((C.d i : K) * killingForm K 𝔤 (b.h i) (b.h i))⁻¹ = c at hc0 hc1 ⊢
  have : CharZero K := algebraRat.charZero K
  have : LieAlgebra.IsKilling K 𝔤 := b.isKilling C hb hC
  have hB := LieAlgebra.bijective_units_smul (LieAlgebra.bijective_of_nondegenerate
    (LieAlgebra.IsKilling.killingForm_nondegenerate K 𝔤)) (Units.mk0 a⁻¹ (inv_ne_zero ha))
  have hsymm0 : (killingForm K 𝔤).IsSymm :=
    LinearMap.BilinForm.isSymm_iff.mpr (LieModule.traceForm_isSymm K 𝔤 𝔤)
  have hsymm : (a⁻¹ • killingForm K 𝔤).IsSymm :=
    ⟨fun x y => by
      rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        hsymm0.eq x y]⟩
  have hinv0 : (killingForm K 𝔤).lieInvariant 𝔤 := LieModule.traceForm_lieInvariant K 𝔤 𝔤
  have hinv : (a⁻¹ • killingForm K 𝔤).lieInvariant 𝔤 := fun x y z => by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      hinv0 x y z, smul_neg]
  obtain ⟨F, ψ, h, hE, hF, hH⟩ := exists_isTwistPackageOp_of_rat C hC b hb
    (a⁻¹ • killingForm K 𝔤) hB hsymm hinv c hc1 (isUnit_iff_ne_zero.mpr hc0) w hw
    (isUniversalRMatrix_quasi_mul_cartan_rat C hC hw)
  obtain ⟨Y, hY⟩ := h.exists_tensorSquare_comm_mul_eq
    (LieAlgebra.comm_casimirTensor_of_isSymm (a⁻¹ • killingForm K 𝔤) hsymm)
  exact ⟨ψ, Y, hY, hE, hF, hH⟩

end Multiple

end KillingRibbon

end UhB

end QuantumGroup
