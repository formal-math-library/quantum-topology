import Canon.NumberTheory.Automorphic.FunctionField.LFunction
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

open PowerSeries MeasureTheory Matrix
open scoped WithZero

noncomputable section

section Helpers

variable {K : Type*} [Field K]

/-- `[t¹] φ⁻¹ = -[t¹] φ` when `φ(0) = 1`. -/
lemma coeff_one_inv_of_constantCoeff (φ : PowerSeries K) (h : constantCoeff φ = 1) :
    coeff 1 φ⁻¹ = -coeff 1 φ := by
  have e := congrArg (coeff 1) (PowerSeries.mul_inv_cancel φ (by simp [h]))
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ, coeff_one] at e
  simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, coeff_zero_eq_constantCoeff_apply,
    constantCoeff_inv, h, inv_one, one_mul, mul_one, zero_add, one_ne_zero, if_false] at e
  linear_combination e

/-- `[t²] φ⁻¹ = -[t²] φ` when `φ(0) = 1` and `[t¹] φ = 0`. -/
lemma coeff_two_inv_of_constantCoeff (φ : PowerSeries K) (h : constantCoeff φ = 1)
    (h1 : coeff 1 φ = 0) : coeff 2 φ⁻¹ = -coeff 2 φ := by
  have e := congrArg (coeff 2) (PowerSeries.mul_inv_cancel φ (by simp [h]))
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ, coeff_one] at e
  simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, coeff_zero_eq_constantCoeff_apply,
    constantCoeff_inv, h, h1, inv_one, one_mul, mul_one, zero_add, zero_mul,
    OfNat.ofNat_ne_zero, if_false, Nat.reduceAdd] at e
  linear_combination e

/-- The Euler product over a single point of degree `d`, coefficientwise. -/
lemma coeff_eulerProduct_unit (d N : ℕ) (P : Polynomial K) :
    coeff N (eulerProduct (fun _ : Unit => d) fun _ => P) =
      if d ≤ N then coeff N ((Polynomial.expand K d P : PowerSeries K))⁻¹
      else if N = 0 then 1 else 0 := by
  rw [eulerProduct, coeff_mk]
  by_cases h : d ≤ N
  · rw [if_pos h, show {x : Unit | d ≤ N} = Set.univ by ext; simp [h], finprod_mem_univ,
      finprod_unique]
  · rw [if_neg h, show {x : Unit | d ≤ N} = ∅ by ext; simp [h], finprod_mem_empty, coeff_one]

/-- `[t¹] ∏_{c ∈ s} (1 - c t) = -∑ s`, with constant term `1`. -/
lemma coeff_prod_one_sub (s : Multiset K) :
    ((s.map fun c => 1 - Polynomial.C c * Polynomial.X).prod).coeff 0 = 1 ∧
      ((s.map fun c => 1 - Polynomial.C c * Polynomial.X).prod).coeff 1 = -s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    refine ⟨by simp [Polynomial.mul_coeff_zero, ih.1], ?_⟩
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
    simp [ih.1, ih.2, Polynomial.coeff_one]

/-- `∑_{(α, β) ∈ s × t} α β = (∑ s)(∑ t)`. -/
lemma sum_map_mul_product (s t : Multiset K) :
    ((s ×ˢ t).map fun p => p.1 * p.2).sum = s.sum * t.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp [ih, add_mul]
    rw [Multiset.sum_map_mul_left, Multiset.map_id']

/-- `det(1 - t f) = 1 - f(1) t` on the line: the characteristic polynomial is `X - f(1)`. -/
lemma charpoly_end_self (f : Module.End ℂ ℂ) :
    f.charpoly = Polynomial.X - Polynomial.C (f 1) := by
  rw [← LinearMap.charpoly_toMatrix f (Module.Basis.singleton Unit ℂ)]
  simp [Matrix.charpoly, Matrix.det_unique, Matrix.charmatrix_apply_eq, LinearMap.toMatrix_apply]

/-- `(1 - a t)` reversed is `t - a`. -/
lemma reverse_one_sub_C_mul_X (a : K) (ha : a ≠ 0) :
    (1 - Polynomial.C a * Polynomial.X).reverse = Polynomial.X - Polynomial.C a := by
  have hd : (1 - Polynomial.C a * Polynomial.X : Polynomial K).natDegree = 1 := by
    rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt] <;>
      simp [Polynomial.natDegree_C_mul_X a ha]
  ext i
  rw [Polynomial.coeff_reverse, hd]
  rcases i with _ | _ | i
  · rw [Polynomial.revAt_le (by norm_num)]; simp [Polynomial.coeff_one]
  · rw [Polynomial.revAt_le (by norm_num)]; simp
  · rw [Polynomial.revAt_eq_self_of_lt (by omega)]
    simp [Polynomial.coeff_X, Polynomial.coeff_one]

/-- The character `u ↦ (v ↦ u v)` of `ℂˣ` on the line `ℂ`. -/
def charRep : Representation ℂ ℂˣ ℂ where
  toFun u := (u : ℂ) • LinearMap.id
  map_one' := by simp; rfl
  map_mul' u v := by ext; simp [mul_comm]

/-- `2 ∈ ℂˣ`. -/
def complexUnitTwo : ℂˣ := Units.mk0 2 two_ne_zero

/-- `3 ∈ ℂˣ`. -/
def three : ℂˣ := Units.mk0 3 three_ne_zero

end Helpers

namespace PowerSeries

/-- A single point of degree one with `P = 1 - 6t` contributes `(1 - 6t)⁻¹`, whose
`t`-coefficient is `6` (not `-6`: the factor is inverted). -/
theorem eulerProduct_degOne_coeff_one :
    coeff 1 (eulerProduct (fun _ : Unit => 1) fun _ => 1 - Polynomial.C (6 : ℚ) * Polynomial.X) =
      6 := by
  rw [coeff_eulerProduct_unit, if_pos le_rfl, Polynomial.expand_one,
    coeff_one_inv_of_constantCoeff _ (by simp)]
  simp

/-- Degree: a single point of degree two contributes nothing to the `t`-coefficient. -/
theorem eulerProduct_degTwo_coeff_one :
    coeff 1 (eulerProduct (fun _ : Unit => 2) fun _ => 1 - Polynomial.C (6 : ℚ) * Polynomial.X) =
      0 := by
  rw [coeff_eulerProduct_unit]; simp

/-- Degree: a single point of degree two with `P = 1 - 6t` contributes `(1 - 6t²)⁻¹`, whose
`t²`-coefficient is `6` (not `36`: the factor is evaluated at `t^{deg x}`). -/
theorem eulerProduct_degTwo_coeff_two :
    coeff 2 (eulerProduct (fun _ : Unit => 2) fun _ => 1 - Polynomial.C (6 : ℚ) * Polynomial.X) =
      6 := by
  rw [coeff_eulerProduct_unit, if_pos le_rfl,
    coeff_two_inv_of_constantCoeff _ (by simp)
      (by simp)]
  simp

/-- Characterisation: at one closed point of degree one, the `t`-coefficient of `L(Γ¹, Γ², t)`
is `tr(γ¹ ⊗ γ²) = tr γ¹ · tr γ²`. -/
theorem coeff_one_satakeLFunction_unit {K : Type*} [Field K] (s t : Multiset K) :
    coeff 1 (satakeLFunction (fun _ : Unit => 1) (fun _ => s) (fun _ => t)) = s.sum * t.sum := by
  simp only [satakeLFunction]
  rw [coeff_eulerProduct_unit, if_pos le_rfl, Polynomial.expand_one]
  have hm : ((s ×ˢ t).map fun p => (1 : Polynomial K) - Polynomial.C (p.1 * p.2) *
      Polynomial.X) = ((s ×ˢ t).map fun p => p.1 * p.2).map
        fun c => 1 - Polynomial.C c * Polynomial.X := by
    simp [Multiset.map_map]
  rw [hm, coeff_one_inv_of_constantCoeff _ (by
    rw [Polynomial.constantCoeff_coe, (coeff_prod_one_sub _).1]),
    Polynomial.coeff_coe, (coeff_prod_one_sub _).2, sum_map_mul_product, neg_neg]

/-- `γ¹ = (2) ∈ GL₁`, `γ² = (3) ∈ GL₁` at one point of degree one: the `t`-coefficient
is `2 · 3 = 6` (the tensor product, not the direct sum, which would give `5`). -/
theorem satakeLFunction_gl1_coeff_one :
    coeff 1 (satakeLFunction (fun _ : Unit => 1) (fun _ => {(2 : ℚ)}) (fun _ => {3})) = 6 := by
  rw [coeff_one_satakeLFunction_unit]; simp; norm_num

/-- Degenerate: for `k = 0` (`GL₀`, empty eigenvalue multisets) the L-function is `1`. -/
theorem satakeLFunction_zero_left {K ι : Type*} [Field K] (deg : ι → ℕ) (Γ : ι → Multiset K) :
    satakeLFunction deg (fun _ => 0) Γ = 1 := by
  ext N
  simp [satakeLFunction, eulerProduct]

/-- Over `ℂ`, `P = 1 - 2t` and `Q = 1 - 3t` at one point of degree one: `α = 2`,
`β = 3`, so the `t`-coefficient of `L(X, F, π'; t)` is `6` (the roots of the reversed
polynomials, not `1/6`). -/
theorem twistedLFunction_coeff_one :
    coeff 1 (twistedLFunction (fun _ : Unit => 1)
      (fun _ => 1 - Polynomial.C (2 : ℂ) * Polynomial.X)
      (fun _ => 1 - Polynomial.C (3 : ℂ) * Polynomial.X)) = 6 := by
  simp only [twistedLFunction, reverse_one_sub_C_mul_X (2 : ℂ) two_ne_zero,
    reverse_one_sub_C_mul_X (3 : ℂ) three_ne_zero, Polynomial.roots_X_sub_C]
  rw [coeff_one_satakeLFunction_unit]; simp; norm_num

/-- Degenerate: over an algebraically closed field, a trivial local factor `Q = 1` (rank `0`)
gives `L = 1`. -/
theorem twistedLFunction_one_right {K ι : Type*} [Field K] [IsAlgClosed K] (deg : ι → ℕ)
    (P : ι → Polynomial K) : twistedLFunction deg P (fun _ => 1) = 1 := by
  ext N
  simp [twistedLFunction, satakeLFunction, eulerProduct, Polynomial.reverse,
    Polynomial.reflect_one]

end PowerSeries

namespace Representation

/-- One point, `T` the character `u ↦ u` of `ℂˣ` and `x_v = 1/2`:
`L(T) = (1 - 1/2)⁻¹ = 2`. -/
theorem eulerLFunction_charRep_unit :
    eulerLFunction charRep (fun _ : Unit => Units.mk0 (1 / 2 : ℂ) (by norm_num)) = 2 := by
  simp only [eulerLFunction, tprod_fintype, Finset.univ_unique, Finset.prod_singleton]
  rw [show (1 : Module.End ℂ ℂ) - charRep (Units.mk0 (1 / 2 : ℂ) (by norm_num)) =
      (1 - 1 / 2 : ℂ) • LinearMap.id from LinearMap.ext_ring (by simp [charRep])]
  simp only [LinearMap.det_smul, LinearMap.det_id, Module.finrank_self]
  norm_num

/-- Euler product: two points with `x = 2⁻¹, 3⁻¹` give `L(T) = 2 · 3/2 = 3`. -/
theorem eulerLFunction_charRep_bool :
    eulerLFunction charRep (fun b : Bool => bif b then complexUnitTwo⁻¹ else three⁻¹) = 3 := by
  simp only [eulerLFunction, tprod_fintype, Fintype.prod_bool, cond_true, cond_false]
  rw [show (1 : Module.End ℂ ℂ) - charRep complexUnitTwo⁻¹ = (1 - 2⁻¹ : ℂ) • LinearMap.id from
      LinearMap.ext_ring (by simp [charRep, complexUnitTwo]),
    show (1 : Module.End ℂ ℂ) - charRep three⁻¹ = (1 - 3⁻¹ : ℂ) • LinearMap.id from
      LinearMap.ext_ring (by simp [charRep, three])]
  simp only [LinearMap.det_smul, LinearMap.det_id, Module.finrank_self]
  norm_num

/-- Trivial `T` on `ℂ`, one point of degree one, `q = 2`, `s = 1`:
`L(T, 1) = (1 - 2⁻¹)⁻¹ = 2` (the twist is `q^{-s deg}`, not `q^{s deg}`). -/
theorem eulerLFunctionAt_trivial_degOne :
    eulerLFunctionAt (trivial ℂ (Multiplicative ℤ) ℂ) (fun _ : Unit => Multiplicative.ofAdd 1)
      (MonoidHom.id _) 2 1 = 2 := by
  have hT : (trivial ℂ (Multiplicative ℤ) ℂ) (Multiplicative.ofAdd 1) = LinearMap.id :=
    LinearMap.ext fun v => by simp
  have hs : ∀ c : ℂ, (1 : Module.End ℂ ℂ) - c • LinearMap.id = (1 - c) • LinearMap.id :=
    fun c => LinearMap.ext_ring (by simp)
  simp only [eulerLFunctionAt, tprod_fintype, Finset.univ_unique, Finset.prod_singleton, hT, hs,
    LinearMap.det_smul, LinearMap.det_id, Module.finrank_self, pow_one, mul_one]
  norm_num [Complex.cpow_neg_one]

/-- Degree: trivial `T`, one point of degree two, `q = 2`, `s = 1`: `N_v = 4`, so
`L(T, 1) = (1 - 4⁻¹)⁻¹ = 4/3`. -/
theorem eulerLFunctionAt_trivial_degTwo :
    eulerLFunctionAt (trivial ℂ (Multiplicative ℤ) ℂ) (fun _ : Unit => Multiplicative.ofAdd 2)
      (MonoidHom.id _) 2 1 = 4 / 3 := by
  have hT : (trivial ℂ (Multiplicative ℤ) ℂ) (Multiplicative.ofAdd 2) = LinearMap.id :=
    LinearMap.ext fun v => by simp
  have hs : ∀ c : ℂ, (1 : Module.End ℂ ℂ) - c • LinearMap.id = (1 - c) • LinearMap.id :=
    fun c => LinearMap.ext_ring (by simp)
  simp only [eulerLFunctionAt, tprod_fintype, Finset.univ_unique, Finset.prod_singleton, hT, hs,
    LinearMap.det_smul, LinearMap.det_id, Module.finrank_self, pow_one, mul_one]
  have hc : ((2 : ℝ) : ℂ) ^ (-1 * (((Multiplicative.toAdd
      ((MonoidHom.id (Multiplicative ℤ)) (Multiplicative.ofAdd 2))) : ℤ) : ℂ)) = 4⁻¹ := by
    rw [show (-1 * (((Multiplicative.toAdd ((MonoidHom.id (Multiplicative ℤ))
      (Multiplicative.ofAdd 2))) : ℤ) : ℂ)) = ((-2 : ℤ) : ℂ) by simp, Complex.cpow_intCast]
    norm_num
  rw [hc]
  norm_num

/-- Agreement: `L(T, 0) = L(T)` (`ω₀` is the trivial character). -/
theorem eulerLFunctionAt_zero {G S V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (T : Representation ℂ G V) (x : S → G) (deg : G →* Multiplicative ℤ) (q : ℝ) :
    eulerLFunctionAt T x deg q 0 = eulerLFunction T x := by
  simp [eulerLFunctionAt, eulerLFunction]

section LocalFactor

variable {n K V : Type*} [Fintype n] [DecidableEq n] [Field K] [Valued K ℤᵐ⁰]
  [MeasurableSpace (Matrix n n K)] [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ (GL n K) V} {ψ : AddChar K Circle} {μM : Measure (Matrix n n K)}
  {μ : Measure (GL n K)}

/-- Characterisation: `L(π; t) · P(π; t) = 1` for the polynomial `P` of every Godement–Jacquet
datum (the normalised generator is unique). -/
theorem localLFactor_mul_L (D : GodementJacquetFactors ρ ψ μM μ) :
    godementJacquetLocalLFactor ρ ψ μM μ * (D.L : PowerSeries ℂ) = 1 := by
  have h : Nonempty (GodementJacquetFactors ρ ψ μM μ) := ⟨D⟩
  have hL : h.some.L = D.L := by
    have h1 : h.some.L ∣ D.L := (h.some.L_dvd_iff D.L).2 ((D.L_dvd_iff D.L).1 dvd_rfl)
    have h2 : D.L ∣ h.some.L :=
      (D.L_dvd_iff h.some.L).2 ((h.some.L_dvd_iff h.some.L).1 dvd_rfl)
    obtain ⟨u, hu⟩ := associated_of_dvd_dvd h1 h2
    obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.1 u.isUnit
    have h0 := congrArg (Polynomial.coeff · 0) hu
    simp only [← hr, Polynomial.mul_coeff_zero, Polynomial.coeff_C_zero, h.some.L_coeff_zero,
      D.L_coeff_zero, one_mul] at h0
    rw [← hu, ← hr, h0, map_one, mul_one]
  rw [godementJacquetLocalLFactor, dif_pos h, hL]
  exact PowerSeries.inv_mul_cancel _ (by simp [Polynomial.constantCoeff_coe, D.L_coeff_zero])

/-- Degenerate: the local factor has constant term `1`, also without a Godement–Jacquet datum
(the empty factor is `1`, not `0`). -/
theorem constantCoeff_localLFactor : constantCoeff (godementJacquetLocalLFactor ρ ψ μM μ) = 1 := by
  rw [godementJacquetLocalLFactor]
  split_ifs with h
  · simp [Polynomial.constantCoeff_coe, h.some.L_coeff_zero]
  · simp

end LocalFactor

/-- `Γ_π = {2}` (`GL₁`) against the trivial rank-two local system at one point of
degree one: `Γ_E = {1, 1}`, so the `t`-coefficient of `L(π × E, t)` is `2 · 2 = 4` (eigenvalues
with multiplicity; neither side dropped). -/
theorem automorphicLFunction_trivial_coeff_one :
    coeff 1 (automorphicLFunction (fun _ : Unit => 1) (fun _ => {complexUnitTwo})
      (trivial ℂ Unit (ℂ × ℂ)) (fun _ => ())) = 4 := by
  have h1 : (trivial ℂ Unit (ℂ × ℂ)) () = 1 := LinearMap.ext fun v => by simp
  have hr : (LinearMap.charpoly ((trivial ℂ Unit (ℂ × ℂ)) ())).roots = 2 • {1} := by
    rw [h1, LinearMap.charpoly_one, show (Polynomial.X - 1 : Polynomial ℂ) =
      Polynomial.X - Polynomial.C 1 by simp, Polynomial.roots_pow, Polynomial.roots_X_sub_C]
    simp
  simp only [automorphicLFunction, hr]
  rw [coeff_one_satakeLFunction_unit, two_nsmul]
  simp [complexUnitTwo]
  norm_num

/-- Geometric Frobenius: `Γ_π = {2}` against the character `Fr ↦ 3` at one point of degree one:
the `t`-coefficient is `2 · 3 = 6` (the eigenvalue of `Fr_x`, not of `Fr_x⁻¹`). -/
theorem automorphicLFunction_charRep_coeff_one :
    coeff 1 (automorphicLFunction (fun _ : Unit => 1) (fun _ => {complexUnitTwo}) charRep
      (fun _ => three)) = 6 := by
  simp only [automorphicLFunction, charpoly_end_self, Polynomial.roots_X_sub_C]
  rw [coeff_one_satakeLFunction_unit]
  simp [complexUnitTwo, three, charRep]
  norm_num

/-- Degenerate: for `k = 0` (empty Satake parameters) `L(π × E, t) = 1`. -/
theorem automorphicLFunction_zero {ι W V : Type*} [Group W] [AddCommGroup V] [Module ℂ V]
    [Module.Free ℂ V] [Module.Finite ℂ V] (deg : ι → ℕ) (ρ : Representation ℂ W V)
    (frob : ι → W) : automorphicLFunction deg (fun _ => 0) ρ frob = 1 := by
  simp [automorphicLFunction, PowerSeries.satakeLFunction_zero_left]

end Representation
