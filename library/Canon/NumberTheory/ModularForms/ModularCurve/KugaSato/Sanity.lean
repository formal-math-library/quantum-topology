import Canon.NumberTheory.ModularForms.ModularCurve.KugaSato
import Mathlib.AlgebraicGeometry.EllipticCurve.ModelsWithJ
import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange

open CategoryTheory Limits PowerSeries

noncomputable section

universe u

namespace WeierstrassCurve

variable (K : Type*) [Field K]

/-- `j - 1728 ≠ 0` in `K(j)`. -/
theorem ratFunc_X_sub_1728_ne_zero : (RatFunc.X : RatFunc K) - 1728 ≠ 0 := by
  have h := RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero (1728 : K))
  have e : RatFunc.C (1728 : K) = 1728 := map_ofNat RatFunc.C 1728
  simpa [RatFunc.algebraMap_X, e] using h

/-- The discriminant of `E_j` is `j² / (j - 1728)³`. -/
theorem universalJLine_Δ :
    (universalJLine K).Δ = RatFunc.X ^ 2 / (RatFunc.X - 1728) ^ 3 := by
  have h := ratFunc_X_sub_1728_ne_zero K
  simp only [universalJLine, Δ, b₂, b₄, b₆, b₈]
  field_simp
  ring

/-- `E_j` is an elliptic curve: its discriminant is a unit of `K(j)`. -/
instance isElliptic_universalJLine : (universalJLine K).IsElliptic :=
  ⟨by
    rw [universalJLine_Δ]
    exact (div_ne_zero (pow_ne_zero _ RatFunc.X_ne_zero)
      (pow_ne_zero _ (ratFunc_X_sub_1728_ne_zero K))).isUnit⟩

/-- Test of the statement: the `j`-invariant of `E_j` is `j`. -/
theorem universalJLine_j : (universalJLine K).j = RatFunc.X := by
  have h := ratFunc_X_sub_1728_ne_zero K
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have hΔ : (universalJLine K).Δ = RatFunc.X ^ 2 / (RatFunc.X - 1728) ^ 3 := by
    simp only [universalJLine, Δ, b₂, b₄, b₆, b₈]
    field_simp
    ring
  have hc : (universalJLine K).c₄ = RatFunc.X / (RatFunc.X - 1728) := by
    simp only [universalJLine, c₄, b₂, b₄]
    field_simp
    ring
  rw [j, Units.val_inv_eq_inv_val, coe_Δ', hΔ, hc]
  field_simp

/-- Agreement with Mathlib: `E_j` is Mathlib's `ofJNe0Or1728 j` after the change of variables
`u = j - 1728`. -/
theorem smul_ofJNe0Or1728_eq_universalJLine :
    (⟨Units.mk0 (RatFunc.X - 1728) (ratFunc_X_sub_1728_ne_zero K), 0, 0, 0⟩ :
      VariableChange (RatFunc K)) • ofJNe0Or1728 (RatFunc.X : RatFunc K) = universalJLine K := by
  have h := ratFunc_X_sub_1728_ne_zero K
  ext <;>
    simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
      variableChange_a₆, ofJNe0Or1728, universalJLine, Units.val_inv_eq_inv_val,
      Units.val_mk0] <;>
    (try field_simp) <;> (try ring)

/-- Agreement: the lattice `Λ` of a period pair lies in the period lattice of its Weierstrass
curve (`g₂ = c₄ / 12`, `g₃ = c₆ / 216`). -/
theorem lattice_le_periodLattice (L : PeriodPair) :
    L.lattice ≤ L.weierstrassCurve.periodLattice := by
  have h₄ : L.weierstrassCurve.c₄ = 12 * L.g₂ := by
    simp only [PeriodPair.weierstrassCurve, c₄, b₂, b₄]
    ring
  have h₆ : L.weierstrassCurve.c₆ = 216 * L.g₃ := by
    simp only [PeriodPair.weierstrassCurve, c₆, b₂, b₄, b₆]
    ring
  unfold periodLattice
  exact le_iSup₂_of_le L ⟨by rw [h₄]; ring, by rw [h₆]; ring⟩ le_rfl

/-- Characterisation: `Λ` depends only on `(E, ω)`: a change of variables with `u = 1` does not
change it. -/
theorem periodLattice_variableChange (W : WeierstrassCurve ℂ) (C : VariableChange ℂ)
    (hu : C.u = 1) : (C • W).periodLattice = W.periodLattice := by
  simp only [periodLattice, variableChange_c₄, variableChange_c₆, hu, inv_one, Units.val_one,
    one_pow, one_mul]

/-- Degenerate case: a singular `W` (`Δ = 0`) has period lattice `⊥`, given that every lattice has
`Δ(Λ) = g₂³ - 27 g₃² ≠ 0` (true, but not yet in Mathlib). Any lattice with `g₂ = c₄ / 12`,
`g₃ = c₆ / 216` has a Weierstrass curve with the same `c₄, c₆`, hence the same `Δ`. -/
theorem periodLattice_eq_bot_of_Δ_eq_zero
    (hΛ : ∀ L : PeriodPair, L.weierstrassCurve.IsElliptic)
    (W : WeierstrassCurve ℂ) (hW : W.Δ = 0) : W.periodLattice = ⊥ := by
  refine eq_bot_iff.mpr (iSup₂_le fun L hL => ?_)
  exfalso
  have h₄ : L.weierstrassCurve.c₄ = W.c₄ := by
    simp only [PeriodPair.weierstrassCurve, c₄, b₂, b₄, hL.1]
    ring
  have h₆ : L.weierstrassCurve.c₆ = W.c₆ := by
    simp only [PeriodPair.weierstrassCurve, c₆, b₂, b₄, b₆, hL.2]
    ring
  have hΔ : L.weierstrassCurve.Δ = 0 := by
    have e := L.weierstrassCurve.c_relation
    rw [h₄, h₆, ← W.c_relation, hW] at e
    simpa using e
  exact (hΛ L).isUnit.ne_zero hΔ

end WeierstrassCurve

namespace ModularForm

/-- `E₄ = 1 + 240 Σ σ₃(n) qⁿ`. -/
def e₄Series : ℚ⟦X⟧ :=
  mk fun n => if n = 0 then 1 else 240 * (ArithmeticFunction.sigma 3 n : ℚ)

/-- `E₆ = 1 - 504 Σ σ₅(n) qⁿ`. -/
def e₆Series : ℚ⟦X⟧ :=
  mk fun n => if n = 0 then 1 else -504 * (ArithmeticFunction.sigma 5 n : ℚ)

/-- `(E₄³ - E₆²) / q = 1728 Δ / q`. -/
def denSeries : ℚ⟦X⟧ :=
  mk fun n => coeff (n + 1) (e₄Series ^ 3 - e₆Series ^ 2)

/-- `φ = q j(q) = 1728 E₄³ q / (E₄³ - E₆²)`. -/
def qjSeries : ℚ⟦X⟧ :=
  C (1728 : ℚ) * e₄Series ^ 3 * denSeries⁻¹

theorem sigma_values : ArithmeticFunction.sigma 3 1 = 1 ∧ ArithmeticFunction.sigma 3 2 = 9 ∧
    ArithmeticFunction.sigma 3 3 = 28 ∧ ArithmeticFunction.sigma 5 1 = 1 ∧
    ArithmeticFunction.sigma 5 2 = 33 ∧ ArithmeticFunction.sigma 5 3 = 244 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem e₄Series_coeff : constantCoeff e₄Series = 1 ∧ coeff 1 e₄Series = 240 ∧
    coeff 2 e₄Series = 2160 ∧ coeff 3 e₄Series = 6720 := by
  obtain ⟨s1, s2, s3, -, -, -⟩ := sigma_values
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [e₄Series, coeff_mk, constantCoeff_mk, s1, s2, s3] <;> norm_num

theorem e₆Series_coeff : constantCoeff e₆Series = 1 ∧ coeff 1 e₆Series = -504 ∧
    coeff 2 e₆Series = -16632 ∧ coeff 3 e₆Series = -122976 := by
  obtain ⟨-, -, -, s1, s2, s3⟩ := sigma_values
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [e₆Series, coeff_mk, constantCoeff_mk, s1, s2, s3] <;> norm_num

theorem e₄Series_cube : coeff 1 (e₄Series ^ 3) = 720 ∧ coeff 2 (e₄Series ^ 3) = 179280 ∧
    coeff 3 (e₄Series ^ 3) = 16954560 := by
  obtain ⟨c0, c1, c2, c3⟩ := e₄Series_coeff
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_succ, c0, c1, c2, c3]

theorem e₆Series_sq : coeff 1 (e₆Series ^ 2) = -1008 ∧ coeff 2 (e₆Series ^ 2) = 220752 ∧
    coeff 3 (e₆Series ^ 2) = 16519104 := by
  obtain ⟨c0, c1, c2, c3⟩ := e₆Series_coeff
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_succ, c0, c1, c2, c3]

/-- `q j(q) = 1 + 744 q + 196884 q² + ⋯`. -/
theorem qjSeries_coeff : constantCoeff qjSeries = 1 ∧ coeff 1 qjSeries = 744 ∧
    coeff 2 qjSeries = 196884 := by
  obtain ⟨A1, A2, A3⟩ := e₄Series_cube
  obtain ⟨B1, B2, B3⟩ := e₆Series_sq
  have d0 : constantCoeff denSeries = 1728 := by norm_num [denSeries, A1, B1]
  have d1 : coeff 1 denSeries = -41472 := by norm_num [denSeries, A2, B2]
  have d2 : coeff 2 denSeries = 435456 := by norm_num [denSeries, A3, B3]
  have key : qjSeries * denSeries = C (1728 : ℚ) * e₄Series ^ 3 := by
    rw [qjSeries, mul_assoc, PowerSeries.inv_mul_cancel _ (by rw [d0]; norm_num), mul_one]
  have k0 := congrArg constantCoeff key
  have k1 := congrArg (coeff 1) key
  have k2 := congrArg (coeff 2) key
  obtain ⟨c0, -, -, -⟩ := e₄Series_coeff
  rw [coeff_C_mul] at k1 k2
  simp only [map_mul, map_pow, constantCoeff_C, c0, one_pow, mul_one, d0] at k0
  simp only [coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton, zero_add, Nat.reduceAdd, coeff_zero_eq_constantCoeff_apply, d0, d1,
    d2, A1, A2] at k1 k2
  have f0 : constantCoeff qjSeries = 1 := by linarith
  have f1 : coeff 1 qjSeries = 744 := by linarith
  have f2 : coeff 2 qjSeries = 196884 := by linarith
  exact ⟨f0, f1, f2⟩

/-- Degenerate case: the constant term of Tate's `q` is `0` (`q` vanishes at `j⁻¹ = 0`). -/
theorem constantCoeff_tateQSeries : constantCoeff tateQSeries = 0 := by
  have h : tateQSeries =
      mk fun n => if n = 0 then 0 else (n : ℚ)⁻¹ * coeff (n - 1) (qjSeries ^ n) := rfl
  rw [h]
  simp

/-- The coefficient of `j⁻¹` in Tate's `q` is `1`. -/
theorem coeff_one_tateQSeries : coeff 1 tateQSeries = 1 := by
  have h : tateQSeries =
      mk fun n => if n = 0 then 0 else (n : ℚ)⁻¹ * coeff (n - 1) (qjSeries ^ n) := rfl
  obtain ⟨f0, -, -⟩ := qjSeries_coeff
  rw [h]
  norm_num [f0]

/-- The coefficient of `j⁻²` in Tate's `q` is `744`. -/
theorem coeff_two_tateQSeries : coeff 2 tateQSeries = 744 := by
  have h : tateQSeries =
      mk fun n => if n = 0 then 0 else (n : ℚ)⁻¹ * coeff (n - 1) (qjSeries ^ n) := rfl
  obtain ⟨f0, f1, -⟩ := qjSeries_coeff
  rw [h]
  norm_num [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_succ, f0, f1]

/-- The coefficient of `j⁻³` in Tate's `q` is `750420`. -/
theorem coeff_three_tateQSeries : coeff 3 tateQSeries = 750420 := by
  have h : tateQSeries =
      mk fun n => if n = 0 then 0 else (n : ℚ)⁻¹ * coeff (n - 1) (qjSeries ^ n) := rfl
  obtain ⟨f0, f1, f2⟩ := qjSeries_coeff
  rw [h]
  norm_num [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_succ, f0, f1, f2]

end ModularForm

namespace UpperHalfPlane

/-- `Units.mk0` respects equality of the underlying numbers. -/
theorem units_mk0_congr {a b : ℂ} {ha : a ≠ 0} (h : a = b) :
    Units.mk0 a ha = Units.mk0 b (h ▸ ha) :=
  Units.ext h

/-- The Tate period has `|q| < 1`. -/
theorem norm_tatePeriod_lt_one (τ : ℍ) : ‖(tatePeriod τ : ℂ)‖ < 1 :=
  Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos

/-- At `τ = i` the Tate period is the real number `e^{-2π}`. -/
theorem tatePeriod_I : (tatePeriod I : ℂ) = Real.exp (-2 * Real.pi) := by
  rw [tatePeriod, Units.val_mk0, Function.Periodic.qParam, coe_I, Complex.ofReal_exp]
  congr 1
  push_cast
  linear_combination 2 * (Real.pi : ℂ) * Complex.I_mul_I

/-- The class of `1/4` goes to the class of `e^{πi/2} = i`. -/
theorem tateParametrization_quarter (τ : ℍ) :
    tateParametrization τ (QuotientAddGroup.mk (1 / 4 : ℂ)) =
      Additive.ofMul (QuotientGroup.mk (Units.mk0 Complex.I Complex.I_ne_zero) :
        ℂˣ ⧸ Subgroup.zpowers (tatePeriod τ)) := by
  have h : Function.Periodic.qParam 1 (1 / 4 : ℂ) = Complex.I := by
    rw [Function.Periodic.qParam]
    convert Complex.exp_pi_div_two_mul_I using 2
    push_cast
    ring
  show Additive.ofMul (QuotientGroup.mk (Units.mk0 (Function.Periodic.qParam 1 (1 / 4 : ℂ))
    (Function.Periodic.qParam_ne_zero _)) : ℂˣ ⧸ Subgroup.zpowers (tatePeriod τ)) = _
  rw [units_mk0_congr h]

/-- Characterisation: the Tate parametrization is surjective. -/
theorem tateParametrization_surjective (τ : ℍ) : Function.Surjective (tateParametrization τ) := by
  intro x
  obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (Additive.toMul x)
  refine ⟨QuotientAddGroup.mk (Function.Periodic.invQParam 1 (w : ℂ)), ?_⟩
  have h : Function.Periodic.qParam 1 (Function.Periodic.invQParam 1 (w : ℂ)) = w :=
    Function.Periodic.qParam_right_inv one_ne_zero w.ne_zero
  show Additive.ofMul (QuotientGroup.mk (Units.mk0
    (Function.Periodic.qParam 1 (Function.Periodic.invQParam 1 (w : ℂ)))
    (Function.Periodic.qParam_ne_zero _)) : ℂˣ ⧸ Subgroup.zpowers (tatePeriod τ)) = x
  rw [units_mk0_congr h, Units.mk0_val, hw]
  try rfl

end UpperHalfPlane

namespace AlgebraicGeometry

/-- Degenerate case: `E₀ = S`, the terminal `S`-scheme. -/
theorem kugaSato_zero {S : Scheme.{u}} (E : Over S) : Nonempty (kugaSato E 0 ≅ Over.mk (𝟙 S)) :=
  ⟨IsTerminal.uniqueUpToIso
    (IsTerminal.ofUniqueHom (fun _ => Pi.lift fun i => i.elim0)
      fun _ _ => Pi.hom_ext _ _ fun i => i.elim0)
    Over.mkIdTerminal⟩

/-- `E₁ = E`. -/
theorem kugaSato_one {S : Scheme.{u}} (E : Over S) : Nonempty (kugaSato E 1 ≅ E) :=
  ⟨productUniqueIso _⟩

end AlgebraicGeometry

namespace Representation

/-- For an injective reduction (here the identity of `GL₂(ℤ/n)`), `K_n` is trivial and `V_n` is
the whole space. -/
theorem levelInvariants_id {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℚ V]
    (ρ : Representation ℚ (GL (Fin 2) (ZMod n)) V) :
    ρ.levelInvariants (MonoidHom.id _) = ⊤ := by
  refine eq_top_iff.mpr fun v _ => ?_
  rw [levelInvariants, mem_invariants]
  rintro ⟨g, hg⟩
  rw [MonoidHom.mem_ker, MonoidHom.id_apply] at hg
  subst hg
  show ρ 1 v = v
  simp

/-- Degenerate case `n = 1`: `K₁` is all of `G`, so `V₁ = W^G`. -/
theorem levelInvariants_one {G V : Type*} [Group G] [AddCommGroup V] [Module ℚ V]
    (ρ : Representation ℚ G V) (red : G →* GL (Fin 2) (ZMod 1)) :
    ρ.levelInvariants red = ρ.invariants := by
  have : Subsingleton (ZMod 1) := ZMod.subsingleton_iff.mpr rfl
  ext v
  simp only [levelInvariants, mem_invariants]
  constructor
  · intro h g
    exact h ⟨g, MonoidHom.mem_ker.mpr
      (Units.ext (Matrix.ext fun _ _ => Subsingleton.elim _ _))⟩
  · intro h g
    exact h g

end Representation
