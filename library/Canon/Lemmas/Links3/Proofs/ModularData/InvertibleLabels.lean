import Canon.Lemmas.LowRank.Invertible
import Canon.Published3.ModularData.InvertibleLabelGroup

/-!
# Invertible labels and charges of modular data

Modular data with Galois symmetry are those of a modular symbol with the same fusion rule and the
same `S`-matrix.  Their invertible labels, the group of these labels, the charges and the characters
of the group are those of the modular symbol.

## Main results

* `Published3.Links.InvertibleLabels.exists_modularSymbol`: the modular symbol.
* `Published3.Links.InvertibleLabels.isInvertibleLabel_iff`,
  `Published3.Links.InvertibleLabels.charge_eq_monodromyCharge`: labels and charges agree.
* `Published3.Links.InvertibleLabels.groupEquiv`,
  `Published3.Links.InvertibleLabels.chargeHom_eq_monodromyCharacter`: the groups are isomorphic,
  with the same characters.
-/

open Finset Matrix
open scoped ComplexConjugate
open ModularData (IsCongruenceData)

noncomputable section

namespace Published3.Links.InvertibleLabels

variable {I : Type*} [Fintype I] [DecidableEq I] {N : I → I → I → ℕ} {dual : I → I} {one : I}
  {S : Matrix I I ℂ} {d θ : I → ℂ} {D γ : ℂ}

/-- The labels of modular data with their unit and their duality. -/
def labelSet (h : IsCongruenceData N dual one S d θ D γ) : LabelSet I where
  unit := one
  dual := dual
  dual_involutive := h.pre.hdual
  dual_unit := h.dual_one

/-- Modular data with Galois symmetry are those of a modular symbol with the same fusion rule and
the same `S`-matrix; its twists are those of the data for the inverse braiding. -/
theorem exists_modularSymbol (h : IsCongruenceData N dual one S d θ D γ) :
    ∃ M : ModularSymbol (labelSet h), (∀ i j k, M.N i j k = N i j k) ∧ M.sTilde = S ∧
      ∀ i, M.twist i = (θ i)⁻¹ := by
  have hD := h.D_ne_zero
  have hγ := h.gamma_ne_zero
  have hS : S one one = 1 := by rw [h.pre.hone, h.pre.hd1]
  have hs : (D⁻¹ • S) ^ 2 = (labelSet h).chargeConjugation ℂ := by
    ext i j
    rw [pow_two, mul_apply]
    refine Eq.trans (sum_congr rfl fun v _ => ?_) (h.sum_s_mul_s i j)
    simp only [Matrix.smul_apply, smul_eq_mul]
    field_simp
  have hr : ∑ i, S i one ^ 2 = D ^ 2 := by
    rw [h.sq]
    exact sum_congr rfl fun i _ => by rw [h.pre.hone]
  have hroot : ((Real.sqrt (∑ i, S i one ^ 2).re : ℂ)⁻¹) ^ 2 = (D ^ 2)⁻¹ := by
    obtain ⟨r, hr0⟩ : ∃ r : ℝ, (r : ℂ) = D := ⟨D.re, Complex.conj_eq_iff_re.1 h.conj_D⟩
    rw [hr, ← hr0, ← Complex.ofReal_pow, Complex.ofReal_re, inv_pow, ← Complex.ofReal_pow,
      Real.sq_sqrt (sq_nonneg r)]
  have hsTs : D⁻¹ • S * diagonal (fun i => (θ i)⁻¹) * (D⁻¹ • S) =
      (γ ^ 3)⁻¹ • (diagonal θ * (D⁻¹ • S) * diagonal θ) := by
    ext i j
    have h1 := h.sum_s_mul_inv_t_mul_s i j
    rw [mul_apply, Matrix.smul_apply, mul_diagonal, diagonal_mul]
    have h2 : ∀ v, (D⁻¹ • S * diagonal fun i => (θ i)⁻¹) i v * (D⁻¹ • S) v j =
        γ⁻¹ * (S i v / D * (θ v / γ)⁻¹ * (S v j / D)) := fun v => by
      rw [mul_diagonal, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
      have := h.pre.hθ0 v
      field_simp
    rw [sum_congr rfl fun v _ => h2 v, ← mul_sum, h1, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    field_simp
  have hθ : diagonal θ * diagonal (fun i => (θ i)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i => mul_inv_cancel₀ (h.pre.hθ0 i))
  have hC : diagonal θ * (labelSet h).chargeConjugation ℂ * diagonal (fun i => (θ i)⁻¹) =
      (labelSet h).chargeConjugation ℂ := by
    ext i j
    rw [mul_diagonal, diagonal_mul, LabelSet.chargeConjugation, of_apply]
    split_ifs with hij
    · have : θ i = θ j := by rw [hij]; exact h.pre.hθdual j
      rw [this, mul_one, mul_inv_cancel₀ (h.pre.hθ0 j)]
    · rw [mul_zero, zero_mul]
  refine ⟨{
    N := fun i => of fun j k => (N i j k : ℚ)
    sTilde := S
    sTilde_unit_unit := hS
    sTilde_dual := fun i j => (h.conj_S i j).symm
    sTilde_ne_zero := fun i => (h.pre.hone i).trans_ne (h.pre.hd i)
    isSymm := Matrix.ext fun i j => h.pre.hsymm j i
    unitary := ?_
    verlinde := fun i => ?_
    S := D⁻¹ • S
    T := diagonal fun i => (θ i)⁻¹
    sTilde_eq := ?_
    N_nat := fun i j k => ⟨N i j k, rfl⟩
    isDiag_T := isDiag_diagonal _
    T_unit := ?_
    modular_rel := ?_
    S_sq := hs
    norm_T := fun i => ?_
    T_dual := fun i => ?_ }, fun _ _ _ => rfl, rfl, fun i => diagonal_apply_eq _ _⟩
  · rw [mem_unitaryGroup_iff]
    ext i j
    have hstar : star ((Real.sqrt (∑ i, S i one ^ 2).re : ℂ)⁻¹) =
        (Real.sqrt (∑ i, S i one ^ 2).re : ℂ)⁻¹ := by
      rw [star_inv₀]
      exact congrArg _ (Complex.conj_ofReal _)
    rw [star_smul, smul_mul_smul_comm, Matrix.smul_apply, mul_apply]
    refine (congrArg₂ (· • ·) ?_ (h.sum_S_mul_conj_S i j)).trans ?_ (b := (D ^ 2)⁻¹ • _)
    · refine Eq.trans ?_ hroot
      rw [pow_two]
      exact congrArg _ hstar
    · rw [one_apply, smul_eq_mul]
      split_ifs
      · exact inv_mul_cancel₀ (pow_ne_zero 2 hD)
      · exact mul_zero _
  · ext j a
    rw [mul_diagonal, mul_apply]
    have h1 := h.pre.hS a i j
    have h2 := h.pre.hd a
    have h3 : S one a = d a := (h.pre.hsymm one a).trans (h.pre.hone a)
    have h4 : ∀ w, ((of fun j k => (N i j k : ℚ)).map ((↑) : ℚ → ℂ)) j w * S w a =
        (N i j w : ℂ) * S a w := fun w => by
      rw [map_apply, of_apply, h.pre.hsymm w a, Rat.cast_natCast]
    rw [sum_congr rfl fun w _ => h4 w]
    show _ = S j a * (S i a / S one a)
    rw [h3, h.pre.hsymm i a, h.pre.hsymm j a]
    field_simp
    linear_combination -h1
  · show S = ((D⁻¹ • S) one one)⁻¹ • (D⁻¹ • S)
    rw [Matrix.smul_apply, hS, smul_eq_mul, mul_one, inv_inv, smul_smul, mul_inv_cancel₀ hD,
      one_smul]
  · show diagonal (fun i => (θ i)⁻¹) one one = 1
    rw [diagonal_apply_eq, h.pre.hθ1, inv_one]
  · show (D⁻¹ • S * diagonal fun i => (θ i)⁻¹) ^ 3 =
      ((∑ i, diagonal (fun i => (θ i)⁻¹) i i * S i one ^ 2) * (D⁻¹ • S) one one) • (D⁻¹ • S) ^ 2
    have h1 : ∑ i, diagonal (fun i => (θ i)⁻¹) i i * S i one ^ 2 = ∑ i, d i ^ 2 * (θ i)⁻¹ :=
      sum_congr rfl fun i _ => by rw [diagonal_apply_eq, h.pre.hone, mul_comm]
    have h2 : (∑ i, d i ^ 2 * (θ i)⁻¹) * (D⁻¹ • S) one one = (γ ^ 3)⁻¹ := by
      rw [Matrix.smul_apply, hS, smul_eq_mul, mul_one]
      rw [mul_inv_eq_iff_eq_mul₀ hD, ← h.gamma_cube_mul_sum,
        inv_mul_cancel_left₀ (pow_ne_zero 3 hγ)]
    rw [h1, h2, hs]
    calc (D⁻¹ • S * diagonal fun i => (θ i)⁻¹) ^ 3
        = (D⁻¹ • S * diagonal (fun i => (θ i)⁻¹) * (D⁻¹ • S)) * diagonal (fun i => (θ i)⁻¹) *
            (D⁻¹ • S) * diagonal fun i => (θ i)⁻¹ := by
          rw [pow_succ, pow_two]
          simp only [Matrix.mul_assoc]
      _ = (γ ^ 3)⁻¹ • (diagonal θ * (D⁻¹ • S) * (diagonal θ * diagonal fun i => (θ i)⁻¹) *
            (D⁻¹ • S) * diagonal fun i => (θ i)⁻¹) := by
          rw [hsTs]
          simp only [Matrix.smul_mul, Matrix.mul_assoc]
      _ = (γ ^ 3)⁻¹ • (labelSet h).chargeConjugation ℂ := by
          rw [hθ, Matrix.mul_one, Matrix.mul_assoc (diagonal θ), ← pow_two, hs, hC]
  · show ‖diagonal (fun i => (θ i)⁻¹) i i‖ = 1
    rw [diagonal_apply_eq, norm_inv, h.norm_theta, inv_one]
  · show diagonal (fun i => (θ i)⁻¹) (dual i) (dual i) = diagonal (fun i => (θ i)⁻¹) i i
    rw [diagonal_apply_eq, diagonal_apply_eq, h.pre.hθdual]

/-- **The invertible labels agree**: for fusion rules with Frobenius reciprocity it is enough that
no label but the unit occurs in the product with the dual. -/
theorem isInvertibleLabel_iff (h : IsCongruenceData N dual one S d θ D γ) (g : I) :
    _root_.ModularData.IsInvertibleLabel N dual one g ↔
      Published3.ModularData.IsInvertibleLabel (labelSet h) N g :=
  ⟨fun hg => ⟨h.pre.hN1 g, hg⟩, fun hg => hg.2⟩

variable {h : IsCongruenceData N dual one S d θ D γ} {M : ModularSymbol (labelSet h)}

/-- The invertible labels of the modular symbol. -/
theorem isInvertibleLabel_iff_modularSymbol (hN : ∀ i j k, M.N i j k = N i j k) (g : I) :
    _root_.ModularData.IsInvertibleLabel N dual one g ↔
      Published3.ModularData.IsInvertibleLabel (labelSet h) M.N g := by
  rw [isInvertibleLabel_iff h]
  unfold Published3.ModularData.IsInvertibleLabel
  simp only [hN]
  norm_cast

/-- **The charges agree.** -/
theorem charge_eq_monodromyCharge (hS : M.sTilde = S) (g i : I) :
    _root_.ModularData.charge S d g i =
      Published3.ModularData.monodromyCharge M.toModularFusionRule g i := by
  have hd : ∀ j, M.quantumDim j = d j := fun j => by
    rw [ModularFusionRule.quantumDim, hS]
    exact h.pre.hone j
  rw [_root_.ModularData.charge, Published3.ModularData.monodromyCharge, hd, hd, hS]

/-- **The groups of invertible labels agree.** -/
def groupEquiv (hN : ∀ i j k, M.N i j k = N i j k) :
    h.Inv ≃* Published3.ModularData.InvertibleLabel M where
  toFun g := ⟨g.1, (isInvertibleLabel_iff_modularSymbol hN g.1).1 g.2⟩
  invFun g := ⟨g.1, (isInvertibleLabel_iff_modularSymbol hN g.1).2 g.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' a b := by
    refine Subtype.ext ?_
    have h1 := Published3.ModularData.N_eq_ite M
      ((isInvertibleLabel_iff_modularSymbol hN a.1).1 a.2) b.1
      (_root_.ModularData.mulLabel N a.1 b.1)
    rw [hN, h.N_mulLabel a.2, Nat.cast_one] at h1
    exact of_not_not fun hne => one_ne_zero (h1.trans (if_neg hne))

/-- The isomorphism keeps the labels. -/
theorem groupEquiv_val (hN : ∀ i j k, M.N i j k = N i j k) (g : h.Inv) :
    (groupEquiv hN g).1 = g.1 :=
  rfl

/-- **The characters of the group agree.** -/
theorem chargeHom_eq_monodromyCharacter (hN : ∀ i j k, M.N i j k = N i j k) (hS : M.sTilde = S)
    (i : I) (g : h.Inv) :
    h.chargeHom i g = Published3.ModularData.monodromyCharacter M i (groupEquiv hN g) :=
  Units.ext (charge_eq_monodromyCharge hS g.1 i)

end Published3.Links.InvertibleLabels

end
