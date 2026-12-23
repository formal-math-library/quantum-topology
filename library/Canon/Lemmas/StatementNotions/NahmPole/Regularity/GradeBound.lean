/-
Pointwise bounds of graded expressions.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.Grade

/-!
# Bounds of graded expressions

With the derivatives of order at most `m` bounded in the scaling, let `x` and `x'` bound
`y^(m+2) D^(m+1) Φ` and `y^(m+3) D^(m+2) Φ`.  A graded expression of degree `d ≤ m + 4` and order
at most `m + 2` is `y^(-d) O(1 + x + x^2 + x')`, the square occurring for `2m + 4 ≤ d` alone and
each of the terms only where degree and order allow it.

## Main definitions

* `KapustinWitten.StatementNotions.firstTier`, `KapustinWitten.StatementNotions.secondTier`: the terms
  that the degree and order allow.
* `KapustinWitten.StatementNotions.HasJetBound`: a bound of the derivatives of one order.

## Main results

* `KapustinWitten.StatementNotions.Grade.exists_bound`: the bound.
-/

open Set
open scoped ContDiff

noncomputable section

namespace KapustinWitten.StatementNotions

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {Ω : Set Coord}
  {E₀ : Coord → Matrix (Fin 4) (Fin 4) ℝ} {A Φ : Coord → Fin 4 → 𝔸}

/-- The derivatives of order `k` at `z` are at most `x` in the scaling. -/
def HasJetBound (E₀ : Coord → Matrix (Fin 4) (Fin 4) ℝ) (A Φ : Coord → Fin 4 → 𝔸) (k : ℕ) (x : ℝ)
    (z : Coord) : Prop :=
  ∀ l : List (Fin 4), l.length = k → ∀ b,
    z 3 ^ (k + 1) * ‖covIter E₀ A l (fun w => Φ w b) z‖ ≤ x

/-- The contribution of the order `m + 1` to an expression of degree `d` and order `k`. -/
def firstTier (m d k : ℕ) (x : ℝ) : ℝ :=
  if d ≤ m + 1 ∨ k ≤ m then 0 else x + if 2 * m + 4 ≤ d then x ^ 2 else 0

/-- The contribution of the order `m + 2` to an expression of degree `d` and order `k`. -/
def secondTier (m d k : ℕ) (x' : ℝ) : ℝ :=
  if d ≤ m + 2 ∨ k ≤ m + 1 then 0 else x'

theorem firstTier_nonneg {m d k : ℕ} {x : ℝ} (hx : 0 ≤ x) : 0 ≤ firstTier m d k x := by
  unfold firstTier
  split_ifs <;> positivity

theorem secondTier_nonneg {m d k : ℕ} {x' : ℝ} (hx : 0 ≤ x') : 0 ≤ secondTier m d k x' := by
  unfold secondTier
  split_ifs <;> positivity

/-- The terms allowed in two factors multiply to the terms allowed in the product. -/
theorem tier_mul_le {m d₁ d₂ d k : ℕ} (h : d₁ + d₂ ≤ d) (hd : d ≤ m + 4) (h1 : 1 ≤ d₁)
    (h2 : 1 ≤ d₂) {x x' : ℝ} (hx : 0 ≤ x) (hx' : 0 ≤ x') :
    (1 + firstTier m d₁ k x + secondTier m d₁ k x') *
        (1 + firstTier m d₂ k x + secondTier m d₂ k x') ≤
      3 * (1 + firstTier m d k x + secondTier m d k x') := by
  unfold firstTier secondTier
  split_ifs <;> first | (exfalso; omega) | nlinarith [sq_nonneg x]

/-- **The bound of a graded expression.** -/
theorem Grade.exists_bound {d k : ℕ} {f : Coord → 𝔸} (h : Grade Ω E₀ A Φ d k f) {K : Set Coord}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) {m : ℕ} {M : ℝ}
    (hM : ∀ z ∈ K ∩ upperPart, ∀ j ≤ m, HasJetBound E₀ A Φ j M z)
    (hk : k ≤ m + 2) (hd : d ≤ m + 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K ∩ upperPart, ∀ x x' : ℝ, 0 ≤ x → 0 ≤ x' →
      HasJetBound E₀ A Φ (m + 1) x z → HasJetBound E₀ A Φ (m + 2) x' z →
      z 3 ^ d * ‖f z‖ ≤ C * (1 + firstTier m d k x + secondTier m d k x') := by
  induction h with
  | @field l b d k h1 h2 =>
    obtain ⟨Y, hY⟩ := hK.exists_bound_of_continuousOn (f := fun z : Coord => z 3)
      (continuous_apply 3).continuousOn
    have hC : 0 ≤ max Y 1 ^ d * max M 1 := by positivity
    refine ⟨max Y 1 ^ d * max M 1, hC, fun z hz x x' hx hx' hb hb' => ?_⟩
    have hy : 0 < z 3 := hz.2
    have hyY : z 3 ≤ max Y 1 :=
      ((le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans (hY z hz.1))).trans (le_max_left _ _)
    obtain ⟨e, he⟩ : ∃ e, d = (l.length + 1) + e := ⟨d - (l.length + 1), by omega⟩
    have hpow : z 3 ^ e ≤ max Y 1 ^ d :=
      (pow_le_pow_left₀ hy.le hyY e).trans (pow_le_pow_right₀ (le_max_right _ _) (by omega))
    have key : ∀ u, z 3 ^ (l.length + 1) * ‖covIter E₀ A l (fun w => Φ w b) z‖ ≤ u → 0 ≤ u →
        z 3 ^ d * ‖covIter E₀ A l (fun w => Φ w b) z‖ ≤ max Y 1 ^ d * u := fun u hu hu0 => by
      calc z 3 ^ d * ‖covIter E₀ A l (fun w => Φ w b) z‖
          = z 3 ^ e * (z 3 ^ (l.length + 1) * ‖covIter E₀ A l (fun w => Φ w b) z‖) := by
            rw [he, pow_add]; ring
        _ ≤ max Y 1 ^ d * u :=
            mul_le_mul hpow hu (by positivity) (by positivity)
    have hM1 : 1 ≤ max M 1 := le_max_right _ _
    have hY0 : 0 ≤ max Y 1 ^ d := by positivity
    rcases Nat.lt_or_ge m l.length with hl | hl
    · rcases Nat.lt_or_ge (m + 1) l.length with hl' | hl'
      · have e' : l.length = m + 2 := by omega
        have := key x' (e' ▸ hb' l e' b) hx'
        have := mul_le_mul_of_nonneg_right hM1 (mul_nonneg hY0 hx')
        have := mul_nonneg hC (firstTier_nonneg (m := m) (d := d) (k := k) hx)
        have : secondTier m d k x' = x' := by simp [secondTier]; omega
        nlinarith [hC]
      · have e' : l.length = m + 1 := by omega
        have := key x (e' ▸ hb l e' b) hx
        have := mul_le_mul_of_nonneg_right hM1 (mul_nonneg hY0 hx)
        have := mul_nonneg hC (secondTier_nonneg (m := m) (d := d) (k := k) hx')
        have : x ≤ firstTier m d k x := by
          unfold firstTier
          split_ifs <;> first | (exfalso; omega) | nlinarith [sq_nonneg x]
        nlinarith [hC, mul_le_mul_of_nonneg_left this hC]
    · have := key (max M 1) ((hM z hz l.length hl l rfl b).trans (le_max_left _ _)) (by positivity)
      have := mul_nonneg hC (firstTier_nonneg (m := m) (d := d) (k := k) hx)
      have := mul_nonneg hC (secondTier_nonneg (m := m) (d := d) (k := k) hx')
      nlinarith
  | zero d k =>
    refine ⟨0, le_rfl, fun z _ x x' _ _ _ _ => by simp⟩
  | @add d k f g _ _ i1 i2 =>
    obtain ⟨C₁, hC₁, e1⟩ := i1 hk hd
    obtain ⟨C₂, hC₂, e2⟩ := i2 hk hd
    refine ⟨C₁ + C₂, by positivity, fun z hz x x' hx hx' hb hb' => ?_⟩
    have hy : 0 ≤ z 3 ^ d := by have : 0 < z 3 := hz.2; positivity
    nlinarith [mul_le_mul_of_nonneg_left (norm_add_le (f z) (g z)) hy, e1 z hz x x' hx hx' hb hb',
      e2 z hz x x' hx hx' hb hb']
  | @smul d k c f hc _ ih =>
    obtain ⟨C, hC, e1⟩ := ih hk hd
    obtain ⟨L, hL⟩ := hK.exists_bound_of_continuousOn (hc.continuousOn.mono hKΩ)
    refine ⟨max L 0 * C, by positivity, fun z hz x x' hx hx' hb hb' => ?_⟩
    have hy : 0 ≤ z 3 ^ d := by have : 0 < z 3 := hz.2; positivity
    calc z 3 ^ d * ‖c z • f z‖ = ‖c z‖ * (z 3 ^ d * ‖f z‖) := by rw [norm_smul]; ring
      _ ≤ max L 0 * (C * (1 + firstTier m d k x + secondTier m d k x')) :=
        mul_le_mul ((hL z hz.1).trans (le_max_left _ _)) (e1 z hz x x' hx hx' hb hb')
          (by positivity) (le_max_right _ _)
      _ = _ := by ring
  | @mul d₁ d₂ d k f g hf hg h i1 i2 =>
    obtain rfl | h1 := Nat.eq_zero_or_pos d₁
    · refine ⟨0, le_rfl, fun z hz x x' _ _ _ _ => ?_⟩
      simp [hf.eq_zero_of_degree rfl z ⟨hKΩ hz.1, hz.2⟩]
    obtain rfl | h2 := Nat.eq_zero_or_pos d₂
    · refine ⟨0, le_rfl, fun z hz x x' _ _ _ _ => ?_⟩
      simp [hg.eq_zero_of_degree rfl z ⟨hKΩ hz.1, hz.2⟩]
    obtain ⟨C₁, hC₁, e1⟩ := i1 hk (by omega)
    obtain ⟨C₂, hC₂, e2⟩ := i2 hk (by omega)
    obtain ⟨Y, hY⟩ := hK.exists_bound_of_continuousOn (f := fun z : Coord => z 3)
      (continuous_apply 3).continuousOn
    refine ⟨max Y 1 ^ d * (3 * (C₁ * C₂)), by positivity, fun z hz x x' hx hx' hb hb' => ?_⟩
    have hy : 0 < z 3 := hz.2
    have hyY : z 3 ≤ max Y 1 :=
      ((le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans (hY z hz.1))).trans (le_max_left _ _)
    obtain ⟨e, he⟩ : ∃ e, d = d₁ + d₂ + e := ⟨d - (d₁ + d₂), by omega⟩
    have hpow : z 3 ^ e ≤ max Y 1 ^ d :=
      (pow_le_pow_left₀ hy.le hyY e).trans (pow_le_pow_right₀ (le_max_right _ _) (by omega))
    have b1 := e1 z hz x x' hx hx' hb hb'
    have b2 := e2 z hz x x' hx hx' hb hb'
    have hprod := mul_le_mul b1 b2 (by positivity) (le_trans (by positivity) b1)
    calc z 3 ^ d * ‖f z * g z‖ ≤ z 3 ^ d * (‖f z‖ * ‖g z‖) :=
          mul_le_mul_of_nonneg_left (norm_mul_le _ _) (by positivity)
      _ = z 3 ^ e * ((z 3 ^ d₁ * ‖f z‖) * (z 3 ^ d₂ * ‖g z‖)) := by
          rw [he, pow_add, pow_add]; ring
      _ ≤ max Y 1 ^ d * (C₁ * C₂ * (3 * (1 + firstTier m d k x + secondTier m d k x'))) := by
          refine mul_le_mul hpow (hprod.trans ?_) (by positivity) (by positivity)
          refine le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left
            (tier_mul_le h hd h1 h2 hx hx') (mul_nonneg hC₁ hC₂))
      _ = _ := by ring
  | @congr d k f g _ e ih =>
    obtain ⟨C, hC, e1⟩ := ih hk hd
    exact ⟨C, hC, fun z hz x x' hx hx' hb hb' => by
      rw [← e ⟨hKΩ hz.1, hz.2⟩]; exact e1 z hz x x' hx hx' hb hb'⟩

end KapustinWitten.StatementNotions

end
