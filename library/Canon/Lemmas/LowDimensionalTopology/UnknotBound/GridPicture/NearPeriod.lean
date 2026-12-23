/-
The conditions on a near curve need only be checked on one period.
-/
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.NearCurve
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Near curves, one period

* `LowDimensionalTopology.GridPicture.OnPart`: the conditions of a near curve on the parts with one number.
* `LowDimensionalTopology.GridPicture.isNearCurve_of_onPart`: they suffice for the numbers `0, …, n - 1`.
-/

open Real Set Grid.RoundStair

open scoped ContDiff Real

namespace LowDimensionalTopology.GridPicture

/-- The conditions of a near curve on the vertical and the horizontal part of number `q`. -/
structure OnPart (c : ℝ) (a b : ℤ → ℝ) (X Y : ℝ → ℝ) (q : ℤ) : Prop where
  near_vertical : ∀ τ ∈ Icc (2 * (q : ℝ)) (2 * q + 1), |X τ - a q| ≤ 2 ∧
    min (b q) (b (q + 1)) - 2 ≤ Y τ ∧ Y τ ≤ max (b q) (b (q + 1)) + 2
  near_horizontal : ∀ τ ∈ Icc (2 * (q : ℝ) + 1) (2 * q + 2), |Y τ - b (q + 1)| ≤ 2 ∧
    min (a q) (a (q + 1)) - 2 ≤ X τ ∧ X τ ≤ max (a q) (a (q + 1)) + 2
  move_vertical : ∀ τ ∈ Icc (2 * (q : ℝ)) (2 * q + 1), 0 < (b (q + 1) - b q) * deriv Y τ
  turn_horizontal : ∀ τ ∈ Icc (2 * (q : ℝ) + 1) (2 * q + 2),
    ∀ σ ∈ Icc (2 * (q : ℝ) + 1) (2 * q + 2), X τ = X σ → Y τ = Y σ → τ = σ
  ends_start : ∀ σ ∈ Ioc (2 * (q : ℝ) + 1) (2 * q + 2),
    (a (q + 1) - a q) * X (2 * q + 1) < (a (q + 1) - a q) * X σ
  ends_end : ∀ σ ∈ Ico (2 * (q : ℝ) + 1) (2 * q + 2),
    (a (q + 1) - a q) * X σ < (a (q + 1) - a q) * X (2 * q + 2)
  immersed_horizontal : ∀ τ ∈ Icc (2 * (q : ℝ) + 1) (2 * q + 2), deriv X τ ≠ 0 ∨ deriv Y τ ≠ 0
  move_crossing : ∀ (r : ℤ) σ, Crosses a b r q → σ ∈ Icc (2 * (q : ℝ) + 1) (2 * q + 2) →
    X σ = a r → deriv X σ ≠ 0
  first_half : ∀ τ ∈ Icc (2 * (q : ℝ)) (2 * q + 1 / 2),
    2 < |Y τ - b (q + 1)| ∧ 0 ≤ (a q - a (q - 1)) * deriv X τ
  second_half : ∀ τ ∈ Icc (2 * (q : ℝ) + 1 / 2) (2 * q + 1),
    2 < |Y τ - b q| ∧ 0 ≤ (a (q + 1) - a q) * deriv X τ
  rest_vertical : ∀ τ ∈ Icc (2 * (q : ℝ)) (2 * q + 1),
    4 ≤ |Y τ - b q| → 4 ≤ |Y τ - b (q + 1)| →
      X τ = a q ∧ deriv X τ = 0 ∧ τ ∈ Icc (2 * (q : ℝ) + c) (2 * q + 1 - c)
  rest_horizontal : ∀ τ ∈ Icc (2 * (q : ℝ) + 1) (2 * q + 2),
    4 ≤ |X τ - a q| → 4 ≤ |X τ - a (q + 1)| → τ ∈ Icc (2 * (q : ℝ) + 1 + c) (2 * q + 2 - c)

/-- The conditions at one number give those at a number a period away. -/
theorem OnPart.add_period {n : ℕ} {c : ℝ} {a b : ℤ → ℝ} {X Y : ℝ → ℝ}
    (ha : ∀ q, a (q + n) = a q) (hb : ∀ q, b (q + n) = b q)
    (hX : ∀ τ, X (τ + 2 * n) = X τ) (hY : ∀ τ, Y (τ + 2 * n) = Y τ) {q : ℤ}
    (h : OnPart c a b X Y q) (j : ℤ) : OnPart c a b X Y (q + n * j) := by
  have e : ((q + n * j : ℤ) : ℝ) = q + (n : ℝ) * j := by push_cast; ring
  have pX : ∀ τ, X τ = X (τ - 2 * ((n : ℝ) * j)) := fun τ => by
    have := Function.Periodic.int_mul hX j (τ - 2 * ((n : ℝ) * j))
    rwa [show τ - 2 * ((n : ℝ) * j) + (j : ℝ) * (2 * n) = τ by ring] at this
  have pY : ∀ τ, Y τ = Y (τ - 2 * ((n : ℝ) * j)) := fun τ => by
    have := Function.Periodic.int_mul hY j (τ - 2 * ((n : ℝ) * j))
    rwa [show τ - 2 * ((n : ℝ) * j) + (j : ℝ) * (2 * n) = τ by ring] at this
  have dX : ∀ τ, deriv X τ = deriv X (τ - 2 * ((n : ℝ) * j)) := fun τ => by
    conv_lhs => rw [funext pX]
    exact deriv_comp_sub_const ..
  have dY : ∀ τ, deriv Y τ = deriv Y (τ - 2 * ((n : ℝ) * j)) := fun τ => by
    conv_lhs => rw [funext pY]
    exact deriv_comp_sub_const ..
  have A : ∀ i : ℤ, a (i + n * j) = a i := fun i => add_mul_eq ha i j
  have B : ∀ i : ℤ, b (i + n * j) = b i := fun i => add_mul_eq hb i j
  have A1 : a (q + n * j + 1) = a (q + 1) := by rw [add_right_comm, A]
  have B1 : b (q + n * j + 1) = b (q + 1) := by rw [add_right_comm, B]
  have A0 : a (q + n * j - 1) = a (q - 1) := by
    rw [show q + n * j - 1 = q - 1 + n * j by ring, A]
  constructor
  · intro τ hτ
    rw [e] at hτ
    rw [A, B, B1, pX, pY]
    exact h.near_vertical _ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  · intro τ hτ
    rw [e] at hτ
    rw [A, A1, B1, pX, pY]
    exact h.near_horizontal _ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  · intro τ hτ
    rw [e] at hτ
    rw [B, B1, dY]
    exact h.move_vertical _ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  · intro τ hτ σ hσ hx hy
    rw [e] at hτ hσ
    rw [pX τ, pX σ] at hx
    rw [pY τ, pY σ] at hy
    linarith [h.turn_horizontal _ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ _
      ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ hx hy]
  · intro σ hσ
    rw [e] at hσ ⊢
    rw [A, A1, pX σ, pX (2 * _ + 1)]
    convert h.ends_start (σ - 2 * ((n : ℝ) * j)) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ using 3
    ring
  · intro σ hσ
    rw [e] at hσ ⊢
    rw [A, A1, pX σ, pX (2 * _ + 2)]
    convert h.ends_end (σ - 2 * ((n : ℝ) * j)) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ using 3
    ring
  · intro τ hτ
    rw [e] at hτ
    rw [dX, dY]
    exact h.immersed_horizontal _ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  · intro r σ hx hσ he
    rw [e] at hσ
    rw [dX]
    obtain ⟨hA, hB⟩ := hx
    rw [A, A1] at hA
    rw [B1] at hB
    rw [pX] at he
    exact h.move_crossing r _ ⟨hA, hB⟩ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ he
  · intro τ hτ
    rw [e] at hτ
    rw [A, A0, B1, pY, dX]
    exact h.first_half _ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  · intro τ hτ
    rw [e] at hτ
    rw [A, A1, B, pY, dX]
    exact h.second_half _ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  · intro τ hτ
    rw [e] at hτ ⊢
    rw [A, B, B1, pX, pY, dX]
    intro h1 h2
    obtain ⟨r0, r1, r2, r3⟩ :=
      h.rest_vertical _ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ h1 h2
    exact ⟨r0, r1, by linarith, by linarith⟩
  · intro τ hτ
    rw [e] at hτ ⊢
    rw [A, A1, pX]
    intro h1 h2
    obtain ⟨r2, r3⟩ := h.rest_horizontal _ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ h1 h2
    exact ⟨by linarith, by linarith⟩

/-- **One period suffices.** -/
theorem isNearCurve_of_onPart {n : ℕ} {c : ℝ} {a b : ℤ → ℝ} {X Y : ℝ → ℝ} (hn : 0 < n)
    (ha : ∀ q, a (q + n) = a q) (hb : ∀ q, b (q + n) = b q)
    (hX : ∀ τ, X (τ + 2 * n) = X τ) (hY : ∀ τ, Y (τ + 2 * n) = Y τ)
    (hXs : ContDiff ℝ ∞ X) (hYs : ContDiff ℝ ∞ Y)
    (h : ∀ q : ℤ, 0 ≤ q → q < n → OnPart c a b X Y q) : IsNearCurve n c a b X Y := by
  have hall : ∀ q, OnPart c a b X Y q := fun q => by
    have hn' : (0 : ℤ) < n := by exact_mod_cast hn
    have := (h (q % n) (Int.emod_nonneg q hn'.ne') (Int.emod_lt_of_pos q hn')).add_period
      ha hb hX hY (q / n)
    rwa [Int.emod_add_mul_ediv] at this
  exact ⟨hX, hY, hXs, hYs, fun q => (hall q).near_vertical, fun q => (hall q).near_horizontal,
    fun q => (hall q).move_vertical, fun q τ σ hτ hσ => (hall q).turn_horizontal τ hτ σ hσ,
    fun q => ⟨(hall q).ends_start, (hall q).ends_end⟩, fun q => (hall q).immersed_horizontal,
    fun q p σ hx hσ => (hall p).move_crossing q σ hx hσ, fun q => (hall q).first_half,
    fun q => (hall q).second_half, fun q => (hall q).rest_vertical,
    fun q => (hall q).rest_horizontal⟩

end LowDimensionalTopology.GridPicture
