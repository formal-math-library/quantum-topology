/-
The linearised Seiberg-Witten equations on fast parts near a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CovariantHessian
import Canon.Lemmas.SeibergWitten.VortexSurface.FastTerms
import Canon.Lemmas.SeibergWitten.VortexSurface.Kato

/-!
# Fast parts are massive

For a connection and a spinor of size `ρ` that change slowly along planes, the linearised
Seiberg-Witten equations bound the fast parts of variations by the inverse of `ρ`.

## Main result

* `SeibergWitten.VortexSurface.IsSlowAlong.exists_pathMeanOne_fast_le`: the estimate.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {A φ : ℝ → Y → ℍ[ℝ]} {V : ℝ → Y → SpinorPair} {s : ℝ}

/-- The square of the linearised equations at a point, up to a divergence. -/
theorem sum_norm_variationDeriv_sq_add_le
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hs : s = 1 ∨ s = -1)
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V p.1 p.2)
    {t : ℝ} {y : Y} {B₀ B₁ b : ℝ} (hB₀ : ‖sliceTerm u 0 he y‖ ≤ B₀)
    (hB₁ : ∀ k, ‖pathDeriv e (fun _ y => imQ (direction he u y)) t y (unit k)‖ ≤ B₁)
    (h1 : ‖A t y‖ * ‖V t y‖ ≤ b * ‖V t y‖) (h2 : ‖φ t y‖ * ‖V t y‖ ≤ b * ‖V t y‖)
    (h3 : -(b * ‖V t y‖ ^ 2) ≤ ∑ i, ∑ j, ⟪pathDeriv e A t y (unit i), unit j⟫ *
      symbolProduct s i j (V t y) (spinorRight (imQ (direction he u y)) (V t y)))
    (h4 : |∑ i, ⟪pathSymbol s (unit i) (V t y), massTerm (spinorDeriv he u A φ t y (unit i) *
      imQ (direction he u y)) (V t y)⟫| ≤ b * ‖V t y‖ ^ 2) :
    ∑ k, ‖variationDeriv he u A V t y (unit k)‖ ^ 2 + (‖φ t y‖ * ‖V t y‖) ^ 2 +
      ∑ j, ∑ k, symbolProduct s j k (pathDeriv e V t y (unit j)) (pathDeriv e V t y (unit k)) +
      (∑ k, pathDeriv e (fun t y => ⟪pathSymbol s (unit k) (V t y),
          massTerm (φ t y * imQ (direction he u y)) (V t y)⟫) t y (unit k) -
        1 / 2 * ∑ j, ∑ k, pathDeriv e (fun t y => ⟪A t y, unit k⟫ * symbolProduct s j k (V t y)
            (spinorRight (imQ (direction he u y)) (V t y))) t y (unit j)) ≤
      2 * ‖pathHessian he u s A φ V t y‖ ^ 2 +
        (2 * B₀ ^ 2 + (2 + 20 * B₁) * b) * ‖V t y‖ ^ 2 := by
  set P := ∑ k, pathSymbol s (unit k) (variationDeriv he u A V t y (unit k))
  set M := massTerm (φ t y * imQ (direction he u y)) (V t y)
  have e1 : ‖P + M‖ ^ 2 ≤ 2 * ‖pathHessian he u s A φ V t y‖ ^ 2 + 2 * B₀ ^ 2 * ‖V t y‖ ^ 2 := by
    have e2 : P + M = pathHessian he u s A φ V t y - sliceTerm u 0 he y (V t y) := by
      rw [pathHessian_eq_sum_variationDeriv]
      abel
    have e3 := ((sliceTerm u 0 he y).le_opNorm (V t y)).trans
      (mul_le_mul_of_nonneg_right hB₀ (norm_nonneg _))
    have e4 := (norm_sub_le (pathHessian he u s A φ V t y) (sliceTerm u 0 he y (V t y))).trans
      (add_le_add_right e3 _)
    rw [← e2] at e4
    refine (pow_le_pow_left₀ (norm_nonneg _) e4 2).trans ?_
    nlinarith [sq_nonneg (‖pathHessian he u s A φ V t y‖ - B₀ * ‖V t y‖)]
  have e2 := norm_sum_pathSymbol_sq s fun k => variationDeriv he u A V t y (unit k)
  have e3 := sum_symbolProduct_variationDeriv (he := he) (u := u) hn hV hs hA t y
  have e4 := two_mul_inner_sum_variationDeriv (he := he) (u := u) (A := A) (s := s) hn hV hn1 hφ t y
  have e5 : ‖M‖ = ‖φ t y‖ * ‖V t y‖ := by
    rw [norm_massTerm, norm_mul, norm_imQ (hn1 y), mul_one]
  have hB : 0 ≤ B₁ := (norm_nonneg _).trans (hB₁ 0)
  have e6 (j k : Fin 4) : |⟪A t y, unit k⟫ * symbolProduct s j k (V t y) (spinorRight
      (pathDeriv e (fun _ y => imQ (direction he u y)) t y (unit j)) (V t y))| ≤
        2 * B₁ * b * ‖V t y‖ ^ 2 := by
    have e7 := abs_real_inner_le_norm (A t y) (unit k)
    have e8 := (norm_spinorRight_le (pathDeriv e (fun _ y => imQ (direction he u y)) t y (unit j))
      (V t y)).trans (mul_le_mul_of_nonneg_right (hB₁ j) (norm_nonneg _))
    have e9 := (abs_symbolProduct_le hs j k (V t y) (spinorRight (pathDeriv e
      (fun _ y => imQ (direction he u y)) t y (unit j)) (V t y))).trans
        (mul_le_mul_of_nonneg_left e8 (by positivity))
    rw [norm_unit, mul_one] at e7
    rw [abs_mul]
    refine (mul_le_mul e7 e9 (abs_nonneg _) (norm_nonneg _)).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hB (norm_nonneg (V t y)))]
  have e7 (k : Fin 4) : |⟪pathSymbol s (unit k) (V t y), massTerm (φ t y * pathDeriv e
      (fun _ y => imQ (direction he u y)) t y (unit k)) (V t y)⟫| ≤ B₁ * b * ‖V t y‖ ^ 2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_pathSymbol hs, norm_unit, one_mul, norm_massTerm, norm_mul]
    have e8 := mul_le_mul_of_nonneg_left (hB₁ k) (mul_nonneg (norm_nonneg (φ t y))
      (mul_nonneg (norm_nonneg (V t y)) (norm_nonneg (V t y))))
    nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg hB (norm_nonneg (V t y)))]
  have e8 := (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => e7 k)
  have e9 := (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => e6 j k))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e8 e9
  simp only [map_add, add_apply, inner_add_right, Finset.sum_sub_distrib,
    Finset.sum_add_distrib] at e4
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib] at e3
  have e10 := norm_add_sq_real P M
  rw [e2, e3, e4, e5] at e10
  push_cast at e8 e9
  rw [abs_le] at h4 e8 e9
  linarith

/-- Integrals of the terms of a sum. -/
private theorem integral_terms {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a g : Fin 4 → X → ℝ} {c : X → ℝ} {q G : Fin 4 → Fin 4 → X → ℝ} (ha : ∀ k, Integrable (a k) μ)
    (hc : Integrable c μ) (hq : ∀ j k, Integrable (q j k) μ) (hg : ∀ k, Integrable (g k) μ)
    (hG : ∀ j k, Integrable (G j k) μ) :
    Integrable (fun x => ∑ k, a k x + c x + ∑ j, ∑ k, q j k x +
      (∑ k, g k x - 1 / 2 * ∑ j, ∑ k, G j k x)) μ ∧
    ∫ x, (∑ k, a k x + c x + ∑ j, ∑ k, q j k x + (∑ k, g k x - 1 / 2 * ∑ j, ∑ k, G j k x)) ∂μ =
      ∑ k, ∫ x, a k x ∂μ + ∫ x, c x ∂μ + ∑ j, ∑ k, ∫ x, q j k x ∂μ +
        (∑ k, ∫ x, g k x ∂μ - 1 / 2 * ∑ j, ∑ k, ∫ x, G j k x ∂μ) := by
  have h1 {f : Fin 4 → X → ℝ} (hf : ∀ k, Integrable (f k) μ) :
      Integrable (fun x => ∑ k, f k x) μ ∧ ∫ x, ∑ k, f k x ∂μ = ∑ k, ∫ x, f k x ∂μ :=
    ⟨integrable_finsetSum _ fun k _ => hf k, integral_finsetSum _ fun k _ => hf k⟩
  have h2 {f : Fin 4 → Fin 4 → X → ℝ} (hf : ∀ j k, Integrable (f j k) μ) :
      Integrable (fun x => ∑ j, ∑ k, f j k x) μ ∧
        ∫ x, ∑ j, ∑ k, f j k x ∂μ = ∑ j, ∑ k, ∫ x, f j k x ∂μ :=
    ⟨(h1 fun j => (h1 (hf j)).1).1, (h1 fun j => (h1 (hf j)).1).2.trans
      (Finset.sum_congr rfl fun j _ => (h1 (hf j)).2)⟩
  have i1 : Integrable (fun x => ∑ k, a k x + c x) μ := (h1 ha).1.add hc
  have i2 : Integrable (fun x => ∑ k, a k x + c x + ∑ j, ∑ k, q j k x) μ := i1.add (h2 hq).1
  have i3 : Integrable (fun x => ∑ k, g k x - 1 / 2 * ∑ j, ∑ k, G j k x) μ :=
    (h1 hg).1.sub ((h2 hG).1.const_mul (1 / 2))
  refine ⟨i2.add i3, (integral_add i2 i3).trans ?_⟩
  rw [← (h1 ha).2, ← (h2 hq).2, ← (h1 hg).2, ← (h2 hG).2, ← integral_const_mul,
    ← integral_add (h1 ha).1 hc, ← integral_add i1 (h2 hq).1, ← integral_sub (h1 hg).1
      ((h2 hG).1.const_mul (1 / 2))]

/-- Terms of lower order are absorbed. -/
private theorem sum_sq_add_le {X Y g : Fin 4 → ℝ} {q G : Fin 4 → Fin 4 → ℝ}
    {w l P b B₀ B₁ C₁ C₂ : ℝ} (hw : 0 ≤ w) (hb : 1 ≤ b) (hB₁ : 0 ≤ B₁) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (h : ∑ k, X k ^ 2 + P ^ 2 + ∑ j, ∑ k, q j k + (∑ k, g k - 1 / 2 * ∑ j, ∑ k, G j k) ≤
      2 * l ^ 2 + (2 * B₀ ^ 2 + (2 + 20 * B₁) * b) * w ^ 2)
    (hq : ∀ j k, |q j k| ≤ C₂ * 2 * (w * ∑ l, Y l)) (hY : ∀ k, Y k ≤ X k + b * w)
    (hg : ∀ k, |g k| ≤ C₁ * (b * w ^ 2)) (hG : ∀ j k, |G j k| ≤ C₁ * (2 * b * w ^ 2)) :
    ∑ k, X k ^ 2 + P ^ 2 ≤ (4 + 2 * (2 * B₀ ^ 2 + 2 + 20 * B₁ + 20 * C₁ + 128 * C₂ +
      2048 * C₂ ^ 2)) * (l ^ 2 + b * w ^ 2) := by
  have h1 : -(32 * C₂ * (w * ∑ l, Y l)) ≤ ∑ j, ∑ k, q j k := by
    have h2 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
      Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => (abs_le.1 (hq j k)).1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    push_cast at h2
    linarith
  have h2 : -(4 * C₁ * (b * w ^ 2)) ≤ ∑ k, g k := by
    have h3 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => (abs_le.1 (hg k)).1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
    push_cast at h3
    linarith
  have h3 : ∑ j, ∑ k, G j k ≤ 32 * C₁ * (b * w ^ 2) := by
    have h4 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
      Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => (abs_le.1 (hG j k)).2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
    push_cast at h4
    linarith
  have h4 : 32 * C₂ * (w * ∑ l, Y l) ≤
      1 / 2 * ∑ k, X k ^ 2 + 2048 * C₂ ^ 2 * w ^ 2 + 128 * C₂ * (b * w ^ 2) := by
    have h5 (k : Fin 4) : 32 * C₂ * w * Y k ≤
        1 / 2 * X k ^ 2 + 512 * C₂ ^ 2 * w ^ 2 + 32 * C₂ * (b * w ^ 2) := by
      have h6 := mul_le_mul_of_nonneg_left (hY k) (by positivity : 0 ≤ 32 * C₂ * w)
      nlinarith [sq_nonneg (X k - 32 * C₂ * w)]
    have h6 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h5 k
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at h6
    push_cast at h6
    linarith
  have h5 : (2 * B₀ ^ 2 + 2048 * C₂ ^ 2) * w ^ 2 ≤
      (2 * B₀ ^ 2 + 2048 * C₂ ^ 2) * (b * w ^ 2) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg w) hb) (by positivity)
  have h6 : 0 ≤ b * w ^ 2 := by positivity
  have h7 : 0 ≤ (2 * B₀ ^ 2 + 2 + 20 * B₁ + 20 * C₁ + 128 * C₂ + 2048 * C₂ ^ 2) * l ^ 2 := by
    positivity
  nlinarith [sq_nonneg P]

/-- A bound for a number with a small square. -/
private theorem le_mul_add {z l w E K : ℝ} (hl : 0 ≤ l) (hw : 0 ≤ w) (hE : 0 ≤ E)
    (hK : 1 ≤ K) (h : z ^ 2 ≤ K ^ 3 * E * (l ^ 2 + z * w)) : z ≤ 2 * (1 + E) * K ^ 3 * (l + w) := by
  have h0 : 1 ≤ K ^ 3 := one_le_pow₀ hK
  set Q := K ^ 3
  have h1 : z ^ 2 ≤ 2 * (Q * E) * l ^ 2 + (Q * E * w) ^ 2 := by
    nlinarith [sq_nonneg (z - Q * E * w)]
  have h2 : 2 * (Q * E) ≤ (2 * (1 + E) * Q) ^ 2 := by
    have h3 : Q * E ≤ Q ^ 2 * (1 + E) ^ 2 := by
      have h4 : E ≤ (1 + E) ^ 2 := by nlinarith
      have h5 : Q ≤ Q ^ 2 := by nlinarith
      exact mul_le_mul h5 h4 hE (sq_nonneg Q)
    nlinarith [mul_nonneg (by linarith : 0 ≤ Q) hE]
  have h3 : (Q * E * w) ^ 2 ≤ (2 * (1 + E) * Q * w) ^ 2 := by
    have h4 : Q * E * w ≤ 2 * (1 + E) * Q * w := by
      refine mul_le_mul_of_nonneg_right ?_ hw
      nlinarith
    exact pow_le_pow_left₀ (by positivity) h4 2
  refine le_of_sq_le_sq ?_ (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg l), mul_nonneg (sq_nonneg (2 * (1 + E) * Q))
    (mul_nonneg hl hw)]

variable [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The integral of an inequality up to a divergence. -/
private theorem sum_pathMean_sq_add_le
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ) {Ω : Set (ℝ × Y)}
    {a X : Fin 4 → ℝ → Y → SpinorPair} {c V L : ℝ → Y → SpinorPair} {g : Fin 4 → ℝ → Y → ℝ}
    {G : Fin 4 → Fin 4 → ℝ → Y → ℝ} {κ : ℝ} (ha : ∀ k, IsTestField Ω (a k)) (hc : IsCompactPath c)
    (hX : ∀ k, IsTestField Ω (X k)) (hV : IsTestField Ω V) (hL : IsTestField Ω L)
    (hg : ∀ k, IsTestField Ω (g k)) (hG : ∀ j k, IsTestField Ω (G j k))
    (h : ∀ t y, ∑ k, ‖a k t y‖ ^ 2 + ‖c t y‖ ^ 2 +
      ∑ j, ∑ k, symbolProduct s j k (X j t y) (X k t y) +
        (∑ k, g k t y - 1 / 2 * ∑ j, ∑ k, G j k t y) ≤ 2 * ‖L t y‖ ^ 2 + κ * ‖V t y‖ ^ 2) :
    ∑ k, pathMean e (a k) ^ 2 + pathMean e c ^ 2 +
      ∑ j, ∑ k, ∫ p : ℝ × Y, symbolProduct s j k (X j p.1 p.2) (X k p.1 p.2)
        ∂(volume.prod (frameVolume e)) +
      (∑ k, ∫ p : ℝ × Y, g k p.1 p.2 ∂(volume.prod (frameVolume e)) -
        1 / 2 * ∑ j, ∑ k, ∫ p : ℝ × Y, G j k p.1 p.2 ∂(volume.prod (frameVolume e))) ≤
      2 * pathMean e L ^ 2 + κ * pathMean e V ^ 2 := by
  have i0 : Integrable (fun p : ℝ × Y => ‖c p.1 p.2‖ ^ 2) (volume.prod (frameVolume e)) :=
    (hc.memLp he 2).integrable_norm_pow two_ne_zero
  obtain ⟨i1, e1⟩ := integral_terms (fun k => (ha k).integrable_norm_sq he) i0
    (fun j k => ((hX j).bilin (symbolProduct s j k) (hX k).1).integrable he)
    (fun k => (hg k).integrable he) (fun j k => (hG j k).integrable he)
  have i2 := (hL.integrable_norm_sq he).const_mul 2
  have i3 := (hV.integrable_norm_sq he).const_mul κ
  have e2 := integral_mono i1 (i2.add i3) fun p => h p.1 p.2
  simp only [pathMean_sq]
  rw [← e1, ← integral_const_mul, ← integral_const_mul, ← integral_add i2 i3]
  exact e2

variable [T2Space Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- The covariant derivatives of a variation on which the terms with the first derivatives of the
connection and of the spinor are bounded by `b`. -/
theorem exists_sum_pathMean_sq_le : ∃ C, 0 ≤ C ∧ ∀ (b s : ℝ) (A φ : ℝ → Y → ℍ[ℝ])
    (V : ℝ → Y → SpinorPair), 1 ≤ b → s = 1 ∨ s = -1 →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      IsTestField Set.univ V → (∀ t y, ‖A t y‖ * ‖V t y‖ ≤ b * ‖V t y‖ ∧
        ‖φ t y‖ * ‖V t y‖ ≤ b * ‖V t y‖ ∧
        -(b * ‖V t y‖ ^ 2) ≤ ∑ i, ∑ j, ⟪pathDeriv e A t y (unit i), unit j⟫ *
          symbolProduct s i j (V t y) (spinorRight (imQ (direction he u y)) (V t y)) ∧
        |∑ i, ⟪pathSymbol s (unit i) (V t y), massTerm (spinorDeriv he u A φ t y (unit i) *
          imQ (direction he u y)) (V t y)⟫| ≤ b * ‖V t y‖ ^ 2) →
      ∑ k, pathMean e (fun t y => variationDeriv he u A V t y (unit k)) ^ 2 +
        pathMean e (fun t y => ‖φ t y‖ • V t y) ^ 2 ≤
          C * (pathMean e (pathHessian he u s A φ V) ^ 2 + b * pathMean e V ^ 2) := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) : direction he u y ⬝ᵥ direction he u y = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using direction_sq_add_sq_add_sq he u (hu0 y)
  have hN : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => imQ (direction he u y) :=
    imQCLM.contMDiff.comp hn
  obtain ⟨B₁, hB₁, h1⟩ := exists_norm_pathDeriv_le he hN
  have hZ : Continuous (sliceTerm u 0 he) := (contMDiff_sliceTerm_of_direction hn (x := 0)
    ⟨contMDiff_const, contMDiff_const⟩).continuous
  obtain ⟨B₀, hB₀⟩ := (isCompact_range (hZ.norm (E := SpinorPair →L[ℝ] SpinorPair))).bddAbove
  obtain ⟨C₁, hC₁, h2⟩ := exists_abs_integral_pathDeriv_le he
  obtain ⟨C₂, hC₂, h3⟩ := exists_abs_integral_skew_le he SpinorPair
  refine ⟨4 + 2 * (2 * |B₀| ^ 2 + 2 + 20 * B₁ + 20 * C₁ + 128 * C₂ + 2048 * C₂ ^ 2), by positivity,
    fun b s A φ V hb hs hA hφ hV h => ?_⟩
  have hg (k : Fin 4) : IsTestField Set.univ fun t y => ⟪pathSymbol s (unit k) (V t y),
      massTerm (φ t y * imQ (direction he u y)) (V t y)⟫ := isTestField_inner_massTerm
    (χ := fun _ y => _ * imQ (direction he u y)) (isSmoothFunctionFamily_bilin (.mul ℝ ℍ[ℝ]) hφ
      (LargeField.isSmoothFunctionFamily_const hN)) hV s _
  have hG (j k : Fin 4) : IsTestField Set.univ fun t y => ⟪A t y, unit k⟫ *
      symbolProduct s j k (V t y) (spinorRight (imQ (direction he u y)) (V t y)) := by
    have h4 : IsSmoothFunctionFamily fun t y => innerSL ℝ (unit k) (A t y) :=
      IsSmoothFunctionFamily.clm_comp (u := A) hA _
    have h5 := hV.bilin (symbolProduct s j k) (g := fun t y => innerSL ℝ (unit k) (A t y) •
      spinorRight (imQ (direction he u y)) (V t y)) (h4.smul (isSmoothFunctionFamily_bilin
        spinorRight (LargeField.isSmoothFunctionFamily_const hN) hV.1))
    simpa only [map_smul, smul_eq_mul, innerSL_apply_apply, real_inner_comm (unit k)] using h5
  have h4 := sum_pathMean_sq_add_le (s := s) he
    (a := fun k t y => variationDeriv he u A V t y (unit k))
    (X := fun k t y => pathDeriv e V t y (unit k)) (c := fun t y => ‖φ t y‖ • V t y)
    (fun k => hV.variationDeriv hn hA (unit k))
    (hV.isCompactPath.of_eq_zero (hφ.continuous.norm.smul hV.1.continuous) fun t y h => by
      rw [h, smul_zero])
    (fun k => hV.pathDeriv he (unit k)) hV (IsTestField.pathHessian (he := he) hu hu0 hA hφ hV s)
    (fun k => (hg k).pathDeriv he (unit k)) (fun j k => (hG j k).pathDeriv he (unit j))
    (κ := 2 * |B₀| ^ 2 + (2 + 20 * B₁) * b) fun t y => ?_
  · have h5 {f : ℝ → Y → ℝ} {c : ℝ} (k : Fin 4) (hf : IsTestField Set.univ f)
        (h5 : ∀ t y, |f t y| ≤ c * ‖V t y‖ ^ 2) : |∫ p : ℝ × Y, pathDeriv e f p.1 p.2 (unit k)
          ∂(volume.prod (frameVolume e))| ≤ C₁ * (c * pathMean e V ^ 2) := by
      refine (h2 f k hf).trans (mul_le_mul_of_nonneg_left ?_ hC₁)
      rw [pathMean_sq, ← integral_const_mul]
      exact integral_mono (hf.integrable he).abs ((hV.integrable_norm_sq he).const_mul c)
        fun p => h5 p.1 p.2
    have hA1 (t : ℝ) (y : Y) (k : Fin 4) : |⟪A t y, unit k⟫| ≤ ‖A t y‖ := by
      simpa [norm_unit] using abs_real_inner_le_norm (A t y) (unit k)
    have hJ (t : ℝ) (y : Y) : ‖spinorRight (imQ (direction he u y)) (V t y)‖ ≤ ‖V t y‖ := by
      simpa [norm_imQ (hn1 y)] using norm_spinorRight_le (imQ (direction he u y)) (V t y)
    refine sum_sq_add_le (Y := fun k => pathMean e fun t y => pathDeriv e V t y (unit k))
      (pathMean_nonneg V) hb hB₁ hC₁ hC₂ h4 (fun j k => ?_) (fun k => ?_)
      (fun k => h5 k (hg k) fun t y => ?_) fun j k => h5 j (hG j k) fun t y => ?_
    · exact (h3 _ 2 V j k (symbolProduct_swap hs j k) zero_le_two (abs_symbolProduct_le hs j k)
        hV).trans (mul_le_mul_of_nonneg_left (hV.integral_norm_mul_sum_le he) (by positivity))
    · rw [← one_mul (pathMean e fun t y => variationDeriv he u A V t y (unit k))]
      refine (hV.variationDeriv hn hA (unit k)).pathMean_le_add he hV zero_le_one (by linarith)
        fun t y => ?_
      have h7 : pathDeriv e V t y (unit k) = variationDeriv he u A V t y (unit k) +
          (1 / 2 * ⟪A t y, unit k⟫) • spinorRight (imQ (direction he u y)) (V t y) :=
        (sub_add_cancel _ _).symm
      rw [h7, one_mul]
      refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
      rw [norm_smul, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have h8 := mul_le_mul (hA1 t y k) (hJ t y) (norm_nonneg _) (norm_nonneg _)
      rw [Real.norm_eq_abs]
      linarith [(h t y).1, mul_nonneg (abs_nonneg ⟪A t y, unit k⟫)
        (norm_nonneg (spinorRight (imQ (direction he u y)) (V t y)))]
    · refine (abs_real_inner_le_norm _ _).trans ?_
      rw [norm_pathSymbol hs, norm_unit, one_mul, norm_massTerm, norm_mul, norm_imQ (hn1 y),
        mul_one]
      linarith [mul_le_mul_of_nonneg_left (h t y).2.1 (norm_nonneg (V t y)), sq ‖V t y‖]
    · rw [abs_mul]
      have h6 := (abs_symbolProduct_le hs j k (V t y) (spinorRight (imQ (direction he u y))
        (V t y))).trans (mul_le_mul_of_nonneg_left (hJ t y) (by positivity))
      refine (mul_le_mul (hA1 t y k) h6 (abs_nonneg _) (norm_nonneg _)).trans ?_
      linarith [mul_le_mul_of_nonneg_left (h t y).1 (norm_nonneg (V t y)), sq ‖V t y‖]
  · rw [norm_smul, norm_norm]
    obtain ⟨h5, h6, h7, h8⟩ := h t y
    exact sum_norm_variationDeriv_sq_add_le hn hn1 hs hA hφ hV.1
      ((hB₀ ⟨y, rfl⟩).trans (le_abs_self _)) (fun k => h1 k t y) h5 h6 h7 h8

variable {v : ℝ → Y → Fin 3 → ℝ} (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)

include hv1

/-- **Fast parts are massive.** -/
theorem IsSlowAlong.exists_pathMeanOne_fast_le : ∃ (C : ℝ) (N : ℕ), ∀ (K ρ s : ℝ)
    (Ω : Set (ℝ × Y)) (m : ℝ → Y → Fin 3 → ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (W : ℝ → Y → SpinorPair),
      1 ≤ K → 1 ≤ ρ → s = 1 ∨ s = -1 →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      IsSlowAlong he u v m Ω K ρ A φ → HasMass Ω K ρ φ e → IsTestField Ω W →
      (∀ t y, slowHalf s (v t y) (m t y) (direction he u y) (W t y) = 0) →
      pathMeanOne e W + ρ * pathMean e W ≤
        C * K ^ N * (pathMean e (pathHessian he u s A φ W) + pathMean e W) := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) : direction he u y ⬝ᵥ direction he u y = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using direction_sq_add_sq_add_sq he u (hu0 y)
  obtain ⟨C₁, hC₁, h1⟩ := exists_sum_pathMean_sq_le (he := he) hu hu0
  obtain ⟨C₂, h2⟩ := exists_pathMeanOne_le (he := he) hu hu0
  obtain ⟨C₃, hC₃, h3⟩ := IsSlowAlong.exists_le_sum_symbolProduct (he := he) hn hn1
  obtain ⟨C₄, hC₄, h4⟩ := IsSlowAlong.exists_abs_sum_inner_massTerm_le (he := he) hn hn1
  refine ⟨|C₂| * (3 + 2 * (C₁ * (1 + C₃ + C₄))) + 2 * (1 + C₁ * (1 + C₃ + C₄)), 4,
    fun K ρ s Ω m A φ W hK hρ hs hA hφ h hm hW hW0 => ?_⟩
  have hK2 : K * ρ ≤ K ^ 2 * ρ := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ K) (by linarith : 0 ≤ ρ)]
  have hK3 : 1 ≤ K ^ 2 * ρ := (one_le_mul_of_one_le_of_one_le hK hρ).trans hK2
  have hb1 : K * ρ ≤ (1 + C₃ + C₄) * (K ^ 2 * ρ) := by nlinarith
  have hb3 : C₃ * (K * ρ) ≤ (1 + C₃ + C₄) * (K ^ 2 * ρ) := by
    nlinarith [mul_le_mul_of_nonneg_left hK2 hC₃]
  have hb4 : C₄ * (K ^ 2 * ρ) ≤ (1 + C₃ + C₄) * (K ^ 2 * ρ) := by nlinarith
  have h5 := h1 ((1 + C₃ + C₄) * (K ^ 2 * ρ)) s A φ W (by nlinarith) hs hA hφ
    ⟨hW.1, hW.2.1, Set.subset_univ _⟩ fun t y => by
      by_cases h0 : W t y = 0
      · simp [h0]
      · have h6 : (t, y) ∈ Ω := hW.2.2 (subset_tsupport _ h0)
        refine ⟨mul_le_mul_of_nonneg_right ((h.norm_le t y h6).1.trans hb1) (norm_nonneg _),
          mul_le_mul_of_nonneg_right ((h.norm_le t y h6).2.trans hb1) (norm_nonneg _),
          (neg_le_neg (mul_le_mul_of_nonneg_right hb3 (sq_nonneg _))).trans
            (h3 K ρ s Ω v m A φ t y (W t y) hK hρ hs (hv1 t y) (hA.mdifferentiableAt (by simp)) h h6
              (hW0 t y)),
          (h4 K ρ s Ω v m A φ t y (W t y) hK hρ hs (hv1 t y) h h6 (hW0 t y)).trans
            (mul_le_mul_of_nonneg_right hb4 (sq_nonneg _))⟩
  have h6 := hm.sq_mul_pathMean_sq_le he (by linarith) hφ.continuous hW
    (D := fun k t y => variationDeriv he u A W t y (unit k))
    (fun k => hW.variationDeriv hn hA (unit k)) fun k t y => by
      rw [variationDeriv, inner_sub_right, real_inner_smul_right, inner_self_spinorRight, mul_zero,
        sub_zero]
  have h7 := h2 (K * ρ) s Ω A φ W (one_le_mul_of_one_le_of_one_le hK hρ) hs hA hφ
    (fun t y => h.norm_le t y) hW
  have hl := pathMean_nonneg (e := e) (pathHessian he u s A φ W)
  have hw := pathMean_nonneg (e := e) W
  set l := pathMean e (pathHessian he u s A φ W)
  set w := pathMean e W
  set E := C₁ * (1 + C₃ + C₄)
  have hE : C₁ ≤ E := le_mul_of_one_le_right hC₁ (by linarith)
  have h8 : ρ * w ≤ 2 * (1 + E) * K ^ 3 * (l + w) := by
    refine le_mul_add hl hw (hC₁.trans hE) hK ?_
    rw [mul_pow]
    refine h6.trans ((mul_le_mul_of_nonneg_left h5 (by linarith)).trans ?_)
    have h9 : K * C₁ ≤ K ^ 3 * E :=
      mul_le_mul (le_self_pow₀ hK three_ne_zero) hE hC₁ (by positivity)
    linarith [mul_le_mul_of_nonneg_right h9 (sq_nonneg l)]
  have h9 : 0 ≤ ρ * w := by positivity
  have hF : 2 * (1 + E) * K ^ 3 * (l + w) ≤ 2 * (1 + E) * K ^ 4 * (l + w) := by
    have h10 : K ^ 3 ≤ K ^ 4 := pow_le_pow_right₀ hK (by norm_num)
    have h11 : 0 ≤ 1 + E := by linarith
    gcongr
  have h10 : pathMeanOne e W ≤ |C₂| * (3 + 2 * E) * K ^ 4 * (l + w) := by
    have h11 : l + K * ρ * w ≤ (3 + 2 * E) * K ^ 4 * (l + w) := by
      have h12 := mul_le_mul_of_nonneg_left h8 (by linarith : 0 ≤ K)
      have h13 : l + w ≤ K ^ 4 * (l + w) := le_mul_of_one_le_left (by linarith) (one_le_pow₀ hK)
      linarith
    refine h7.trans ((mul_le_mul_of_nonneg_right (le_abs_self C₂) (by positivity)).trans ?_)
    exact (mul_le_mul_of_nonneg_left h11 (abs_nonneg C₂)).trans_eq (by ring)
  linarith

end SeibergWitten.VortexSurface
