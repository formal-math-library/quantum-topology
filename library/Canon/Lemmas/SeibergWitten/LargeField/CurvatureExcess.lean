/-
The excess of the anti-self-dual curvature of a solution over its expected size.
-/
import Canon.Lemmas.SeibergWitten.LargeField.AntiSelfDual
import Canon.Lemmas.SeibergWitten.LargeField.Bounds
import Canon.Lemmas.SeibergWitten.LargeField.SpinorSeries

/-!
# The excess of the anti-self-dual curvature

Let `(a, φ)` be a solution with the perturbation `r v - b` for large `r`, with `φ = α + β` and with
the anti-self-dual part `X` of the curvature.  On `Y` we have `|X| = r (1 - |α|²)` up to terms of
lower order.  On a cylinder the difference `w` of the two sides, with a correction by `r |β|²`,
is bounded below by its Laplacian.

## Main definition

* `SeibergWitten.LargeField.curvatureExcess he u v r z`: the function `w`.

## Main results

* `SeibergWitten.LargeField.exists_le_metricLaplacian_curvatureExcess`: the inequality.
-/

open scoped Manifold ContDiff RealInnerProductSpace Matrix
open Set Quaternion Manifold FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

/-- The inequality for the length of the anti-self-dual curvature, divided by this length. -/
theorem le_laplacian_of_mul {K r N x P G L : ℝ} (hK : 0 ≤ K) (hr : 0 ≤ r)
    (hN : 0 < N) (hNx : N ^ 2 = 1 + x ^ 2) (hP : 0 ≤ P) (hP2 : P ≤ 2) (hG : 0 ≤ G)
    (h : r * P * x ^ 2 - 2 * r * x * G - K * (r * x * (1 + P) + x ^ 2) ≤ N * L) :
    r * P * N - 2 * r * G - (2 + 3 * K) * r - K * N ≤ L := by
  have hxN : x ≤ N := abs_le_of_sq_le_sq' (by linarith) hN.le |>.2
  have hN1 : 1 ≤ N := by nlinarith [sq_nonneg x]
  have h1 : N * (r * P * N - 2 * r * G - (2 + 3 * K) * r - K * N) ≤ N * L := by
    refine le_trans ?_ h
    have e : x ^ 2 = N ^ 2 - 1 := by linarith
    have h2 : 0 ≤ r * G * (N - x) := mul_nonneg (mul_nonneg hr hG) (by linarith)
    have h3 : r * P ≤ r * 2 * N := by
      calc r * P ≤ r * 2 := by gcongr
        _ ≤ r * 2 * N := le_mul_of_one_le_right (by positivity) hN1
    have h4 : K * (r * x * (1 + P)) ≤ K * (r * N * 3) := by
      gcongr
      linarith
    rw [e]
    linarith
  exact le_of_mul_le_mul_left h1 hN

/-- The bound of the terms of lower order behind the bound of the excess: `q` is the root of `r`,
`P`, `m`, `s` are the lengths of the spinor and of its parts, `A`, `B` those of the derivatives. -/
theorem excess_lowerOrder_le {K q P m s A B : ℝ} (hK : 0 ≤ K) (hq : 1 ≤ q) (hKq : K ^ 2 ≤ q)
    (hP : 0 ≤ P) (hm : 0 ≤ m) (hB : 0 ≤ B) (h : P ^ 2 = m ^ 2 + s ^ 2) (hP2 : P ^ 2 ≤ 2) :
    2 * q ^ 2 * (K * (A * s + m * B + m * s)) + (q ^ 2 + q) * (K * m * (P + B)) +
        2 * q ^ 2 * (K * s * (P + A + B)) ≤
      2 * q * A ^ 2 + 2 * q ^ 2 * B ^ 2 + 2 * q ^ 4 * s ^ 2 + (10 * K + 8 * K ^ 2) * q ^ 2 := by
  have hq0 : 0 < q := by linarith
  have hqq : q ≤ q ^ 2 := by nlinarith
  have hPm : m ≤ P := abs_le_of_sq_le_sq' (by linarith [sq_nonneg s]) hP |>.2
  have hPs : s ≤ P := abs_le_of_sq_le_sq' (by linarith [sq_nonneg m]) hP |>.2
  have mP : m * P ≤ 2 := by linarith [mul_le_mul_of_nonneg_right hPm hP]
  have sP : s * P ≤ 2 := by linarith [mul_le_mul_of_nonneg_right hPs hP]
  have ms : m * s ≤ 1 := by linarith [sq_nonneg (m - s)]
  have f1 : 2 * q ^ 2 * (K * (m * s)) ≤ 2 * q ^ 2 * (K * 1) := by gcongr
  have f2 : (q ^ 2 + q) * (K * (m * P)) ≤ 2 * q ^ 2 * (K * 2) := by gcongr; linarith
  have f3 : 2 * q ^ 2 * (K * (s * P)) ≤ 2 * q ^ 2 * (K * 2) := by gcongr
  have g1 : 4 * q ^ 2 * K * (A * s) ≤ 2 * q * A ^ 2 + 2 * q ^ 4 * s ^ 2 := by
    have a1 : 0 ≤ 2 * q * (A - K * q * s) ^ 2 := by positivity
    have a2 : K ^ 2 * (2 * q ^ 3 * s ^ 2) ≤ q * (2 * q ^ 3 * s ^ 2) := by gcongr
    linarith
  have g2 : (q ^ 2 + q) * (K * (m * B)) ≤ 2 * q ^ 2 * (K * (m * B)) := by gcongr; linarith
  have g3 : 4 * q ^ 2 * (K * (m * B)) + 2 * q ^ 2 * (K * (s * B)) ≤
      2 * q ^ 2 * B ^ 2 + 8 * K ^ 2 * q ^ 2 := by
    have a1 : 0 ≤ q ^ 2 * (B - 2 * K * m) ^ 2 := by positivity
    have a2 : 0 ≤ q ^ 2 * (B - K * s) ^ 2 := by positivity
    have a3 : q ^ 2 * K ^ 2 * (4 * m ^ 2 + s ^ 2) ≤ q ^ 2 * K ^ 2 * 8 := by
      gcongr
      linarith [sq_nonneg s]
    linarith
  linarith

/-- The inequality behind the bound of the excess, in the notation of
`SeibergWitten.LargeField.excess_lowerOrder_le`; `L₀`, `L₁`, `L₂` are the Laplacians. -/
theorem le_of_excess_bounds {K q N P m s A B G L₀ L₁ L₂ : ℝ} (hK : 0 ≤ K) (hq : 1 ≤ q)
    (hKq : K ^ 2 ≤ q) (hN : 0 < N) (hP : 0 ≤ P) (hm : 0 ≤ m) (hB : 0 ≤ B)
    (h : P ^ 2 = m ^ 2 + s ^ 2) (hP2 : P ^ 2 ≤ 2)
    (hG : G ≤ A ^ 2 + B ^ 2 + K * (A * s + m * B + m * s))
    (h0 : q ^ 2 * P ^ 2 * N - 2 * q ^ 2 * G - (2 + 3 * K) * q ^ 2 - K * N ≤ L₀)
    (h1 : |L₁ - (2 * A ^ 2 + q ^ 2 * (P ^ 2 - 1) * m ^ 2)| ≤ K * m * (P + B))
    (h2 : |L₂ - (2 * B ^ 2 + q ^ 2 * (P ^ 2 + 1) * s ^ 2)| ≤ K * s * (P + A + B)) :
    (q ^ 2 * m ^ 2 - K) * (N - (q ^ 2 + q) * (1 - m ^ 2) + 2 * q ^ 2 * s ^ 2) -
        (2 + 15 * K + 8 * K ^ 2) * q ^ 2 ≤ L₀ + (q ^ 2 + q) * L₁ + 2 * q ^ 2 * L₂ := by
  have hq0 : 0 < q := by linarith
  have hqq : q ≤ q ^ 2 := by nlinarith
  have e0 := excess_lowerOrder_le (A := A) hK hq hKq hP hm hB h hP2
  have e1 : (q ^ 2 + q) * (2 * A ^ 2 + q ^ 2 * (P ^ 2 - 1) * m ^ 2 - K * m * (P + B)) ≤
      (q ^ 2 + q) * L₁ := mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 h1).1]) (by positivity)
  have e2 : 2 * q ^ 2 * (2 * B ^ 2 + q ^ 2 * (P ^ 2 + 1) * s ^ 2 - K * s * (P + A + B)) ≤
      2 * q ^ 2 * L₂ := mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 h2).1]) (by positivity)
  have e3 := mul_le_mul_of_nonneg_left hG (by positivity : 0 ≤ 2 * q ^ 2)
  have i2 : K * (q ^ 2 + q) * (1 - m ^ 2) ≤ K * (2 * q ^ 2) * 1 := by
    have a1 : K * (q ^ 2 + q) * (1 - m ^ 2) ≤ K * (q ^ 2 + q) * 1 := by
      gcongr
      linarith [sq_nonneg m]
    have a2 : K * (q ^ 2 + q) * 1 ≤ K * (2 * q ^ 2) * 1 := by gcongr; linarith
    exact a1.trans a2
  have i1 : 0 ≤ q ^ 2 * s ^ 2 * N := by positivity
  have i3 : 0 ≤ K * (q ^ 2 * s ^ 2) := by positivity
  have i4 : 0 ≤ q ^ 2 * q * s ^ 2 * m ^ 2 := by positivity
  have i5 : 0 ≤ q ^ 4 * s ^ 2 * m ^ 2 := by positivity
  have i6 : 0 ≤ q ^ 4 * s ^ 4 := by positivity
  rw [h] at h0 e1 e2
  linarith

/-- The derivatives of the two parts of a spinor are almost orthogonal. -/
theorem two_mul_inner_eq {v n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1)
    {a b c d : ℍ[ℝ]} (ha : imQ v * a = a * imQ n - c) (hb : imQ v * b = -(b * imQ n) - d) :
    2 * ⟪a, b⟫ = ⟪c, d⟫ + ⟪c, b * imQ n⟫ - ⟪a * imQ n, d⟫ := by
  have h1 : ⟪imQ v * a, imQ v * b⟫ = ⟪a, b⟫ := by
    rw [inner_imQ_mul, ← mul_assoc, imQ_mul_self_of_dotProduct_self hv, neg_one_mul,
      inner_neg_right, neg_neg]
  have h2 : ⟪a * imQ n, b * imQ n⟫ = ⟪a, b⟫ := by
    rw [inner_mul_imQ, mul_assoc, imQ_mul_self_of_dotProduct_self hn, mul_neg_one, inner_neg_right,
      neg_neg]
  rw [ha, hb, inner_sub_left, inner_sub_right, inner_sub_right, inner_neg_right, inner_neg_right,
    h2] at h1
  linarith

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)

include hdir hn hv hv1 in
/-- The derivatives of `β` are in the same part of the spinors, up to terms of order zero. -/
theorem imQ_mul_covariantPath_betaPath {z : ℝ → MonopoleFloer.Field Y}
    (hz : MonopoleFloer.IsSmoothFamily z) (i : Option (Fin 3)) (t : ℝ) (y : Y) :
    imQ (v y) * covariantPath he u (fun t => (z t).1) i (betaPath he u v z) t y =
      -(covariantPath he u (fun t => (z t).1) i (betaPath he u v z) t y * imQ (direction he u y)) -
        unitDeriv he i (fun y => imQ (v y)) y * betaPath he u v z t y := by
  have hβ := isSmoothFunctionFamily_betaPath (he := he) (u := u) hdir hv hz
  have h1 (t : ℝ) (y : Y) : imQ (v y) * betaPath he u v z t y =
      (-1 : ℝ) • (betaPath he u v z t y * imQ (direction he u y)) := by
    rw [neg_one_smul]
    exact imQ_mul_betaPart (hv1 y) (hn y)
  have h2 := covariantPath_mul_left (he := he) (u := u) (a := fun t => (z t).1)
    (q := fun y => imQ (v y)) i (imQCLM.contMDiff.comp hv) hβ
  have h3 : IsSmoothFunctionFamily fun t y => betaPath he u v z t y * imQ (direction he u y) :=
    isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hβ
      (isSmoothFunctionFamily_const (imQCLM.contMDiff.comp hdir))
  rw [funext fun t => funext fun y => h1 t y, covariantPath_const_smul _ i h3,
    covariantPath_mul_direction hdir hn i hβ] at h2
  have h4 := congrFun (congrFun h2 t) y
  rw [neg_one_smul] at h4
  exact eq_sub_of_add_eq' h4.symm

include hdir hn hv hv1 in
/-- The derivatives of the two parts of a spinor are almost orthogonal. -/
theorem gradientNorm_sq_le_add {Q : ℝ} (hQ0 : 0 ≤ Q)
    (hQ : ∀ i y, ‖unitDeriv he i (fun y => imQ (v y)) y‖ ≤ Q) {z : ℝ → MonopoleFloer.Field Y}
    (hz : MonopoleFloer.IsSmoothFamily z) (t : ℝ) (y : Y) :
    gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y ^ 2 ≤
      gradientNorm he u (fun t => (z t).1) (alphaPath he u v z) t y ^ 2 +
        gradientNorm he u (fun t => (z t).1) (betaPath he u v z) t y ^ 2 +
      (4 * Q + 4 * Q ^ 2) * (gradientNorm he u (fun t => (z t).1) (alphaPath he u v z) t y *
          ‖betaPath he u v z t y‖ +
        ‖alphaPath he u v z t y‖ *
          gradientNorm he u (fun t => (z t).1) (betaPath he u v z) t y +
        ‖alphaPath he u v z t y‖ * ‖betaPath he u v z t y‖) := by
  have hα := isSmoothFunctionFamily_alphaPath (he := he) (u := u) hdir hv hz
  have hβ := isSmoothFunctionFamily_betaPath (he := he) (u := u) hdir hv hz
  have hφ : (fun t => (z t).2) = fun t y => alphaPath he u v z t y + betaPath he u v z t y :=
    funext fun t => funext fun y => (alphaPath_add_betaPath t y).symm
  have hA (i : Option (Fin 3)) := norm_covariantPath_le (he := he) (u := u) (a := fun t => (z t).1)
    (f := alphaPath he u v z) i t y
  have hB (i : Option (Fin 3)) := norm_covariantPath_le (he := he) (u := u) (a := fun t => (z t).1)
    (f := betaPath he u v z) i t y
  have h1 (i : Option (Fin 3)) :=
    two_mul_inner_eq (hv1 y) (hn y)
      (imQ_mul_covariantPath_alphaPath hdir hn hv hz i t (.of_forall hv1))
      (imQ_mul_covariantPath_betaPath (he := he) (u := u) hdir hn hv hv1 hz i t y)
  have hN := norm_imQ (hn y)
  set A := gradientNorm he u (fun t => (z t).1) (alphaPath he u v z) t y
  set B := gradientNorm he u (fun t => (z t).1) (betaPath he u v z) t y
  set m := ‖alphaPath he u v z t y‖
  set s := ‖betaPath he u v z t y‖
  have hA0 : 0 ≤ A := gradientNorm_nonneg _ _
  have hB0 : 0 ≤ B := gradientNorm_nonneg _ _
  have h2 (i : Option (Fin 3)) :
      ‖covariantPath he u (fun t => (z t).1) i (fun t => (z t).2) t y‖ ^ 2 ≤
        ‖covariantPath he u (fun t => (z t).1) i (alphaPath he u v z) t y‖ ^ 2 +
          ‖covariantPath he u (fun t => (z t).1) i (betaPath he u v z) t y‖ ^ 2 +
            (Q * (A * s + m * B) + Q ^ 2 * (m * s)) := by
    have h3 : covariantPath he u (fun t => (z t).1) i (fun t => (z t).2) t y =
        covariantPath he u (fun t => (z t).1) i (alphaPath he u v z) t y +
          covariantPath he u (fun t => (z t).1) i (betaPath he u v z) t y := by
      rw [hφ, covariantPath_add _ hα hβ]
    have hq := hQ i y
    have h4 := (le_abs_self _).trans (abs_real_inner_le_norm
      (unitDeriv he i (fun y => imQ (v y)) y * alphaPath he u v z t y)
      (unitDeriv he i (fun y => imQ (v y)) y * betaPath he u v z t y))
    have h5 := (le_abs_self _).trans (abs_real_inner_le_norm
      (unitDeriv he i (fun y => imQ (v y)) y * alphaPath he u v z t y)
      (covariantPath he u (fun t => (z t).1) i (betaPath he u v z) t y * imQ (direction he u y)))
    have h6 := (neg_le_abs _).trans (abs_real_inner_le_norm
      (covariantPath he u (fun t => (z t).1) i (alphaPath he u v z) t y * imQ (direction he u y))
      (unitDeriv he i (fun y => imQ (v y)) y * betaPath he u v z t y))
    rw [norm_mul, norm_mul] at h4
    rw [norm_mul, norm_mul _ (imQ _), hN, mul_one] at h5
    rw [norm_mul _ (imQ _), hN, mul_one, norm_mul] at h6
    have h7 : ‖unitDeriv he i (fun y => imQ (v y)) y‖ * m *
        (‖unitDeriv he i (fun y => imQ (v y)) y‖ * s) ≤ Q * m * (Q * s) := by gcongr
    have h8 : ‖unitDeriv he i (fun y => imQ (v y)) y‖ * m *
        ‖covariantPath he u (fun t => (z t).1) i (betaPath he u v z) t y‖ ≤ Q * m * B := by
      gcongr
      exact hB i
    have h9 : ‖covariantPath he u (fun t => (z t).1) i (alphaPath he u v z) t y‖ *
        (‖unitDeriv he i (fun y => imQ (v y)) y‖ * s) ≤ A * (Q * s) := by
      gcongr
      exact hA i
    rw [h3, norm_add_sq_real]
    linarith [h1 i]
  have h3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h2 i
  simp only [Finset.sum_add_distrib, ← gradientNorm_sq, Finset.sum_const, Finset.card_univ,
    Fintype.card_option, Fintype.card_fin, nsmul_eq_mul] at h3
  push_cast at h3
  have h4 : 0 ≤ 4 * Q * (m * s) := by positivity
  have h5 : 0 ≤ 4 * Q ^ 2 * (A * s + m * B) := by positivity
  linarith

/-- The excess of the length of the anti-self-dual curvature over its expected size. -/
def curvatureExcess (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : Y) → TangentSpace (𝓡 3) x) (v : Y → Fin 3 → ℝ) (r : ℝ)
    (z : ℝ → MonopoleFloer.Field Y) (t : ℝ) (y : Y) : ℝ :=
  smoothNorm (fun t y => imQ (antiSelfDual he u (fun t => (z t).1) t y)) t y -
    (r + √r) * (1 - ‖alphaPath he u v z t y‖ ^ 2) + 2 * r * ‖betaPath he u v z t y‖ ^ 2

include hdir hv in
theorem isSmoothFunctionFamily_curvatureExcess {r : ℝ} {z : ℝ → MonopoleFloer.Field Y}
    (hz : MonopoleFloer.IsSmoothFamily z) :
    IsSmoothFunctionFamily (curvatureExcess he u v r z) := by
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.1
  have h0 : IsSmoothFunctionFamily fun (_ : ℝ) (_ : Y) => (1 : ℝ) := contMDiff_const
  have h1 := h0.sub (isSmoothFunctionFamily_norm_sq
    (isSmoothFunctionFamily_alphaPath (he := he) hdir hv hz))
  exact ((isSmoothFunctionFamily_smoothNorm
    ((isSmoothFunctionFamily_antiSelfDual hdir ha).clm_comp imQCLM)).sub
      (h1.const_smul (r + √r))).add ((isSmoothFunctionFamily_norm_sq
        (isSmoothFunctionFamily_betaPath (he := he) hdir hv hz)).const_smul (2 * r))

variable [CompactSpace Y] [T2Space Y]

section Explicit

variable (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)

include hdir hn hv hv1 hb in
/-- The Laplacian of the excess, with a constant `K` larger than those of the Laplacians of the
curvature and of the two parts of the spinor. -/
theorem le_metricLaplacian_curvatureExcess {K K₁ r : ℝ} (hB : HasCoefficientBound he v b K₁)
    (hK₁ : 24 * K₁ + 4 * K₁ ^ 2 ≤ K) (hr : 2 + 16 * K + 8 * K ^ 2 + K ^ 4 ≤ r)
    {z : ℝ → MonopoleFloer.Field Y} {t : ℝ} {y : Y} (hz : IsPathAt he u v b r z t y)
    (h7 : |metricLaplacian he (fun t y => ‖alphaPath he u v z t y‖ ^ 2) t y -
        (2 * gradientNorm he u (fun t => (z t).1) (alphaPath he u v z) t y ^ 2 +
          r * (‖(z t).2 y‖ ^ 2 - 1) * ‖alphaPath he u v z t y‖ ^ 2)| ≤
      K * ‖alphaPath he u v z t y‖ * (‖(z t).2 y‖ +
        gradientNorm he u (fun t => (z t).1) (betaPath he u v z) t y))
    (h8 : |metricLaplacian he (fun t y => ‖betaPath he u v z t y‖ ^ 2) t y -
        (2 * gradientNorm he u (fun t => (z t).1) (betaPath he u v z) t y ^ 2 +
          r * (‖(z t).2 y‖ ^ 2 + 1) * ‖betaPath he u v z t y‖ ^ 2)| ≤
      K * ‖betaPath he u v z t y‖ * (‖(z t).2 y‖ +
        gradientNorm he u (fun t => (z t).1) (alphaPath he u v z) t y +
        gradientNorm he u (fun t => (z t).1) (betaPath he u v z) t y))
    (hφ2 : ‖(z t).2 y‖ ^ 2 ≤ 2) :
    r * ‖alphaPath he u v z t y‖ ^ 2 * curvatureExcess he u v r z t y -
        (2 + 16 * K + 8 * K ^ 2 + K ^ 4) * (|curvatureExcess he u v r z t y| + r) ≤
      metricLaplacian he (curvatureExcess he u v r z) t y := by
  have hK0 := hB.nonneg
  have hK : 0 ≤ K := le_trans (by positivity) hK₁
  have hK' : 0 ≤ 16 * K + 8 * K ^ 2 := by positivity
  have hK4 : 0 ≤ K ^ 4 := by positivity
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  set q := √r
  have hq2 : q ^ 2 = r := Real.sq_sqrt hr0.le
  have hq : 1 ≤ q := Real.one_le_sqrt.2 hr1
  have hKq : K ^ 2 ≤ q := by
    refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
    have : (K ^ 2) ^ 2 = K ^ 4 := by ring
    linarith
  have hz' := hz.smooth
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz'.1
  have hα := isSmoothFunctionFamily_norm_sq
    (isSmoothFunctionFamily_alphaPath (he := he) hdir hv hz')
  have hβ := isSmoothFunctionFamily_norm_sq
    (isSmoothFunctionFamily_betaPath (he := he) hdir hv hz')
  set X : ℝ → Y → ℍ[ℝ] := fun t y => imQ (antiSelfDual he u (fun t => (z t).1) t y)
  have hX : IsSmoothFunctionFamily X :=
    (isSmoothFunctionFamily_antiSelfDual hdir ha).clm_comp imQCLM
  have hN := isSmoothFunctionFamily_smoothNorm hX
  have hw : curvatureExcess he u v r z = fun t y => smoothNorm X t y +
      (r + q) * ‖alphaPath he u v z t y‖ ^ 2 + 2 * r * ‖betaPath he u v z t y‖ ^ 2 - (r + q) := by
    funext t y
    rw [curvatureExcess]
    ring
  have f1 : IsSmoothFunctionFamily fun t y => (r + q) * ‖alphaPath he u v z t y‖ ^ 2 :=
    hα.const_smul (r + q)
  have f2 : IsSmoothFunctionFamily fun t y => 2 * r * ‖betaPath he u v z t y‖ ^ 2 :=
    hβ.const_smul (2 * r)
  have f3 : IsSmoothFunctionFamily fun (_ : ℝ) (_ : Y) => r + q := contMDiff_const
  have h5 : metricLaplacian he (curvatureExcess he u v r z) t y =
      metricLaplacian he (smoothNorm X) t y +
        (r + q) * metricLaplacian he (fun t y => ‖alphaPath he u v z t y‖ ^ 2) t y +
          2 * r * metricLaplacian he (fun t y => ‖betaPath he u v z t y‖ ^ 2) t y := by
    rw [hw, metricLaplacian_sub he ((hN.add f1).add f2) f3, metricLaplacian_add he (hN.add f1) f2,
      metricLaplacian_add he hN f1, metricLaplacian_const_mul he hα,
      metricLaplacian_const_mul he hβ, metricLaplacian_const, sub_zero]
  have h6 := le_metricLaplacian_antiSelfDual hdir hn hv hb hB hr1 hz
  have h9 := gradientNorm_sq_le_add (he := he) (u := u) hdir hn hv hv1 hK0 hB.unitDeriv_le hz' t y
  have h10 := norm_sq_spinor_eq (he := he) (u := u) (z := z) hn hv1 t y
  have hA := gradientNorm_nonneg (he := he) (u := u) (a := fun t => (z t).1)
    (f := alphaPath he u v z) t y
  have hB := gradientNorm_nonneg (he := he) (u := u) (a := fun t => (z t).1)
    (f := betaPath he u v z) t y
  have hw' := congrFun (congrFun hw t) y
  rw [h5]
  set N := smoothNorm X t y
  set P := ‖(z t).2 y‖
  set m := ‖alphaPath he u v z t y‖
  set s := ‖betaPath he u v z t y‖
  set A := gradientNorm he u (fun t => (z t).1) (alphaPath he u v z) t y
  set B := gradientNorm he u (fun t => (z t).1) (betaPath he u v z) t y
  set G := gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y
  set L₀ := metricLaplacian he (smoothNorm X) t y
  set L₁ := metricLaplacian he (fun t y => ‖alphaPath he u v z t y‖ ^ 2) t y
  set L₂ := metricLaplacian he (fun t y => ‖betaPath he u v z t y‖ ^ 2) t y
  set w := curvatureExcess he u v r z t y
  have hm : 0 ≤ m := norm_nonneg _
  have hs : 0 ≤ s := norm_nonneg _
  have hP : 0 ≤ P := norm_nonneg _
  have hN0 : 0 < N := smoothNorm_pos _ _ _
  have k1 : 24 * K₁ ≤ K := le_trans (le_add_of_nonneg_right (by positivity)) hK₁
  have k3 : 4 * K₁ + 4 * K₁ ^ 2 ≤ K := by linarith
  have hG : G ^ 2 ≤ A ^ 2 + B ^ 2 + K * (A * s + m * B + m * s) := h9.trans (by gcongr)
  have h11 := le_laplacian_of_mul (L := L₀) hK hr0.le hN0 (smoothNorm_sq X t y) (sq_nonneg P) hφ2
    (sq_nonneg G) ((sub_le_sub_left (by gcongr) _).trans h6)
  have h12 := le_of_excess_bounds (L₀ := L₀) (L₁ := L₁) (L₂ := L₂) hK hq hKq hN0 hP hm hB h10 hφ2 hG
    (by rwa [hq2]) (by rwa [hq2]) (by rwa [hq2])
  rw [hq2] at h12
  have h13 : N - (r + q) * (1 - m ^ 2) + 2 * r * s ^ 2 = w := by
    rw [hw']
    ring
  rw [h13] at h12
  have h14 : K * w ≤ K * |w| := mul_le_mul_of_nonneg_left (le_abs_self w) hK
  have h15 : 0 ≤ (2 + 15 * K + 8 * K ^ 2 + K ^ 4) * |w| := by positivity
  have h16 : 0 ≤ (K + K ^ 4) * r := by positivity
  linarith

end Explicit

section Family

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : Set W}
  {e : W → Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : ∀ w, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e w) univ}
  {u : W → (x : Y) → TangentSpace (𝓡 3) x} {v b : W → Y → Fin 3 → ℝ}

/-- **The Laplacian of the excess**, for a compact family. -/
theorem exists_le_metricLaplacian_curvatureExcess_family (hE : IsFrameFamily e)
    (hdir : ∀ w, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction (he w) (u w)))
    (hn : ∀ w y, direction (he w) (u w) y ⬝ᵥ direction (he w) (u w) y = 1) (hM : IsCompact M)
    (hv : IsSmoothFunctionFamily v) (hv1 : ∀ w y, v w y ⬝ᵥ v w y = 1)
    (hb : IsSmoothFunctionFamily b) : ∃ C, 0 < C ∧ ∀ w ∈ M, ∀ r, C ≤ r → ∀ z t y,
      IsPathAt (he w) (u w) (v w) (b w) r z t y → ‖(z t).2 y‖ ^ 2 ≤ 2 →
      r * ‖alphaPath (he w) (u w) (v w) z t y‖ ^ 2 * curvatureExcess (he w) (u w) (v w) r z t y -
        C * (|curvatureExcess (he w) (u w) (v w) r z t y| + r) ≤
      metricLaplacian (he w) (curvatureExcess (he w) (u w) (v w) r z) t y := by
  obtain ⟨K₁, h₁⟩ := exists_hasCoefficientBound (he := he) hE hM hv hb
  obtain ⟨K₂, hK₂, h₂⟩ :=
    exists_abs_metricLaplacian_sub_le_family (he := he) hE hdir hn hM hv hv1 hb
  set K := 24 * |K₁| + 4 * |K₁| ^ 2 + K₂
  have hK : 0 ≤ K := by positivity
  refine ⟨2 + 16 * K + 8 * K ^ 2 + K ^ 4, by positivity, fun w hw r hr z t y hz hφ => ?_⟩
  have h3 : K₂ ≤ K := le_add_of_nonneg_left (by positivity)
  have hA := gradientNorm_nonneg (he := he w) (u := u w) (a := fun t => (z t).1)
    (f := alphaPath (he w) (u w) (v w) z) t y
  have hB := gradientNorm_nonneg (he := he w) (u := u w) (a := fun t => (z t).1)
    (f := betaPath (he w) (u w) (v w) z) t y
  obtain ⟨h4, h5⟩ := h₂ w hw r z t y hz
  refine le_metricLaplacian_curvatureExcess (hdir w) (hn w) (hv.contMDiff w) (hv1 w)
    (hb.contMDiff w) (h₁ w hw) ?_ hr hz (h4.trans (by gcongr)) (h5.trans (by gcongr)) hφ
  simp only [K]
  rw [abs_of_nonneg (h₁ w hw).nonneg]
  linarith

end Family

include hdir hn hv hv1 in
/-- **The Laplacian of the excess.** -/
theorem exists_le_metricLaplacian_curvatureExcess (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) :
    ∃ C, 0 < C ∧ ∀ r, C ≤ r → ∀ z t y, IsPathAt he u v b r z t y → ‖(z t).2 y‖ ^ 2 ≤ 2 →
      r * ‖alphaPath he u v z t y‖ ^ 2 * curvatureExcess he u v r z t y -
        C * (|curvatureExcess he u v r z t y| + r) ≤
      metricLaplacian he (curvatureExcess he u v r z) t y := by
  obtain ⟨C, hC, h⟩ := exists_le_metricLaplacian_curvatureExcess_family (W := ℝ)
    (he := fun _ => he) (u := fun _ => u) (isFrameFamily_const he) (fun _ => hdir) (fun _ => hn)
    isCompact_singleton (isSmoothFunctionFamily_const hv) (fun _ => hv1)
    (isSmoothFunctionFamily_const hb)
  exact ⟨C, hC, h 0 rfl⟩

end SeibergWitten.LargeField
