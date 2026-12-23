/-
Norms in mean square on a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveSum
import Canon.Lemmas.SeibergWitten.VortexSurface.Norms
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Norms on a curve

The norm in mean square on the zeros of a normal section is a seminorm on the continuous functions
with compact support.

## Main results

* `SeibergWitten.VortexSurface.curveIntegral_norm_smul_sq`: the norm of a multiple.
* `SeibergWitten.VortexSurface.sqrt_curveIntegral_le_sum`: the norm of a sum.
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {d : ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)
  (hd : IsRetraction e σ d foot R) (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h : ℍ[ℝ],
    ‖h‖ ≤ C * (‖R t y h‖ + ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖))
  {Z : Set (ℝ × Y)} (hZ : IsClosed Z) (hZΩ : Z ⊆ Ω) {W : Type*} [NormedAddCommGroup W]

include hn hn1 hv hvl hv1 hσ hd hc hZ hZΩ

/-- The mean square on the curve is a limit of means over normal discs. -/
private theorem tendsto_norm_sq {f : ℝ → Y → W} (hf : IsCompactPath f)
    (hfZ : ∀ t y, σ t y = 0 → f t y ≠ 0 → (t, y) ∈ Z) :
    0 ≤ curveIntegral e σ foot (fun t y => ‖f t y‖ ^ 2) ∧
      Tendsto (fun r : ℝ => (Real.pi * r ^ 2)⁻¹ *
        ∫ p in {p : ℝ × Y | ‖σ p.1 p.2‖ < r}, ‖f (foot p).1 (foot p).2‖ ^ 2
          ∂(volume.prod (frameVolume e))) (𝓝[>] 0)
        (𝓝 (curveIntegral e σ foot fun t y => ‖f t y‖ ^ 2)) ∧
      ∀ r ≤ d / 3, IntegrableOn (fun p : ℝ × Y => ‖f (foot p).1 (foot p).2‖ ^ 2)
        {p : ℝ × Y | ‖σ p.1 p.2‖ < r} (volume.prod (frameVolume e)) := by
  obtain ⟨C, r₀, -, h⟩ := exists_tendsto_curveIntegral hn hn1 hv hvl hv1 hσ hd hc
  have h1 : HasCompactSupport fun p : ℝ × Y => ‖f p.1 p.2‖ ^ 2 :=
    hf.2.mono fun p hp hp' => hp (by simp [hp'])
  have h2 : closure ({p : ℝ × Y | σ p.1 p.2 = 0} ∩
      Function.support fun p : ℝ × Y => ‖f p.1 p.2‖ ^ 2) ⊆ Ω :=
    (closure_minimal (fun p hp => hfZ _ _ hp.1 fun h => hp.2 (by simp [h])) hZ).trans hZΩ
  obtain ⟨h3, h4, -⟩ := h (fun t y => ‖f t y‖ ^ 2) (hf.1.norm.pow 2) h1 (fun t y => sq_nonneg _) h2
  exact ⟨h3, h4, fun r hr => integrableOn_foot hn hn1 hv hv1 hσ hd hc (f := fun t y => ‖f t y‖ ^ 2)
    (hf.1.norm.pow 2) h1 (fun t y => sq_nonneg _) h2 hr⟩

/-- The mean square on the curve is not negative. -/
theorem IsCompactPath.curveIntegral_norm_sq_nonneg {f : ℝ → Y → W} (hf : IsCompactPath f)
    (hfZ : ∀ t y, σ t y = 0 → f t y ≠ 0 → (t, y) ∈ Z) :
    0 ≤ curveIntegral e σ foot fun t y => ‖f t y‖ ^ 2 :=
  (tendsto_norm_sq hn hn1 hv hvl hv1 hσ hd hc hZ hZΩ hf hfZ).1

/-- **The norm of a multiple** on the curve. -/
theorem curveIntegral_norm_smul_sq [NormedSpace ℝ W] {f : ℝ → Y → W} (hf : IsCompactPath f)
    (hfZ : ∀ t y, σ t y = 0 → f t y ≠ 0 → (t, y) ∈ Z) (c : ℝ) :
    curveIntegral e σ foot (fun t y => ‖c • f t y‖ ^ 2) =
      c ^ 2 * curveIntegral e σ foot fun t y => ‖f t y‖ ^ 2 := by
  obtain ⟨-, h, -⟩ := tendsto_norm_sq hn hn1 hv hvl hv1 hσ hd hc hZ hZΩ hf hfZ
  refine ((h.const_mul (c ^ 2)).congr fun r => ?_).limUnder_eq
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, integral_const_mul]
  exact mul_left_comm _ _ _

/-- **The triangle inequality** for the norm in mean square on the curve. -/
theorem sqrt_curveIntegral_le_sum {W' ι : Type*} [NormedAddCommGroup W'] [Fintype ι]
    {f : ι → ℝ → Y → W} {g : ℝ → Y → W'} (hf : ∀ j, IsCompactPath (f j)) (hg : IsCompactPath g)
    (hfZ : ∀ j t y, σ t y = 0 → f j t y ≠ 0 → (t, y) ∈ Z)
    (h : ∀ t y, σ t y = 0 → ‖g t y‖ ≤ ∑ j, ‖f j t y‖) :
    √(curveIntegral e σ foot fun t y => ‖g t y‖ ^ 2) ≤
      ∑ j, √(curveIntegral e σ foot fun t y => ‖f j t y‖ ^ 2) := by
  have h1 (j : ι) := tendsto_norm_sq hn hn1 hv hvl hv1 hσ hd hc hZ hZΩ (hf j) (hfZ j)
  obtain ⟨-, h2, h3⟩ := tendsto_norm_sq hn hn1 hv hvl hv1 hσ hd hc hZ hZΩ hg fun t y h0 h1 => by
    by_contra h2
    refine h1 (norm_le_zero_iff.1 ((h t y h0).trans_eq (Finset.sum_eq_zero fun j _ => ?_)))
    by_contra h3
    exact h2 (hfZ j t y h0 (norm_ne_zero_iff.1 h3))
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set N : ι → ℝ := fun j => √(curveIntegral e σ foot fun t y => ‖f j t y‖ ^ 2)
  set ε : ℝ := δ / (Fintype.card ι + 1) with hε
  have hN (j : ι) : 0 < N j + ε := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (by positivity)
  set A : ℝ := ∑ j, (N j + ε) with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun j _ => (hN j).le
  have h4 : A ≤ ∑ j, N j + δ := by
    rw [hA, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hε,
      mul_div_assoc', add_le_add_iff_left, div_le_iff₀ (by positivity)]
    nlinarith
  have h5 (t : ℝ) (y : Y) (h0 : σ t y = 0) :
      ‖g t y‖ ^ 2 ≤ ∑ j, A / (N j + ε) * ‖f j t y‖ ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (h t y h0) 2).trans
      ((Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ => (hN j).le)
        (g := fun j => ‖f j t y‖ ^ 2 / (N j + ε)) (fun j _ => div_nonneg (sq_nonneg _) (hN j).le)
          fun j _ => (mul_div_cancel₀ _ (hN j).ne').ge).trans_eq ?_)
    rw [← hA, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h6 : curveIntegral e σ foot (fun t y => ‖g t y‖ ^ 2) ≤
      ∑ j, A / (N j + ε) * curveIntegral e σ foot fun t y => ‖f j t y‖ ^ 2 := by
    refine le_of_tendsto_of_tendsto h2
      (tendsto_finsetSum _ fun j _ => (h1 j).2.1.const_mul (A / (N j + ε))) ?_
    have hd0 := hd.pos
    filter_upwards [Ioo_mem_nhdsGT (show 0 < d / 3 by positivity)] with r hr
    have h7 (j : ι) (_ : j ∈ Finset.univ) := ((h1 j).2.2 r hr.2.le).const_mul (A / (N j + ε))
    refine (mul_le_mul_of_nonneg_left (setIntegral_mono_on (h3 r hr.2.le)
      (integrable_finsetSum _ h7)
      (measurableSet_lt hσ.contMDiff.continuous.norm.measurable measurable_const)
      fun p (hp : ‖σ p.1 p.2‖ < r) => h5 _ _ (hd.eq_zero p
          (hp.trans_le (hr.2.le.trans (div_le_self hd0.le (by norm_num))))))
        (by positivity)).trans_eq ?_
    rw [integral_finsetSum _ h7, Finset.mul_sum]
    simp only [integral_const_mul, mul_left_comm]
  refine (Real.sqrt_le_left hA0 |>.2 (h6.trans ?_)).trans h4
  rw [sq]
  nth_rw 2 [hA]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (hN j), mul_assoc, ← sq]
  refine mul_le_mul_of_nonneg_left ?_ hA0
  rw [← Real.sq_sqrt (h1 j).1]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_right (by positivity)) 2

/-- The triangle inequality for two functions on the curve. -/
theorem sqrt_curveIntegral_le_add {W' : Type*} [NormedAddCommGroup W'] {f g : ℝ → Y → W}
    {h : ℝ → Y → W'} (hf : IsCompactPath f) (hg : IsCompactPath g) (hh : IsCompactPath h)
    (hfZ : ∀ t y, σ t y = 0 → f t y ≠ 0 → (t, y) ∈ Z)
    (hgZ : ∀ t y, σ t y = 0 → g t y ≠ 0 → (t, y) ∈ Z)
    (hle : ∀ t y, σ t y = 0 → ‖h t y‖ ≤ ‖f t y‖ + ‖g t y‖) :
    √(curveIntegral e σ foot fun t y => ‖h t y‖ ^ 2) ≤
      √(curveIntegral e σ foot fun t y => ‖f t y‖ ^ 2) +
        √(curveIntegral e σ foot fun t y => ‖g t y‖ ^ 2) := by
  simpa using sqrt_curveIntegral_le_sum hn hn1 hv hvl hv1 hσ hd hc hZ hZΩ (f := ![f, g])
    (Fin.forall_fin_two.2 ⟨hf, hg⟩) hh (Fin.forall_fin_two.2 ⟨hfZ, hgZ⟩) (by simpa using hle)

end SeibergWitten.VortexSurface
