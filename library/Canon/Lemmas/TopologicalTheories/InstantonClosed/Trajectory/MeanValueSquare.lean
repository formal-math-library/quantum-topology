/-
Square distances to the points of a closed manifold, uniform in the point and in a family of frames.
-/
import Canon.InstantonFloer.Closed.Connection
import Canon.Lemmas.Manifold.FrameVolumeFinite
import Canon.Lemmas.Manifold.Divergence.ChartDensity
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Canon.Lemmas.SeibergWitten.Compactness.FrameFamily
import Canon.Lemmas.InstantonFloer.Closed.GaugeCalculus
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.FrameFamily
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.ParameterFamily

/-!
# Approximate square distances

On a closed three-manifold with a smooth family of frames `f σ` of a parameter `σ` and a time
every parameter, time `τ` and point `x₀` have a smooth function `D` which is, near `(τ, x₀)`, the
square distance for the frame `f σ τ` up to third order in `q = (t - τ)² + D`: the square of its
gradient for `f σ t` is `4 D` up to `q^(3/2)`, its Laplacian is `6` up to `q^(1/2)`, and the
volume of `{D ≤ δ²}` lies between two multiples of `δ³`, with constants independent of `x₀`, and
of `σ` and `τ` in compact intervals.  In a chart `D` is the square norm of the coordinates which
are orthonormal at `(σ, τ, x₀)`, a cut-off keeping it large elsewhere.

## Main results

* `FarTopology.InstantonClosed.exists_isSquareDistance`: uniform approximate square distances.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set MeasureTheory Filter Metric Module

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- Gradient and Laplacian of the square norm near the origin of orthonormal coordinates. -/
theorem square_estimates {L n : ℝ} (hL : 0 ≤ L) (y : EuclideanSpace ℝ (Fin 3))
    (h k : Fin 3 → EuclideanSpace ℝ (Fin 3)) (hy : ‖y‖ ≤ n) (hn1 : n ≤ 1)
    (hh : ∀ i, ‖h i - EuclideanSpace.single i 1‖ ≤ L * n) (hk : ∀ i, ‖k i‖ ≤ L) :
    |∑ i, (2 * ⟪y, h i⟫) ^ 2 - 4 * ‖y‖ ^ 2| ≤ 12 * L * (2 + L) * (n ^ 2 * n) ∧
      |∑ i, 2 * (‖h i‖ ^ 2 + ⟪y, k i⟫) - 6| ≤ (6 * L * (2 + L) + 6 * L) * n := by
  have hn : 0 ≤ n := (norm_nonneg y).trans hy
  have hd : ∀ i, |⟪y, h i⟫ - y i| ≤ L * n ^ 2 := fun i => by
    have h1 : ⟪y, h i⟫ - y i = ⟪y, h i - EuclideanSpace.single i 1⟫ := by
      simp [inner_sub_right, EuclideanSpace.inner_single_right]
    rw [h1]
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖y‖ * ‖h i - EuclideanSpace.single i 1‖ ≤ n * (L * n) :=
          mul_le_mul hy (hh i) (norm_nonneg _) hn
      _ = L * n ^ 2 := by ring
  have hyi : ∀ i, |y i| ≤ n := fun i => by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le y i).trans hy
  constructor
  · rw [EuclideanSpace.real_norm_sq_eq y, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)).trans_eq
      (b := ∑ _i : Fin 3, 4 * L * (2 + L) * (n ^ 2 * n))
      (by simp; ring)
    rw [show (2 * ⟪y, h i⟫) ^ 2 - 4 * y i ^ 2 =
      4 * ((⟪y, h i⟫ - y i) * (⟪y, h i⟫ - y i + 2 * y i)) by ring, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h2 : |⟪y, h i⟫ - y i + 2 * y i| ≤ L * n ^ 2 + 2 * n := by
      refine (abs_add_le _ _).trans (add_le_add (hd i) ?_)
      rw [abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left (hyi i) zero_le_two
    have h3 : L * n ^ 2 + 2 * n ≤ (2 + L) * n := by
      nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn1 hn) hL]
    calc 4 * (|⟪y, h i⟫ - y i| * |⟪y, h i⟫ - y i + 2 * y i|)
        ≤ 4 * (L * n ^ 2 * ((2 + L) * n)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hd i) (h2.trans h3) (abs_nonneg _)
            (by positivity)) zero_le_four
      _ = 4 * L * (2 + L) * (n ^ 2 * n) := by ring
  · rw [show (6 : ℝ) = ∑ _i : Fin 3, (2 : ℝ) by simp; norm_num, ← Finset.sum_sub_distrib]
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)).trans_eq
      (b := ∑ _i : Fin 3, 2 * ((L * (2 + L) + L) * n)) (by simp; ring)
    rw [show 2 * (‖h i‖ ^ 2 + ⟪y, k i⟫) - 2 = 2 * ((‖h i‖ - 1) * (‖h i‖ + 1) + ⟪y, k i⟫) by ring,
      abs_mul, abs_two]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) zero_le_two
    have h1 : |‖h i‖ - 1| ≤ L * n := by
      simpa using (abs_norm_sub_norm_le (h i) (EuclideanSpace.single i (1 : ℝ))).trans (hh i)
    have h2 : |‖h i‖ + 1| ≤ 2 + L := by
      rw [abs_of_nonneg (by positivity)]
      have := (abs_le.1 h1).2
      nlinarith
    rw [abs_mul]
    calc |‖h i‖ - 1| * |‖h i‖ + 1| + |⟪y, k i⟫|
        ≤ L * n * (2 + L) + n * L := add_le_add (mul_le_mul h1 h2 (abs_nonneg _) (by positivity))
          ((abs_real_inner_le_norm _ _).trans (mul_le_mul hy (hk i) (norm_nonneg _) hn))
      _ = (L * (2 + L) + L) * n := by ring

/-- The derivatives of a square norm with a defect that vanishes to first order. -/
theorem frameDeriv_square {y : M → EuclideanSpace ℝ (Fin 3)} {w : M → ℝ}
    (hy : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ y)
    (hw : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ w) (i : Fin 3) {x : M} (h0 : w x = 0)
    (h1 : frameDeriv e.toFun i w x = 0) :
    frameDeriv e.toFun i (fun z => ⟪y z, y z⟫ + w z * w z) x =
        2 * ⟪y x, frameDeriv e.toFun i y x⟫ ∧
      frameDeriv e.toFun i (frameDeriv e.toFun i fun z => ⟪y z, y z⟫ + w z * w z) x =
        2 * (‖frameDeriv e.toFun i y x‖ ^ 2
          + ⟪y x, frameDeriv e.toFun i (frameDeriv e.toFun i y) x⟫) := by
  have hd : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hy' := contMDiff_frameDeriv (e.contMDiff_toFun i) hy
  have hw' := contMDiff_frameDeriv (e.contMDiff_toFun i) hw
  have hi : ∀ {f g : M → EuclideanSpace ℝ (Fin 3)},
      ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ f →
      ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ g →
      ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (fun z => ⟪f z, g z⟫) ∧
      ∀ z, frameDeriv e.toFun i (fun z => ⟪f z, g z⟫) z =
        ⟪frameDeriv e.toFun i f z, g z⟫ + ⟪f z, frameDeriv e.toFun i g z⟫ := fun hf hg =>
    ⟨contMDiff_bilin (innerSL ℝ) hf hg, fun z => frameDeriv_fun_bilin e.toFun i (innerSL ℝ)
      (hf.mdifferentiableAt hd) (hg.mdifferentiableAt hd)⟩
  have hm : ∀ {f g : M → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f → ContMDiff (𝓡 3) 𝓘(ℝ) ∞ g →
      ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (fun z => f z * g z) ∧
      ∀ z, frameDeriv e.toFun i (fun z => f z * g z) z =
        frameDeriv e.toFun i f z * g z + f z * frameDeriv e.toFun i g z := fun hf hg =>
    ⟨contMDiff_bilin (ContinuousLinearMap.mul ℝ ℝ) hf hg, fun z => frameDeriv_fun_bilin e.toFun i
      (ContinuousLinearMap.mul ℝ ℝ) (hf.mdifferentiableAt hd) (hg.mdifferentiableAt hd)⟩
  obtain ⟨hyy, hyy'⟩ := hi hy hy
  obtain ⟨hww, hww'⟩ := hm hw hw
  have hfirst : frameDeriv e.toFun i (fun z => ⟪y z, y z⟫ + w z * w z) = fun z =>
      (⟪frameDeriv e.toFun i y z, y z⟫ + ⟪y z, frameDeriv e.toFun i y z⟫) +
        (frameDeriv e.toFun i w z * w z + w z * frameDeriv e.toFun i w z) := funext fun z => by
    rw [frameDeriv_fun_add e.toFun i (hyy.mdifferentiableAt hd) (hww.mdifferentiableAt hd),
      hyy', hww']
  refine ⟨?_, ?_⟩
  · rw [hfirst]
    simp [h0, real_inner_comm (y x)]
    ring
  obtain ⟨a1, a1'⟩ := hi hy' hy
  obtain ⟨a2, a2'⟩ := hi hy hy'
  obtain ⟨b1, b1'⟩ := hm hw' hw
  obtain ⟨b2, b2'⟩ := hm hw hw'
  have c1 : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun z =>
      ⟪frameDeriv e.toFun i y z, y z⟫ + ⟪y z, frameDeriv e.toFun i y z⟫ := a1.add a2
  have c2 : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun z =>
      frameDeriv e.toFun i w z * w z + w z * frameDeriv e.toFun i w z := b1.add b2
  rw [hfirst, frameDeriv_fun_add e.toFun i (c1.mdifferentiableAt hd) (c2.mdifferentiableAt hd),
    frameDeriv_fun_add e.toFun i (a1.mdifferentiableAt hd) (a2.mdifferentiableAt hd),
    frameDeriv_fun_add e.toFun i (b1.mdifferentiableAt hd) (b2.mdifferentiableAt hd),
    a1', a2', b1', b2', h0, h1, real_inner_self_eq_norm_sq, real_inner_comm (y x)]
  ring

/-- Gradient and Laplacian of a square norm of affine coordinates `P (Z - z₀)` with a defect `w`
which vanishes to first order, from the first and second derivatives of `Z`. -/
theorem quadratic_estimates (P : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (z₀ : EuclideanSpace ℝ (Fin 3)) {Z : M → EuclideanSpace ℝ (Fin 3)}
    (hZ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ Z) {w : M → ℝ}
    (hw : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ w) {L n : ℝ} {x : M} (hL : 0 ≤ L) (hw0 : w x = 0)
    (hw1 : ∀ i, frameDeriv e.toFun i w x = 0) (hyn : ‖P (Z x - z₀)‖ ≤ n) (hn1 : n ≤ 1)
    (hh : ∀ i, ‖P (frameDeriv e.toFun i Z x) - EuclideanSpace.single i 1‖ ≤ L * n)
    (hk : ∀ i, ‖P (frameDeriv e.toFun i (frameDeriv e.toFun i Z) x +
      frameDivergence e.isFrame i x • frameDeriv e.toFun i Z x)‖ ≤ L) :
    |∑ i, frameDeriv e.toFun i (fun z => ⟪P (Z z - z₀), P (Z z - z₀)⟫ + w z * w z) x ^ 2 -
        4 * ‖P (Z x - z₀)‖ ^ 2| ≤ 12 * L * (2 + L) * (n ^ 2 * n) ∧
      |frameLaplacian e (fun z => ⟪P (Z z - z₀), P (Z z - z₀)⟫ + w z * w z) x - 6| ≤
        (6 * L * (2 + L) + 6 * L) * n := by
  have hd : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set y : M → EuclideanSpace ℝ (Fin 3) := fun z => P (Z z - z₀)
  have hy : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ y :=
    P.contMDiff.comp (hZ.sub contMDiff_const)
  have hVi : ∀ i, frameDeriv e.toFun i y = fun z => P (frameDeriv e.toFun i Z z) := fun i =>
    funext fun z => by
      have hsub : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun z => Z z - z₀) z :=
        (hZ.sub contMDiff_const).mdifferentiableAt hd
      refine (frameDeriv_clm_apply e.toFun i P hsub).trans (congrArg P ?_)
      simpa [sub_eq_add_neg, frameDeriv_fun_const] using
        frameDeriv_fun_add e.toFun i (hZ.mdifferentiableAt (x := z) hd)
          (g := fun _ => -z₀) (contMDiff_const.mdifferentiableAt hd)
  have hWi : ∀ i, frameDeriv e.toFun i (frameDeriv e.toFun i y) x +
      frameDivergence e.isFrame i x • frameDeriv e.toFun i y x =
        P (frameDeriv e.toFun i (frameDeriv e.toFun i Z) x +
          frameDivergence e.isFrame i x • frameDeriv e.toFun i Z x) := fun i => by
    rw [hVi, frameDeriv_clm_apply e.toFun i P
      ((contMDiff_frameDeriv (e.contMDiff_toFun i) hZ).mdifferentiableAt hd)]
    simp
  obtain ⟨e1, e2⟩ := square_estimates hL (y x) (fun i => P (frameDeriv e.toFun i Z x))
    (fun i => P (frameDeriv e.toFun i (frameDeriv e.toFun i Z) x +
      frameDivergence e.isFrame i x • frameDeriv e.toFun i Z x)) hyn hn1 hh hk
  have hD1 : ∀ i, frameDeriv e.toFun i (fun z => ⟪y z, y z⟫ + w z * w z) x =
      2 * ⟪y x, P (frameDeriv e.toFun i Z x)⟫ := fun i => by
    rw [(frameDeriv_square e hy hw i hw0 (hw1 i)).1, hVi]
  have hsum : frameLaplacian e (fun z => ⟪y z, y z⟫ + w z * w z) x =
      ∑ i, 2 * (‖P (frameDeriv e.toFun i Z x)‖ ^ 2 + ⟪y x,
        P (frameDeriv e.toFun i (frameDeriv e.toFun i Z) x +
          frameDivergence e.isFrame i x • frameDeriv e.toFun i Z x)⟫) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hD1, ← hWi, (frameDeriv_square e hy hw i hw0 (hw1 i)).2, hVi]
    simp [inner_add_right, inner_smul_right]
    ring
  show |∑ i, frameDeriv e.toFun i (fun z => ⟪y z, y z⟫ + w z * w z) x ^ 2 - _| ≤ _ ∧
    |frameLaplacian e (fun z => ⟪y z, y z⟫ + w z * w z) x - 6| ≤ _
  simp only [hD1, hsum]
  exact ⟨e1, e2⟩

variable [MeasurableSpace M] [BorelSpace M]

/-- `D` is, near `(τ, x₀)`, a square distance for the frames `f` with the constants `C`, `r`
and `c`. -/
structure IsSquareDistance (f : ℝ → OrientedFrame o) (C r c τ : ℝ) (x₀ : M) (D : M → ℝ) :
    Prop where
  /-- It is smooth. -/
  smooth : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ D
  /-- It is not negative. -/
  nonneg : ∀ x, 0 ≤ D x
  /-- It vanishes at its point alone. -/
  eq_zero_iff : ∀ x, D x = 0 ↔ x = x₀
  /-- Where it is small its gradient has square `4 D` up to third order. -/
  gradient : ∀ t x, (t - τ) ^ 2 + D x < r ^ 2 →
    |∑ i, frameDeriv (f t).toFun i D x ^ 2 - 4 * D x| ≤
      C * (((t - τ) ^ 2 + D x) * √((t - τ) ^ 2 + D x))
  /-- Where it is small its Laplacian is `6` up to first order. -/
  laplace : ∀ t x, (t - τ) ^ 2 + D x < r ^ 2 →
    |frameLaplacian (f t) D x - 6| ≤ C * √((t - τ) ^ 2 + D x)
  /-- Its small sublevels have at least the volume of balls. -/
  volume_ge : ∀ t, |t - τ| ≤ r → ∀ δ, 0 < δ → δ ≤ r →
    ENNReal.ofReal (c * δ ^ 3) ≤ frameVolume (f t).toFun {x | D x ≤ δ ^ 2}
  /-- Its small sublevels have at most the volume of balls. -/
  volume_le : ∀ t, |t - τ| ≤ r → ∀ δ, 0 < δ → δ ≤ r →
    frameVolume (f t).toFun {x | D x < δ ^ 2} ≤ ENNReal.ofReal (C * δ ^ 3)

/-- The constants may be worsened. -/
theorem IsSquareDistance.mono {f : ℝ → OrientedFrame o} {C r c C' r' c' τ : ℝ} {x₀ : M}
    {D : M → ℝ} (h : IsSquareDistance f C r c τ x₀ D) (hC : C ≤ C') (hr0 : 0 ≤ r') (hr : r' ≤ r)
    (hc : c' ≤ c) : IsSquareDistance f C' r' c' τ x₀ D :=
  ⟨h.smooth, h.nonneg, h.eq_zero_iff,
    fun t x hx => (h.gradient t x (hx.trans_le (pow_le_pow_left₀ hr0 hr 2))).trans
      (mul_le_mul_of_nonneg_right hC (mul_nonneg (add_nonneg (sq_nonneg _) (h.nonneg x))
        (Real.sqrt_nonneg _))),
    fun t x hx => (h.laplace t x (hx.trans_le (pow_le_pow_left₀ hr0 hr 2))).trans
      (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _)),
    fun t ht δ hδ hδr => le_trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hc (pow_nonneg hδ.le 3)))
      (h.volume_ge t (ht.trans hr) δ hδ (hδr.trans hr)),
    fun t ht δ hδ hδr => (h.volume_le t (ht.trans hr) δ hδ (hδr.trans hr)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC (pow_nonneg hδ.le 3)))⟩

variable [T2Space M] [CompactSpace M]

omit [T2Space M] in
/-- **The volumes of compact intervals of parameters and times are comparable.** -/
theorem exists_frameVolume_bounds {f : ℝ → ℝ → OrientedFrame o}
    (hf : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
      fun q : (ℝ × ℝ) × M => frameMatrix e.isFrame (f q.1.1 q.1.2).toFun q.2 a b) (c d a b : ℝ) :
    ∃ l U : ℝ, 0 < l ∧ 0 ≤ U ∧ ∀ σ ∈ Icc c d, ∀ t ∈ Icc a b, ∀ s, MeasurableSet s →
      ENNReal.ofReal l * frameVolume e.toFun s ≤ frameVolume (f σ t).toFun s ∧
        frameVolume (f σ t).toFun s ≤ ENNReal.ofReal U * frameVolume e.toFun s := by
  have hK := ((isCompact_Icc (a := c) (b := d)).prod (isCompact_Icc (a := a) (b := b))).prod
    (isCompact_univ (X := M))
  have hc : Continuous fun q : (ℝ × ℝ) × M =>
      frameRatio e.isFrame (f q.1.1 q.1.2).toFun q.2 := by
    refine Continuous.inv₀ (continuous_abs.comp ?_) fun q =>
      abs_ne_zero.2 (isUnit_det_frameMatrix e.isFrame (f q.1.1 q.1.2).isFrame q.2).ne_zero
    simp only [Matrix.det_fin_three]
    have := fun i j => (hf i j).continuous
    fun_prop
  obtain ⟨l, hl0, hl⟩ := hK.exists_forall_le' (a := (0 : ℝ)) hc.continuousOn
    fun q _ => frameRatio_pos e.isFrame (f q.1.1 q.1.2).isFrame q.2
  obtain ⟨U, hU⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨l, |U|, hl0, abs_nonneg U, fun σ hσ t ht s hs => ?_⟩
  rw [frameVolume_eq_withDensity_frameRatio e.isFrame (f σ t).isFrame, withDensity_apply _ hs,
    ← setLIntegral_const s, ← setLIntegral_const s]
  exact ⟨setLIntegral_mono' hs fun x _ =>
      ENNReal.ofReal_le_ofReal (hl ((σ, t), x) ⟨⟨hσ, ht⟩, trivial⟩),
    setLIntegral_mono' hs fun x _ => ENNReal.ofReal_le_ofReal
      ((le_abs_self _).trans ((hU ((σ, t), x) ⟨⟨hσ, ht⟩, trivial⟩).trans (le_abs_self U)))⟩


omit [T2Space M] [CompactSpace M] in
/-- The volume of the part of a compact set of a chart over a ball is comparable to the cube of
the radius. -/
theorem exists_chart_ball_bounds (p : M) {Q : Set (EuclideanSpace ℝ (Fin 3))} (hQ : IsCompact Q)
    (hQt : Q ⊆ (extChartAt (𝓡 3) p).target) : ∃ m U : ℝ, 0 < m ∧ 0 ≤ U ∧
      ∀ z₀ δ, 0 ≤ δ → ∀ S, MeasurableSet S →
        (closedBall z₀ δ ⊆ Q ∩ (extChartAt (𝓡 3) p).symm ⁻¹' S →
          ENNReal.ofReal (m * δ ^ 3) ≤ frameVolume e.toFun S) ∧
        ((∀ x ∈ S, x ∈ (extChartAt (𝓡 3) p).source ∧
            extChartAt (𝓡 3) p x ∈ Q ∩ closedBall z₀ δ) →
          frameVolume e.toFun S ≤ ENNReal.ofReal (U * δ ^ 3)) := by
  set μ := (finBasis ℝ (EuclideanSpace ℝ (Fin 3))).addHaar
  set φ := extChartAt (𝓡 3) p
  have hg := (contDiffOn_toReal_chartDensity e.isFrame p).continuousOn.mono hQt
  obtain ⟨d, hd0, hdQ⟩ := hQ.exists_forall_le' (a := (0 : ℝ)) hg
    fun z hz => toReal_chartDensity_pos e.isFrame p (hQt hz)
  obtain ⟨U₀, hU₀⟩ := hQ.exists_bound_of_continuousOn hg
  have hb0 : 0 < (μ (ball 0 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
  have hball : ∀ z₀ δ, 0 ≤ δ →
      μ (closedBall z₀ δ) = ENNReal.ofReal ((μ (ball 0 1)).toReal * δ ^ 3) := fun z₀ δ hδ => by
    rw [Measure.addHaar_closedBall μ z₀ hδ, finrank_euclideanSpace_fin, mul_comm _ (δ ^ 3),
      ENNReal.ofReal_mul (pow_nonneg hδ 3), ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  refine ⟨d * (μ (ball 0 1)).toReal, |U₀| * (μ (ball 0 1)).toReal, mul_pos hd0 hb0,
    by positivity, fun z₀ δ hδ S hS => ⟨fun hsub => ?_, fun hsup => ?_⟩⟩
  · calc ENNReal.ofReal (d * (μ (ball 0 1)).toReal * δ ^ 3)
        = ∫⁻ _ in closedBall z₀ δ, ENNReal.ofReal d ∂μ := by
          rw [setLIntegral_const, hball z₀ δ hδ, mul_assoc, ENNReal.ofReal_mul hd0.le]
      _ ≤ ∫⁻ z in closedBall z₀ δ, chartDensity e.toFun p z ∂μ :=
          setLIntegral_mono' measurableSet_closedBall fun z hz =>
            (ENNReal.ofReal_le_iff_le_toReal
              (chartDensity_ne_top e.isFrame p (hQt (hsub hz).1))).2 (hdQ z (hsub hz).1)
      _ ≤ ∫⁻ z in φ.target ∩ φ.symm ⁻¹' S, chartDensity e.toFun p z ∂μ :=
          lintegral_mono_set fun z hz => ⟨hQt (hsub hz).1, (hsub hz).2⟩
      _ = chartVolume e.toFun p S := (chartVolume_apply e.toFun p hS).symm
      _ ≤ _ := Measure.le_iff'.1 (le_iSup (fun x => chartVolume e.toFun x) p) _
  have hzS : ∀ z ∈ φ.target ∩ φ.symm ⁻¹' S, z ∈ Q ∩ closedBall z₀ δ := fun z hz => by
    simpa [φ.right_inv hz.1] using (hsup _ hz.2).2
  rw [frameVolume_apply_of_subset e.toFun p hS (fun x hx => by
    simpa [φ, extChartAt_source] using (hsup x hx).1), chartVolume_apply e.toFun p hS]
  calc ∫⁻ z in φ.target ∩ φ.symm ⁻¹' S, chartDensity e.toFun p z ∂μ
      ≤ ∫⁻ _ in φ.target ∩ φ.symm ⁻¹' S, ENNReal.ofReal |U₀| ∂μ :=
        setLIntegral_mono measurable_const fun z hz => by
          rw [← ENNReal.ofReal_toReal (chartDensity_ne_top e.isFrame p hz.1)]
          exact ENNReal.ofReal_le_ofReal
            ((le_abs_self _).trans ((hU₀ z (hzS z hz).1).trans (le_abs_self U₀)))
    _ ≤ ENNReal.ofReal |U₀| * μ (closedBall z₀ δ) := by
        rw [setLIntegral_const]
        exact mul_le_mul' le_rfl (measure_mono fun z hz => (hzS z hz).2)
    _ = _ := by rw [hball z₀ δ hδ, ← ENNReal.ofReal_mul (abs_nonneg U₀), mul_assoc]

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
/-- **Orthonormal coordinates at every time and point** of a part of a chart: the linear maps
which normalise the chart there are bounded, and with them the derivatives along the frames are
near the standard basis. -/
theorem exists_coordinate_bounds {f : ℝ → ℝ → OrientedFrame o}
    (hf : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
      fun q : (ℝ × ℝ) × M => frameMatrix e.isFrame (f q.1.1 q.1.2).toFun q.2 a b) (c d a b : ℝ)
    (p : M) {Q : Set (EuclideanSpace ℝ (Fin 3))} (hQc : IsCompact Q) (hQv : Convex ℝ Q)
    (hQt : Q ⊆ (extChartAt (𝓡 3) p).target) {Z : M → EuclideanSpace ℝ (Fin 3)}
    (hZ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ Z)
    (hZφ : ∀ z ∈ Q, Z =ᶠ[𝓝 ((extChartAt (𝓡 3) p).symm z)] extChartAt (𝓡 3) p) :
    ∃ α β L : ℝ, 1 ≤ α ∧ 1 ≤ β ∧ 0 ≤ L ∧ ∀ σ ∈ Icc c d, ∀ τ ∈ Icc a b, ∀ z₀ ∈ Q,
      ∃ A₀ P : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
        (∀ v, A₀ (P v) = v) ∧ ‖P‖ ≤ β ∧ ‖A₀‖ ≤ α ∧
        ∀ t ∈ Icc a b, ∀ z ∈ Q, ∀ n, |t - τ| ≤ n → ‖P (z - z₀)‖ ≤ n → ∀ i,
          ‖P (frameDeriv (f σ t).toFun i Z ((extChartAt (𝓡 3) p).symm z)) -
              EuclideanSpace.single i 1‖ ≤ L * n ∧
            ‖P (frameDeriv (f σ t).toFun i (frameDeriv (f σ t).toFun i Z)
                ((extChartAt (𝓡 3) p).symm z) +
              frameDivergence (f σ t).isFrame i ((extChartAt (𝓡 3) p).symm z) •
                frameDeriv (f σ t).toFun i Z ((extChartAt (𝓡 3) p).symm z))‖ ≤ L := by
  set φ := extChartAt (𝓡 3) p
  set K := φ.symm '' Q
  have hK : IsCompact K := hQc.image_of_continuousOn
    ((continuousOn_extChartAt_symm p).mono hQt)
  set g : ℝ × ℝ → OrientedFrame o := fun q => f q.1 q.2
  have hVf : ∀ i, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      fun q : (ℝ × ℝ) × M => frameDeriv (g q.1).toFun i Z q.2 := fun i =>
    SeibergWitten.contMDiff_frameDeriv_family' (e' := fun q => (g q).toFun) e.isFrame hf i
      (F := fun _ => Z) (hZ.comp contMDiff_snd)
  set V : ℝ × ℝ → Fin 3 → M → EuclideanSpace ℝ (Fin 3) := fun q i =>
    frameDeriv (g q).toFun i Z
  set A : (ℝ × ℝ) × M → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := fun x =>
    ∑ i, (EuclideanSpace.proj i).smulRight (V x.1 i x.2) with hA
  have hAc : Continuous A := by
    refine continuous_finsetSum _ fun i _ => ?_
    exact ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3))) (EuclideanSpace.proj i)).continuous.comp (hVf i).continuous
  have hAu : ∀ t : ℝ × ℝ, ∀ z ∈ Q, IsUnit (A (t, φ.symm z)) := fun t z hz => by
    have hVm : ∀ i, V t i (φ.symm z) = mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ (φ.symm z)
        ((g t).toFun i (φ.symm z)) := fun i =>
      DFunLike.congr_fun (hZφ z hz).mfderiv_eq ((g t).toFun i (φ.symm z))
    rw [ContinuousLinearMap.isUnit_iff_bijective]
    have hinj : Function.Injective (A (t, φ.symm z)) := by
      refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
      have hlin := ((g t).isFrame.linearIndependent (mem_univ (φ.symm z)))
      have hsum : mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ (φ.symm z)
          (∑ i, w i • (g t).toFun i (φ.symm z)) = 0 := by
        simp only [map_sum, map_smul, ← hVm]
        have hw' : (∑ i, w i • V t i (φ.symm z) : EuclideanSpace ℝ (Fin 3)) = 0 := by
          simpa [A] using hw
        exact hw'
      have hker := (isInvertible_mfderiv_extChartAt (φ.map_target (hQt hz))).bijective.injective
        (hsum.trans (map_zero _).symm)
      ext i
      exact Fintype.linearIndependent_iff.1 hlin (fun i => w i) hker i
    exact ⟨hinj, LinearMap.surjective_of_injective (f := (A (t, φ.symm z)).toLinearMap) hinj⟩
  have hIK : IsCompact ((Icc c d ×ˢ Icc a b) ×ˢ K) := (isCompact_Icc.prod isCompact_Icc).prod hK
  have hPc : ContinuousOn (fun x => Ring.inverse (A x)) ((Icc c d ×ˢ Icc a b) ×ˢ K) := by
    rintro ⟨t, x⟩ ⟨-, z, hz, rfl⟩
    obtain ⟨u, hu⟩ := hAu t z hz
    have : ContinuousAt Ring.inverse (A (t, φ.symm z)) :=
      hu ▸ NormedRing.inverse_continuousAt u
    exact (this.comp hAc.continuousAt).continuousWithinAt
  obtain ⟨β, hβ⟩ := hIK.exists_bound_of_continuousOn hPc
  obtain ⟨α, hα⟩ := hIK.exists_bound_of_continuousOn hAc.continuousOn
  obtain ⟨B, hB⟩ := hIK.exists_bound_of_continuousOn
    (f := fun x : (ℝ × ℝ) × M => fun i => frameDeriv (g x.1).toFun i (V x.1 i) x.2 +
      frameDivergence (g x.1).isFrame i x.2 • V x.1 i x.2) (continuous_pi fun i =>
      ((SeibergWitten.contMDiff_frameDeriv_family' (e' := fun q => (g q).toFun) e.isFrame hf i
          (F := fun q => V q i) (hVf i)).continuous.add
        ((continuous_finsetSum _ fun j _ =>
          (SeibergWitten.contMDiff_structureFunction_family (e' := fun q => (g q).toFun) e.isFrame
            (fun q => (g q).isFrame) hf j i j).continuous).smul (hVf i).continuous))).continuousOn
  obtain ⟨Lip, hLip⟩ := (ContDiffOn.exists_lipschitzOnWith (n := 1)
    (((contDiffOn_pi.2 fun i => contDiffOn_chart_parameterFamily
      (u := fun q => V q i) (hVf i) p).of_le (by simp)).mono
      fun z hz => ⟨trivial, hQt hz.2⟩)
    one_ne_zero (((convex_Icc _ _).prod (convex_Icc _ _)).prod hQv)
      ((isCompact_Icc.prod isCompact_Icc).prod hQc) :
    ∃ Lip, LipschitzOnWith Lip (fun z i => V z.1 i (φ.symm z.2))
      ((Icc c d ×ˢ Icc a b) ×ˢ Q))
  set β' := |β| + 1
  set α' := |α| + 1
  have hα1 : 1 ≤ α' := le_add_of_nonneg_left (abs_nonneg α)
  refine ⟨α', β', β' * Lip * α' + β' * |B|, hα1, le_add_of_nonneg_left (abs_nonneg β),
    by positivity, fun σ hσ τ hτ z₀ hz₀ => ?_⟩
  set A₀ := A ((σ, τ), φ.symm z₀) with hA₀
  set P := Ring.inverse A₀
  have hPA : ∀ v, P (A₀ v) = v := fun v =>
    DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hAu (σ, τ) z₀ hz₀)) v
  have hAP : ∀ v, A₀ (P v) = v := fun v =>
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hAu (σ, τ) z₀ hz₀)) v
  have hPn : ‖P‖ ≤ β' := (hβ ((σ, τ), φ.symm z₀) ⟨⟨hσ, hτ⟩, z₀, hz₀, rfl⟩).trans
    ((le_abs_self β).trans (le_add_of_nonneg_right zero_le_one))
  have hAn : ‖A₀‖ ≤ α' := (hα ((σ, τ), φ.symm z₀) ⟨⟨hσ, hτ⟩, z₀, hz₀, rfl⟩).trans
    ((le_abs_self α).trans (le_add_of_nonneg_right zero_le_one))
  refine ⟨A₀, P, hAP, hPn, hAn, fun t ht z hz n hnt hnz i => ⟨?_, ?_⟩⟩
  · have hn0 : 0 ≤ n := (abs_nonneg _).trans hnt
    have hsingle : P (V (σ, τ) i (φ.symm z₀)) = EuclideanSpace.single i 1 := by
      refine (congrArg P ?_).trans (hPA (EuclideanSpace.single i 1))
      simp [A₀, hA]
    rw [← hsingle, ← map_sub]
    have h2 : ‖z - z₀‖ ≤ α' * n := by
      rw [← hAP (z - z₀)]
      exact (A₀.le_opNorm _).trans (mul_le_mul hAn hnz (norm_nonneg _) (by positivity))
    have h1 : ‖V (σ, t) i (φ.symm z) - V (σ, τ) i (φ.symm z₀)‖ ≤ Lip * (α' * n) := by
      have := hLip.dist_le_mul ((σ, t), z) ⟨⟨hσ, ht⟩, hz⟩
        ((σ, τ), z₀) ⟨⟨hσ, hτ⟩, hz₀⟩
      have hmax : dist ((σ, t), z) ((σ, τ), z₀) ≤ α' * n := by
        rw [Prod.dist_eq, Prod.dist_eq, dist_self, Real.dist_eq, dist_eq_norm]
        exact max_le (max_le (by positivity) (hnt.trans (le_mul_of_one_le_left hn0 hα1))) h2
      replace this := this.trans (mul_le_mul_of_nonneg_left hmax Lip.coe_nonneg)
      rw [dist_eq_norm] at this
      exact (norm_le_pi_norm _ i).trans this
    refine ((P.le_opNorm _).trans (mul_le_mul hPn h1 (norm_nonneg _) (by positivity))).trans ?_
    rw [show (β' * Lip * α' + β' * |B|) * n = β' * (Lip * (α' * n)) + β' * |B| * n by ring]
    exact le_add_of_nonneg_right (by positivity)
  · refine ((P.le_opNorm _).trans (mul_le_mul hPn
      (((norm_le_pi_norm (fun i => frameDeriv (f σ t).toFun i (V (σ, t) i) (φ.symm z) +
        frameDivergence (f σ t).isFrame i (φ.symm z) • V (σ, t) i (φ.symm z)) i).trans
          (hB ((σ, t), φ.symm z) ⟨⟨hσ, ht⟩, z, hz, rfl⟩)).trans
        (le_abs_self B)) (norm_nonneg _) (by positivity))).trans ?_
    exact le_add_of_nonneg_left (by positivity)

/-- Near each point there are square distances with common constants. -/
theorem exists_nhds_isSquareDistance {f : ℝ → ℝ → OrientedFrame o}
    (hf : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
      fun q : (ℝ × ℝ) × M => frameMatrix e.isFrame (f q.1.1 q.1.2).toFun q.2 a b) (c₀ d₀ a b : ℝ)
    (p : M) : ∃ U ∈ 𝓝 p, ∃ C r c : ℝ, 0 ≤ C ∧ 0 < r ∧ 0 < c ∧
      ∀ σ ∈ Icc c₀ d₀, ∀ τ ∈ Icc a b, ∀ x₀ ∈ U, ∃ D, IsSquareDistance (f σ) C r c τ x₀ D := by
  set φ := extChartAt (𝓡 3) p
  have hd : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨χ⟩ : Nonempty (SmoothBumpFunction (𝓡 3) p) := inferInstance
  set O : Set M := interior {x | χ x = 1}
  have hpO : p ∈ O := mem_interior_iff_mem_nhds.2 χ.eventuallyEq_one
  have htgt : φ.target ∩ φ.symm ⁻¹' O ∈ 𝓝 (φ p) :=
    inter_mem ((isOpen_extChartAt_target p).mem_nhds (mem_extChartAt_target p))
      ((continuousAt_extChartAt_symm p).preimage_mem_nhds (by
        rw [extChartAt_to_inv]; exact isOpen_interior.mem_nhds hpO))
  obtain ⟨s, hs0, hs⟩ := nhds_basis_closedBall.mem_iff.1 htgt
  set ρ := s / 3 with hρ
  have hρ0 : 0 < ρ := by positivity
  set Q := closedBall (φ p) (2 * ρ) with hQdef
  have hQ : Q ⊆ φ.target ∩ φ.symm ⁻¹' O :=
    (closedBall_subset_closedBall (by rw [hρ]; linarith)).trans hs
  set K := φ.symm '' Q
  have hK : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn
    ((continuousOn_extChartAt_symm p).mono fun z hz => (hQ hz).1)
  have hKs : ∀ x ∈ K, x ∈ φ.source ∧ x ∈ O ∧ φ x ∈ Q := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨φ.map_target (hQ hz).1, (hQ hz).2, by rwa [φ.right_inv (hQ hz).1]⟩
  have hO : ∀ x ∈ O, (χ : M → ℝ) =ᶠ[𝓝 x] fun _ => 1 := fun x hx =>
    eventually_of_mem (isOpen_interior.mem_nhds hx) fun z hz =>
      (interior_subset hz : z ∈ {x | χ x = 1})
  set Z : M → EuclideanSpace ℝ (Fin 3) := fun x => χ x • φ x
  have hZ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ Z :=
    χ.contMDiff_smul contMDiffOn_extChartAt
  set I := Icc (a - 1) (b + 1)
  obtain ⟨R, hR⟩ := χ.hasCompactSupport.isCompact.exists_bound_of_continuousOn
    ((continuousOn_extChartAt p).mono
      (χ.tsupport_subset_extChartAt_source))
  obtain ⟨α', β', L, hα1, hβ1, hL, hcoord⟩ := exists_coordinate_bounds e hf c₀ d₀ (a - 1) (b + 1) p
    (isCompact_closedBall (φ p) (2 * ρ)) (convex_closedBall _ _) (fun z hz => (hQ hz).1) hZ
    fun z hz => (hO _ (hQ hz).2).mono fun x hx => by simp [Z, hx, φ]
  obtain ⟨l, Uv, hl, hUv, hvol⟩ := exists_frameVolume_bounds e hf c₀ d₀ (a - 1) (b + 1)
  obtain ⟨m, Mv, hm, hMv, hball⟩ := exists_chart_ball_bounds e p
    (isCompact_closedBall (φ p) (2 * ρ)) fun z hz => (hQ hz).1
  refine ⟨φ.source ∩ φ ⁻¹' ball (φ p) ρ, inter_mem (extChartAt_source_mem_nhds p)
    ((continuousAt_extChartAt p).preimage_mem_nhds (ball_mem_nhds _ hρ0)),
    12 * L * (2 + L) + 6 * L + Uv * (Mv * α' ^ 3),
    min (1 / 2) (ρ / (α' + |R|)), l * (m / β' ^ 3),
    by positivity, by positivity, mul_pos hl (div_pos hm (by positivity)), ?_⟩
  rintro σ hσ τ hτ x₀ ⟨hx₀s, hx₀b⟩
  have hτI : τ ∈ I := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have htI : ∀ t, |t - τ| ≤ 1 / 2 → t ∈ I := fun t ht => by
    have := abs_le.1 ht
    exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  set z₀ := φ x₀ with hz₀def
  have hz₀ : dist z₀ (φ p) < ρ := hx₀b
  have hz₀Q : z₀ ∈ Q := mem_closedBall.2 (by linarith)
  have hx₀K : x₀ ∈ K := ⟨z₀, hz₀Q, φ.left_inv hx₀s⟩
  obtain ⟨A₀, P, hAP, hPn, hAn, hder⟩ := hcoord σ hσ τ hτI z₀ hz₀Q
  set y : M → EuclideanSpace ℝ (Fin 3) := fun x => P (Z x - z₀) with hy_def
  set w : M → ℝ := fun x => 1 - χ x with hw_def
  have hy : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ y :=
    P.contMDiff.comp (hZ.sub contMDiff_const)
  have hw : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ w := contMDiff_const.sub χ.contMDiff
  set D : M → ℝ := fun x => ⟪y x, y x⟫ + w x * w x with hD_def
  have hD0 : ∀ x, 0 ≤ D x := fun x => add_nonneg real_inner_self_nonneg (mul_self_nonneg _)
  have hZO : ∀ x ∈ O, Z x = φ x := fun x hx => by simp [Z, (hO x hx).eq_of_nhds]
  have hnear : ∀ x, D x < min (1 / 2) (ρ / (α' + |R|)) ^ 2 →
      x ∈ O ∧ φ x ∈ Q ∧ x ∈ φ.source ∧ w x = 0 ∧ D x = ‖y x‖ ^ 2 := by
    intro x hx
    set r := min (1 / 2) (ρ / (α' + |R|))
    have hr0 : 0 < r := by positivity
    have hDy : ‖y x‖ ≤ √(D x) := Real.le_sqrt_of_sq_le (by
      simp only [hD_def, real_inner_self_eq_norm_sq]; linarith [mul_self_nonneg (w x)])
    have hDw : |w x| ≤ √(D x) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by
        simp only [hD_def, sq]; linarith [real_inner_self_nonneg (x := y x)])
    have hsr : √(D x) ≤ r := Real.sqrt_le_iff.2 ⟨hr0.le, hx.le⟩
    have hfne : x ∈ tsupport χ := subset_tsupport _ (fun h0 => by
      have h1 : |w x| ≤ 1 / 2 := hDw.trans (hsr.trans (min_le_left _ _))
      simp [hw_def, h0] at h1
      norm_num at h1)
    have hxs : x ∈ φ.source := χ.tsupport_subset_extChartAt_source hfne
    have hdist : ‖φ x - z₀‖ ≤ ρ := by
      have h1 : φ x - z₀ = A₀ (y x) + w x • φ x := by
        rw [hy_def, hAP]; simp [Z, hw_def, sub_smul]
      rw [h1]
      calc ‖A₀ (y x) + w x • φ x‖ ≤ α' * √(D x) + √(D x) * |R| := by
            refine (norm_add_le _ _).trans (add_le_add ((A₀.le_opNorm _).trans
              (mul_le_mul hAn hDy (norm_nonneg _) (by positivity))) ?_)
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul hDw ((hR x hfne).trans (le_abs_self R)) (norm_nonneg _)
              (Real.sqrt_nonneg _)
        _ = √(D x) * (α' + |R|) := by ring
        _ ≤ ρ := by
          rw [← le_div_iff₀ (by positivity)]
          exact hsr.trans (min_le_right _ _)
    have hxQ : φ x ∈ Q := mem_closedBall.2 (by
      have := dist_triangle (φ x) z₀ (φ p)
      rw [← dist_eq_norm] at hdist
      linarith)
    have hxO : x ∈ O := by simpa [φ.left_inv hxs] using (hQ hxQ).2
    have hw0 : w x = 0 := by simp [hw_def, (hO x hxO).eq_of_nhds]
    exact ⟨hxO, hxQ, hxs, hw0, by simp [hD_def, hw0]⟩
  have hest : ∀ t x, (t - τ) ^ 2 + D x < min (1 / 2) (ρ / (α' + |R|)) ^ 2 →
      |∑ i, frameDeriv (f σ t).toFun i D x ^ 2 - 4 * D x| ≤
          (12 * L * (2 + L) + 6 * L) * (((t - τ) ^ 2 + D x) * √((t - τ) ^ 2 + D x)) ∧
        |frameLaplacian (f σ t) D x - 6| ≤
          (12 * L * (2 + L) + 6 * L) * √((t - τ) ^ 2 + D x) := by
    intro t x hx
    obtain ⟨hxO, hxQ, hxs, hw0, hDx⟩ :=
      hnear x (lt_of_le_of_lt (le_add_of_nonneg_left (sq_nonneg _)) hx)
    set n := √((t - τ) ^ 2 + D x) with hn_def
    have hn0 : 0 ≤ n := Real.sqrt_nonneg _
    have hn2 : n ^ 2 = (t - τ) ^ 2 + D x :=
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (hD0 x))
    have hn1 : n ≤ 1 / 2 := Real.sqrt_le_iff.2
      ⟨by norm_num, hx.le.trans (pow_le_pow_left₀ (by positivity) (min_le_left _ _) 2)⟩
    have hnt : |t - τ| ≤ n := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (hD0 x))
    have hyn : ‖y x‖ ≤ n := Real.le_sqrt_of_sq_le (by rw [hDx]; linarith [sq_nonneg (t - τ)])
    have ht : t ∈ I := htI t (hnt.trans hn1)
    have hw1 : ∀ i, frameDeriv (f σ t).toFun i w x = 0 := fun i => by
      have hc : w =ᶠ[𝓝 x] fun _ => 0 := (hO x hxO).mono fun z hz => by simp [hw_def, hz]
      exact (DFunLike.congr_fun hc.mfderiv_eq _).trans
        (frameDeriv_fun_const (f σ t).toFun i (0 : ℝ) x)
    have hd' := hder t ht (φ x) hxQ n hnt (by
      simpa only [hy_def, hZO x hxO] using hyn)
    rw [φ.left_inv hxs] at hd'
    obtain ⟨e1, e2⟩ := quadratic_estimates (f σ t) P z₀ hZ hw hL hw0 hw1
      hyn (hn1.trans (by norm_num)) (fun i => (hd' i).1) (fun i => (hd' i).2)
    rw [hn2] at e1
    rw [← hDx] at e1
    exact ⟨e1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
        (mul_nonneg (add_nonneg (sq_nonneg _) (hD0 x)) hn0)),
      e2.trans (mul_le_mul_of_nonneg_right (by nlinarith) hn0)⟩
  have hsmooth : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ D :=
    (contMDiff_bilin (innerSL ℝ) hy hy).add (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℝ) hw hw)
  set C₄ := Mv * α' ^ 3
  have hC₄ : 0 ≤ C₄ := by positivity
  have hUC : 0 ≤ Uv * C₄ := mul_nonneg hUv hC₄
  suffices hv : ∀ δ, 0 < δ → δ ≤ min (1 / 2) (ρ / (α' + |R|)) →
      ENNReal.ofReal (m / β' ^ 3 * δ ^ 3) ≤ frameVolume e.toFun {x | D x ≤ δ ^ 2} ∧
        frameVolume e.toFun {x | D x < δ ^ 2} ≤ ENNReal.ofReal (C₄ * δ ^ 3) by
    refine ⟨D, hsmooth, hD0, ?_,
      fun t x hx => (hest t x hx).1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hUC)
        (mul_nonneg (add_nonneg (sq_nonneg _) (hD0 x)) (Real.sqrt_nonneg _))),
      fun t x hx => (hest t x hx).2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hUC)
        (Real.sqrt_nonneg _)),
      fun t ht δ hδ hδr => ?_, fun t ht δ hδ hδr => ?_⟩
    rotate_left
    · rw [mul_assoc, ENNReal.ofReal_mul hl.le]
      exact (mul_le_mul' le_rfl (hv δ hδ hδr).1).trans
        (hvol σ hσ t (htI t (ht.trans (min_le_left _ _))) _
          (isClosed_le hsmooth.continuous continuous_const).measurableSet).1
    · refine (((hvol σ hσ t (htI t (ht.trans (min_le_left _ _))) _
        (isOpen_lt hsmooth.continuous continuous_const).measurableSet).2).trans
          (mul_le_mul' le_rfl (hv δ hδ hδr).2)).trans ?_
      rw [← ENNReal.ofReal_mul hUv, ← mul_assoc]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity))
    refine fun x => ⟨fun hx => ?_, ?_⟩
    · obtain ⟨hxO, -, hxs, -, hDx⟩ := hnear x (by rw [hx]; positivity)
      refine φ.injOn hxs hx₀s (sub_eq_zero.1 ?_)
      rw [← hZO x hxO]
      have hy0 : y x = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (hDx.symm.trans hx))
      rw [← hAP (Z x - z₀)]
      exact (congrArg A₀ hy0).trans (map_zero _)
    · rintro rfl
      have hxO := (hKs x hx₀K).2.1
      simp [hD_def, hy_def, hw_def, hZO x hxO, (hO x hxO).eq_of_nhds, ← hz₀def]
  intro δ hδ hδr
  refine ⟨?_, ?_⟩
  have hS : MeasurableSet {x | D x ≤ δ ^ 2} :=
    (isClosed_le hsmooth.continuous continuous_const).measurableSet
  have hδρ : δ ≤ ρ := (hδr.trans (min_le_right _ _)).trans
    (div_le_self hρ0.le (by linarith [abs_nonneg R]))
  have hsub : ∀ z ∈ closedBall z₀ (δ / β'),
      z ∈ Q ∧ z ∈ φ.target ∩ φ.symm ⁻¹' {x | D x ≤ δ ^ 2} := fun z hz => by
    rw [mem_closedBall, dist_eq_norm] at hz
    have hzQ : z ∈ Q := mem_closedBall.2 (by
      have := dist_triangle z z₀ (φ p)
      rw [dist_eq_norm z z₀] at this
      linarith [div_le_self hδ.le hβ1])
    obtain ⟨hzt, hzO⟩ := hQ hzQ
    refine ⟨hzQ, hzt, ?_⟩
    have hzy : ‖y (φ.symm z)‖ ≤ δ := by
      simp only [hy_def]
      rw [hZO _ hzO, φ.right_inv hzt]
      calc ‖P (z - z₀)‖ ≤ β' * (δ / β') :=
            (P.le_opNorm _).trans (mul_le_mul hPn hz (norm_nonneg _) (by positivity))
        _ = δ := mul_div_cancel₀ _ (by positivity)
    simp only [mem_ofPred_eq, mem_preimage, hD_def, hw_def, (hO _ hzO).eq_of_nhds,
      real_inner_self_eq_norm_sq, sub_self, mul_zero, add_zero]
    exact pow_le_pow_left₀ (norm_nonneg _) hzy 2
  rw [show m / β' ^ 3 * δ ^ 3 = m * (δ / β') ^ 3 by field_simp]
  exact (hball z₀ _ (by positivity) _ hS).1 fun z hz => ⟨(hsub z hz).1, (hsub z hz).2.2⟩
  rw [show C₄ * δ ^ 3 = Mv * (α' * δ) ^ 3 by simp only [C₄]; ring]
  refine (hball z₀ _ (by positivity) _
    (isOpen_lt hsmooth.continuous continuous_const).measurableSet).2 fun x hx => ?_
  replace hx : D x < δ ^ 2 := hx
  obtain ⟨hxO, hxQ, hxs, -, hDx⟩ := hnear x (hx.trans_le (pow_le_pow_left₀ hδ.le hδr 2))
  refine ⟨hxs, hxQ, mem_closedBall.2 ?_⟩
  rw [dist_eq_norm, show φ x - z₀ = A₀ (y x) by rw [hy_def, hAP, hZO x hxO]]
  exact (A₀.le_opNorm _).trans (mul_le_mul hAn
    ((sq_le_sq₀ (norm_nonneg _) hδ.le).1 (hDx ▸ hx.le)) (norm_nonneg _) (by positivity))

/-- **Uniform approximate square distances.** -/
theorem exists_isSquareDistance {f : ℝ → ℝ → OrientedFrame o}
    (hf : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
      fun q : (ℝ × ℝ) × M => frameMatrix e.isFrame (f q.1.1 q.1.2).toFun q.2 a b) (c₀ d₀ a b : ℝ) :
    ∃ C r c : ℝ, 0 ≤ C ∧ 0 < r ∧ 0 < c ∧
      ∀ σ ∈ Icc c₀ d₀, ∀ τ ∈ Icc a b, ∀ x₀ : M, ∃ D, IsSquareDistance (f σ) C r c τ x₀ D := by
  obtain ⟨C, r, c, hC, hr, hc, h⟩ := IsCompact.induction_on (isCompact_univ (X := M))
    (p := fun s => ∃ C r c : ℝ, 0 ≤ C ∧ 0 < r ∧ 0 < c ∧
      ∀ σ ∈ Icc c₀ d₀, ∀ τ ∈ Icc a b, ∀ x₀ ∈ s, ∃ D, IsSquareDistance (f σ) C r c τ x₀ D)
    ⟨0, 1, 1, le_rfl, one_pos, one_pos, fun _ _ _ _ _ h => absurd h (notMem_empty _)⟩
    (fun s t hst ⟨C, r, c, hC, hr, hc, h⟩ =>
      ⟨C, r, c, hC, hr, hc, fun σ hσ τ hτ x hx => h σ hσ τ hτ x (hst hx)⟩)
    (fun s t ⟨C, r, c, hC, hr, hc, h⟩ ⟨C', r', c', hC', hr', hc', h'⟩ =>
      ⟨max C C', min r r', min c c', le_max_of_le_left hC, lt_min hr hr', lt_min hc hc',
        fun σ hσ τ hτ x hx => hx.elim
          (fun hx => (h σ hσ τ hτ x hx).imp fun D hD => hD.mono (le_max_left _ _) (lt_min hr hr').le
            (min_le_left _ _) (min_le_left _ _))
          fun hx => (h' σ hσ τ hτ x hx).imp fun D hD =>
            hD.mono (le_max_right _ _) (lt_min hr hr').le
            (min_le_right _ _) (min_le_right _ _)⟩)
    fun p _ => by
      obtain ⟨U, hU, h⟩ := exists_nhds_isSquareDistance e hf c₀ d₀ a b p
      exact ⟨U, mem_nhdsWithin_of_mem_nhds hU, h⟩
  exact ⟨C, r, c, hC, hr, hc, fun σ hσ τ hτ x => h σ hσ τ hτ x trivial⟩

end FarTopology.InstantonClosed

end
