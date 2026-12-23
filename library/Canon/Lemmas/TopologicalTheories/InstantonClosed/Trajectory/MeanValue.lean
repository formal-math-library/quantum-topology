/-
The mean value inequality on the cylinder over a closed three-manifold.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.MeanValueProfile
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.MeanValueSquare
import Canon.Lemmas.TopologicalTheories.InstantonFloer.TimeFamily
import Canon.Lemmas.SeibergWitten.Cylinder.Stretch.SpinorMaximum

/-!
# The mean value inequality

Let `f` be a smooth family of frames on a closed three-manifold, `κ` the logarithmic derivative
of their volumes and let `u`, not negative, satisfy
`∂²u/∂t² + κ ∂u/∂t + Δ u ≥ ∂p/∂t + κ p + div q - B - K u` on the strip `|t - t₀| ≤ r` of the
cylinder with the metric `dt² + g_t`, where `|p|` and the components of `q` are at most `A`.
Then `u (t₀, x)` is at most a constant times the sum of `r⁻⁴ + K²` times the integral of `u` over
the strip, of `r A` and of `r² B`.  The constant depends on the family and on a compact interval
of the times `t₀` alone, and serves a compact interval of a parameter of the family.  The proof
integrates against a supersolution with a pole at `(t₀, x)`, smoothed at the scale `ε`, so that
only the first derivatives of the supersolution meet `p` and `q`, and lets `ε` tend to zero.

## Main definition

* `FarTopology.InstantonClosed.cylinderLaplacian`: the Laplacian of the cylinder.

## Main results

* `FarTopology.InstantonClosed.exists_mean_value_parameterFamily`: the inequality uniformly over
  a parameter.
* `FarTopology.InstantonClosed.exists_mean_value_family`: the inequality for a family of frames.
* `FarTopology.InstantonClosed.exists_mean_value`: the inequality for one frame.
-/

open scoped Manifold ContDiff Topology
open Set MeasureTheory Filter

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- The Laplacian of the cylinder with the metrics of the frames `f` on functions of a time and a
point. -/
def cylinderLaplacian (f : ℝ → OrientedFrame o) (u : ℝ → M → ℝ) (t : ℝ) (x : M) : ℝ :=
  deriv (deriv fun s => u s x) t + volumeRate e f t x * deriv (fun s => u s x) t +
    frameLaplacian (f t) (u t) x

/-- The derivative along the frame of a function of a function. -/
theorem frameDeriv_comp_hasDerivAt {G : ℝ → ℝ} {g : M → ℝ} {x : M} {d : ℝ} (i : Fin 3)
    (hG : HasDerivAt G d (g x)) (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ) g x) :
    frameDeriv e.toFun i (fun z => G (g z)) x = d * frameDeriv e.toFun i g x := by
  have h := ((hasMFDerivAt_iff_hasFDerivAt.2 hG.hasFDerivAt).comp x hg.hasMFDerivAt).mfderiv
  refine (congrArg (fun L : TangentSpace (𝓡 3) x →L[ℝ] ℝ => L (e.toFun i x)) h).trans ?_
  show (frameDeriv e.toFun i g x : ℝ) • d = _
  exact mul_comm _ _

/-- The Laplacian of a function of a function. -/
theorem frameLaplacian_comp {G : ℝ → ℝ} {g : M → ℝ} (hg : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ g) {x : M}
    (hG : ∀ z, ContDiffAt ℝ ∞ G (g z)) :
    frameLaplacian e (fun z => G (g z)) x =
      deriv (deriv G) (g x) * ∑ i, frameDeriv e.toFun i g x ^ 2 +
        deriv G (g x) * frameLaplacian e g x := by
  have hd : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hG' : ∀ z, ContDiffAt ℝ ∞ (deriv G) (g z) := fun z => by
    have h : deriv G = fun y => fderiv ℝ G y 1 := rfl
    rw [h]
    exact ((hG z).fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const
  have h1 : ∀ i z, frameDeriv e.toFun i (fun z => G (g z)) z =
      deriv G (g z) * frameDeriv e.toFun i g z := fun i z =>
    frameDeriv_comp_hasDerivAt e i ((hG z).differentiableAt hd).hasDerivAt (hg.mdifferentiableAt hd)
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun z => deriv G (g z) := fun z =>
    (hG' z).contMDiffAt.comp z (hg z)
  rw [frameLaplacian, frameLaplacian, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : frameDeriv e.toFun i (fun z => deriv G (g z) * frameDeriv e.toFun i g z) x =
      frameDeriv e.toFun i (fun z => deriv G (g z)) x * frameDeriv e.toFun i g x
        + deriv G (g x) * frameDeriv e.toFun i (frameDeriv e.toFun i g) x :=
    frameDeriv_fun_bilin e.toFun i (ContinuousLinearMap.mul ℝ ℝ) (hs.mdifferentiableAt hd)
      ((contMDiff_frameDeriv (e.contMDiff_toFun i) hg).mdifferentiableAt hd)
  rw [show frameDeriv e.toFun i (fun z => G (g z)) = _ from funext (h1 i), h2,
    frameDeriv_comp_hasDerivAt e i ((hG' x).differentiableAt hd).hasDerivAt
      (hg.mdifferentiableAt hd)]
  ring

/-- The second derivative of a function of the square of the time. -/
theorem deriv_deriv_comp_sq {G : ℝ → ℝ} (t₀ a : ℝ)
    (hG : ∀ t, ContDiffAt ℝ ∞ G ((t - t₀) ^ 2 + a)) (t : ℝ) :
    deriv (deriv fun s => G ((s - t₀) ^ 2 + a)) t =
      deriv (deriv G) ((t - t₀) ^ 2 + a) * (4 * (t - t₀) ^ 2) +
        deriv G ((t - t₀) ^ 2 + a) * 2 := by
  have hd : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hq : ∀ s, HasDerivAt (fun s : ℝ => (s - t₀) ^ 2 + a) (2 * (s - t₀)) s := fun s => by
    simpa using (((hasDerivAt_id s).sub_const t₀).pow 2).add_const a
  have hG' : DifferentiableAt ℝ (deriv G) ((t - t₀) ^ 2 + a) := by
    have h : deriv G = fun y => fderiv ℝ G y 1 := rfl
    rw [h]
    exact (((hG t).fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const).differentiableAt hd
  have h1 : (deriv fun s => G ((s - t₀) ^ 2 + a)) =
      fun s => deriv G ((s - t₀) ^ 2 + a) * (2 * (s - t₀)) := funext fun s =>
    (((hG s).differentiableAt hd).hasDerivAt.comp s (hq s)).deriv
  rw [h1]
  refine ((hG'.hasDerivAt.comp t (hq t)).fun_mul
    (((hasDerivAt_id' t).sub_const t₀).const_mul 2)).deriv.trans ?_
  simp only [Function.comp_apply]
  ring

variable {e} {f : ℝ → OrientedFrame o}
  (hf : ∀ a b, IsSmoothFamily fun t x => frameMatrix e.isFrame (f t).toFun x a b)

include hf

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

omit [MeasurableSpace M] [BorelSpace M] in
/-- The Laplacian of the cylinder of a smooth family is continuous. -/
theorem continuous_cylinderLaplacian {u : ℝ → M → ℝ} (hu : IsSmoothFamily u) :
    Continuous fun p : ℝ × M => cylinderLaplacian e f u p.1 p.2 :=
  ((contMDiff_timeDeriv (contMDiff_timeDeriv hu)).continuous.add
    ((isSmoothFamily_volumeRate hf).continuous.mul (contMDiff_timeDeriv hu).continuous)).add
    (continuous_finsetSum _ fun i _ =>
      (isSmoothFamily_frameDeriv hf (isSmoothFamily_frameDeriv hf hu i) i).continuous.add
        ((continuous_frameDivergence_family hf i).mul
          (isSmoothFamily_frameDeriv hf hu i).continuous))

/-- **Green's formula on a strip.** -/
theorem integral_mul_cylinderLaplacian {u v : ℝ → M → ℝ} (hu : IsSmoothFamily u)
    (hv : IsSmoothFamily v) {a b : ℝ} (ha : ∀ x, v a x = 0)
    (ha' : ∀ x, deriv (fun s => v s x) a = 0) (hb : ∀ x, v b x = 0)
    (hb' : ∀ x, deriv (fun s => v s x) b = 0) :
    ∫ t in a..b, ∫ x, v t x * cylinderLaplacian e f u t x ∂frameVolume (f t).toFun =
      ∫ t in a..b, ∫ x, u t x * cylinderLaplacian e f v t x ∂frameVolume (f t).toFun := by
  have hd : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hu1 := contMDiff_timeDeriv hu
  have hv1 := contMDiff_timeDeriv hv
  have hκ := (isSmoothFamily_volumeRate hf).continuous
  set G : ℝ → M → ℝ := fun s x =>
    v s x * deriv (fun s => u s x) s - u s x * deriv (fun s => v s x) s with hG
  set G' : ℝ → M → ℝ := fun t x => v t x * deriv (deriv fun s => u s x) t
    - u t x * deriv (deriv fun s => v s x) t with hG'
  have cG : Continuous fun p : ℝ × M => G p.1 p.2 :=
    (hv.continuous.mul hu1.continuous).sub (hu.continuous.mul hv1.continuous)
  have cG' : Continuous fun p : ℝ × M => G' p.1 p.2 :=
    (hv.continuous.mul (contMDiff_timeDeriv hu1).continuous).sub
      (hu.continuous.mul (contMDiff_timeDeriv hv1).continuous)
  have hder := hasDerivAt_integral_frameVolume hf (g := G) (g' := G')
    (fun t => cG.comp (continuous_const.prodMk continuous_id)) cG' cG fun s x => by
    have := (((contDiff_time hv x).differentiable hd s).hasDerivAt.fun_mul
      ((contDiff_time hu1 x).differentiable hd s).hasDerivAt).fun_sub
      (((contDiff_time hu x).differentiable hd s).hasDerivAt.fun_mul
        ((contDiff_time hv1 x).differentiable hd s).hasDerivAt)
    refine this.congr_deriv ?_
    simp only [hG']
    ring
  have hWi := continuous_integral_frameVolume hf
    (g := fun t x => G' t x + volumeRate e f t x * G t x) (cG'.add (hκ.mul cG))
  have hzero : ∫ t in a..b,
      ∫ x, (G' t x + volumeRate e f t x * G t x) ∂frameVolume (f t).toFun = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
      (hWi.intervalIntegrable a b)]
    simp [hG, ha, ha', hb, hb']
  have hsplit : ∀ t, ∫ x, (G' t x + volumeRate e f t x * G t x) ∂frameVolume (f t).toFun =
      (∫ x, v t x * cylinderLaplacian e f u t x ∂frameVolume (f t).toFun) -
        ∫ x, u t x * cylinderLaplacian e f v t x ∂frameVolume (f t).toFun := fun t => by
    have := isLocallyFiniteMeasure_frameVolume (f t).isFrame
    have hint : ∀ {h : M → ℝ}, Continuous h → Integrable h (frameVolume (f t).toFun) := fun hh =>
      hh.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hcu := (continuous_cylinderLaplacian hf hu).comp
      ((continuous_const (y := t)).prodMk continuous_id)
    have hcv := (continuous_cylinderLaplacian hf hv).comp
      ((continuous_const (y := t)).prodMk continuous_id)
    have hΔ : ∀ {h : M → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ h → Continuous (frameLaplacian (f t) h) :=
      fun hh => continuous_finsetSum _ fun i _ =>
        (contMDiff_frameDeriv ((f t).contMDiff_toFun i)
          (contMDiff_frameDeriv ((f t).contMDiff_toFun i) hh)).continuous.add
          ((continuous_frameDivergence (f t).isFrame i).mul
            (contMDiff_frameDeriv ((f t).contMDiff_toFun i) hh).continuous)
    have hW' : Continuous fun x => G' t x + volumeRate e f t x * G t x :=
      (cG'.add (hκ.mul cG)).comp (continuous_const.prodMk continuous_id)
    have i1 := hint (h := fun x => v t x * frameLaplacian (f t) (u t) x)
      ((contMDiff_slice hv t).continuous.mul (hΔ (contMDiff_slice hu t)))
    have i2 := hint (h := fun x => u t x * frameLaplacian (f t) (v t) x)
      ((contMDiff_slice hu t).continuous.mul (hΔ (contMDiff_slice hv t)))
    have i3 := hint (h := fun x => v t x * cylinderLaplacian e f u t x)
      ((contMDiff_slice hv t).continuous.mul hcu)
    have i4 := hint (h := fun x => u t x * cylinderLaplacian e f v t x)
      ((contMDiff_slice hu t).continuous.mul hcv)
    have hgreen : ∫ x, (v t x * frameLaplacian (f t) (u t) x - u t x * frameLaplacian (f t) (v t) x)
        ∂frameVolume (f t).toFun = 0 := by
      rw [integral_sub i1 i2, sub_eq_zero]
      exact SeibergWitten.integral_mul_frameLaplacian_comm (f t).isFrame (contMDiff_slice hu t)
        (contMDiff_slice hv t)
    rw [← integral_sub i3 i4,
      ← add_zero (∫ x, (G' t x + volumeRate e f t x * G t x) ∂_), ← hgreen,
      ← integral_add (g := fun x =>
        v t x * frameLaplacian (f t) (u t) x - u t x * frameLaplacian (f t) (v t) x)
        (hint hW') (i1.sub i2)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [hG, hG', cylinderLaplacian]
    ring
  have hcont : ∀ {g h : ℝ → M → ℝ}, IsSmoothFamily g → IsSmoothFamily h → Continuous fun t =>
      ∫ x, g t x * cylinderLaplacian e f h t x ∂frameVolume (f t).toFun := fun hg hh =>
    continuous_integral_frameVolume hf (hg.continuous.mul (continuous_cylinderLaplacian hf hh))
  rw [← sub_eq_zero, ← intervalIntegral.integral_sub ((hcont hv hu).intervalIntegrable a b)
    ((hcont hu hv).intervalIntegrable a b), ← hzero]
  exact intervalIntegral.integral_congr fun t _ => (hsplit t).symm

omit hf in
/-- **Integration by parts on a slice.** -/
theorem integral_mul_frameDiv (e : OrientedFrame o) {φ : M → ℝ} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ φ)
    {W : Fin 3 → M → ℝ} (hW : ∀ b, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (W b)) :
    ∫ x, φ x * frameDiv e W x ∂frameVolume e.toFun =
      -∫ x, ∑ b, W b x * frameDeriv e.toFun b φ x ∂frameVolume e.toFun := by
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  have hint : ∀ {f : M → ℝ}, Continuous f → Integrable f (frameVolume e.toFun) := fun hf =>
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hd : ∀ {f : M → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f → ∀ b,
      Continuous (frameDeriv e.toFun b f) := fun hf b =>
    (contMDiff_frameDeriv (e.contMDiff_toFun b) hf).continuous
  have hm : ∀ b, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => φ x * W b x := fun b => hφ.mul (hW b)
  have hdiv : Continuous fun x => frameDiv e W x := continuous_finsetSum _ fun b _ =>
    (hd (hW b) b).add ((continuous_frameDivergence e.isFrame b).mul (hW b).continuous)
  have hsum : Continuous fun x => ∑ b, W b x * frameDeriv e.toFun b φ x :=
    continuous_finsetSum _ fun b _ => (hW b).continuous.mul (hd hφ b)
  rw [eq_neg_iff_add_eq_zero, ← integral_add (hint (f := fun x => φ x * frameDiv e W x)
    (hφ.continuous.mul hdiv)) (hint hsum)]
  have heq : ∀ x, φ x * frameDiv e W x + ∑ b, W b x * frameDeriv e.toFun b φ x =
      ∑ b, (frameDeriv e.toFun b (fun y => φ y * W b y) x +
        frameDivergence e.isFrame b x • (φ x * W b x)) := fun x => by
    rw [frameDiv, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [show frameDeriv e.toFun b (fun y => φ y * W b y) x =
        frameDeriv e.toFun b φ x * W b x + φ x * frameDeriv e.toFun b (W b) x from
      frameDeriv_fun_bilin e.toFun b (ContinuousLinearMap.mul ℝ ℝ)
        (hφ.mdifferentiableAt (by simp)) ((hW b).mdifferentiableAt (by simp)), smul_eq_mul]
    ring
  simp only [heq]
  rw [integral_finsetSum _ fun b _ => hint (f := fun x => frameDeriv e.toFun b
    (fun y => φ y * W b y) x + frameDivergence e.isFrame b x • (φ x * W b x))
      ((hd (hm b) b).add ((continuous_frameDivergence e.isFrame b).smul (hm b).continuous))]
  exact Finset.sum_eq_zero fun b _ => integral_frameDeriv_add_frameDivergence_smul e.isFrame b
    ((hm b).of_le (by simp)) (.of_compactSpace _)

/-- **Integration by parts in the time.** -/
theorem integral_mul_timeDeriv {g h : ℝ → M → ℝ} (hg : IsSmoothFamily g) (hh : IsSmoothFamily h)
    {a b : ℝ} (ha : ∀ x, g a x = 0) (hb : ∀ x, g b x = 0) :
    ∫ t in a..b, ∫ x, g t x * (deriv (fun s => h s x) t + volumeRate e f t x * h t x)
        ∂frameVolume (f t).toFun =
      -∫ t in a..b, ∫ x, deriv (fun s => g s x) t * h t x ∂frameVolume (f t).toFun := by
  have hd : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hκ := (isSmoothFamily_volumeRate hf).continuous
  have h1 : Continuous fun p : ℝ × M =>
      g p.1 p.2 * (deriv (fun s => h s p.2) p.1 + volumeRate e f p.1 p.2 * h p.1 p.2) :=
    hg.continuous.mul ((contMDiff_timeDeriv hh).continuous.add (hκ.mul hh.continuous))
  have h2 : Continuous fun p : ℝ × M => deriv (fun s => g s p.2) p.1 * h p.1 p.2 :=
    (contMDiff_timeDeriv hg).continuous.mul hh.continuous
  have c1 := continuous_integral_frameVolume hf (g := fun t x =>
    g t x * (deriv (fun s => h s x) t + volumeRate e f t x * h t x)) h1
  have c2 := continuous_integral_frameVolume hf
    (g := fun t x => deriv (fun s => g s x) t * h t x) h2
  rw [eq_neg_iff_add_eq_zero,
    ← intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
  have hder : ∀ t, HasDerivAt (fun s => ∫ x, g s x * h s x ∂frameVolume (f s).toFun)
      ((∫ x, g t x * (deriv (fun s => h s x) t + volumeRate e f t x * h t x)
          ∂frameVolume (f t).toFun) +
        ∫ x, deriv (fun s => g s x) t * h t x ∂frameVolume (f t).toFun) t := fun t => by
    have := isLocallyFiniteMeasure_frameVolume (f t).isFrame
    have hint : ∀ {k : M → ℝ}, Continuous k → Integrable k (frameVolume (f t).toFun) := fun hk =>
      hk.integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [← integral_add
      (hint (k := fun x => g t x * (deriv (fun s => h s x) t + volumeRate e f t x * h t x))
        (h1.comp (continuous_const.prodMk continuous_id)))
      (hint (k := fun x => deriv (fun s => g s x) t * h t x)
        (h2.comp (continuous_const.prodMk continuous_id)))]
    refine (hasDerivAt_integral_frameVolume hf (g := fun s x => g s x * h s x)
      (g' := fun s x => deriv (fun r => g r x) s * h s x + g s x * deriv (fun r => h r x) s)
      (fun s => (contMDiff_slice hg s).continuous.mul (contMDiff_slice hh s).continuous)
      (((contMDiff_timeDeriv hg).continuous.mul hh.continuous).add
        (hg.continuous.mul (contMDiff_timeDeriv hh).continuous))
      (hg.continuous.mul hh.continuous) (fun s x => ?_) t).congr_deriv
        (integral_congr_ae (.of_forall fun x => by ring))
    exact ((contDiff_time hg x).differentiable hd s).hasDerivAt.fun_mul
      ((contDiff_time hh x).differentiable hd s).hasDerivAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
    ((c1.add c2).intervalIntegrable a b)]
  simp [ha, hb]

omit [T2Space M] in
/-- The integral over a strip is additive on continuous families. -/
theorem integral_strip_add {g h : ℝ → M → ℝ} (hg : Continuous fun p : ℝ × M => g p.1 p.2)
    (hh : Continuous fun p : ℝ × M => h p.1 p.2) (a b : ℝ) :
    ∫ t in a..b, ∫ x, (g t x + h t x) ∂frameVolume (f t).toFun =
      (∫ t in a..b, ∫ x, g t x ∂frameVolume (f t).toFun) +
        ∫ t in a..b, ∫ x, h t x ∂frameVolume (f t).toFun := by
  rw [← intervalIntegral.integral_add
    ((continuous_integral_frameVolume hf hg).intervalIntegrable a b)
    ((continuous_integral_frameVolume hf hh).intervalIntegrable a b)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have := isLocallyFiniteMeasure_frameVolume (f t).isFrame
  exact integral_add
    ((hg.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (.of_compactSpace _))
    ((hh.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (.of_compactSpace _))

omit [T2Space M] in
/-- The integral over a strip respects differences of continuous families. -/
theorem integral_strip_sub {g h : ℝ → M → ℝ} (hg : Continuous fun p : ℝ × M => g p.1 p.2)
    (hh : Continuous fun p : ℝ × M => h p.1 p.2) (a b : ℝ) :
    ∫ t in a..b, ∫ x, (g t x - h t x) ∂frameVolume (f t).toFun =
      (∫ t in a..b, ∫ x, g t x ∂frameVolume (f t).toFun) -
        ∫ t in a..b, ∫ x, h t x ∂frameVolume (f t).toFun := by
  rw [eq_sub_iff_add_eq, ← integral_strip_add hf (g := fun t x => g t x - h t x) (hg.sub hh) hh]
  simp only [sub_add_cancel]

/-- **A supersolution up to a divergence, tested against a family which is not negative.** -/
theorem integral_test_nonneg {u p Φ : ℝ → M → ℝ} {q : ℝ → Fin 3 → M → ℝ}
    (hu : IsSmoothFamily u) (hp : IsSmoothFamily p) (hq : ∀ b, IsSmoothFamily fun t => q t b)
    (hΦ : IsSmoothFamily Φ) (hΦ0 : ∀ t x, 0 ≤ Φ t x) {a b A B K r : ℝ} (hab : a ≤ b)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : 0 < r) (ha : ∀ x, Φ a x = 0)
    (ha' : ∀ x, deriv (fun s => Φ s x) a = 0) (hb : ∀ x, Φ b x = 0)
    (hb' : ∀ x, deriv (fun s => Φ s x) b = 0)
    (hineq : ∀ t ∈ Icc a b, ∀ x, |p t x| ≤ A ∧ (∀ i, |q t i x| ≤ A) ∧
      deriv (fun s => p s x) t + volumeRate e f t x * p t x + frameDiv (f t) (q t) x - B -
        K * u t x ≤ cylinderLaplacian e f u t x) :
    0 ≤ (∫ t in a..b,
        ∫ x, u t x * (cylinderLaplacian e f Φ t x + K * Φ t x) ∂frameVolume (f t).toFun) +
      (A + r * B) * ∫ t in a..b, ∫ x, (|deriv (fun s => Φ s x) t| +
        ∑ i, |frameDeriv (f t).toFun i (Φ t) x| + Φ t x / r) ∂frameVolume (f t).toFun := by
  set H : ℝ → M → ℝ := fun t x => |deriv (fun s => Φ s x) t| +
    ∑ i, |frameDeriv (f t).toFun i (Φ t) x| + Φ t x / r with hH
  set F : ℝ → M → ℝ := fun t x => u t x * (cylinderLaplacian e f Φ t x + K * Φ t x) with hF
  set X : ℝ → M → ℝ := fun t x => Φ t x * cylinderLaplacian e f u t x with hX
  set Y : ℝ → M → ℝ := fun t x => u t x * cylinderLaplacian e f Φ t x with hY
  set P₁ : ℝ → M → ℝ := fun t x =>
    Φ t x * (deriv (fun s => p s x) t + volumeRate e f t x * p t x) with hP₁
  set P₂ : ℝ → M → ℝ := fun t x => deriv (fun s => Φ s x) t * p t x with hP₂
  set Q₁ : ℝ → M → ℝ := fun t x => Φ t x * frameDiv (f t) (q t) x with hQ₁
  set Q₂ : ℝ → M → ℝ := fun t x => ∑ i, q t i x * frameDeriv (f t).toFun i (Φ t) x with hQ₂
  have hΦt := (contMDiff_timeDeriv hΦ).continuous
  have hΦx := fun i => (isSmoothFamily_frameDeriv hf hΦ i).continuous
  have cH : Continuous fun z : ℝ × M => (A + r * B) * H z.1 z.2 :=
    ((hΦt.abs.add (continuous_finsetSum _ fun i _ => (hΦx i).abs)).add
      (hΦ.continuous.div_const r)).const_mul _
  have cΦ := continuous_cylinderLaplacian hf hΦ
  have cF : Continuous fun z : ℝ × M => F z.1 z.2 :=
    hu.continuous.mul (cΦ.add (hΦ.continuous.const_mul K))
  have cX : Continuous fun z : ℝ × M => X z.1 z.2 :=
    hΦ.continuous.mul (continuous_cylinderLaplacian hf hu)
  have cY : Continuous fun z : ℝ × M => Y z.1 z.2 := hu.continuous.mul cΦ
  have cP₁ : Continuous fun z : ℝ × M => P₁ z.1 z.2 :=
    hΦ.continuous.mul ((contMDiff_timeDeriv hp).continuous.add
      ((isSmoothFamily_volumeRate hf).continuous.mul hp.continuous))
  have cP₂ : Continuous fun z : ℝ × M => P₂ z.1 z.2 := hΦt.mul hp.continuous
  have cQ₁ : Continuous fun z : ℝ × M => Q₁ z.1 z.2 :=
    hΦ.continuous.mul (continuous_finsetSum _ fun i _ =>
      (isSmoothFamily_frameDeriv hf (hq i) i).continuous.add
        ((continuous_frameDivergence_family hf i).mul (hq i).continuous))
  have cQ₂ : Continuous fun z : ℝ × M => Q₂ z.1 z.2 :=
    continuous_finsetSum _ fun i _ => (hq i).continuous.mul (hΦx i)
  have z₁ : (∫ t in a..b, ∫ x, (X t x - Y t x) ∂frameVolume (f t).toFun) = 0 := by
    rw [integral_strip_sub hf cX cY, sub_eq_zero]
    exact integral_mul_cylinderLaplacian hf hu hΦ ha ha' hb hb'
  have z₂ : (∫ t in a..b, ∫ x, (P₁ t x + P₂ t x) ∂frameVolume (f t).toFun) = 0 := by
    rw [integral_strip_add hf cP₁ cP₂, ← eq_neg_iff_add_eq_zero]
    exact integral_mul_timeDeriv hf hΦ hp ha hb
  have z₃ : (∫ t in a..b, ∫ x, (Q₁ t x + Q₂ t x) ∂frameVolume (f t).toFun) = 0 := by
    rw [integral_strip_add hf cQ₁ cQ₂, ← eq_neg_iff_add_eq_zero, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ =>
      integral_mul_frameDiv (f t) (contMDiff_slice hΦ t) fun i => contMDiff_slice (hq i) t
  have h : 0 ≤ ∫ t in a..b, ∫ x, ((F t x + (A + r * B) * H t x) +
      (((X t x - Y t x) - (P₁ t x + P₂ t x)) - (Q₁ t x + Q₂ t x)))
        ∂frameVolume (f t).toFun := by
    refine intervalIntegral.integral_nonneg hab fun t ht => integral_nonneg fun x => ?_
    obtain ⟨hpA, hqA, hle⟩ := hineq t ht x
    have e1 : P₂ t x ≤ A * |deriv (fun s => Φ s x) t| :=
      ((le_abs_self _).trans_eq (abs_mul _ _)).trans
        ((mul_le_mul_of_nonneg_left hpA (abs_nonneg _)).trans_eq (mul_comm _ _))
    have e2 : Q₂ t x ≤ A * ∑ i, |frameDeriv (f t).toFun i (Φ t) x| := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => ((le_abs_self _).trans_eq (abs_mul _ _)).trans
        (mul_le_mul_of_nonneg_right (hqA i) (abs_nonneg _))
    have e3 : B * Φ t x = r * B * (Φ t x / r) := by field_simp
    have e4 := mul_nonneg hA (div_nonneg (hΦ0 t x) hr.le)
    have e5 := mul_nonneg (mul_nonneg hr.le hB) (add_nonneg (abs_nonneg
      (deriv (fun s => Φ s x) t)) (Finset.sum_nonneg (s := Finset.univ) fun i _ =>
        abs_nonneg (frameDeriv (f t).toFun i (Φ t) x)))
    have e6 := mul_le_mul_of_nonneg_left hle (hΦ0 t x)
    simp only [hF, hH, hX, hY, hP₁, hQ₁, Pi.zero_apply] at e6 ⊢
    linarith
  rw [integral_strip_add hf (g := fun t x => F t x + (A + r * B) * H t x)
      (h := fun t x => ((X t x - Y t x) - (P₁ t x + P₂ t x)) - (Q₁ t x + Q₂ t x))
      (cF.add cH) (((cX.sub cY).sub (cP₁.add cP₂)).sub (cQ₁.add cQ₂)),
    integral_strip_sub hf (g := fun t x => (X t x - Y t x) - (P₁ t x + P₂ t x))
      (h := fun t x => Q₁ t x + Q₂ t x) ((cX.sub cY).sub (cP₁.add cP₂)) (cQ₁.add cQ₂),
    integral_strip_sub hf (g := fun t x => X t x - Y t x) (h := fun t x => P₁ t x + P₂ t x)
      (cX.sub cY) (cP₁.add cP₂), z₁, z₂, z₃,
    integral_strip_add hf (h := fun t x => (A + r * B) * H t x) cF cH] at h
  simpa [integral_const_mul, intervalIntegral.integral_const_mul, hF, hH] using h

omit hf [T2Space M] in
/-- Where the square distance to a point is small a continuous function is nearly its value at
the point. -/
theorem exists_radius_nearly {C r₁ c t₀ : ℝ} {x₀ : M} {D : M → ℝ}
    (hDx : IsSquareDistance f C r₁ c t₀ x₀ D) {u : ℝ → M → ℝ} (hu : IsSmoothFamily u)
    {r η : ℝ} (hr : 0 < r) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ r / 2 ∧ ∀ t x, |t - t₀| ≤ ε / 2 → D x ≤ (ε / 2) ^ 2 →
      u t₀ x₀ - η ≤ u t x := by
  have hS : IsCompact ((Icc (t₀ - r) (t₀ + r) ×ˢ (univ : Set M)) ∩
      {p | u p.1 p.2 ≤ u t₀ x₀ - η}) :=
    (isCompact_Icc.prod isCompact_univ).inter_right (isClosed_le hu.continuous continuous_const)
  have hqc : Continuous fun p : ℝ × M => (p.1 - t₀) ^ 2 + D p.2 :=
    ((continuous_fst.sub continuous_const).pow 2).add (hDx.smooth.continuous.comp continuous_snd)
  obtain ⟨m, hm, hmS⟩ := hS.exists_forall_le' (a := (0 : ℝ)) hqc.continuousOn
    fun p hp => (add_nonneg (sq_nonneg (p.1 - t₀)) (hDx.nonneg p.2)).lt_of_ne fun h0 => by
      obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (hDx.nonneg _)).1 h0.symm
      have hp2 : u p.1 p.2 ≤ u t₀ x₀ - η := hp.2
      rw [sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1),
        (hDx.eq_zero_iff _).1 h2] at hp2
      linarith
  refine ⟨min (r / 2) (√m), by positivity, min_le_left _ _, fun t x ht hx => ?_⟩
  by_contra hlt
  have hsm : (min (r / 2) √m) ^ 2 ≤ m := by
    calc (min (r / 2) √m) ^ 2 ≤ √m ^ 2 := pow_le_pow_left₀ (by positivity) (min_le_right _ _) 2
      _ = m := Real.sq_sqrt hm.le
  have htI : t ∈ Icc (t₀ - r) (t₀ + r) := by
    have := abs_le.1 (ht.trans (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two))
    constructor <;> linarith
  have hq := hmS (t, x) ⟨⟨htI, trivial⟩, (not_le.1 hlt).le⟩
  have h2 : (t - t₀) ^ 2 ≤ (min (r / 2) √m / 2) ^ 2 := sq_le_sq.2 (by
    rwa [abs_of_nonneg (by positivity : 0 ≤ min (r / 2) √m / 2)])
  simp only at hq
  nlinarith

omit hf [T2Space M] [CompactSpace M] in
/-- The parametrix on the cylinder is smooth. -/
theorem isSmoothFamily_parametrix {C C' K r₁ c r ε t₀ : ℝ} {x₀ : M} {D : M → ℝ}
    (hDx : IsSquareDistance f C' r₁ c t₀ x₀ D) (hε : 0 < ε) :
    IsSmoothFamily fun t x => parametrix C K r ε ((t - t₀) ^ 2 + D x) := fun p =>
  (contDiffAt_parametrix (q := (p.1 - t₀) ^ 2 + D p.2) (by
    have := hDx.nonneg p.2
    positivity)).contMDiffAt.comp p
      (((contMDiff_fst.sub contMDiff_const).pow 2).add (hDx.smooth.comp contMDiff_snd) p)

omit hf [T2Space M] [CompactSpace M] in
/-- At the ends of the strip the parametrix and its derivative in time vanish. -/
theorem parametrix_ends {C C' K r₁ c r ε t₀ t : ℝ} {x₀ : M} {D : M → ℝ}
    (hDx : IsSquareDistance f C' r₁ c t₀ x₀ D) (hr : 0 < r) (hε : 0 < ε)
    (ht : (t - t₀) ^ 2 = r ^ 2) (x : M) :
    parametrix C K r ε ((t - t₀) ^ 2 + D x) = 0 ∧
      deriv (fun s => parametrix C K r ε ((s - t₀) ^ 2 + D x)) t = 0 := by
  obtain ⟨h0, h1, -⟩ := parametrix_eq_zero (C := C) (K := K) (ε := ε) hr
    (le_add_of_le_of_nonneg ht.ge (hDx.nonneg x))
  refine ⟨h0, ?_⟩
  have hq : HasDerivAt (fun s : ℝ => (s - t₀) ^ 2 + D x) (2 * (t - t₀)) t := by
    simpa using (((hasDerivAt_id t).sub_const t₀).pow 2).add_const (D x)
  have hs : 0 < (t - t₀) ^ 2 + D x + ε ^ 2 := by
    have := hDx.nonneg x
    positivity
  refine ((((contDiffAt_parametrix hs).differentiableAt (by simp)).hasDerivAt).comp t
    hq).deriv.trans ?_
  rw [h1, zero_mul]

omit hf [T2Space M] [CompactSpace M] in
/-- **The parametrix is a supersolution on the cylinder**, strict at the pole, and it controls
itself and its first derivatives. -/
theorem exists_parametrix_estimates : ∃ C₁ C₄ : ℝ, 0 < C₁ ∧ 0 ≤ C₄ ∧
    ∀ (f : ℝ → OrientedFrame o) (C₀ r₁ c r K ε t₀ : ℝ) (x₀ : M) (D : M → ℝ),
      IsSquareDistance f C₀ r₁ c t₀ x₀ D →
      0 ≤ C₀ → (∀ t x, |t - t₀| ≤ r → |volumeRate e f t x| ≤ C₀) →
      0 ≤ K → 0 < r → r ≤ r₁ → 3 * C₀ * r ≤ 1 / 8 → K * r ^ 2 ≤ 1 / 4 →
      0 < ε → ε ≤ r / 2 → ∀ t x,
        let Φ : ℝ → M → ℝ := fun t x => parametrix (3 * C₀) K r ε ((t - t₀) ^ 2 + D x)
        0 ≤ Φ t x ∧
          cylinderLaplacian e f Φ t x + K * Φ t x ≤ C₁ / r ^ 4 -
            (if (t - t₀) ^ 2 + D x < r ^ 2 / 4 then
              8 * ε ^ 2 / ((t - t₀) ^ 2 + D x + ε ^ 2) ^ 3 else 0) ∧
          |deriv (fun s => Φ s x) t| + ∑ b, |frameDeriv (f t).toFun b (Φ t) x| + Φ t x / r ≤
            C₄ * r * ({y | D y < r ^ 2}.indicator (fun _ => C₁ / r ^ 4) x -
              cylinderLaplacian e f Φ t x) := by
  obtain ⟨C₁, hC₁, hG⟩ := exists_parametrix_le
  obtain ⟨C₃, hC₃, hS⟩ := exists_parametrix_size_le
  refine ⟨C₁, 96 * C₃, hC₁, by positivity, fun f C₀ r₁ c r K ε t₀ x₀ D hDx hC₀ hκ hK hr hrr hCr
    hKr hε hεr t x => ?_⟩
  intro Φ
  set C₂ := 3 * C₀ with hC₂_def
  have hC₂ : 0 ≤ C₂ := by positivity
  set G := parametrix C₂ K r ε
  have hGs : ∀ t x, ContDiffAt ℝ ∞ G ((t - t₀) ^ 2 + D x) := fun t x =>
    contDiffAt_parametrix (by
      have := hDx.nonneg x
      positivity)
  set q := (t - t₀) ^ 2 + D x with hq_def
  have hq0 : 0 ≤ q := add_nonneg (sq_nonneg _) (hDx.nonneg x)
  have hε2 : ε ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hε.le (by linarith) 2
  set P := 4 * (t - t₀) ^ 2 + ∑ i, frameDeriv (f t).toFun i D x ^ 2
  set T := 2 + volumeRate e f t x * (2 * (t - t₀)) + frameLaplacian (f t) D x
  have hgg : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun z => (t - t₀) ^ 2 + D z :=
    contMDiff_const.add hDx.smooth
  have hder : ∀ i, frameDeriv (f t).toFun i (fun z => (t - t₀) ^ 2 + D z) =
      frameDeriv (f t).toFun i D := fun i => funext fun z => by
    rw [frameDeriv_fun_add (f t).toFun i ((contMDiff_const (n := ∞)).mdifferentiableAt (by simp))
      (hDx.smooth.mdifferentiableAt (by simp)), frameDeriv_fun_const, zero_add]
  have hdt : deriv (fun s => Φ s x) t = deriv G q * (2 * (t - t₀)) := by
    have h : HasDerivAt (fun s : ℝ => (s - t₀) ^ 2 + D x) (2 * (t - t₀)) t := by
      simpa using (((hasDerivAt_id t).sub_const t₀).pow 2).add_const (D x)
    exact (((hGs t x).differentiableAt (by simp)).hasDerivAt.comp t h).deriv
  have hdx : ∀ i, frameDeriv (f t).toFun i (Φ t) x = deriv G q * frameDeriv (f t).toFun i D x :=
    fun i =>
    (frameDeriv_comp_hasDerivAt (f t) i ((hGs t x).differentiableAt (by simp)).hasDerivAt
      (hgg.mdifferentiableAt (by simp))).trans (by rw [hder])
  have hL : cylinderLaplacian e f Φ t x = deriv (deriv G) q * P + deriv G q * T := by
    rw [cylinderLaplacian, hdt, deriv_deriv_comp_sq t₀ (D x) (fun s => hGs s x),
      show Φ t = fun z => G ((fun z => (t - t₀) ^ 2 + D z) z) from rfl,
      frameLaplacian_comp (f t) hgg (fun z => hGs t z)]
    simp only [frameLaplacian, hder, P, T, q]
    ring
  have hsub : q < r ^ 2 → D x < r ^ 2 ∧ √(D x) ≤ √q ∧ (t - t₀) ^ 2 + D x < r₁ ^ 2 := fun hlt =>
    ⟨lt_of_le_of_lt (le_add_of_nonneg_left (sq_nonneg _)) hlt,
      Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)),
      hlt.trans_le (pow_le_pow_left₀ hr.le hrr 2)⟩
  have hkey := hG C₂ K r ε q P T hC₂ hK hr hCr hKr hε.ne' hε2 hq0 fun hlt => by
      obtain ⟨-, -, hDlt⟩ := hsub hlt
      have hqn : 0 ≤ q * √q := mul_nonneg hq0 (Real.sqrt_nonneg _)
      refine ⟨?_, ?_⟩
      · rw [show P - 4 * q = ∑ i, frameDeriv (f t).toFun i D x ^ 2 - 4 * D x by
          simp only [P, q]; ring]
        exact (hDx.gradient t x hDlt).trans
          (mul_le_mul_of_nonneg_right (by linarith) hqn)
      · rw [show T - 8 = volumeRate e f t x * (2 * (t - t₀)) +
          (frameLaplacian (f t) D x - 6) by simp only [T]; ring]
        have hts : |t - t₀| ≤ √q := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (hDx.nonneg x))
        have htr : |t - t₀| ≤ r := hts.trans (Real.sqrt_le_iff.2 ⟨hr.le, hlt.le⟩)
        refine (abs_add_le _ _).trans ((add_le_add ?_ (hDx.laplace t x hDlt)).trans_eq
          (show 2 * C₀ * √q + C₀ * √q = C₂ * √q by rw [hC₂_def]; ring))
        rw [abs_mul, abs_mul, abs_two]
        calc |volumeRate e f t x| * (2 * |t - t₀|) ≤ C₀ * (2 * √q) := by
              gcongr
              exact hκ t x htr
          _ = 2 * C₀ * √q := by ring
  rw [← hL] at hkey
  have hwpos : 0 < q + ε ^ 2 := by positivity
  set w := √(q + ε ^ 2)
  have hw : 0 < w := Real.sqrt_pos.2 hwpos
  have hpole : 0 ≤ r⁻¹ / 8 / ((q + ε ^ 2) * w) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rcases lt_or_ge q (r ^ 2) with h | h
    · exact (hS C₂ K r ε q hC₂ hK hr hCr hKr hε.ne' hε2 hq0 h).1
    · exact (parametrix_eq_zero hr h).1.ge
  · refine hkey.trans (sub_le_sub_right ?_ _)
    split_ifs
    · linarith
    · positivity
  rw [hdt]
  simp only [hdx]
  show |deriv G q * (2 * (t - t₀))| + ∑ b, |deriv G q * frameDeriv (f t).toFun b D x| + G q / r ≤ _
  rcases le_or_gt (r ^ 2) q with h | h
  · obtain ⟨h0, h1, -⟩ := parametrix_eq_zero (C := C₂) (K := K) (ε := ε) hr h
    have hnn : 0 ≤ {y | D y < r ^ 2}.indicator (fun _ => C₁ / r ^ 4) x :=
      indicator_nonneg (fun _ _ => by positivity) x
    have hr4 : ¬q < r ^ 2 / 4 := by linarith [sq_pos_of_pos hr]
    have h0' : parametrix C₂ K r ε q = 0 := h0
    rw [h0', if_neg h.not_gt, if_neg hr4, mul_zero, add_zero, sub_zero] at hkey
    rw [show deriv G q = 0 from h1, show G q = 0 from h0]
    simp only [zero_mul, abs_zero, Finset.sum_const_zero, add_zero, zero_div]
    exact mul_nonneg (by positivity) (by linarith)
  obtain ⟨hDr, hsq, hDlt⟩ := hsub h
  obtain ⟨hΦ0, hΦ1, hΦ2⟩ := hS C₂ K r ε q hC₂ hK hr hCr hKr hε.ne' hε2 hq0 h
  rw [indicator_of_mem (show x ∈ {y | D y < r ^ 2} from hDr)]
  have hqw : √q ≤ w := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
  have ht2 : |t - t₀| ≤ w := by
    rw [← Real.sqrt_sq_eq_abs]
    exact (Real.sqrt_le_sqrt (le_add_of_nonneg_right (hDx.nonneg x))).trans hqw
  have hDi : ∀ i, |frameDeriv (f t).toFun i D x| ≤ 3 * w := fun i => by
    have hg := (abs_le.1 (hDx.gradient t x hDlt)).2
    have hCs : C₀ * √q ≤ 1 / 8 := (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_iff.2 ⟨hr.le, h.le⟩) hC₀).trans (by
        nlinarith [mul_nonneg hC₀ hr.le])
    have hD9 : frameDeriv (f t).toFun i D x ^ 2 ≤ 9 * q := by
      have h2 := mul_le_mul_of_nonneg_left hCs hq0
      have h3 := Finset.single_le_sum (f := fun j => frameDeriv (f t).toFun j D x ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      linarith [hDx.nonneg x, sq_nonneg (t - t₀)]
    calc |frameDeriv (f t).toFun i D x| ≤ √(9 * q) := Real.abs_le_sqrt hD9
      _ = 3 * √q := by
        rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      _ ≤ 3 * w := by linarith
  have hinv : 1 / ((q + ε ^ 2) * w) ≤ 8 * r * (C₁ / r ^ 4 - cylinderLaplacian e f Φ t x) := by
    rw [if_pos h] at hkey
    have hrest : r⁻¹ / 8 / ((q + ε ^ 2) * w) ≤ C₁ / r ^ 4 - cylinderLaplacian e f Φ t x := by
      have h0 := mul_nonneg hK hΦ0
      split_ifs at hkey with h4
      · have : 0 ≤ 8 * ε ^ 2 / (q + ε ^ 2) ^ 3 := by positivity
        linarith
      · linarith
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left hrest (by positivity : 0 ≤ 8 * r))
    field_simp
  have h1 : |deriv G q * (2 * (t - t₀))| ≤ 2 * (|deriv G q| * w) := by
    rw [abs_mul, abs_mul, abs_two]
    linarith [mul_le_mul_of_nonneg_left ht2 (abs_nonneg (deriv G q))]
  have h2 : ∑ b, |deriv G q * frameDeriv (f t).toFun b D x| ≤ 9 * (|deriv G q| * w) := by
    refine (Finset.sum_le_sum fun b _ => ?_).trans_eq (b := ∑ _b : Fin 3, 3 * (|deriv G q| * w))
      (by simp; ring)
    rw [abs_mul]
    linarith [mul_le_mul_of_nonneg_left (hDi b) (abs_nonneg (deriv G q))]
  have h3 : G q / r ≤ C₃ * (1 / ((q + ε ^ 2) * w)) := by
    rw [div_le_iff₀ hr]
    exact hΦ1.trans_eq (by ring)
  have h4 : |deriv G q| * w ≤ C₃ * (1 / ((q + ε ^ 2) * w)) := hΦ2.trans_eq (by ring)
  linarith [mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ 12 * C₃)]

omit hf [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
/-- The supersolution weighted by `u`, below its mass at the pole. -/
theorem mul_cylinderLaplacian_parametrix_le {C₁ r K ε η : ℝ} {x₀ : M} {D : M → ℝ}
    (hD : ∀ x, 0 ≤ D x) {Φ : ℝ → M → ℝ} (hε : 0 < ε) (hεr : ε ≤ r / 2)
    {u : ℝ → M → ℝ} (hu0 : ∀ t x, 0 ≤ u t x) (t₀ : ℝ)
    (hεu : ∀ t x, |t - t₀| ≤ ε / 2 → D x ≤ (ε / 2) ^ 2 → u t₀ x₀ - η ≤ u t x) {t : ℝ} {x : M}
    (hbound : cylinderLaplacian e f Φ t x + K * Φ t x ≤ C₁ / r ^ 4 -
      (if (t - t₀) ^ 2 + D x < r ^ 2 / 4 then
        8 * ε ^ 2 / ((t - t₀) ^ 2 + D x + ε ^ 2) ^ 3 else 0)) :
    u t x * (cylinderLaplacian e f Φ t x + K * Φ t x) ≤
      C₁ / r ^ 4 * u t x - (Icc (t₀ - ε / 2) (t₀ + ε / 2)).indicator
        (fun _ => {x | D x ≤ (ε / 2) ^ 2}.indicator (fun _ => (ε ^ 4)⁻¹ * (u t₀ x₀ - η)) x) t := by
  set S : Set M := {x | D x ≤ (ε / 2) ^ 2}
  have := hD x
  refine (mul_le_mul_of_nonneg_left hbound (hu0 t x)).trans ?_
  rw [mul_sub, mul_comm (u t x)]
  refine sub_le_sub_left ?_ _
  by_cases hS' : t ∈ Icc (t₀ - ε / 2) (t₀ + ε / 2) ∧ x ∈ S
  · have htε : |t - t₀| ≤ ε / 2 := abs_le.2 ⟨by linarith [hS'.1.1], by linarith [hS'.1.2]⟩
    have ht2 : (t - t₀) ^ 2 ≤ (ε / 2) ^ 2 := sq_le_sq.2 (by
      rwa [abs_of_nonneg (by positivity : 0 ≤ ε / 2)])
    have hxS : D x ≤ (ε / 2) ^ 2 := hS'.2
    rw [indicator_of_mem hS'.1, indicator_of_mem hS'.2, if_pos (by nlinarith),
      mul_comm (ε ^ 4)⁻¹]
    refine mul_le_mul (hεu t x htε hxS) ?_ (by positivity) (hu0 t x)
    rw [le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
    calc ((t - t₀) ^ 2 + D x + ε ^ 2) ^ 3 ≤ (2 * ε ^ 2) ^ 3 :=
          pow_le_pow_left₀ (by positivity) (by nlinarith) 3
      _ = ε ^ 4 * (8 * ε ^ 2) := by ring
  · have h0 : (Icc (t₀ - ε / 2) (t₀ + ε / 2)).indicator
        (fun _ => S.indicator (fun _ => (ε ^ 4)⁻¹ * (u t₀ x₀ - η)) x) t = 0 := by
      rw [indicator_apply_eq_zero]
      intro ht
      exact indicator_of_notMem (fun hx => hS' ⟨ht, hx⟩) _
    rw [h0]
    refine mul_nonneg (hu0 t x) ?_
    split_ifs <;> positivity

omit hf [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
/-- The rate of the volume of a family of a parameter and a time is continuous. -/
theorem continuous_volumeRate_family {g : ℝ → ℝ → OrientedFrame o}
    (hg : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
      fun z : (ℝ × ℝ) × M => frameMatrix e.isFrame (g z.1.1 z.1.2).toFun z.2 a b) :
    Continuous fun z : (ℝ × ℝ) × M => volumeRate e (g z.1.1) z.1.2 z.2 := by
  have hdet : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
      fun z : (ℝ × ℝ) × M => (frameMatrix e.isFrame (g z.1.1 z.1.2).toFun z.2).det := by
    simp only [Matrix.det_fin_three]
    exact ((((((hg 0 0).mul (hg 1 1)).mul (hg 2 2)).sub (((hg 0 0).mul (hg 1 2)).mul (hg 2 1))).sub
      (((hg 0 1).mul (hg 1 0)).mul (hg 2 2))).add (((hg 0 1).mul (hg 1 2)).mul (hg 2 0))).add
        (((hg 0 2).mul (hg 1 0)).mul (hg 2 1)) |>.sub (((hg 0 2).mul (hg 1 1)).mul (hg 2 0))
  have hρ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
      fun z : (ℝ × ℝ) × M => frameRatio e.isFrame (g z.1.1 z.1.2).toFun z.2 := fun z => by
    have h0 : (frameMatrix e.isFrame (g z.1.1 z.1.2).toFun z.2).det ≠ 0 :=
      (isUnit_det_frameMatrix e.isFrame (g z.1.1 z.1.2).isFrame z.2).ne_zero
    exact ContDiffAt.comp_contMDiffAt (f := fun z : (ℝ × ℝ) × M =>
      (frameMatrix e.isFrame (g z.1.1 z.1.2).toFun z.2).det)
        ((contDiffAt_abs h0).inv (abs_pos.2 h0).ne') (hdet z)
  exact (contMDiff_deriv_parameterFamily
    (F := fun s t x => frameRatio e.isFrame (g s t).toFun x) hρ).continuous.div₀ hρ.continuous
      fun z => (frameRatio_pos e.isFrame (g z.1.1 z.1.2).isFrame z.2).ne'

omit hf in
/-- **The supersolution and its first derivatives are small in mean**, with constants which serve
all families. -/
theorem exists_integral_error_le : ∃ C₁ C₅ : ℝ, 0 < C₁ ∧ 0 ≤ C₅ ∧
    ∀ f : ℝ → OrientedFrame o,
      (∀ a b, IsSmoothFamily fun t x => frameMatrix e.isFrame (f t).toFun x a b) →
    ∀ (C₀ r₁ c r K ε t₀ : ℝ) (x₀ : M) (D : M → ℝ), IsSquareDistance f C₀ r₁ c t₀ x₀ D →
      0 ≤ C₀ → (∀ t x, |t - t₀| ≤ r → |volumeRate e f t x| ≤ C₀) →
      0 ≤ K → 0 < r → r ≤ r₁ → 3 * C₀ * r ≤ 1 / 8 → K * r ^ 2 ≤ 1 / 4 →
      0 < ε → ε ≤ r / 2 →
        let Φ : ℝ → M → ℝ := fun t x => parametrix (3 * C₀) K r ε ((t - t₀) ^ 2 + D x)
        (∀ t x, 0 ≤ Φ t x ∧ cylinderLaplacian e f Φ t x + K * Φ t x ≤ C₁ / r ^ 4 -
          (if (t - t₀) ^ 2 + D x < r ^ 2 / 4 then
            8 * ε ^ 2 / ((t - t₀) ^ 2 + D x + ε ^ 2) ^ 3 else 0)) ∧
        ∫ t in (t₀ - r)..(t₀ + r), ∫ x, (|deriv (fun s => Φ s x) t| +
          ∑ b, |frameDeriv (f t).toFun b (Φ t) x| + Φ t x / r) ∂frameVolume (f t).toFun ≤
            C₅ * C₀ * r := by
  obtain ⟨C₁, C₄, hC₁, hC₄, hest⟩ := exists_parametrix_estimates (e := e)
  refine ⟨C₁, 2 * C₄ * C₁, hC₁, by positivity, fun f hf C₀ r₁ c r K ε t₀ x₀ D hDx hC₀ hκ hK hr
    hrr hCr hKr hε hεr => ?_⟩
  intro Φ
  have h := fun t x => hest f C₀ r₁ c r K ε t₀ x₀ D hDx hC₀ hκ hK hr hrr hCr hKr hε hεr t x
  refine ⟨fun t x => ⟨(h t x).1, (h t x).2.1⟩, ?_⟩
  have hab : t₀ - r ≤ t₀ + r := by linarith
  have hΦ : IsSmoothFamily Φ := isSmoothFamily_parametrix hDx hε
  have hH : Continuous fun p : ℝ × M => |deriv (fun s => Φ s p.2) p.1| +
      ∑ b, |frameDeriv (f p.1).toFun b (Φ p.1) p.2| + Φ p.1 p.2 / r :=
    ((contMDiff_timeDeriv hΦ).continuous.abs.add (continuous_finsetSum _ fun b _ =>
      (isSmoothFamily_frameDeriv hf hΦ b).continuous.abs)).add (hΦ.continuous.div_const r)
  have hcL := continuous_cylinderLaplacian hf hΦ
  have cH := continuous_integral_frameVolume hf (g := fun t x => |deriv (fun s => Φ s x) t| +
      ∑ b, |frameDeriv (f t).toFun b (Φ t) x| + Φ t x / r) hH
  have cL := continuous_integral_frameVolume hf
    (g := fun t x => cylinderLaplacian e f Φ t x) hcL
  have hend : ∀ t, (t - t₀) ^ 2 = r ^ 2 → ∀ x, Φ t x = 0 ∧ deriv (fun s => Φ s x) t = 0 :=
    fun t ht x => parametrix_ends hDx hr hε ht x
  have herr : ∀ t x, |deriv (fun s => Φ s x) t| + ∑ b, |frameDeriv (f t).toFun b (Φ t) x| +
      Φ t x / r ≤ C₄ * r * ({y | D y < r ^ 2}.indicator (fun _ => C₁ / r ^ 4) x -
        cylinderLaplacian e f Φ t x) := fun t x => (h t x).2.2
  clear_value Φ
  have hgreen : ∫ t in (t₀ - r)..(t₀ + r),
      ∫ x, cylinderLaplacian e f Φ t x ∂frameVolume (f t).toFun = 0 := by
    have h1 : IsSmoothFamily fun (_ : ℝ) (_ : M) => (1 : ℝ) := contMDiff_const
    have hgr := integral_mul_cylinderLaplacian hf h1 hΦ (a := t₀ - r) (b := t₀ + r)
      (fun x => (hend _ (by ring) x).1) (fun x => (hend _ (by ring) x).2)
      (fun x => (hend _ (by ring) x).1) (fun x => (hend _ (by ring) x).2)
    have hc : ∀ t b, frameDeriv (f t).toFun b (fun _ : M => (1 : ℝ)) = fun _ => 0 := fun t b =>
      funext (frameDeriv_fun_const (f t).toFun b 1)
    have hz : ∀ t x, cylinderLaplacian e f (fun _ _ => (1 : ℝ)) t x = 0 := fun t x => by
      simp [cylinderLaplacian, frameLaplacian, hc, frameDeriv_fun_const]
    simpa [hz] using hgr.symm
  set S : Set M := {y | D y < r ^ 2}
  have hSm : MeasurableSet S := (isOpen_lt hDx.smooth.continuous continuous_const).measurableSet
  have hslice : ∀ t, |t - t₀| ≤ r → ∫ x, (|deriv (fun s => Φ s x) t| +
      ∑ b, |frameDeriv (f t).toFun b (Φ t) x| + Φ t x / r) ∂frameVolume (f t).toFun ≤
      C₄ * r * (C₁ / r ^ 4 * (C₀ * r ^ 3) -
        ∫ x, cylinderLaplacian e f Φ t x ∂frameVolume (f t).toFun) := fun t ht => by
    have := isLocallyFiniteMeasure_frameVolume (f t).isFrame
    have : IsFiniteMeasure (frameVolume (f t).toFun) := CompactSpace.isFiniteMeasure
    have hint : ∀ {g : M → ℝ}, Continuous g → Integrable g (frameVolume (f t).toFun) := fun hg =>
      hg.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hii : Integrable (S.indicator fun _ => C₁ / r ^ 4) (frameVolume (f t).toFun) :=
      (integrable_const _).indicator hSm
    have hiL := hint (g := fun x => cylinderLaplacian e f Φ t x)
      (hcL.comp (continuous_const.prodMk continuous_id))
    have hvol : (frameVolume (f t).toFun).real S ≤ C₀ * r ^ 3 :=
      ENNReal.toReal_le_of_le_ofReal (by positivity)
        (hDx.volume_le t (ht.trans hrr) r hr hrr)
    refine (integral_mono (hint (hH.comp (continuous_const.prodMk continuous_id)))
      ((hii.sub hiL).const_mul _) fun x => herr t x).trans ?_
    rw [integral_const_mul, integral_sub' hii hiL, integral_indicator hSm, setIntegral_const,
      smul_eq_mul, mul_comm (Measure.real _ S)]
    refine mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) (by positivity)
    exact mul_le_mul_of_nonneg_left hvol (by positivity)
  refine (intervalIntegral.integral_mono_on hab (cH.intervalIntegrable _ _)
    (((continuous_const.sub cL).const_mul _).intervalIntegrable _ _) fun t ht => hslice t
      (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)).trans_eq ?_
  simp only [Pi.sub_apply]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    intervalIntegrable_const (cL.intervalIntegrable _ _), hgreen, intervalIntegral.integral_const,
    smul_eq_mul, sub_zero]
  field_simp
  ring

omit hf in
/-- **The mean value inequality** on the cylinder, at a scale small against `K`, uniformly over the
parameters of a family in a compact interval. -/
theorem exists_mean_value_of_small {g : ℝ → ℝ → OrientedFrame o}
    (hg : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
      fun z : (ℝ × ℝ) × M => frameMatrix e.isFrame (g z.1.1 z.1.2).toFun z.2 a b) (c d a b : ℝ) :
    ∃ C r₀ : ℝ, 0 < C ∧ 0 < r₀ ∧ ∀ σ ∈ Icc c d, let f := g σ
    ∀ (u p : ℝ → M → ℝ) (q : ℝ → Fin 3 → M → ℝ), IsSmoothFamily u → IsSmoothFamily p →
      (∀ i, IsSmoothFamily fun t => q t i) → (∀ t x, 0 ≤ u t x) →
      ∀ t₀ ∈ Icc a b, ∀ A B K r : ℝ, 0 ≤ A → 0 ≤ B → 0 ≤ K → 0 < r → r ≤ r₀ →
      K * r ^ 2 ≤ 1 / 4 →
      (∀ t ∈ Icc (t₀ - r) (t₀ + r), ∀ x, |p t x| ≤ A ∧ (∀ i, |q t i x| ≤ A) ∧
        deriv (fun s => p s x) t + volumeRate e f t x * p t x + frameDiv (f t) (q t) x - B -
          K * u t x ≤ cylinderLaplacian e f u t x) →
      ∀ x, u t₀ x ≤ C * ((r ^ 4)⁻¹ * (∫ t in (t₀ - r)..(t₀ + r),
        ∫ y, u t y ∂frameVolume (f t).toFun) + r * A + r ^ 2 * B) := by
  obtain ⟨Cd, r₁, κ, hCd, hr₁, hκp, hD⟩ := exists_isSquareDistance e hg c d a b
  obtain ⟨κ₀, hκ₀⟩ := (((isCompact_Icc (a := c) (b := d)).prod
    (isCompact_Icc (a := a - 1) (b := b + 1))).prod
    (isCompact_univ (X := M))).exists_bound_of_continuousOn
      (continuous_volumeRate_family hg).continuousOn
  obtain ⟨C₁, C₅, hC₁, hC₅, hG'⟩ := exists_integral_error_le (e := e)
  set C₀ := max Cd |κ₀|
  have hC₀ : 0 ≤ C₀ := le_max_of_le_left hCd
  refine ⟨8 * (C₁ + C₅ * C₀) / κ, min (min r₁ 1) (1 / (24 * (C₀ + 1))), by positivity,
    by positivity, fun σ hσ => ?_⟩
  intro f u p q hu hp hq hu0 t₀ ht₀ A B K r hA hB hK hr hrr hKr hineq x₀
  have hf : ∀ a b, IsSmoothFamily fun t x => frameMatrix e.isFrame (f t).toFun x a b :=
    fun a b => isSmoothFamily_member (F := fun s t x => frameMatrix e.isFrame (g s t).toFun x a b)
      (hg a b) σ
  have hG := hG' f hf
  obtain ⟨D, hD'⟩ := hD σ hσ t₀ ht₀ x₀
  rename' κ => c, hκp => hc
  have hDx := hD'.mono (C' := C₀) (le_max_left _ _) hr₁.le le_rfl le_rfl
  have hrr₁ : r ≤ r₁ := hrr.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr1 : r ≤ 1 := hrr.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hCr : 3 * C₀ * r ≤ 1 / 8 := by
    have h := (le_div_iff₀ (by positivity)).1 (hrr.trans (min_le_right _ _))
    nlinarith
  have hκ : ∀ t x, |t - t₀| ≤ r → |volumeRate e f t x| ≤ C₀ := fun t x ht =>
    ((hκ₀ ((σ, t), x) ⟨⟨hσ, by linarith [(abs_le.1 ht).1, ht₀.1],
      by linarith [(abs_le.1 ht).2, ht₀.2]⟩,
      trivial⟩).trans (le_abs_self _)).trans (le_max_right _ _)
  have hUc := continuous_integral_frameVolume hf hu.continuous
  have hab : t₀ - r ≤ t₀ + r := by linarith
  set U := ∫ t in (t₀ - r)..(t₀ + r), ∫ y, u t y ∂frameVolume (f t).toFun with hU
  have hU0 : 0 ≤ U := intervalIntegral.integral_nonneg hab fun t _ => integral_nonneg (hu0 t)
  refine le_of_forall_pos_le_add fun η hη => ?_
  rcases le_or_gt (u t₀ x₀) η with hsmall | hbig
  · exact hsmall.trans (le_add_of_nonneg_left (by positivity))
  obtain ⟨ε, hε, hεr, hεu⟩ := exists_radius_nearly hDx hu hr hη
  obtain ⟨hpt₀, herr⟩ := hG C₀ r₁ c r K ε t₀ x₀ D hDx hC₀ hκ hK hr hrr₁ hCr hKr hε hεr
  set Φ : ℝ → M → ℝ := fun t x => parametrix (3 * C₀) K r ε ((t - t₀) ^ 2 + D x)
  have hΦ : IsSmoothFamily Φ := isSmoothFamily_parametrix hDx hε
  have hΦ0 : ∀ t x, 0 ≤ Φ t x := fun t x => (hpt₀ t x).1
  have hends : ∀ t, (t - t₀) ^ 2 = r ^ 2 → ∀ x, Φ t x = 0 ∧ deriv (fun s => Φ s x) t = 0 :=
    fun t ht x => parametrix_ends hDx hr hε ht x
  have hL := continuous_cylinderLaplacian hf hΦ
  have cA := continuous_integral_frameVolume hf
    (g := fun t x => u t x * (cylinderLaplacian e f Φ t x + K * Φ t x))
    (hu.continuous.mul (hL.add (hΦ.continuous.const_mul K)))
  -- the integral against the parametrix exceeds the error terms
  have hzero : 0 ≤ (∫ t in (t₀ - r)..(t₀ + r),
      ∫ x, u t x * (cylinderLaplacian e f Φ t x + K * Φ t x) ∂frameVolume (f t).toFun) +
        (A + r * B) * (C₅ * C₀ * r) := by
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left herr (by positivity)))
    exact integral_test_nonneg hf hu hp hq hΦ hΦ0 hab hA hB hr
      (fun x => (hends _ (by ring) x).1) (fun x => (hends _ (by ring) x).2)
      (fun x => (hends _ (by ring) x).1) (fun x => (hends _ (by ring) x).2) hineq
  -- the pointwise inequality, integrated over the slices
  set S : Set M := {x | D x ≤ (ε / 2) ^ 2}
  have hSm : MeasurableSet S := (isClosed_le hDx.smooth.continuous continuous_const).measurableSet
  set J := Icc (t₀ - ε / 2) (t₀ + ε / 2)
  set a' := (ε ^ 4)⁻¹ * (u t₀ x₀ - η)
  set c₀ := a' * (c * (ε / 2) ^ 3)
  have ha : 0 ≤ a' := mul_nonneg (by positivity) (by linarith)
  have hpt := fun t x => mul_cylinderLaplacian_parametrix_le (e := e) (f := f) hDx.nonneg hε hεr
    hu0 t₀ hεu (hpt₀ t x).2
  have hslice : ∀ t, ∫ x, u t x * (cylinderLaplacian e f Φ t x + K * Φ t x)
      ∂frameVolume (f t).toFun ≤
      C₁ / r ^ 4 * (∫ y, u t y ∂frameVolume (f t).toFun) -
        J.indicator (fun _ => c₀) t := fun t => by
    have := isLocallyFiniteMeasure_frameVolume (f t).isFrame
    have : IsFiniteMeasure (frameVolume (f t).toFun) := CompactSpace.isFiniteMeasure
    have hint : ∀ {g : M → ℝ}, Continuous g → Integrable g (frameVolume (f t).toFun) := fun hg =>
      hg.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hiu := (hint (contMDiff_slice hu t).continuous).const_mul (C₁ / r ^ 4)
    have hUK : Continuous fun x => u t x * (cylinderLaplacian e f Φ t x + K * Φ t x) :=
      (hu.continuous.mul (hL.add
        (hΦ.continuous.const_mul K))).comp (continuous_const.prodMk continuous_id)
    by_cases ht : t ∈ J
    · have hii : Integrable (S.indicator fun _ => a') (frameVolume (f t).toFun) :=
        (integrable_const a').indicator hSm
      have hvol : c * (ε / 2) ^ 3 ≤ (frameVolume (f t).toFun).real S :=
        (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1
          (hDx.volume_ge t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) (ε / 2)
            (by positivity) (by linarith))
      refine (integral_mono (hint hUK) (hiu.sub hii) fun x => ?_).trans ?_
      · exact (hpt t x).trans_eq (congrArg (C₁ / r ^ 4 * u t x - ·)
          (indicator_of_mem (show t ∈ Icc (t₀ - ε / 2) (t₀ + ε / 2) from ht) _))
      · simp only [Pi.sub_apply]
        rw [integral_sub hiu hii, integral_const_mul, integral_indicator hSm, setIntegral_const,
          indicator_of_mem ht, smul_eq_mul, mul_comm _ a']
        exact sub_le_sub_left (mul_le_mul_of_nonneg_left hvol ha) _
    · rw [indicator_of_notMem ht, sub_zero, ← integral_const_mul]
      refine integral_mono (hint hUK) hiu fun x => (hpt t x).trans_eq ?_
      rw [indicator_of_notMem (show t ∉ Icc (t₀ - ε / 2) (t₀ + ε / 2) from ht), sub_zero]
  have hJ : IntervalIntegrable (J.indicator fun _ => c₀) volume (t₀ - r) (t₀ + r) :=
    ((integrableOn_const (C := c₀) (hs := measure_Icc_lt_top.ne)).integrable_indicator
      measurableSet_Icc).intervalIntegrable
  have hfin := hzero.trans (add_le_add (intervalIntegral.integral_mono_on hab
    (cA.intervalIntegrable _ _) (((hUc.const_mul _).intervalIntegrable _ _).sub hJ)
    fun t _ => hslice t) le_rfl)
  have hsubI : J ⊆ Ioc (t₀ - r) (t₀ + r) := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [intervalIntegral.integral_sub ((hUc.const_mul _).intervalIntegrable _ _) hJ,
    intervalIntegral.integral_const_mul, ← hU,
    intervalIntegral.integral_of_le hab (f := J.indicator _),
    setIntegral_indicator measurableSet_Icc,
    inter_eq_right.2 hsubI, setIntegral_const, Real.volume_real_Icc_of_le (by linarith),
    smul_eq_mul] at hfin
  have hc₀ : (t₀ + ε / 2 - (t₀ - ε / 2)) * c₀ = (u t₀ x₀ - η) * (c / 8) := by
    simp only [c₀, a']
    field_simp
    ring
  rw [hc₀] at hfin
  rw [← sub_le_iff_le_add, show 8 * (C₁ + C₅ * C₀) / c *
    ((r ^ 4)⁻¹ * U + r * A + r ^ 2 * B) = (C₁ + C₅ * C₀) *
      ((r ^ 4)⁻¹ * U + r * A + r ^ 2 * B) / (c / 8) by field_simp,
    le_div_iff₀ (by positivity)]
  have h1 : 0 ≤ C₁ * (r * A + r ^ 2 * B) := by positivity
  have h2 : 0 ≤ C₅ * C₀ * ((r ^ 4)⁻¹ * U) := by positivity
  have h3 : C₁ / r ^ 4 * U = C₁ * ((r ^ 4)⁻¹ * U) := by ring
  linarith

omit hf in
/-- **The mean value inequality on the cylinder**, in divergence form, uniformly over the
parameters of a family in a compact interval. -/
theorem exists_mean_value_parameterFamily {g : ℝ → ℝ → OrientedFrame o}
    (hg : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
      fun z : (ℝ × ℝ) × M => frameMatrix e.isFrame (g z.1.1 z.1.2).toFun z.2 a b) (c d a b : ℝ) :
    ∃ C r₀ : ℝ, 0 < C ∧ 0 < r₀ ∧ ∀ σ ∈ Icc c d, let f := g σ
    ∀ (u p : ℝ → M → ℝ) (q : ℝ → Fin 3 → M → ℝ), IsSmoothFamily u → IsSmoothFamily p →
      (∀ i, IsSmoothFamily fun t => q t i) → (∀ t x, 0 ≤ u t x) →
      ∀ t₀ ∈ Icc a b, ∀ A B K r : ℝ, 0 ≤ A → 0 ≤ B → 0 ≤ K → 0 < r → r ≤ r₀ →
      (∀ t ∈ Icc (t₀ - r) (t₀ + r), ∀ x, |p t x| ≤ A ∧ (∀ i, |q t i x| ≤ A) ∧
        deriv (fun s => p s x) t + volumeRate e f t x * p t x + frameDiv (f t) (q t) x - B -
          K * u t x ≤ cylinderLaplacian e f u t x) →
      ∀ x, u t₀ x ≤ C * (((r ^ 4)⁻¹ + K ^ 2) * (∫ t in (t₀ - r)..(t₀ + r),
        ∫ y, u t y ∂frameVolume (f t).toFun) + r * A + r ^ 2 * B) := by
  obtain ⟨C, r₀, hC, hr₀, h'⟩ := exists_mean_value_of_small hg c d a b
  refine ⟨32 * C, r₀, by positivity, hr₀,
    fun σ hσ => ?_⟩
  intro f u p q hu hp hq hu0 t₀ ht₀ A B K r hA hB hK hr hrr hineq x
  have hf : ∀ a b, IsSmoothFamily fun t x => frameMatrix e.isFrame (f t).toFun x a b :=
    fun a b => isSmoothFamily_member (F := fun s t x => frameMatrix e.isFrame (g s t).toFun x a b)
      (hg a b) σ
  have h := h' σ hσ
  set N := 1 + 4 * K * r ^ 2 with hN
  have hN1 : 1 ≤ N := by rw [hN]; nlinarith [mul_nonneg hK (sq_nonneg r)]
  have hN0 : 0 < N := by linarith
  set s := r / √N
  have hsN : 1 ≤ √N := Real.one_le_sqrt.2 hN1
  have hs : 0 < s := by positivity
  have hsr : s ≤ r := div_le_self hr.le hsN
  have hs2 : s ^ 2 = r ^ 2 / N := by rw [div_pow, Real.sq_sqrt hN0.le]
  have hKs : K * s ^ 2 ≤ 1 / 4 := by
    rw [hs2, ← mul_div_assoc, div_le_iff₀ hN0]
    linarith
  have hsub : Icc (t₀ - s) (t₀ + s) ⊆ Icc (t₀ - r) (t₀ + r) :=
    Icc_subset_Icc (by linarith) (by linarith)
  refine (h u p q hu hp hq hu0 t₀ ht₀ A B K s hA hB hK hs (hsr.trans hrr) hKs
    (fun t ht => hineq t (hsub ht)) x).trans ?_
  have hc := continuous_integral_frameVolume hf hu.continuous
  set U := ∫ t in (t₀ - r)..(t₀ + r), ∫ y, u t y ∂frameVolume (f t).toFun
  have hUU : (∫ t in (t₀ - s)..(t₀ + s), ∫ y, u t y ∂frameVolume (f t).toFun) ≤ U :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith)
      (by linarith) (ae_of_all _ fun t => integral_nonneg (hu0 t)) (hc.intervalIntegrable _ _)
  have hU0 : 0 ≤ U := intervalIntegral.integral_nonneg (by linarith) fun t _ =>
    integral_nonneg (hu0 t)
  have hpow : (s ^ 4)⁻¹ ≤ 32 * ((r ^ 4)⁻¹ + K ^ 2) := by
    rw [show s ^ 4 = (r ^ 2 / N) ^ 2 by rw [← hs2]; ring, hN]
    field_simp
    nlinarith [sq_nonneg (1 - 4 * K * r ^ 2), mul_nonneg hK (sq_nonneg r),
      mul_nonneg (sq_nonneg r) (sq_nonneg K)]
  have h1 := mul_le_mul_of_nonneg_left hUU (by positivity : 0 ≤ (s ^ 4)⁻¹)
  have h2 := mul_le_mul_of_nonneg_right hpow hU0
  have h3 := mul_le_mul_of_nonneg_right hsr hA
  have h4 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le hsr 2) hB
  have h5 : 0 ≤ r * A + r ^ 2 * B := by positivity
  rw [mul_comm 32 C, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  linarith

/-- **The mean value inequality on the cylinder** of a family of frames, in divergence form. -/
theorem exists_mean_value_family (a b : ℝ) : ∃ C r₀ : ℝ, 0 < C ∧ 0 < r₀ ∧
    ∀ (u p : ℝ → M → ℝ) (q : ℝ → Fin 3 → M → ℝ), IsSmoothFamily u → IsSmoothFamily p →
      (∀ i, IsSmoothFamily fun t => q t i) → (∀ t x, 0 ≤ u t x) →
      ∀ t₀ ∈ Icc a b, ∀ A B K r : ℝ, 0 ≤ A → 0 ≤ B → 0 ≤ K → 0 < r → r ≤ r₀ →
      (∀ t ∈ Icc (t₀ - r) (t₀ + r), ∀ x, |p t x| ≤ A ∧ (∀ i, |q t i x| ≤ A) ∧
        deriv (fun s => p s x) t + volumeRate e f t x * p t x + frameDiv (f t) (q t) x - B -
          K * u t x ≤ cylinderLaplacian e f u t x) →
      ∀ x, u t₀ x ≤ C * (((r ^ 4)⁻¹ + K ^ 2) * (∫ t in (t₀ - r)..(t₀ + r),
        ∫ y, u t y ∂frameVolume (f t).toFun) + r * A + r ^ 2 * B) := by
  have hc : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
      fun z : (ℝ × ℝ) × M => frameMatrix e.isFrame (f z.1.2).toFun z.2 a b := fun a b =>
    (hf a b).comp (f := fun z : (ℝ × ℝ) × M => (z.1.2, z.2))
      ((contDiff_snd.comp_contMDiff contMDiff_fst).prodMk contMDiff_snd)
  obtain ⟨C, r₀, hC, hr₀, h⟩ := exists_mean_value_parameterFamily (g := fun _ => f) hc 0 0 a b
  exact ⟨C, r₀, hC, hr₀, h 0 ⟨le_rfl, le_rfl⟩⟩

omit hf in
/-- **The mean value inequality on the cylinder over one frame**, in divergence form. -/
theorem exists_mean_value (e : OrientedFrame o) : ∃ C r₀ : ℝ, 0 < C ∧ 0 < r₀ ∧
    ∀ (u p : ℝ → M → ℝ) (q : ℝ → Fin 3 → M → ℝ), IsSmoothFamily u → IsSmoothFamily p →
      (∀ i, IsSmoothFamily fun t => q t i) → (∀ t x, 0 ≤ u t x) →
      ∀ t₀ A B K r : ℝ, 0 ≤ A → 0 ≤ B → 0 ≤ K → 0 < r → r ≤ r₀ →
      (∀ t ∈ Icc (t₀ - r) (t₀ + r), ∀ x, |p t x| ≤ A ∧ (∀ i, |q t i x| ≤ A) ∧
        deriv (fun s => p s x) t + frameDiv e (q t) x - B - K * u t x ≤
          deriv (deriv fun s => u s x) t + frameLaplacian e (u t) x) →
      ∀ x, u t₀ x ≤ C * (((r ^ 4)⁻¹ + K ^ 2) * (∫ t in (t₀ - r)..(t₀ + r),
        ∫ y, u t y ∂frameVolume e.toFun) + r * A + r ^ 2 * B) := by
  have hf : ∀ a b, IsSmoothFamily fun (_ : ℝ) x => frameMatrix e.isFrame e.toFun x a b :=
    fun a b => (contMDiff_frameMatrix e.isFrame e.isFrame a b).comp contMDiff_snd
  obtain ⟨C, r₀, hC, hr₀, h⟩ := exists_mean_value_family (f := fun _ => e) hf 0 0
  refine ⟨C, r₀, hC, hr₀, fun u p q hu hp hq hu0 t₀ A B K r hA hB hK hr hrr hineq x => ?_⟩
  have hshift : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : ℝ → M → V},
      IsSmoothFamily g → IsSmoothFamily fun t => g (t + t₀) := fun hg =>
    hg.comp ((contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd)
  have hκ : ∀ t y, volumeRate e (fun _ => e) t y = 0 := fun t y => by simp [volumeRate]
  refine (le_of_eq (by rw [zero_add])).trans ((h (fun t => u (t + t₀)) (fun t => p (t + t₀))
    (fun t => q (t + t₀)) (hshift hu) (hshift hp) (fun i => hshift (hq i))
    (fun t => hu0 (t + t₀)) 0 ⟨le_rfl, le_rfl⟩ A B K r hA hB hK hr hrr (fun t ht y => ?_)
      x).trans_eq ?_)
  · obtain ⟨h1, h2, h3⟩ := hineq (t + t₀) ⟨by linarith [ht.1], by linarith [ht.2]⟩ y
    refine ⟨h1, h2, ?_⟩
    have hd : ∀ (g : ℝ → ℝ) (t : ℝ), deriv (fun s => g (s + t₀)) t = deriv g (t + t₀) := fun g t =>
      deriv_comp_add_const g t₀ t
    rw [cylinderLaplacian, hκ, zero_mul, zero_mul, add_zero, add_zero, hd (fun s => p s y),
      show (deriv fun s => u (s + t₀) y) = fun s => deriv (fun r => u r y) (s + t₀) from
        funext fun s => hd (fun r => u r y) s, hd (deriv fun r => u r y)]
    exact h3
  · have hint := intervalIntegral.integral_comp_add_right
      (fun t => ∫ y, u t y ∂frameVolume e.toFun) t₀ (a := 0 - r) (b := 0 + r)
    rw [hint, show 0 - r + t₀ = t₀ - r by ring, show 0 + r + t₀ = t₀ + r by ring]

end FarTopology.InstantonClosed

end
