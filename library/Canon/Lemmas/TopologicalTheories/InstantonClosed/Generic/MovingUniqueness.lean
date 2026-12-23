/-
Uniqueness for flows whose metric moves in time.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.JetNorm
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.BackwardUniqueness
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.MovingFrame

/-!
# Uniqueness with a moving metric

In fixed components the flow of a moving metric is `G u' = ± * d u + r`, `G` the positive matrices
of the metric on forms.  In Agmon's quotient of `⟨* d u, u⟩` by `⟨G u, u⟩` no derivative of `G`
meets a derivative of `u`, so a solution with `r` bounded in square mean by `u` that vanishes at
one time vanishes on the interval.

* `FarTopology.InstantonClosed.eq_zero_of_moving_velocity_sub_le`: the linear uniqueness.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology Matrix
open Set MeasureTheory Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M}

omit [T2Space M] [CompactSpace M] in
/-- The pairing with a symmetric matrix field is symmetric. -/
theorem l2Inner_matForm_comm (e : OrientedFrame o) {S : M → Matrix (Fin 3) (Fin 3) ℝ}
    (hS : ∀ x a b, S x a b = S x b a) (p q : Form M) :
    l2Inner e (matForm S p) q = l2Inner e p (matForm S q) := by
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [matForm, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hS]

/-- **Uniqueness with a moving metric.** -/
theorem eq_zero_of_moving_velocity_sub_le (e : OrientedFrame o)
    {G : ℝ → M → Matrix (Fin 3) (Fin 3) ℝ} (hG : ∀ a b, IsSmoothFamily fun t x => G t x a b)
    (hsymm : ∀ t x a b, G t x a b = G t x b a)
    {u : ℝ → Form M} (hu : IsSmoothPath u) (hu' : ∀ s, IsConnection (u s)) (ε : ℝ)
    {a b C Λ : ℝ} (hΛ : 0 < Λ)
    (hpos : ∀ s ∈ Icc a b, ∀ p : Form M, (∀ i, Continuous (p i)) →
      l2Inner e p p ≤ Λ * l2Inner e (matForm (G s) p) p)
    (hf : ∀ s ∈ Icc a b,
      l2Inner e (matForm (G s) (formVelocity u s) - ε • starCovCurl e 0 (u s))
        (matForm (G s) (formVelocity u s) - ε • starCovCurl e 0 (u s)) ≤
          C * l2Inner e (u s) (u s))
    {c t : ℝ} (hc : c ∈ Icc a b) (ht : t ∈ Icc a b) (h0 : u c = 0) : u t = 0 := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  set l : ℝ → Form M := fun s => ε • starCovCurl e 0 (u s)
  have hl : IsSmoothPath l := isSmoothPath_smul_starCovCurl_zero hu ε
  set w : ℝ → Form M := fun s => matForm (G s) (u s)
  have hw : IsSmoothPath w := fun i =>
    show ContMDiff _ _ _ fun p : ℝ × M => ∑ j, G p.1 p.2 i j • u p.1 j p.2 from
      contMDiff_finsetSum fun j _ => (hG i j).smul (hu j)
  set dG : ℝ → M → Matrix (Fin 3) (Fin 3) ℝ :=
    fun s x => Matrix.of fun i j => deriv (fun r => G r x i j) s
  have hGd : ∀ s x i j, HasDerivAt (fun r => G r x i j) (dG s x i j) s := fun s x i j =>
    ((mdifferentiable_iff_differentiable.1 (((hG i j).comp
      (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp))) s).hasDerivAt
  -- the derivative of the metric is bounded on the interval
  have hcol : ∀ j, IsSmoothPath fun s i x => G s x i j • (1 : ℍ[ℝ]) := fun j i =>
    (hG i j).smul contMDiff_const
  choose R hR using fun j => exists_norm_le_of_isSmoothPath (isSmoothPath_formVelocity (hcol j)) a b
  have hdG : ∀ s ∈ Icc a b, ∀ x i j, |dG s x i j| ≤ ∑ j, |R j| := fun s hs x i j => by
    have h := hR j s hs i x
    rw [show formVelocity (fun r i x => G r x i j • (1 : ℍ[ℝ])) s i x = dG s x i j • (1 : ℍ[ℝ])
      from ((hGd s x i j).smul_const (1 : ℍ[ℝ])).deriv, norm_smul, norm_one, mul_one,
      Real.norm_eq_abs] at h
    exact h.trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |R j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)))
  set K := 3 * (∑ j, |R j|) with hK
  have hK0 : 0 ≤ K := by positivity
  have hv : ∀ s, IsConnection (formVelocity u s) := fun s => isConnection_formVelocity hu hu' s
  have huc : ∀ s i, Continuous (u s i) := fun s i => (contMDiff_slice (hu i) s).continuous
  have hvc : ∀ s i, Continuous (formVelocity u s i) := fun s i => (hv s i).1.continuous
  have hlc : ∀ s i, Continuous (l s i) := fun s i => (contMDiff_slice (hl i) s).continuous
  have hwc : ∀ s i, Continuous (w s i) := fun s i => (contMDiff_slice (hw i) s).continuous
  have hGc : ∀ s i j, Continuous fun x => G s x i j := fun s i j =>
    (hG i j).continuous.comp (continuous_const.prodMk continuous_id)
  have hmat : ∀ s {p : Form M}, (∀ i, Continuous (p i)) → ∀ i, Continuous (matForm (G s) p i) :=
    fun s _ hp i => continuous_finsetSum _ fun j _ => (hGc s i j).smul (hp j)
  set r : ℝ → Form M := fun s => matForm (G s) (formVelocity u s) - l s
  have hrc : ∀ s i, Continuous (r s i) := fun s i => (hmat s (hvc s) i).sub (hlc s i)
  set q : ℝ → Form M := fun s => matForm (dG s) (u s)
  have hw' : ∀ s, formVelocity w s = q s + matForm (G s) (formVelocity u s) := fun s => by
    funext i x
    refine ((HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) fun j _ =>
      (hGd s x i j).smul (hasDerivAt_formVelocity hu s j x)).congr_deriv ?_).deriv
    simp only [q, matForm, Pi.add_apply, Finset.sum_add_distrib]
    abel
  have hqc : ∀ s i, Continuous (q s i) := fun s i => by
    have h : q s i = fun x => formVelocity w s i x - matForm (G s) (formVelocity u s) i x :=
      funext fun x => by rw [hw']; simp
    exact h ▸ (contMDiff_slice (isSmoothPath_formVelocity hw i) s).continuous.sub
      (hmat s (hvc s) i)
  set h : ℝ → ℝ := fun s => l2Inner e (w s) (u s)
  set g : ℝ → ℝ := fun s => l2Inner e (l s) (u s)
  set k : ℝ → ℝ := fun s => l2Inner e (q s) (u s)
  have hsplit : ∀ s, matForm (G s) (formVelocity u s) = (1 : ℝ) • l s + (1 : ℝ) • r s := fun s => by
    simp [r]
  have hd : ∀ s, HasDerivAt h (k s + 2 * (g s + l2Inner e (r s) (u s))) s := fun s => by
    refine (hasDerivAt_l2Inner e hw hu s).congr_deriv ?_
    rw [hw', show q s + matForm (G s) (formVelocity u s) =
        (1 : ℝ) • q s + (1 : ℝ) • matForm (G s) (formVelocity u s) by simp,
      l2Inner_add_smul_left e (hqc s) (hmat s (hvc s)) (huc s),
      l2Inner_matForm_comm e (hsymm s) (u s) (formVelocity u s),
      l2Inner_comm e (u s) (matForm (G s) (formVelocity u s)), hsplit,
      l2Inner_add_smul_left e (hlc s) (hrc s) (huc s)]
    ring
  have hlu : ∀ s, l2Inner e (formVelocity l s) (u s) = l2Inner e (formVelocity u s) (l s) :=
    fun s => by
    have hvl : formVelocity l s = ε • starCovCurl e 0 (formVelocity u s) := by
      rw [← formVelocity_starCovCurl_zero e hu s]
      funext i x
      exact ((hasDerivAt_formVelocity (isSmoothPath_starCovCurl_zero e hu) s i x).const_smul
        ε).deriv
    have hsym := congrArg (ε * ·)
      (l2Inner_starCovCurl_comm e isConnection_trivial (hv s) (hu' s))
    simpa [hvl, l, l2Inner, real_inner_smul_left, real_inner_smul_right, ← Finset.mul_sum,
      integral_const_mul] using hsym
  have hd' : ∀ s, HasDerivAt g (2 * l2Inner e (l s) (formVelocity u s)) s := fun s => by
    refine (hasDerivAt_l2Inner e hl hu s).congr_deriv ?_
    rw [hlu, l2Inner_comm e (formVelocity u s) (l s)]
    ring
  -- the bounds of the lower terms
  have hl2 : ∀ p : Form M, l2Inner e p p = ∫ x, ∑ i, ‖p i x‖ ^ 2 ∂Manifold.frameVolume e.toFun :=
    fun p => by simp only [l2Inner, real_inner_self_eq_norm_sq]
  have hkb : ∀ s ∈ Icc a b, |k s| ≤ K * l2Inner e (u s) (u s) := fun s hs => by
    rw [hl2, ← integral_const_mul, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans (integral_mono
      ((integrable_inner_forms e (hqc s) (huc s)).norm)
      ((integrable_of_continuous e.isFrame
        (continuous_finsetSum _ fun i _ => (huc s i).norm.pow 2)).const_mul _) fun x => ?_)
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hi : ∀ i, |⟪q s i x, u s i x⟫| ≤
        (∑ j, |R j|) * ((∑ j, ‖u s j x‖) * ‖u s i x‖) := fun i => by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      simp only [q, matForm]
      rw [Finset.mul_sum]
      refine norm_sum_le_of_le _ fun j _ => ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hdG s hs x i j) (norm_nonneg _)
    refine (Finset.sum_le_sum fun i _ => hi i).trans ?_
    rw [← Finset.mul_sum, hK, mul_comm (3 : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun j _ => abs_nonneg _)
    simp only [Fin.sum_univ_three]
    nlinarith [sq_nonneg (‖u s 0 x‖ - ‖u s 1 x‖), sq_nonneg (‖u s 0 x‖ - ‖u s 2 x‖),
      sq_nonneg (‖u s 1 x‖ - ‖u s 2 x‖)]
  have huh : ∀ s ∈ Icc a b, l2Inner e (u s) (u s) ≤ Λ * h s := fun s hs => hpos s hs _ (huc s)
  have hh0 : ∀ s ∈ Icc a b, 0 ≤ h s := fun s hs =>
    nonneg_of_mul_nonneg_right ((l2Inner_self_nonneg _).trans (huh s hs)) hΛ
  have hru : ∀ s ∈ Icc a b, |2 * l2Inner e (r s) (u s)| ≤ (1 + |C|) * l2Inner e (u s) (u s) :=
    fun s hs => by
    have hp := l2Inner_self_nonneg (e := e) ((1 : ℝ) • r s + (1 : ℝ) • u s)
    have hm := l2Inner_self_nonneg (e := e) ((1 : ℝ) • r s + (-1 : ℝ) • u s)
    rw [l2Inner_add_smul_self e (hrc s) (huc s)] at hp hm
    have h2 : l2Inner e (r s) (r s) ≤ |C| * l2Inner e (u s) (u s) :=
      (hf s hs).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (l2Inner_self_nonneg _))
    exact abs_le.2 ⟨by linarith, by linarith⟩
  refine eq_zero_of_l2Inner_self_eq_zero (e := e) (huc t) (le_antisymm ?_ (l2Inner_self_nonneg _))
  have hzero : h t = 0 := by
    refine eq_zero_of_logConvex (K := (K + 1 + |C|) * Λ) (L := K * Λ + |C| * Λ ^ 2)
      (fun s _ => hd s) (fun s _ => hd' s) (fun s hs => ?_) (fun s hs hp => ?_) hh0 (c := c) hc
      ?_ ht
    · refine le_trans ?_ ((mul_le_mul_of_nonneg_left (huh s hs)
        (by positivity : (0 : ℝ) ≤ K + 1 + |C|)).trans_eq (mul_assoc _ _ _).symm)
      rw [show k s + 2 * (g s + l2Inner e (r s) (u s)) - 2 * g s =
        k s + 2 * l2Inner e (r s) (u s) by ring]
      exact (abs_add_le _ _).trans ((add_le_add (hkb s hs) (hru s hs)).trans_eq (by ring))
    · set v := formVelocity u s
      set p : Form M := h s • v + (-l2Inner e (w s) v) • u s
      have hpc : ∀ i, Continuous (p i) := fun i =>
        ((hvc s i).const_smul (h s)).add ((huc s i).const_smul (-l2Inner e (w s) v))
      set W := l2Inner e (matForm (G s) v) v
      set m := l2Inner e (w s) v
      have hGp : matForm (G s) p = h s • matForm (G s) v + (-m) • w s := by
        funext i x
        simp only [p, w, m, matForm, Pi.add_apply, Pi.smul_apply, smul_add, Finset.sum_add_distrib,
          Finset.smul_sum, smul_comm (h s), smul_comm (-l2Inner e (w s) v)]
      have hQp : l2Inner e (matForm (G s) p) p = h s * (W * h s - m * m) := by
        rw [hGp, l2Inner_add_smul_left e (hmat s (hvc s)) (hwc s) hpc,
          l2Inner_comm e (matForm (G s) v) p, l2Inner_comm e (w s) p,
          l2Inner_add_smul_left e (hvc s) (huc s) (hmat s (hvc s)),
          l2Inner_add_smul_left e (hvc s) (huc s) (hwc s),
          l2Inner_comm e v (matForm (G s) v), l2Inner_comm e v (w s),
          l2Inner_comm e (u s) (w s), ← l2Inner_matForm_comm e (hsymm s) (u s) v]
        ring
      have hm : m = g s + l2Inner e (r s) (u s) := by
        simp only [m, w]
        rw [l2Inner_matForm_comm e (hsymm s), l2Inner_comm e (u s), hsplit,
          l2Inner_add_smul_left e (hlc s) (hrc s) (huc s)]
        ring
      have hlv : l2Inner e (l s) v = W - l2Inner e (r s) v := by
        have h1 : W = 1 * l2Inner e (l s) v + 1 * l2Inner e (r s) v := by
          rw [← l2Inner_add_smul_left e (hlc s) (hrc s) (hvc s), ← hsplit]
        linarith
      -- Cauchy-Schwarz for `p` against `r`
      have hP := hpos s hs p hpc
      have h3 := l2Inner_self_nonneg (e := e) ((1 : ℝ) • p + (-(Λ * h s) / 2) • r s)
      rw [l2Inner_add_smul_self e hpc (hrc s), l2Inner_comm e p (r s)] at h3
      have hrp : l2Inner e (r s) p = h s * l2Inner e (r s) v - m * l2Inner e (r s) (u s) := by
        rw [l2Inner_comm e (r s) p, l2Inner_add_smul_left e (hvc s) (huc s) (hrc s),
          l2Inner_comm e v (r s), l2Inner_comm e (u s) (r s)]
        ring
      rw [hQp] at hP
      have hr2 : l2Inner e (r s) (r s) ≤ |C| * (Λ * h s) :=
        (hf s hs).trans ((mul_le_mul_of_nonneg_right (le_abs_self C)
          (l2Inner_self_nonneg _)).trans (mul_le_mul_of_nonneg_left (huh s hs) (abs_nonneg C)))
      have hk2 : g s * k s ≤ |g s| * (K * (Λ * h s)) :=
        (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left
          ((hkb s hs).trans (mul_le_mul_of_nonneg_left (huh s hs) hK0)) (abs_nonneg _)))
      have hsq := mul_le_mul_of_nonneg_left hr2
        (by positivity : (0 : ℝ) ≤ (Λ * h s) ^ 2 / 4)
      -- `2 (W h - m²) - 2 ⟨r, p⟩` is bounded below
      have hcore : -(|C| * Λ ^ 2 * h s ^ 2) ≤
          2 * (W * h s - m * m) - 2 * l2Inner e (r s) p := by
        nlinarith [mul_pos hΛ hp, mul_nonneg (abs_nonneg C) (sq_nonneg (Λ * h s))]
      rw [show 2 * l2Inner e (l s) v * h s - g s * (k s + 2 * (g s + l2Inner e (r s) (u s))) =
        2 * (W * h s - m * m) - 2 * l2Inner e (r s) p - g s * k s by rw [hlv, hrp, hm]; ring]
      nlinarith [mul_nonneg (mul_nonneg (abs_nonneg C) (sq_nonneg Λ))
        (mul_nonneg hp.le (abs_nonneg (g s))), mul_nonneg (mul_nonneg hK0 hΛ.le) (sq_nonneg (h s))]
    · show l2Inner e (w c) (u c) = 0
      simp [w, h0, l2Inner, matForm]
  exact (huh t ht).trans_eq (by rw [hzero, mul_zero])

end FarTopology.InstantonClosed
