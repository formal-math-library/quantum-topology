/-
The maximum principle along a complete Ricci flow of nonnegative Ricci curvature.
-/
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SliceGeometry
import Canon.Lemmas.Riemannian.Surgery.MaximumPrinciple.SquaredDistance
import Canon.Lemmas.Riemannian.Surgery.Shi.DistanceTime
import Canon.Lemmas.Riemannian.Surgery.Shi.Step

/-!
# The maximum principle on complete flows

Along a flow of complete metrics with `Ric ≥ 0` and bounded curvature, a bounded subsolution of
`∂ - Δ - L` that is non-positive at the initial time stays non-positive: subtracting
`ε e^(M t) (1 + d_t(p, ·)²)` makes the maxima attained, and at these the squared distance is
supported by the Laplacian comparison in space and by the exponential bound of distances in time.

* `Riemannian.IsRicciFlowOn.nonpos_of_isComplete`: the maximum principle.
-/

open Bundle Set Filter Function
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian

open Coord (Space)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [PreconnectedSpace M]
  [ChartedSpace (Space n) M] [IsManifold (𝓡 n) ∞ M]

/-- On a connected manifold the distance from a point is finite, continuous and vanishes at the
point. -/
theorem continuous_toReal_riemannianEDist
    (h : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x)) (p : M) :
    letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
    (∀ z, Manifold.riemannianEDist (𝓡 n) p z ≠ ⊤) ∧
      Continuous fun z => (Manifold.riemannianEDist (𝓡 n) p z).toReal := by
  obtain ⟨m, hm, hd⟩ := exists_metricSpace h
  subst hm
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
  refine ⟨fun z => (hd p z).trans_ne ENNReal.ofReal_ne_top, ?_⟩
  simp only [hd, ENNReal.toReal_ofReal dist_nonneg]
  exact continuous_const.dist continuous_id

variable {g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n)
  (fun x : M => TangentSpace (𝓡 n) x)} {a b : ℝ}

/-- **The maximum principle on a complete flow.** Let the slices be complete with `Ric ≥ 0` and
`|Rm|² ≤ K`, and let `v` be bounded above, non-positive at time `a`, with `∂v ≤ Δv + L v` where it
is positive.  Then `v ≤ 0` up to time `b`. -/
theorem IsRicciFlowOn.nonpos_of_isComplete (hg : IsRicciFlowOn g (Icc a b))
    (hc : ∀ t ∈ Icc a b, IsComplete (g t))
    (hric : ∀ t ∈ Icc a b, ∀ x w, 0 ≤ ricciTensor (g t) x w w) {K : ℝ}
    (hK : ∀ t ∈ Icc a b, ∀ x, Global.derivSq (g t) 0 x ≤ K) {v v' : ℝ → M → ℝ} {B L : ℝ}
    (hv : ContinuousOn (uncurry v) (Icc a b ×ˢ univ))
    (hv2 : ∀ t ∈ Ioc a b, ContMDiff (𝓡 n) 𝓘(ℝ) 2 (v t))
    (hbd : ∀ t ∈ Icc a b, ∀ x, v t x ≤ B)
    (hd : ∀ t ∈ Ioc a b, ∀ x, HasDerivWithinAt (fun s => v s x) (v' t x) (Icc a t) t)
    (hsub : ∀ t ∈ Ioc a b, ∀ x, 0 < v t x → v' t x ≤ Global.lap (g t) (v t) x + L * v t x)
    (h0 : ∀ x, v a x ≤ 0) {t : ℝ} (ht : t ∈ Icc a b) (p : M) : v t p ≤ 0 := by
  by_contra! hpos
  set κ : ℝ := n * √K with hκ
  have hκ0 : 0 ≤ κ := mul_nonneg (Nat.cast_nonneg n) (Real.sqrt_nonneg K)
  set D : ℝ → M → ℝ := fun s z =>
    letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨(g s).toRiemannianMetric⟩
    (Manifold.riemannianEDist (𝓡 n) p z).toReal with hDdef
  have hD0 : ∀ s z, 0 ≤ D s z := fun s z => ENNReal.toReal_nonneg
  have hexp : ∀ s ∈ Icc a b, ∀ r ∈ Icc a b, ∀ z, D r z ≤ Real.exp (κ * |r - s|) * D s z := by
    intro s hs r hr z
    have h := riemannianEDist_le_mul_of_inner_le (g s) (g r) (Real.exp_pos (κ * |r - s|))
      (fun y w => (Shi.inner_le_exp_mul hg (fun q hq => hK q hq y) hs hr w).trans_eq (by
        rw [← Real.exp_nat_mul, hκ]; push_cast; ring_nf)) p z
    have hfin := (continuous_toReal_riemannianEDist (g s) p).1 z
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) h
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
  have hDp : ∀ s, D s p = 0 := fun s => by
    let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨(g s).toRiemannianMetric⟩
    simp [hDdef, Manifold.riemannianEDist_self]
  have hDc : ContinuousOn (uncurry D) (Icc a b ×ˢ univ) := by
    rintro ⟨s, z⟩ ⟨hs, -⟩
    refine Metric.tendsto_nhds.2 fun e he => ?_
    set u : ℝ → ℝ := fun r => Real.exp (κ * |r - s|) - 1
    have hcts : Continuous fun q : ℝ × M => u q.1 * (1 + u q.1) * D s q.2 + |D s q.2 - D s z| := by
      have := (continuous_toReal_riemannianEDist (g s) p).2
      fun_prop
    have h1 := (hcts.continuousWithinAt (s := Icc a b ×ˢ univ) (x := (s, z))).tendsto
    simp only [u, sub_self, abs_zero, mul_zero, Real.exp_zero, sub_self, zero_mul, add_zero] at h1
    filter_upwards [h1.eventually (Iio_mem_nhds he), self_mem_nhdsWithin] with ⟨r, y⟩ hq hr
    have e1 := hexp s hs r hr.1 y
    have e2 := hexp r hr.1 s hs y
    rw [abs_sub_comm s r] at e2
    have hu : 0 ≤ u r := sub_nonneg.2 (Real.one_le_exp (by positivity))
    have e3 := mul_le_mul_of_nonneg_left e1 hu
    simp only [u] at hu e3
    refine lt_of_le_of_lt ?_ (mem_Iio.1 hq)
    rw [Real.dist_eq]
    refine (abs_sub_le _ (D s y) _).trans (add_le_add ?_ le_rfl)
    simp only [uncurry_apply_pair]
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg hu (hD0 s y), mul_nonneg hu (mul_nonneg hu (hD0 s y))]
  -- the comparison function
  set Λ : ℝ := 2 * κ + |L| + 2 * n + 1 with hΛ
  set E : ℝ → ℝ := fun s => Real.exp (Λ * (s - a)) with hE
  have hE1 : ∀ s ∈ Icc a b, 1 ≤ E s := fun s hs =>
    Real.one_le_exp (mul_nonneg (by positivity) (by linarith [hs.1]))
  set ε : ℝ := v t p / E t with hεdef
  have hε : 0 < ε := div_pos hpos (Real.exp_pos _)
  set w : ℝ → M → ℝ := fun s z => ε * E s * (1 + D s z ^ 2) with hw
  have hw0 : ∀ s z, 0 < w s z := fun s z => by positivity
  have hwc : ContinuousOn (uncurry w) (Icc a b ×ˢ univ) :=
    ((continuous_const.mul
      ((continuous_const.mul (continuous_fst.sub continuous_const)).rexp)).continuousOn).mul
        (continuousOn_const.add (hDc.pow 2))
  set S : Set (ℝ × M) := {q ∈ Icc a b ×ˢ univ | uncurry w q ≤ uncurry v q} with hS
  have hab : a ≤ b := ht.1.trans ht.2
  have hbb : b ∈ Icc a b := right_mem_Icc.2 hab
  have hSc : IsCompact S := by
    refine ((isCompact_Icc (a := a) (b := b)).prod (isCompact_setOf_riemannianEDist_le (g b)
      (hc b hbb) p (Real.exp (κ * (b - a)) * √(B / ε)))).of_isClosed_subset
      ((isClosed_Icc.prod isClosed_univ).isClosed_le hwc hv) fun q hq => ?_
    obtain ⟨⟨hqt, -⟩, hqle⟩ := hq
    refine ⟨hqt, ?_⟩
    simp only [uncurry_def, hw] at hqle
    have h1 : D q.1 q.2 ^ 2 ≤ B / ε := by
      rw [le_div_iff₀ hε]
      calc D q.1 q.2 ^ 2 * ε ≤ ε * E q.1 * (1 + D q.1 q.2 ^ 2) := by
            nlinarith [mul_le_mul_of_nonneg_left (hE1 _ hqt)
              (mul_nonneg hε.le (sq_nonneg (D q.1 q.2))), mul_pos hε (Real.exp_pos (Λ * (q.1 - a)))]
        _ ≤ B := hqle.trans (hbd _ hqt _)
    have h2 : D b q.2 ≤ Real.exp (κ * (b - a)) * √(B / ε) := by
      refine (hexp q.1 hqt b hbb q.2).trans (mul_le_mul ?_ (Real.le_sqrt_of_sq_le h1) (hD0 _ _)
        (Real.exp_pos _).le)
      rw [Real.exp_le_exp, abs_of_nonneg (by linarith [hqt.2])]
      exact mul_le_mul_of_nonneg_left (by linarith [hqt.1]) hκ0
    show _ ≤ ENNReal.ofReal _
    rw [← ENNReal.ofReal_toReal ((continuous_toReal_riemannianEDist (g b) p).1 q.2)]
    exact ENNReal.ofReal_le_ofReal h2
  have htS : (t, p) ∈ S := ⟨⟨ht, mem_univ _⟩, le_of_eq (by
    simp only [uncurry_apply_pair, hw, hDp, hεdef, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, mul_one]
    rw [div_mul_cancel₀ _ (Real.exp_pos _).ne'])⟩
  obtain ⟨⟨t₀, z⟩, ⟨⟨ht₀, -⟩, hle⟩, hmin⟩ :=
    hSc.exists_isMinOn ⟨_, htS⟩ continuous_fst.continuousOn
  simp only [uncurry_apply_pair] at hle
  have hat : a < t₀ := lt_of_le_of_ne ht₀.1 fun h => by
    subst h
    linarith [h0 z, hw0 a z]
  have ht₀' : t₀ ∈ Ioc a b := ⟨hat, ht₀.2⟩
  have hbefore : ∀ s ∈ Ico a t₀, ∀ y, v s y < w s y := by
    intro s hs y
    by_contra h
    exact hs.2.not_ge (hmin (show (s, y) ∈ S from
      ⟨⟨⟨hs.1, hs.2.le.trans ht₀.2⟩, mem_univ _⟩, not_lt.mp h⟩))
  have : NeBot (𝓝[Ico a t₀] t₀) := by
    rw [nhdsWithin_Ico_eq_nhdsLT hat]
    infer_instance
  have hge : ∀ y, v t₀ y ≤ w t₀ y := fun y => by
    refine le_of_tendsto_of_tendsto
      ((hd t₀ ht₀' y).continuousWithinAt.mono Ico_subset_Icc_self)
      (((hwc (t₀, y) ⟨ht₀, mem_univ _⟩).comp (f := fun s => (s, y))
        (continuousWithinAt_id.prodMk continuousWithinAt_const)
        (fun s hs => ⟨⟨hs.1, hs.2.le.trans ht₀.2⟩, mem_univ _⟩))) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs using (hbefore s hs y).le
  have heq : v t₀ z = w t₀ z := le_antisymm (hge z) hle
  -- in space
  set c := ε * E t₀
  have hc0 : 0 < c := mul_pos hε (Real.exp_pos _)
  have hlap : Global.lap (g t₀) (v t₀) z ≤ 2 * (c * n) := by
    have hD : D t₀ = fun y =>
        (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) :=
          ⟨(g t₀).toRiemannianMetric⟩
        Manifold.riemannianEDist (𝓡 n) p y).toReal := rfl
    obtain ⟨m, hm, hdist⟩ := exists_metricSpace (g t₀)
    subst hm
    have := properSpace_of_isComplete (g t₀) (hc t₀ ht₀) hdist
    refine Global.lap_le_of_isLocalMax_sub_sq_dist (g t₀) hdist (hric t₀ ht₀) hc0.le
      (hv2 t₀ ht₀').contMDiffAt (p := p) (Eventually.of_forall fun y => ?_)
    have hdy : ∀ y, D t₀ y = dist p y := fun y => by
      rw [hD]
      simp only [hdist, ENNReal.toReal_ofReal dist_nonneg]
    have h1 := hge y
    have h2 := heq
    simp only [hw, hdy] at h1 h2
    linarith
  -- in time
  set ψ : ℝ → ℝ := fun s => ε * E s * (1 + Real.exp (2 * κ * (t₀ - s)) * D t₀ z ^ 2) with hψ
  have hψ' : HasDerivAt ψ (c * (Λ * (1 + D t₀ z ^ 2) - 2 * κ * D t₀ z ^ 2)) t₀ := by
    have h1 : HasDerivAt E (E t₀ * Λ) t₀ := by
      simpa using (((hasDerivAt_id t₀).sub_const a).const_mul Λ).exp
    refine ((h1.const_mul ε).fun_mul
      (((((hasDerivAt_id t₀).const_sub t₀).const_mul (2 * κ)).exp.mul_const
        (D t₀ z ^ 2)).const_add 1)).congr_deriv ?_
    simp [c]
    ring
  have hψle : ∀ s ∈ Icc a t₀, w s z ≤ ψ s := by
    intro s hs
    have hsb : s ∈ Icc a b := ⟨hs.1, hs.2.trans ht₀.2⟩
    have h := pow_le_pow_left₀ (hD0 s z) (hexp t₀ ht₀ s hsb z) 2
    rw [mul_pow, abs_of_nonpos (by linarith [hs.2]), ← Real.exp_nat_mul,
      show ((2 : ℕ) : ℝ) * (κ * -(s - t₀)) = 2 * κ * (t₀ - s) by push_cast; ring] at h
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl h) (by positivity)
  have hrate : c * (Λ * (1 + D t₀ z ^ 2) - 2 * κ * D t₀ z ^ 2) ≤ v' t₀ z := by
    refine sub_nonneg.1 (Shi.deriv_nonneg_of_le_left (φ := fun s => v s z - ψ s) hat
      ((hd t₀ ht₀' z).fun_sub hψ'.hasDerivWithinAt) ?_)
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hψt : ψ t₀ = w t₀ z := by simp [hψ, hw]
    have hvs : v s z ≤ w s z := by
      rcases hs.2.lt_or_eq with h | rfl
      · exact (hbefore s ⟨hs.1, h⟩ z).le
      · exact hge z
    linarith [hψle s hs]
  -- the contradiction
  have hv0 : 0 < v t₀ z := heq ▸ hw0 t₀ z
  have h1 := hrate.trans ((hsub t₀ ht₀' z hv0).trans (add_le_add hlap
    ((mul_le_mul_of_nonneg_right (le_abs_self L) hv0.le).trans_eq (by rw [heq]))))
  simp only [hw, hΛ] at h1
  nlinarith [mul_nonneg hc0.le (sq_nonneg (D t₀ z)),
    mul_nonneg (mul_nonneg hc0.le (Nat.cast_nonneg (α := ℝ) n)) (sq_nonneg (D t₀ z))]

end Riemannian
