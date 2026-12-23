/-
Compactness of bounded families of periodic functions on a slab.
-/
import Canon.Lemmas.Parabolic.Torus.Quasilinear.Approximation
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Limits of approximations

* `Parabolic.exists_subseq_uniformCauchy`: periodic tuples on a slab, uniformly bounded and
  Lipschitz, have a uniformly Cauchy subsequence.
* `Parabolic.uniformCauchySeqOn_pdl`: when the Sobolev sums are bounded, all the space derivatives
  of a uniformly Cauchy sequence are uniformly Cauchy.
* `Parabolic.contDiff_of_tendstoUniformly_pdl`: a limit of smooth functions all whose derivatives
  converge uniformly is smooth, and its derivatives are the limits.
* `Parabolic.tendsto_sob_of_dominated`: dominated convergence in every Sobolev sum.
-/

open scoped ContDiff Topology NNReal BoundedContinuousFunction
open MeasureTheory Set Filter

noncomputable section

namespace Parabolic

variable {d m : ℕ}

/-- A derivative of a difference of smooth functions. -/
theorem pdl_sub {f g : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (l : List (Fin d)) : pdl l (f - g) = pdl l f - pdl l g := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [pdl_cons, ih, pd_sub (contDiff_pdl hf l) (contDiff_pdl hg l)]; rfl

/-- The Sobolev sum of a difference of two smooth functions. -/
theorem sob_sub_le (k : ℕ) {f g : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    sob k (f - g) ≤ 2 * sob k f + 2 * sob k g := by
  have hneg : ∀ (k : ℕ) (g : (Fin d → ℝ) → ℝ), sob k (-g) = sob k g := by
    intro k
    induction k with
    | zero => intro g; simp [sob]
    | succ k ih =>
      intro g
      have hp : ∀ i, pd i (-g) = -pd i g := fun i => by funext x; simp [pd, fderiv_neg]
      simp [sob, hp, ih]
  rw [sub_eq_add_neg, ← hneg k g]
  exact sob_add_le k hf hg.neg

/-- The differential of a function of the standard space by its partial derivatives. -/
theorem fderiv_eq_sum_pd (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    fderiv ℝ f x = ∑ p, pd p f x • (ContinuousLinearMap.proj p : (Fin d → ℝ) →L[ℝ] ℝ) := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h := congrFun (alongField_eq_sum (fun _ => v) f) x
  simp only [alongField, Finset.sum_apply, Pi.mul_apply] at h
  rw [h, _root_.sum_apply]
  exact Finset.sum_congr rfl fun p _ => by simp [mul_comm]

/-- The difference of two values of a smooth function with bounded partial derivatives. -/
theorem abs_sub_le_of_abs_pd_le {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ p x, |pd p f x| ≤ M) (x y : Fin d → ℝ) : |f y - f x| ≤ d * M * ‖y - x‖ := by
  refine Convex.norm_image_sub_le_of_norm_fderiv_le (s := univ)
    (fun z _ => hf.differentiable (by simp) z) (fun z _ => ?_) convex_univ (mem_univ x) (mem_univ y)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [fderiv_eq_sum_pd, _root_.sum_apply, Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (M * ‖v‖) fun p _ => ?_).trans (le_of_eq (by simp; ring))
  simpa [abs_mul] using mul_le_mul (h p z) (norm_le_pi_norm v p) (abs_nonneg _) hM

/-- Periodic tuples on a slab, uniformly bounded and uniformly Lipschitz in time and space, have
a subsequence which is uniformly Cauchy on the slab. -/
theorem exists_subseq_uniformCauchy {a b M : ℝ} (hM : 0 ≤ M)
    (V : ℕ → ℝ → Fin m → (Fin d → ℝ) → ℝ)
    (hper : ∀ n t i, IsPeriodic (V n t i))
    (hbd : ∀ n, ∀ t ∈ Icc a b, ∀ i x, |V n t i x| ≤ M)
    (hlip : ∀ n, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ i x y,
      |V n s i x - V n t i y| ≤ M * (|s - t| + ‖x - y‖)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, UniformCauchySeqOn
      (fun n (q : ℝ × (Fin d → ℝ)) => V (φ n) q.1 i q.2) atTop (Icc a b ×ˢ univ) := by
  set K : Set (ℝ × (Fin d → ℝ)) := Icc a b ×ˢ cube d with hK
  have : CompactSpace K :=
    isCompact_iff_compactSpace.1 ((isCompact_Icc (a := a) (b := b)).prod isCompact_cube)
  have hl : ∀ n, LipschitzWith (2 * M).toNNReal
      (fun q : K => fun i => V n q.1.1 i q.1.2) := by
    intro n
    refine LipschitzWith.of_dist_le_mul fun p q => ?_
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]
    refine (hlip n _ p.2.1 _ q.2.1 i _ _).trans ?_
    have h1 : |p.1.1 - q.1.1| ≤ dist p q := by
      rw [Subtype.dist_eq, Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _
    have h2 : ‖p.1.2 - q.1.2‖ ≤ dist p q := by
      rw [Subtype.dist_eq, Prod.dist_eq, ← dist_eq_norm]; exact le_max_right _ _
    nlinarith
  let F : ℕ → (K →ᵇ (Fin m → ℝ)) :=
    fun n => BoundedContinuousFunction.mkOfCompact ⟨_, (hl n).continuous⟩
  have hcpt : IsCompact (closure (range F)) := by
    refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall 0 M)
      (isCompact_closedBall _ _) _ ?_ ?_
    · rintro f q ⟨n, rfl⟩
      exact mem_closedBall_zero_iff.2
        ((pi_norm_le_iff_of_nonneg hM).2 fun i => hbd n _ q.2.1 i _)
    · refine (LipschitzWith.uniformEquicontinuous _ (2 * M).toNNReal ?_).equicontinuous
      rintro ⟨f, n, rfl⟩
      exact hl n
  obtain ⟨g, -, φ, hφ, hlim⟩ :=
    hcpt.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  refine ⟨φ, hφ, fun i => Metric.uniformCauchySeqOn_iff.2 fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq ε hε
  refine ⟨N, fun n hn n' hn' q hq => ?_⟩
  obtain ⟨y, hy, e⟩ := IsPeriodic.exists_mem_cube
    (f := fun x => V (φ n) q.1 i x - V (φ n') q.1 i x)
    (fun x p => by simp only [hper _ _ i x p]) q.2
  rw [Real.dist_eq, e]
  have h1 := (BoundedContinuousFunction.dist_coe_le_dist (f := F (φ n)) (g := F (φ n'))
    ⟨(q.1, y), hq.1, hy⟩).trans_lt (hN n hn n' hn')
  rw [← Real.dist_eq]
  exact (dist_le_pi_dist _ _ i).trans_lt h1

/-- When all the Sobolev sums are bounded, every space derivative of a uniformly Cauchy sequence
on a slab is uniformly Cauchy. -/
theorem uniformCauchySeqOn_pdl {a b : ℝ} {v : ℕ → ℝ → (Fin d → ℝ) → ℝ}
    (hv : ∀ n t, IsPeriodic (v n t) ∧ ContDiff ℝ ∞ (v n t))
    (hbd : ∀ k, ∃ B, ∀ n, ∀ t ∈ Icc a b, sob k (v n t) ≤ B)
    (hc : UniformCauchySeqOn (fun n (q : ℝ × (Fin d → ℝ)) => v n q.1 q.2) atTop
      (Icc a b ×ˢ univ)) (l : List (Fin d)) :
    UniformCauchySeqOn (fun n (q : ℝ × (Fin d → ℝ)) => pdl l (v n q.1) q.2) atTop
      (Icc a b ×ˢ univ) := by
  set w : (ℕ × ℕ) × Icc a b → (Fin d → ℝ) → ℝ :=
    fun z => v z.1.1 z.2 - v z.1.2 z.2 with hw
  set F : Filter ((ℕ × ℕ) × Icc a b) := atTop ×ˢ ⊤ with hF
  have hper : ∀ z, IsPeriodic (w z) := fun z x p => by
    simp only [hw, Pi.sub_apply, (hv _ _).1 x p]
  have h0 : Tendsto (fun z => sob 0 (w z)) F (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.1 hc (√(ε / 2)) (by positivity)
    rw [hF, eventually_prod_iff]
    refine ⟨fun z => N ≤ z.1 ∧ N ≤ z.2,
      eventually_atTop.2 ⟨(N, N), fun z hz => ⟨hz.1, hz.2⟩⟩, fun _ => True,
      Eventually.of_forall fun _ => trivial, fun {z} hz {t} _ => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sob_nonneg _ _)]
    refine lt_of_le_of_lt (sob_le_of_abs_pdl_le 0 (M := √(ε / 2)) ((hv _ _).2.sub (hv _ _).2)
      fun l' hl' x _ => ?_) ?_
    · rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hl'), pdl_nil]
      exact (hN z.1 hz.1 z.2 hz.2 (↑t, x) ⟨t.2, mem_univ _⟩).le
    · rw [pow_zero, one_mul, Real.sq_sqrt (by positivity)]
      linarith
  have hk := tendsto_sob_zero (f := w) (L := F) (fun z => (hv _ _).2.sub (hv _ _).2) hper (fun k => by
    obtain ⟨B, hB⟩ := hbd k
    exact ⟨4 * B, Eventually.of_forall fun z => (sob_sub_le k (hv _ _).2 (hv _ _).2).trans
      (by linarith [hB z.1.1 z.2 z.2.2, hB z.1.2 z.2 z.2.2])⟩) h0 (d + l.length)
  refine Metric.uniformCauchySeqOn_iff.2 fun ε hε => ?_
  have hev := (hk.const_mul ((3 : ℝ) ^ d)).eventually_lt_const
    (show (3 : ℝ) ^ d * 0 < ε ^ 2 by rw [mul_zero]; positivity)
  rw [hF, eventually_prod_iff] at hev
  obtain ⟨p, hp, q, hq, hpq⟩ := hev
  obtain ⟨N, hN⟩ := eventually_atTop.1 hp
  refine ⟨max N.1 N.2, fun n hn n' hn' z hz => ?_⟩
  have h := hpq (hN (n, n') ⟨le_trans (le_max_left _ _) hn, le_trans (le_max_right _ _) hn'⟩)
    (y := ⟨z.1, hz.1⟩) (eventually_top.1 hq _)
  have h2 := (sq_pdl_le_sob ((hv n z.1).2.sub (hv n' z.1).2) (hper ((n, n'), ⟨z.1, hz.1⟩)) l
    z.2).trans_lt h
  rw [show (fun x => v n z.1 x - v n' z.1 x) = v n z.1 - v n' z.1 from rfl,
    pdl_sub (hv n z.1).2 (hv n' z.1).2] at h2
  rw [Real.dist_eq]
  exact abs_lt_of_sq_lt_sq h2 hε.le

/-- A limit of smooth functions all whose derivatives converge uniformly is smooth, and its
derivatives are the limits. -/
theorem contDiff_of_tendstoUniformly_pdl {f : ℕ → (Fin d → ℝ) → ℝ}
    {g : List (Fin d) → (Fin d → ℝ) → ℝ} (hf : ∀ n, ContDiff ℝ ∞ (f n))
    (hg : ∀ l, TendstoUniformly (fun n => pdl l (f n)) (g l) atTop) :
    ContDiff ℝ ∞ (g []) ∧ ∀ l, pdl l (g []) = g l := by
  have hd : ∀ l x, HasFDerivAt (g l)
      (∑ p, g (p :: l) x • (ContinuousLinearMap.proj p : (Fin d → ℝ) →L[ℝ] ℝ)) x := by
    intro l x
    refine hasFDerivAt_of_tendstoUniformly
      (f := fun n => pdl l (f n)) (f' := fun n => fderiv ℝ (pdl l (f n)))
      (g' := fun y => ∑ p, g (p :: l) y • (ContinuousLinearMap.proj p : (Fin d → ℝ) →L[ℝ] ℝ))
      ?_ (fun n y => ((contDiff_pdl (hf n) l).differentiable (by simp) y).hasFDerivAt)
      (fun y => (hg l).tendsto_at y) x
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hev : ∀ᶠ n in atTop, ∀ p, ∀ y,
        dist (g (p :: l) y) (pdl (p :: l) (f n) y) < ε / ((d : ℝ) + 1) :=
      eventually_all.2 fun p => Metric.tendstoUniformly_iff.1 (hg (p :: l)) _ (by positivity)
    filter_upwards [hev] with n hn y
    rw [dist_eq_norm, fderiv_eq_sum_pd]
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _
      (M := (d : ℝ) * (ε / ((d : ℝ) + 1))) (by positivity) fun v => ?_) ?_
    · rw [_root_.sub_apply, _root_.sum_apply, _root_.sum_apply, ← Finset.sum_sub_distrib,
        Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ (ε / ((d : ℝ) + 1) * ‖v‖) fun p _ => ?_).trans
        (le_of_eq (by simp; ring))
      simp only [_root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      rw [← sub_mul, abs_mul]
      exact mul_le_mul (hn p y).le (norm_le_pi_norm v p) (abs_nonneg _) (by positivity)
    · rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
  have hpd : ∀ p l, pd p (g l) = g (p :: l) := fun p l => funext fun x => by
    rw [pd, (hd l x).fderiv, _root_.sum_apply]
    simp [Pi.single_apply]
  have hpdl : ∀ l, pdl l (g []) = g l := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih => rw [pdl_cons, ih, hpd]
  have hsm : ∀ (n : ℕ) l, ContDiff ℝ n (g l) := by
    intro n
    induction n with
    | zero =>
      exact fun l => contDiff_zero.2 (continuous_iff_continuousAt.2 fun x =>
        (hd l x).continuousAt)
    | succ n ih =>
      intro l
      rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt]
      exact ⟨_, ContDiff.sum fun p _ => (ih (p :: l)).smul contDiff_const, hd l⟩
  exact ⟨contDiff_infty.2 fun n => hsm n [], hpdl⟩

/-- Dominated convergence in every Sobolev sum. -/
theorem tendsto_sob_of_dominated {f : ℕ → (Fin d → ℝ) → ℝ} (hf : ∀ n, ContDiff ℝ ∞ (f n))
    (hlim : ∀ l, ∀ x, Tendsto (fun n => pdl l (f n) x) atTop (𝓝 0))
    (hbd : ∀ l, ∃ C, ∀ n x, |pdl l (f n) x| ≤ C) (k : ℕ) :
    Tendsto (fun n => sob k (f n)) atTop (𝓝 0) := by
  have h0 : ∀ l, Tendsto (fun n => ∫ x in cube d, pdl l (f n) x ^ 2) atTop (𝓝 0) := by
    intro l
    obtain ⟨C, hC⟩ := hbd l
    have h := tendsto_integral_of_dominated_convergence
      (μ := (volume : Measure (Fin d → ℝ)).restrict (cube d))
      (F := fun n x => pdl l (f n) x ^ 2) (f := fun _ => (0 : ℝ)) (fun _ => C ^ 2)
      (fun n => ((contDiff_pdl (hf n) l).continuous.pow 2).aestronglyMeasurable)
      (integrableOn_const (hs := isCompact_cube.measure_lt_top.ne))
      (fun n => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hC n x) 2)
      (Eventually.of_forall fun x => by simpa using (hlim l x).pow 2)
    simpa using h
  have key : ∀ (k : ℕ) (l : List (Fin d)),
      Tendsto (fun n => sob k (pdl l (f n))) atTop (𝓝 0) := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      intro l
      simpa using! (h0 l).add (tendsto_finsetSum Finset.univ fun i _ => ih (i :: l))
  exact key k []

end Parabolic
