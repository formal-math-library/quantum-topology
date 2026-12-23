/-
Short-time solutions of quasilinear systems on the torus.
-/
import Canon.Lemmas.Parabolic.Torus.Quasilinear.Bootstrap
import Canon.Lemmas.Parabolic.Torus.Quasilinear.Limit
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Short-time existence

`Parabolic.QuasilinearSystem.exists_solution`: an admissible system on the torus has, for smooth periodic
initial values whose energy of order `2 d + 10` is at most `R` and initial times in `[0, τ]`,
smooth periodic solutions on closed intervals of a length depending on `R` and `τ` alone, which
leave the initial value at a speed bounded in the same way.

The solution is the limit of a subsequence of Galerkin approximations: they are bounded in every
Sobolev sum, so the subsequence converges uniformly with all space derivatives, the limit solves
the differentiated equations in integral form, and the bootstrap in time gives smoothness.
-/

open scoped ContDiff Topology
open MeasureTheory Set Filter

noncomputable section

namespace Parabolic

variable {d m L : ℕ}

/-- A pointwise limit of functions whose derivatives are continuous, uniformly bounded and
converge pointwise to a continuous function has that function as its derivative. -/
theorem hasDerivWithinAt_of_tendsto {a b M : ℝ} {f g : ℕ → ℝ → ℝ} {F G : ℝ → ℝ}
    (hf : ∀ n, ∀ t ∈ Icc a b, HasDerivWithinAt (f n) (g n t) (Icc a b) t)
    (hg : ∀ n, ContinuousOn (g n) (Icc a b)) (hb : ∀ n, ∀ t ∈ Icc a b, ‖g n t‖ ≤ M)
    (hG : ContinuousOn G (Icc a b))
    (hfl : ∀ t ∈ Icc a b, Tendsto (fun n => f n t) atTop (𝓝 (F t)))
    (hgl : ∀ t ∈ Icc a b, Tendsto (fun n => g n t) atTop (𝓝 (G t)))
    {t : ℝ} (ht : t ∈ Icc a b) : HasDerivWithinAt F (G t) (Icc a b) t := by
  have hab : a ≤ b := ht.1.trans ht.2
  have hint : ∀ s ∈ Icc a b, F s - F a = ∫ r in a..s, G r := by
    intro s hs
    have hsub : Icc a s ⊆ Icc a b := Icc_subset_Icc le_rfl hs.2
    have huI : uIoc a s ⊆ Icc a b := by
      rw [uIoc_of_le hs.1]; exact Ioc_subset_Icc_self.trans hsub
    have h1 : ∀ n, ∫ r in a..s, g n r = f n s - f n a := fun n =>
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
        (fun r hr => (hf n r (hsub hr)).continuousWithinAt.mono hsub)
        (fun r hr => (hf n r (hsub (Ioo_subset_Icc_self hr))).hasDerivAt
          (Icc_mem_nhds hr.1 (hr.2.trans_le hs.2)))
        (((hg n).mono hsub).intervalIntegrable_of_Icc hs.1)
    have h2 : Tendsto (fun n => ∫ r in a..s, g n r) atTop (𝓝 (∫ r in a..s, G r)) :=
      intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M)
        (Eventually.of_forall fun n =>
          ((hg n).mono huI).aestronglyMeasurable measurableSet_uIoc)
        (Eventually.of_forall fun n => Eventually.of_forall fun r hr => hb n r (huI hr))
        intervalIntegrable_const (Eventually.of_forall fun r hr => hgl r (huI hr))
    simp only [h1] at h2
    exact tendsto_nhds_unique ((hfl s hs).sub (hfl a (left_mem_Icc.2 hab))) h2
  set G' : ℝ → ℝ := IccExtend hab (fun r : Icc a b => G r) with hG'
  have hc : Continuous G' := (continuousOn_iff_continuous_domRestrict.1 hG).Icc_extend'
  have e : ∀ r ∈ Icc a b, G' r = G r := fun r hr => IccExtend_of_mem _ _ hr
  have hd : HasDerivWithinAt (fun s => F a + ∫ r in a..s, G' r) (G' t) (Icc a b) t :=
    ((hc.integral_hasStrictDerivAt a t).hasDerivAt.const_add _).hasDerivWithinAt
  have he : ∀ s ∈ Icc a b, F s = F a + ∫ r in a..s, G' r := by
    intro s hs
    rw [intervalIntegral.integral_congr (g := G) fun r hr => e r ?_, ← hint s hs]
    · ring
    · rw [uIcc_of_le hs.1] at hr
      exact Icc_subset_Icc le_rfl hs.2 hr
  exact (e t ht) ▸ hd.congr he (he t ht)

namespace QuasilinearSystem

variable {S : QuasilinearSystem d m L}

/-- A derivative of the projected right hand side is bounded by a Sobolev bound of the right hand
side. -/
theorem abs_pdl_trigProj_rhs_le (hS : S.IsAdmissible) {t C : ℝ}
    {U : Fin m → (Fin d → ℝ) → ℝ} (hU : ∀ j, IsPeriodic (U j) ∧ ContDiff ℝ ∞ (U j))
    (i : Fin m) {l : List (Fin d)} {k : ℕ} (hk : d + l.length ≤ k)
    (h : sob k (S.rhs t U i) ≤ C) (n : ℕ) (x : Fin d → ℝ) :
    |pdl l (trigProj n (S.rhs t U i)) x| ≤ √(3 ^ d * C) := by
  have hp := S.isPeriodic_rhs hS t (fun j => (hU j).1) i
  have hs := S.contDiff_rhs hS t (fun j => (hU j).2) i
  refine (abs_pdl_le_sqrt_sob (isPeriodic_contDiff_trigProj n _).2
    (isPeriodic_contDiff_trigProj n _).1 l hk x).trans (Real.sqrt_le_sqrt ?_)
  exact mul_le_mul_of_nonneg_left ((sob_trigProj_le n k hp hs).trans h) (by positivity)

/-- If the derivatives of a bounded sequence of tuples converge, so do the derivatives of the
projections, at growing levels, of the right hand sides. -/
theorem tendsto_pdl_trigProj_rhs (hS : S.IsAdmissible) (t : ℝ) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) {V : ℕ → Fin m → (Fin d → ℝ) → ℝ} {U : Fin m → (Fin d → ℝ) → ℝ}
    (hV : ∀ n j, IsPeriodic (V n j) ∧ ContDiff ℝ ∞ (V n j))
    (hU : ∀ j, IsPeriodic (U j) ∧ ContDiff ℝ ∞ (U j))
    (hbd : ∀ k, ∃ B, ∀ n, sobTuple k (V n) ≤ B)
    (hlim : ∀ j l x, Tendsto (fun n => pdl l (V n j) x) atTop (𝓝 (pdl l (U j) x)))
    (i : Fin m) (l : List (Fin d)) (x : Fin d → ℝ) :
    Tendsto (fun n => pdl l (trigProj (φ n) (S.rhs t (V n) i)) x) atTop
      (𝓝 (pdl l (S.rhs t U i) x)) := by
  set h : ℕ → (Fin d → ℝ) → ℝ := fun n => S.rhs t (V n) i with hh
  set h₀ : (Fin d → ℝ) → ℝ := S.rhs t U i with hh₀
  have hp : ∀ n, IsPeriodic (h n) := fun n => S.isPeriodic_rhs hS t (fun j => (hV n j).1) i
  have hs : ∀ n, ContDiff ℝ ∞ (h n) := fun n => S.contDiff_rhs hS t (fun j => (hV n j).2) i
  have hp₀ : IsPeriodic h₀ := S.isPeriodic_rhs hS t (fun j => (hU j).1) i
  have hs₀ : ContDiff ℝ ∞ h₀ := S.contDiff_rhs hS t (fun j => (hU j).2) i
  have hdp : ∀ n, IsPeriodic (h n - h₀) := fun n y p => by
    simp only [Pi.sub_apply, hp n y p, hp₀ y p]
  have hpt : ∀ l' y, Tendsto (fun n => pdl l' (h n - h₀) y) atTop (𝓝 0) := by
    intro l' y
    obtain ⟨κ, _, σ, G, -, hG, e⟩ := exists_pdl_rhs_eq hS i l'
    have h2 : Tendsto (fun n => G (t, y, jetValue σ (V n) y)) atTop
        (𝓝 (G (t, y, jetValue σ U y))) :=
      (hG.continuous.tendsto _).comp (tendsto_const_nhds.prodMk_nhds
        (tendsto_const_nhds.prodMk_nhds (tendsto_pi_nhds.2 fun b => hlim _ _ y)))
    rw [← e t U (fun j => (hU j).2) y] at h2
    have h3 := h2.sub_const (pdl l' h₀ y)
    rw [sub_self] at h3
    refine h3.congr fun n => ?_
    rw [pdl_sub (hs n) hs₀, Pi.sub_apply, ← e t (V n) (fun j => (hV n j).2) y]
  have hbd' : ∀ l', ∃ C, ∀ n y, |pdl l' (h n - h₀) y| ≤ C := by
    intro l'
    obtain ⟨B, hB⟩ := hbd (d + 2 + l'.length)
    obtain ⟨C, hC⟩ := exists_abs_pdl_rhs_le hS t t B i l'
    obtain ⟨C₀, hC₀⟩ := (hp₀.pdl l').exists_abs_le (contDiff_pdl hs₀ l').continuous
    refine ⟨C + C₀, fun n y => ?_⟩
    rw [pdl_sub (hs n) hs₀]
    exact (abs_sub _ _).trans
      (add_le_add (hC t ⟨le_rfl, le_rfl⟩ (V n) (hV n) (hB n) y) (hC₀ y))
  set k := d + l.length
  have hsum : Tendsto (fun n => 3 ^ d * (2 * sob k (trigProj (φ n) h₀ - h₀) +
      2 * sob k (h n - h₀))) atTop (𝓝 0) := by
    have h1 := (tendsto_sob_trigProj_sub k hp₀ hs₀).comp hφ.tendsto_atTop
    have h2 := tendsto_sob_of_dominated (f := fun n => h n - h₀) (fun n => (hs n).sub hs₀)
      hpt hbd' k
    have h3 := ((h1.const_mul 2).add (h2.const_mul 2)).const_mul ((3 : ℝ) ^ d)
    rw [mul_zero, add_zero, mul_zero] at h3
    exact h3
  rw [tendsto_iff_dist_tendsto_zero]
  have hsqrt := hsum.sqrt
  rw [Real.sqrt_zero] at hsqrt
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hsqrt
  have hd := isPeriodic_contDiff_trigProj (φ n) (h n - h₀)
  have hP := isPeriodic_contDiff_trigProj (φ n) h₀
  have e : trigProj (φ n) (h n) - h₀ =
      trigProj (φ n) (h n - h₀) + (trigProj (φ n) h₀ - h₀) := by
    rw [← add_sub_assoc, ← trigProj_add (f := h n - h₀) _ ((hs n).sub hs₀).continuous
      hs₀.continuous, sub_add_cancel]
  rw [Real.dist_eq, show pdl l (trigProj (φ n) (h n)) x - pdl l h₀ x =
    pdl l (trigProj (φ n) (h n) - h₀) x by
      rw [pdl_sub (isPeriodic_contDiff_trigProj _ _).2 hs₀]; rfl]
  refine (abs_pdl_le_sqrt_sob (f := trigProj (φ n) (h n) - h₀)
    ((isPeriodic_contDiff_trigProj _ _).2.sub hs₀)
    (fun y p => by simp only [Pi.sub_apply, (isPeriodic_contDiff_trigProj _ _).1 y p, hp₀ y p])
    l (k := k) le_rfl x).trans (Real.sqrt_le_sqrt ?_)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [e]
  refine (sob_add_le k (g := trigProj (φ n) h₀ - h₀) hd.2 (hP.2.sub hs₀)).trans ?_
  have := sob_trigProj_le (φ n) k (hdp n) ((hs n).sub hs₀)
  linarith

/-- A bounded and Lipschitz sequence of smooth periodic tuples on a slab, bounded in every
Sobolev sum, has a subsequence converging with all space derivatives to a tuple with the same
properties. -/
theorem exists_subseq_limit {a b M : ℝ} (hM : 0 ≤ M) {V : ℕ → ℝ → Fin m → (Fin d → ℝ) → ℝ}
    (hsm : ∀ n t i, IsPeriodic (V n t i) ∧ ContDiff ℝ ∞ (V n t i))
    (hcont : ∀ n i (l : List (Fin d)),
      ContinuousOn (fun q : ℝ × (Fin d → ℝ) => pdl l (V n q.1 i) q.2) (Icc a b ×ˢ univ))
    (hVk : ∀ k, ∃ B, ∀ n, ∀ t ∈ Icc a b, sobTuple k (V n t) ≤ B)
    (hbd : ∀ n, ∀ t ∈ Icc a b, ∀ i x, |V n t i x| ≤ M)
    (hlip : ∀ n, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ i x y,
      |V n s i x - V n t i y| ≤ M * (|s - t| + ‖x - y‖)) :
    ∃ (φ : ℕ → ℕ) (U : ℝ → Fin m → (Fin d → ℝ) → ℝ), StrictMono φ ∧
      (∀ t ∈ Icc a b, ∀ i, IsPeriodic (U t i) ∧ ContDiff ℝ ∞ (U t i)) ∧
      (∀ i (l : List (Fin d)),
        ContinuousOn (fun q : ℝ × (Fin d → ℝ) => pdl l (U q.1 i) q.2) (Icc a b ×ˢ univ)) ∧
      ∀ t ∈ Icc a b, ∀ i l x,
        Tendsto (fun n => pdl l (V (φ n) t i) x) atTop (𝓝 (pdl l (U t i) x)) := by
  obtain ⟨φ, hφ, hcauchy⟩ :=
    exists_subseq_uniformCauchy hM V (fun n t i => (hsm n t i).1) hbd hlip
  set W : Fin m → List (Fin d) → ℝ × (Fin d → ℝ) → ℝ :=
    fun i l q => limUnder atTop fun n => pdl l (V (φ n) q.1 i) q.2 with hW
  have hW' : ∀ i l, TendstoUniformlyOn
      (fun n (q : ℝ × (Fin d → ℝ)) => pdl l (V (φ n) q.1 i) q.2) (W i l) atTop
      (Icc a b ×ˢ univ) := by
    intro i l
    have hk : ∀ k, ∃ B, ∀ n, ∀ t ∈ Icc a b, sob k (V (φ n) t i) ≤ B := fun k =>
      (hVk k).imp fun B hB n t ht => (sob_le_sobTuple k _ i).trans (hB _ t ht)
    have hc := uniformCauchySeqOn_pdl (fun n t => hsm (φ n) t i) hk (hcauchy i) l
    exact hc.tendstoUniformlyOn_of_tendsto fun q hq => (hc.cauchySeq hq).tendsto_limUnder
  have hWlim : ∀ i l, ∀ t ∈ Icc a b, ∀ x,
      Tendsto (fun n => pdl l (V (φ n) t i) x) atTop (𝓝 (W i l (t, x))) :=
    fun i l t ht x => (hW' i l).tendsto_at ⟨ht, mem_univ x⟩
  have hUs : ∀ t ∈ Icc a b, ∀ i, ContDiff ℝ ∞ (fun x => W i [] (t, x)) ∧
      ∀ l, pdl l (fun x => W i [] (t, x)) = fun x => W i l (t, x) := fun t ht i =>
    contDiff_of_tendstoUniformly_pdl (fun n => (hsm (φ n) t i).2)
      (g := fun l x => W i l (t, x)) fun l => Metric.tendstoUniformly_iff.2 fun ε hε =>
        (Metric.tendstoUniformlyOn_iff.1 (hW' i l) ε hε).mono fun n hn x =>
          hn (t, x) ⟨ht, mem_univ x⟩
  refine ⟨φ, fun t i x => W i [] (t, x), hφ, fun t ht i => ⟨fun x p => ?_, (hUs t ht i).1⟩,
    fun i l => ?_, fun t ht i l x => ?_⟩
  · exact tendsto_nhds_unique (hWlim i [] t ht _)
      ((hWlim i [] t ht x).congr fun n => ((hsm (φ n) t i).1 x p).symm)
  · exact ((hW' i l).continuousOn (Frequently.of_forall fun n => hcont (φ n) i l)).congr
      fun q hq => congrFun ((hUs q.1 hq.1 i).2 l) q.2
  · rw [(hUs t ht i).2 l]
    exact hWlim i l t ht x

/-- A pointwise limit of projections of a smooth periodic function at growing levels is the
function. -/
theorem eq_of_tendsto_trigProj {φ : ℕ → ℕ} (hφ : StrictMono φ) {f g : (Fin d → ℝ) → ℝ}
    (hf : IsPeriodic f ∧ ContDiff ℝ ∞ f)
    (h : ∀ x, Tendsto (fun n => trigProj (φ n) f x) atTop (𝓝 (g x))) : g = f := by
  funext x
  refine tendsto_nhds_unique (h x) ?_
  have h0 := (((tendsto_sob_trigProj_sub d hf.1 hf.2).comp
    hφ.tendsto_atTop).const_mul ((3 : ℝ) ^ d)).sqrt
  rw [mul_zero, Real.sqrt_zero] at h0
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h0
  rw [Real.dist_eq]
  exact Real.abs_le_sqrt (sq_le_sob (f := trigProj (φ n) f - f)
    ((isPeriodic_contDiff_trigProj _ _).2.sub hf.2)
    (fun y p => by
      simp only [Pi.sub_apply, (isPeriodic_contDiff_trigProj _ _).1 y p, hf.1 y p]) x)

/-- A limit of approximations, with all space derivatives, satisfies the differentiated
equations. -/
theorem hasDerivWithinAt_pdl_limit (hS : S.IsAdmissible) {a b : ℝ}
    {U₀ : Fin m → (Fin d → ℝ) → ℝ} {V : ℕ → ℝ → Fin m → (Fin d → ℝ) → ℝ}
    {U : ℝ → Fin m → (Fin d → ℝ) → ℝ} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hV : ∀ n, S.IsApproximation a b U₀ n (V n))
    (hVk : ∀ k, ∃ B, ∀ n, ∀ t ∈ Icc a b, sobTuple k (V n t) ≤ B)
    (hU : ∀ t ∈ Icc a b, ∀ i, IsPeriodic (U t i) ∧ ContDiff ℝ ∞ (U t i))
    (hUc : ∀ i (l : List (Fin d)),
      ContinuousOn (fun q : ℝ × (Fin d → ℝ) => pdl l (U q.1 i) q.2) (Icc a b ×ˢ univ))
    (hlim : ∀ t ∈ Icc a b, ∀ i l x,
      Tendsto (fun n => pdl l (V (φ n) t i) x) atTop (𝓝 (pdl l (U t i) x)))
    (i : Fin m) (l : List (Fin d)) {t : ℝ} (ht : t ∈ Icc a b) (x : Fin d → ℝ) :
    HasDerivWithinAt (fun s => pdl l (U s i) x) (pdl l (S.rhs t (U t) i) x) (Icc a b) t := by
  have hgc : ContinuousOn (fun s => pdl l (S.rhs s (U s) i) x) (Icc a b) := by
    obtain ⟨κ, _, σ, G, -, hG, e⟩ := exists_pdl_rhs_eq hS i l
    refine (hG.continuous.comp_continuousOn (continuousOn_id.prodMk
      (continuousOn_const.prodMk (continuousOn_pi.2 fun b => ?_)))).congr
      fun s hs => e s (U s) (fun j => (hU s hs j).2) x
    exact (hUc (σ b).1 (σ b).2).comp (continuousOn_id.prodMk continuousOn_const)
      fun s hs => ⟨hs, mem_univ x⟩
  obtain ⟨Bg, hBg⟩ := hVk (d + 2 + (d + l.length + 0))
  obtain ⟨Cg, -, hCg⟩ := exists_sob_pdl_rhs_le hS a b Bg (d + l.length) []
  exact hasDerivWithinAt_of_tendsto
    (g := fun n s => pdl l (trigProj (φ n) (S.rhs s (V (φ n) s) i)) x) (M := √(3 ^ d * Cg))
    (G := fun s => pdl l (S.rhs s (U s) i) x)
    (fun n r hr => (hV (φ n)).equation i l r hr x)
    (fun n => (hV (φ n)).continuous_deriv i l x)
    (fun n s hs => abs_pdl_trigProj_rhs_le hS ((hV (φ n)).smooth s) i le_rfl
      (hCg s hs _ ((hV (φ n)).smooth s) (hBg (φ n) s hs) i) (φ n) x)
    hgc (fun r hr => hlim r hr i l x)
    (fun s hs => tendsto_pdl_trigProj_rhs hS s hφ (fun n j => (hV (φ n)).smooth s j)
      (hU s hs) (fun k => (hVk k).imp fun B hB n => hB (φ n) s hs) (hlim s hs) i l x)
    ht

/-- **Short-time existence for quasilinear systems on the torus.** The time of existence and the
speed at which the solution leaves its initial value depend only on a bound of the initial energy
of order `2 d + 10` and of the initial time. -/
theorem exists_solution (hS : S.IsAdmissible) (R τ : ℝ) :
    ∃ T > 0, T ≤ 1 ∧ ∃ C, ∀ t₀ ∈ Icc 0 τ, ∀ U₀ : Fin m → (Fin d → ℝ) → ℝ,
      (∀ i, IsPeriodic (U₀ i) ∧ ContDiff ℝ ∞ (U₀ i)) → sobTuple (2 * d + 10) U₀ ≤ R →
      ∃ U, S.IsSolutionOn t₀ (t₀ + T) U ∧ U t₀ = U₀ ∧
        ∀ t ∈ Icc t₀ (t₀ + T), ∀ i x, |U t i x - U₀ i x| ≤ C * (t - t₀) := by
  obtain ⟨T, hT, hT1, B, happ⟩ := exists_approximation hS R τ
  obtain ⟨Cd, -, hCd⟩ := exists_sob_pdl_rhs_le hS 0 (τ + 1) B d []
  refine ⟨T, hT, hT1, √(3 ^ d * Cd), fun t₀ ht₀ U₀ hU₀ hR => ?_⟩
  obtain ⟨V, hV, hVB, hVk⟩ := happ t₀ ht₀ U₀ hU₀ hR
  have ht₀I : t₀ ∈ Icc t₀ (t₀ + T) := left_mem_Icc.2 (by linarith)
  -- the approximations move at bounded speed
  have hspeed : ∀ n, ∀ s ∈ Icc t₀ (t₀ + T), ∀ t ∈ Icc t₀ (t₀ + T), ∀ i x,
      |V n s i x - V n t i x| ≤ √(3 ^ d * Cd) * |s - t| := by
    intro n s hs t ht i x
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr => (hV n).equation i [] r hr x) (fun r hr => ?_) (convex_Icc _ _) ht hs
    exact abs_pdl_trigProj_rhs_le hS ((hV n).smooth r) i (k := d) (by simp)
      (hCd r ⟨ht₀.1.trans hr.1, hr.2.trans (by linarith [ht₀.2])⟩ (V n r) ((hV n).smooth r)
        ((sobTuple_mono (by simp; omega) _).trans (hVB n r hr)) i) n x
  have hsup : ∀ n, ∀ t ∈ Icc t₀ (t₀ + T), ∀ i (l : List (Fin d)),
      d + l.length ≤ 2 * d + 10 → ∀ x, |pdl l (V n t i) x| ≤ √(3 ^ d * B) :=
    fun n t ht i l hl x =>
      (abs_pdl_le_sqrt_sob ((hV n).smooth t i).2 ((hV n).smooth t i).1 l hl x).trans
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
          ((sob_le_sobTuple _ _ i).trans (hVB n t ht)) (by positivity)))
  set P := √(3 ^ d * B)
  set Q := √(3 ^ d * Cd)
  have hP : 0 ≤ P := Real.sqrt_nonneg _
  have hQ : 0 ≤ Q := Real.sqrt_nonneg _
  have hdP : 0 ≤ (d : ℝ) * P := mul_nonneg (Nat.cast_nonneg d) hP
  obtain ⟨φ, U, hφ, hU, hUc, hlim⟩ := exists_subseq_limit (M := P + d * P + Q) (by positivity)
    (fun n => (hV n).smooth) (fun n => (hV n).continuous) hVk
    (fun n t ht i x => (hsup n t ht i [] (by simp; omega) x).trans (by linarith))
    (fun n s hs t ht i x y => by
      have h2 := abs_sub_le_of_abs_pd_le ((hV n).smooth t i).2 hP
        (fun p z => hsup n t ht i [p] (by simp; omega) z) y x
      calc |V n s i x - V n t i y| ≤ |V n s i x - V n t i x| + |V n t i x - V n t i y| :=
            abs_sub_le _ _ _
        _ ≤ Q * |s - t| + d * P * ‖x - y‖ := add_le_add (hspeed n s hs t ht i x) h2
        _ ≤ (P + d * P + Q) * |s - t| + (P + d * P + Q) * ‖x - y‖ :=
            add_le_add (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
              (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
        _ = (P + d * P + Q) * (|s - t| + ‖x - y‖) := (mul_add _ _ _).symm)
  have hinit : U t₀ = U₀ := funext fun i => eq_of_tendsto_trigProj hφ (hU₀ i) fun x =>
    (hlim t₀ ht₀I i [] x).congr fun n => by rw [pdl_nil, (hV (φ n)).initial]
  refine ⟨U, isSolutionOn_of_hasDerivWithinAt hS (by linarith) (fun t ht i => (hU t ht i).1)
    (fun t ht i => (hU t ht i).2) hUc
    (fun i l t ht x => hasDerivWithinAt_pdl_limit hS hφ hV hVk hU hUc hlim i l ht x),
    hinit, fun t ht i x => ?_⟩
  rw [← hinit]
  refine le_of_tendsto ((hlim t ht i [] x).sub (hlim t₀ ht₀I i [] x)).abs
    (Eventually.of_forall fun n => ?_)
  simpa [abs_of_nonneg (sub_nonneg.2 ht.1)] using hspeed (φ n) t ht t₀ ht₀I i x

end QuasilinearSystem

end Parabolic
