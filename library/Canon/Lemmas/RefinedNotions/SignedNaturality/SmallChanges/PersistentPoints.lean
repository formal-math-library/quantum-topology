/-
Maps near a holomorphic one meet the divisors of nearby points.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.DivisorCount

/-!
# Persistence of points on a divisor

A map of a disc to the symmetric product of a surface that is holomorphic near its only point on the
divisor of `p` turns about this divisor along the boundary.  So continuous maps near it meet the
divisors of all points near `p`.

## Main results

* `RefinedNotions.SignedNaturality.exists_eq_zero_of_norm_sub_lt`: zeros of continuous functions near a
  holomorphic one.
* `RefinedNotions.SignedNaturality.eventually_exists_mem_points_of_continuousOn`: persistence.
-/

open Set Filter Metric FloerAnalysis FloerAnalysis.Bubble
open HeegaardFloer.ModelDisk HeegaardFloer.MultiplicityUnique SymmetricProductSpace
open scoped Manifold Topology

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- **Rouché's theorem for continuous functions**: if `H` is holomorphic in a disc and its only
zero is the centre, then a continuous function that is closer to `H` on the circle than `H` is to
zero has a zero in the disc. -/
theorem exists_eq_zero_of_norm_sub_lt {H h : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hH : ContinuousOn H (closedBall c r)) (hd : DifferentiableOn ℂ H (ball c r))
    (h0 : ∀ z ∈ closedBall c r, H z = 0 ↔ z = c) (hh : ContinuousOn h (closedBall c r))
    (hlt : ∀ z ∈ sphere c r, ‖h z - H z‖ < ‖H z‖) : ∃ z ∈ closedBall c r, h z = 0 := by
  by_contra! hno
  -- the functions on the unit disc
  set σ : ℂ → ℂ := fun z => c + r * z with hσ
  have hσc : Continuous σ := by fun_prop
  have hdist (z : ℂ) : dist (σ z) c = r * ‖z‖ := by
    rw [hσ, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
  have hmaps : MapsTo σ (closedBall 0 1) (closedBall c r) := fun z hz => by
    rw [mem_closedBall, hdist]
    exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 hz)
  have hsphere {z : ℂ} (hz : ‖z‖ = 1) : σ z ∈ sphere c r := by rw [mem_sphere, hdist, hz, mul_one]
  have hσ0 {z : ℂ} : σ z = c ↔ z = 0 := by
    rw [hσ, add_eq_left, mul_eq_zero, or_iff_right (Complex.ofReal_ne_zero.2 hr.ne')]
  have hG : ContinuousOn (H ∘ σ) (closedBall 0 1) := hH.comp hσc.continuousOn hmaps
  have hG0 : ∀ z ∈ closedBall (0 : ℂ) 1, (H ∘ σ) z = 0 ↔ z = 0 := fun z hz =>
    (h0 _ (hmaps hz)).trans hσ0
  obtain ⟨n, hn⟩ := exists_hasWinding (hG.mono sphere_subset_closedBall) fun z hz h =>
    one_ne_zero (α := ℝ) (hz.symm.trans (norm_eq_zero.2 ((hG0 z (by simp [hz])).1 h)))
  -- the holomorphic one turns
  have han : AnalyticAt ℂ (H ∘ σ) 0 := by
    refine DifferentiableOn.analyticAt (s := ball 0 1) (hd.comp (by fun_prop) fun z hz => ?_)
      (ball_mem_nhds 0 one_pos)
    rw [mem_ball, hdist]
    exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.1 hz)
  have hone : (({0} : Finset ℂ).card : ℤ) ≤ n := by
    refine card_le_of_hasWinding hG (by simpa using hG0) (fun a ha => ?_) hn
    obtain rfl := Finset.mem_singleton.1 ha
    have hne : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), (H ∘ σ) z = 0 := fun h => by
      obtain ⟨z, hz, hz0⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
        ((eventually_nhdsWithin_of_eventually_nhds (closedBall_mem_nhds (0 : ℂ) one_pos)).and
          self_mem_nhdsWithin) : ∀ᶠ z in 𝓝[≠] (0 : ℂ), _).exists
      exact hz0.2 ((hG0 z hz0.1).1 hz)
    obtain ⟨k, g, hg, hg0, he⟩ := (han.exists_eventuallyEq_pow_smul_nonzero_iff).2 hne
    refine ⟨by simp, k, g, Nat.pos_of_ne_zero fun hk => hg0 ?_, hg.continuousAt, hg0, he⟩
    have := he.self_of_nhds
    rw [hk, pow_zero, one_smul] at this
    exact this.symm.trans ((hG0 0 (by simp)).2 rfl)
  -- the continuous one does not
  have hz : HasWinding (h ∘ σ) 0 := hasWinding_zero_of_forall_ne_zero
    (hh.comp hσc.continuousOn hmaps) fun z hz => hno _ (hmaps hz)
  have hn' : HasWinding (h ∘ σ) n := hasWinding_of_re_div_pos hn (hG.mono sphere_subset_closedBall)
    ((hh.comp hσc.continuousOn hmaps).mono sphere_subset_closedBall) fun z hz => by
      have h1 := hlt _ (hsphere hz)
      have hpos : 0 < ‖H (σ z)‖ := (norm_nonneg _).trans_lt h1
      have h2 : ‖h (σ z) / H (σ z) - 1‖ < 1 := by
        rw [div_sub_one (norm_pos_iff.1 hpos), norm_div]
        exact (div_lt_one hpos).2 h1
      have h3 := (Complex.abs_re_le_norm _).trans_lt h2
      rw [Complex.sub_re, Complex.one_re, abs_lt] at h3
      show 0 < (h (σ z) / H (σ z)).re
      linarith [h3.1]
  have := hz.unique hn'
  simp at hone
  omega

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- **A function of the divisors**: near a tuple `c` with the point `p` the tuples with a point `s`
near `p` are the zeros of a function that is continuous in both and holomorphic along holomorphic
maps. -/
theorem exists_divisorValue {c : SymmetricProductSpace S d} {p : S} (hp : p ∈ points c) :
    ∃ (N : Set S) (U : Set (SymmetricProductSpace S d)) (F : S → SymmetricProductSpace S d → ℂ),
      IsOpen N ∧ p ∈ N ∧ IsOpen U ∧ c ∈ U ∧ (∀ s ∈ N, ∀ x ∈ U, s ∈ points x ↔ F s x = 0) ∧
      ContinuousOn (fun a : S × SymmetricProductSpace S d => F a.1 a.2) (N ×ˢ U) ∧
      ∀ (s : S) (f : ℂ → SymmetricProductSpace S d) (z : ℂ), f z ∈ U →
        MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) f z →
        planeDeriv f z Complex.I = Complex.I • planeDeriv f z 1 →
          DifferentiableAt ℂ (fun w => F s (f w)) z := by
  classical
  set e := chartAt (Fin d → ℂ) c
  set φ := Classical.choose (exists_mem_maximalAtlas_forall_mem_source c)
  have hval : Continuous fun a : ℂ × (Fin d → ℂ) => CLS.value a.1 a.2 := by
    unfold CLS.value
    fun_prop
  refine ⟨φ.source, e.source, fun s x => CLS.value (φ s) (e x), φ.open_source,
    mem_chart_source (Fin d → ℂ) c p hp, e.open_source, mem_chart_source _ c,
    fun s hs x hx => CLS.mem_points_iff hx hs, hval.comp_continuousOn
      ((φ.continuousOn.comp continuousOn_fst fun a ha => ha.1).prodMk
        (e.continuousOn.comp continuousOn_snd fun a ha => ha.2)), fun s f z hz hmd hCR => ?_⟩
  have hch := differentiableAt_chartAt_comp_of_mfderiv hmd hCR hz
  exact (differentiableAt_const _).add (DifferentiableAt.fun_sum fun j _ =>
    (differentiableAt_pi.1 hch j).mul_const _)

/-- **Persistence.**  If `g` is holomorphic where its values lie in the open set `O` and meets the
divisor of `p` at an isolated point with its value in `O`, then continuous maps that converge to `g`
uniformly near the point eventually meet, near the point, the divisors of points that converge
to `p`. -/
theorem eventually_exists_mem_points_of_continuousOn {ι : Type*} {l : Filter ι}
    {f : ι → ℂ → SymmetricProductSpace S d} {g : ℂ → SymmetricProductSpace S d} {q : ι → S}
    {p : S} {O : Set (SymmetricProductSpace S d)} (hO : IsOpen O) {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hgO : g z₀ ∈ O) (hp : p ∈ points (g z₀))
    (hiso : ∀ z ∈ closedBall z₀ r, p ∈ points (g z) → z = z₀)
    (hg : ContinuousOn g (closedBall z₀ r))
    (hhol : ∀ z ∈ ball z₀ r, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) g z ∧
      (g z ∈ O → planeDeriv g z Complex.I = Complex.I • planeDeriv g z 1))
    (hf : ∀ᶠ i in l, ContinuousOn (f i) (closedBall z₀ r))
    (hlim : ∀ z ∈ closedBall z₀ r, Tendsto (fun a : ι × ℂ => f a.1 a.2)
      (l ×ˢ 𝓝[closedBall z₀ r] z) (𝓝 (g z)))
    (hq : Tendsto q l (𝓝 p)) :
    ∀ᶠ i in l, ∃ z ∈ closedBall z₀ r, q i ∈ points (f i z) := by
  obtain ⟨N, U, F, hN, hpN, hU, hcU, hzero, hFc, hFd⟩ := exists_divisorValue hp
  obtain ⟨r₁, hr₁, hr₁sub⟩ := nhdsWithin_basis_ball.mem_iff.1
    ((hg z₀ (mem_closedBall_self hr.le)).preimage_mem_nhdsWithin
      (inter_mem (hO.mem_nhds hgO) (hU.mem_nhds hcU)))
  set r' := min r r₁ / 2 with hr'
  have hr'0 : 0 < r' := by positivity
  have hsub : closedBall z₀ r' ⊆ closedBall z₀ r :=
    closedBall_subset_closedBall (by linarith [min_le_left r r₁])
  have hsub' : ball z₀ r' ⊆ ball z₀ r := ball_subset_ball (by linarith [min_le_left r r₁])
  have hgU : ∀ z ∈ closedBall z₀ r', g z ∈ O ∧ g z ∈ U := fun z hz =>
    hr₁sub ⟨mem_ball.2 ((mem_closedBall.1 hz).trans_lt (by linarith [min_le_right r r₁])), hsub hz⟩
  have hFat {s : S} {x : SymmetricProductSpace S d} (hs : s ∈ N) (hx : x ∈ U) :
      ContinuousAt (fun a : S × SymmetricProductSpace S d => F a.1 a.2) (s, x) :=
    hFc.continuousAt ((hN.prod hU).mem_nhds ⟨hs, hx⟩)
  have hH : ContinuousOn (fun z => F p (g z)) (closedBall z₀ r') := fun z hz =>
    ((hFat hpN (hgU z hz).2).tendsto.comp
      (tendsto_const_nhds.prodMk_nhds ((hg z (hsub hz)).mono hsub)) :)
  have hH0 : ∀ z ∈ closedBall z₀ r', F p (g z) = 0 ↔ z = z₀ := fun z hz =>
    (hzero p hpN _ (hgU z hz).2).symm.trans ⟨hiso z (hsub hz), fun h => h ▸ hp⟩
  have hlim' : ∀ z ∈ closedBall z₀ r', Tendsto (fun a : ι × ℂ => f a.1 a.2)
      (l ×ˢ 𝓝[closedBall z₀ r'] z) (𝓝 (g z)) := fun z hz =>
    (hlim z (hsub hz)).mono_left (prod_mono le_rfl (nhdsWithin_mono _ hsub))
  have hmem := eventually_forall_mem_of_isCompact (isCompact_closedBall z₀ r')
    (P := fun i z => f i z ∈ U) fun z hz =>
      (hlim' z hz).eventually (hU.mem_nhds (hgU z hz).2)
  have hnear := eventually_forall_mem_of_isCompact (isCompact_sphere z₀ r')
    (P := fun i z => ‖F (q i) (f i z) - F p (g z)‖ < ‖F p (g z)‖) fun z hz => by
      have hz' := sphere_subset_closedBall hz
      have hmono := nhdsWithin_mono z (sphere_subset_closedBall (x := z₀) (ε := r'))
      have h1 : Tendsto (fun a : ι × ℂ => F (q a.1) (f a.1 a.2)) (l ×ˢ 𝓝[sphere z₀ r'] z)
          (𝓝 (F p (g z))) := (hFat hpN (hgU z hz').2).tendsto.comp
        ((hq.comp tendsto_fst).prodMk_nhds ((hlim' z hz').mono_left (prod_mono le_rfl hmono)))
      have h2 : Tendsto (fun a : ι × ℂ => F p (g a.2)) (l ×ˢ 𝓝[sphere z₀ r'] z)
          (𝓝 (F p (g z))) := ((hH z hz').mono_left hmono).comp tendsto_snd
      have h3 : F p (g z) ≠ 0 := fun h0 => by
        rw [(hH0 z hz').1 h0, mem_sphere, dist_self] at hz
        exact hr'0.ne hz
      refine (h1.sub h2).norm.eventually_lt h2.norm ?_
      rwa [sub_self, norm_zero, norm_pos_iff]
  filter_upwards [hmem, hnear, hf, hq.eventually (hN.mem_nhds hpN)] with i h1 h2 h3 h4
  obtain ⟨z, hz, hz0⟩ := exists_eq_zero_of_norm_sub_lt hr'0 hH (fun z hz =>
      (hFd p g z (hgU z (ball_subset_closedBall hz)).2 (hhol z (hsub' hz)).1
        ((hhol z (hsub' hz)).2 (hgU z (ball_subset_closedBall hz)).1)).differentiableWithinAt)
    hH0 (h := fun z => F (q i) (f i z)) (fun z hz => ((hFat h4 (h1 z hz)).tendsto.comp
      (tendsto_const_nhds.prodMk_nhds ((h3 z (hsub hz)).mono hsub)) :)) h2
  exact ⟨z, hsub hz, (hzero _ h4 _ (h1 z hz)).2 hz0⟩

end RefinedNotions.SignedNaturality
