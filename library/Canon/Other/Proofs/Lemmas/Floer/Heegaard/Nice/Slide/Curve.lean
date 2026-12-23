import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Finite
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.Model
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.SiteChart
import Canon.Other.Proofs.Lemmas.Manifold.LevelEmbedding

/-!
# The system after a band slide

At a site the slid circle is the image of the model loop. Together with the other curves it forms
a transverse system of disjoint circles: it meets the alpha curves only off the bridge, on the
two lines `y = 0` and `y = 5/2`.

## Main definitions

* `Canon.Floer.Heegaard.CurveSystem.SlideSite.slidCurve`: the new circle;
* `Canon.Floer.Heegaard.CurveSystem.SlideSite.slidSystem`: the system after the slide.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.SlideSite.mem_slidCircle_iff`: the circle in the site;
* `Canon.Floer.Heegaard.CurveSystem.SlideSite.isTransverse_slidSystem`: transversality.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Canon.Floer.Heegaard.CurveSystem.SlideSite

open Slide

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {m k : ℕ} {H : CurveSystem S m k} {o : ManifoldOrientation (𝓡 2) S}
  (site : H.SlideSite o)

/-- The parameter of the slid circle. -/
def slidParam (u : ℝ) : S := site.map (loop site.width (2 * π * u))

/-- The loop runs in the domain of the site. -/
theorem loop_mem (s : ℝ) : loop site.width s ∈ bridgeDomain site.width :=
  loop_mem_bridgeDomain site.width_pos site.width_le s

/-- The loop with period one is smooth. -/
theorem contDiff_loopParam : ContDiff ℝ ∞ fun u => loop site.width (2 * π * u) :=
  (contDiff_loop site.width).comp (contDiff_const.mul contDiff_id)

/-- The parameter of the slid circle is smooth. -/
theorem contMDiff_slidParam : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ site.slidParam := fun u =>
  ContMDiffAt.comp (g := site.map) (f := fun u => loop site.width (2 * π * u)) u
    (site.contMDiffAt _ (site.loop_mem (2 * π * u))) site.contDiff_loopParam.contMDiff.contMDiffAt

/-- The parameter of the slid circle has period one. -/
theorem periodic_slidParam : Periodic site.slidParam 1 := fun u => by
  simp only [slidParam]
  rw [mul_add, mul_one, loop_periodic]

/-- The parameter of the slid circle is injective modulo one. -/
theorem slidParam_injective_mod (s t : ℝ) (h : site.slidParam s = site.slidParam t) :
    ∃ n : ℤ, t = s + n := by
  obtain ⟨hy, n, hn⟩ := site.injective_mod _ (site.loop_mem _) _ (site.loop_mem _) h
  obtain ⟨-, l, hl⟩ := loop_injective_mod site.width_pos site.width_le hn hy.symm
  exact ⟨l, mul_left_cancel₀ Real.two_pi_pos.ne' (by rw [hl]; ring)⟩

/-- The parameter of the slid circle is immersed. -/
theorem mfderiv_slidParam_ne_zero (u : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 2) site.slidParam u (1 : ℝ) ≠ 0 := by
  intro h
  obtain ⟨v, hv, hd⟩ := loop_velocity site.width_pos site.width_le (2 * π * u)
  set g : ℝ → ℝ × ℝ := fun t => loop site.width (2 * π * t)
  have hin : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) u := by
    simpa using (hasDerivAt_id' u).const_mul (2 * π)
  have hg : HasDerivAt g ((2 * π) • v) u := hd.scomp u hin
  have hc : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (site.map ∘ g) u =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) site.map (g u)).comp (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) g u) :=
    mfderiv_comp u ((site.contMDiffAt _ (site.loop_mem _)).mdifferentiableAt (by simp))
      hg.differentiableAt.mdifferentiableAt
  have hgu : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) g u (1 : ℝ) = (2 * π) • v := by
    rw [mfderiv_eq_fderiv, hg.hasFDerivAt.fderiv]
    exact one_smul ℝ _
  rw [show site.slidParam = site.map ∘ g from rfl, hc] at h
  have h' := (site.bijective_mfderiv _ (site.loop_mem _)).1 (h.trans (map_zero _).symm)
  exact hv ((smul_eq_zero.1 (hgu.symm.trans h')).resolve_left Real.two_pi_pos.ne')

/-- The circle after the slide, with its parameter. -/
def slidCurve : SimpleClosedCurve (𝓡 2) S where
  toFun := site.slidParam
  contMDiff_toFun := site.contMDiff_slidParam
  periodic := site.periodic_slidParam
  injective_mod := site.slidParam_injective_mod
  immersion := site.mfderiv_slidParam_ne_zero

/-- The circle after the slide. -/
def slidCircle : Set S := range site.slidParam

/-- The system with the slid circle in the place of the circle that is slid. -/
def slidSystem : CurveSystem S m k :=
  ⟨H.alpha, Function.update H.beta site.src site.slidCircle, H.base⟩

/-- The slid circle lies in the site. -/
theorem slidCircle_subset : site.slidCircle ⊆ site.map '' bridgeDomain site.width := by
  rintro _ ⟨u, rfl⟩
  exact mem_image_of_mem _ (site.loop_mem _)

/-- The line `y = 0` of a site lies on the circle slid. -/
theorem map_mem_beta_src {x : ℝ} : site.map (x, 0) ∈ H.beta site.src :=
  site.range_src ▸ mem_range_self x

/-- The line `y = 3` of a site lies on the circle slid over. -/
theorem map_mem_beta_over {x : ℝ} : site.map (x, 3) ∈ H.beta site.over :=
  site.range_over ▸ mem_range_self x

/-- The slid circle in the site. -/
theorem mem_slidCircle_iff {q : ℝ × ℝ} (hq : q ∈ bridgeDomain site.width) :
    site.map q ∈ site.slidCircle ↔ ∃ (n : ℤ) (s : ℝ), loop site.width s = (q.1 - n, q.2) := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨hy, n, hn⟩ := site.injective_mod _ (site.loop_mem _) _ hq hu
    exact ⟨n, 2 * π * u, Prod.ext (eq_sub_of_add_eq hn.symm) hy⟩
  · rintro ⟨n, s, hs⟩
    refine ⟨s / (2 * π), ?_⟩
    rw [slidParam, mul_div_cancel₀ s Real.two_pi_pos.ne', hs,
      ← site.map_add_int _ q.2 n, sub_add_cancel]

/-- Off the half bridges the slid circle is the two lines `y = 0` and `y = 5/2`. -/
theorem mem_slidCircle_iff_of_forall {x y : ℝ} (hq : (x, y) ∈ bridgeDomain site.width)
    (hx : ∀ n : ℤ, site.width / 2 ≤ |x - n|) :
    site.map (x, y) ∈ site.slidCircle ↔ y = 0 ∨ y = 5 / 2 := by
  have hr := site.width_pos
  obtain ⟨hhigh, hlow⟩ := loopHigh_eq_of_forall hr site.width_le hx
  rw [site.mem_slidCircle_iff hq]
  constructor
  · rintro ⟨n, s, hs⟩
    have hmem : x - n ∈ Icc (site.width / 4) (1 - site.width / 4) := by
      have h1 := loopX_mem_Icc site.width_le s
      rwa [show loopX site.width s = x - n from congrArg Prod.fst hs] at h1
    rcases (exists_loop_eq_sub_int_iff hr site.width_le hmem).1 ⟨s, hs⟩ with h | h
    · exact Or.inr (h.trans hhigh)
    · exact Or.inl (h.trans hlow)
  · intro hy
    have h1 := hx ⌊x⌋
    rw [Int.self_sub_floor, abs_of_nonneg (Int.fract_nonneg x)] at h1
    have h2 := hx (⌊x⌋ + 1)
    push_cast at h2
    rw [← sub_sub, Int.self_sub_floor, abs_sub_comm,
      abs_of_pos (sub_pos.2 (Int.fract_lt_one x))] at h2
    refine ⟨⌊x⌋, (exists_loop_eq_sub_int_iff hr site.width_le
      ⟨by rw [Int.self_sub_floor]; linarith, by rw [Int.self_sub_floor]; linarith⟩).2 ?_⟩
    rw [hhigh, hlow]
    exact hy.symm

/-- An alpha point on the slid circle is off the bridges, on one of the two lines. -/
theorem alpha_slidCircle_cases {q : ℝ × ℝ} (hq : q ∈ bridgeDomain site.width)
    (hc : site.map q ∈ site.slidCircle) (ha : site.map q ∈ H.alphaUnion) :
    (q.2 = 0 ∨ q.2 = 5 / 2) ∧ ∀ n : ℤ, site.width ≤ |q.1 - n| := by
  have hoff : ∀ n : ℤ, site.width ≤ |q.1 - n| := fun n => by
    by_contra! hn
    obtain ⟨h0, h3⟩ := site.alpha_notMem (q.1 - n) hn
    rw [← site.map_add_int _ _ n, sub_add_cancel] at h0 h3
    rcases (site.alpha_iff q hq).1 ha with ⟨-, h⟩ | ⟨-, h⟩
    exacts [h0 h, h3 h]
  exact ⟨(site.mem_slidCircle_iff_of_forall hq fun n => by
    linarith [hoff n, site.width_pos]).1 hc, hoff⟩

/-- The beta curves after the slide, in the site. -/
theorem mem_betaUnion_slidSystem_iff (hd : Pairwise (Disjoint on H.beta)) {q : ℝ × ℝ}
    (hq : q ∈ bridgeDomain site.width) :
    site.map q ∈ site.slidSystem.betaUnion ↔ q.2 = 3 ∨ site.map q ∈ site.slidCircle := by
  simp only [betaUnion, slidSystem, beta_triple, mem_iUnion]
  constructor
  · rintro ⟨l, hl⟩
    by_cases h : l = site.src
    · subst h
      rw [update_self] at hl
      exact Or.inr hl
    rw [update_of_ne h] at hl
    rcases (site.beta_iff q hq).1 (mem_iUnion.2 ⟨l, hl⟩) with h0 | h3
    · exact absurd site.map_mem_beta_src fun hs => Set.disjoint_left.1 (hd h) hl
        (show site.map q ∈ H.beta site.src by rw [show q = (q.1, 0) from Prod.ext rfl h0]; exact hs)
    · exact Or.inl h3
  · rintro (h3 | hc)
    · refine ⟨site.over, ?_⟩
      rw [update_of_ne site.src_ne_over.symm, show q = (q.1, 3) from Prod.ext rfl h3]
      exact site.map_mem_beta_over
    · exact ⟨site.src, by rwa [update_self]⟩

/-- The slid circle misses the other beta circles. -/
theorem disjoint_slidCircle_beta (hd : Pairwise (Disjoint on H.beta)) {l : Fin m}
    (hl : l ≠ site.src) : Disjoint site.slidCircle (H.beta l) := by
  rw [Set.disjoint_left]
  rintro z hz hzl
  obtain ⟨u, rfl⟩ := hz
  rcases (site.beta_iff _ (site.loop_mem _)).1 (mem_iUnion.2 ⟨l, hzl⟩) with h0 | h3
  · refine Set.disjoint_left.1 (hd hl) hzl ?_
    show site.map (loopX _ _, loopY _ _) ∈ _
    rw [show loopY site.width (2 * π * u) = 0 from h0]
    exact site.map_mem_beta_src
  · have h := (loopY_mem_Icc site.width (2 * π * u)).2
    rw [show loopY site.width (2 * π * u) = 3 from h3] at h
    norm_num at h

/-- The beta circles after a slide are disjoint. -/
theorem pairwise_disjoint_slidSystem (hd : Pairwise (Disjoint on H.beta)) :
    Pairwise (Disjoint on site.slidSystem.beta) := by
  intro i j hij
  simp only [slidSystem, beta_triple, onFun]
  by_cases hi : i = site.src
  · subst hi
    rw [update_self, update_of_ne hij.symm]
    exact site.disjoint_slidCircle_beta hd hij.symm
  rw [update_of_ne hi]
  by_cases hj : j = site.src
  · subst hj
    rw [update_self]
    exact (site.disjoint_slidCircle_beta hd hi).symm
  rw [update_of_ne hj]
  exact hd hij

/-- No base point is on the slid circle. -/
theorem base_notMem_slidCircle (l : Fin k) : H.base l ∉ site.slidCircle :=
  fun h => site.base_notMem l (site.slidCircle_subset h)

variable [T2Space S]

/-- The beta circles after a slide are smooth circles. -/
theorem exists_embedding_slidSystem
    (hB : ∀ i, ∃ f : Circle → S, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f ∧ range f = H.beta i)
    (i : Fin m) : ∃ f : Circle → S,
      Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f ∧ range f = site.slidSystem.beta i := by
  simp only [slidSystem, beta_triple]
  by_cases hi : i = site.src
  · subst hi
    obtain ⟨f, hf, hfγ⟩ := site.slidCurve.exists_isSmoothEmbedding_circle o
    refine ⟨f, hf, ?_⟩
    rw [update_self]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, rfl⟩
      obtain ⟨s, rfl⟩ := Circle.exp_surjective z
      refine ⟨s / (2 * π), ((hfγ _).symm.trans ?_)⟩
      rw [mul_div_cancel₀ s Real.two_pi_pos.ne']
    · rintro _ ⟨u, rfl⟩
      exact ⟨_, hfγ u⟩
  · rw [update_of_ne hi]
    exact hB i

/-- Near a point of a level off the bridge domain's gap, the alpha curves are one vertical line. -/
theorem eventually_alpha_iff (hfin : H.crossings.Finite) {q : ℝ × ℝ}
    (hy : q.2 < 1 ∨ 2 < q.2) (ha : site.map q ∈ H.alphaUnion) :
    ∀ᶠ p in 𝓝 q, site.map p ∈ H.alphaUnion ↔ p.1 = q.1 := by
  obtain ⟨c, hc, hlevel⟩ : ∃ c : ℝ, (c = 0 ∨ c = 3) ∧ ∀ᶠ p in 𝓝 q,
      site.map p ∈ H.alphaUnion ↔ site.map (p.1, c) ∈ H.alphaUnion := by
    rcases hy with hy | hy
    · refine ⟨0, Or.inl rfl, ?_⟩
      filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hy] with p hp
      rw [site.alpha_iff p (Or.inl hp)]
      exact ⟨fun h => h.elim (fun h => h.2) fun h => by linarith [h.1, show p.2 < 1 from hp],
        fun h => Or.inl ⟨hp, h⟩⟩
    · refine ⟨3, Or.inr rfl, ?_⟩
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hy] with p hp
      rw [site.alpha_iff p (Or.inr (Or.inl hp))]
      exact ⟨fun h => h.elim (fun h => by linarith [h.1, show 2 < p.2 from hp]) fun h => h.2,
        fun h => Or.inr ⟨hp, h⟩⟩
  have hcd : ∀ x, ((x, c) : ℝ × ℝ) ∈ bridgeDomain site.width := fun x => by
    rcases hc with rfl | rfl
    exacts [Or.inl one_pos, Or.inr (Or.inl (by norm_num : (2 : ℝ) < 3))]
  have hq' := hlevel.self_of_nhds.1 ha
  set g : ℝ → S := fun x => site.map (x, c)
  have hg : Continuous g := site.continuousOn_map.comp_continuous (by fun_prop) hcd
  have hopen : IsOpen (g ⁻¹' (H.crossings \ {g q.1})ᶜ ∩ Metric.ball q.1 (1 / 2)) :=
    ((hfin.subset sdiff_subset).isClosed.isOpen_compl.preimage hg).inter Metric.isOpen_ball
  have hmem : q.1 ∈ g ⁻¹' (H.crossings \ {g q.1})ᶜ ∩ Metric.ball q.1 (1 / 2) :=
    ⟨fun h => h.2 rfl, Metric.mem_ball_self (by norm_num)⟩
  filter_upwards [hlevel, continuousAt_fst.preimage_mem_nhds (hopen.mem_nhds hmem)] with p hp hpU
  rw [hp]
  refine ⟨fun h => ?_, fun h => h ▸ hq'⟩
  have hβ : g p.1 ∈ H.betaUnion := (site.beta_iff _ (hcd _)).2 hc
  have he : g p.1 = g q.1 := by
    by_contra hne
    exact hpU.1 ⟨⟨h, hβ⟩, hne⟩
  have hinj : ((p.1, c) : ℝ × ℝ) = (q.1, c) := site.injOn_window q.1 ⟨hcd _, by
    simpa [Metric.mem_ball, Real.dist_eq] using hpU.2⟩ ⟨hcd _, by simp⟩ he
  exact (Prod.ext_iff.1 hinj).1

/-- The slid system is transverse. -/
theorem isTransverse_slidSystem (hT : H.IsTransverse o) (hA : ∀ i, IsCompact (H.alpha i))
    (hB : ∀ i, IsCompact (H.beta i)) (hd : Pairwise (Disjoint on H.beta)) :
    site.slidSystem.IsTransverse o := by
  have hfin := finite_crossings hA hB hT
  have hslid : IsCompact site.slidCircle := site.slidCurve.isCompact_range
  rintro z ⟨hzα, hzβ⟩
  replace hzα : z ∈ H.alphaUnion := hzα
  by_cases hzs : z ∈ site.slidCircle
  · obtain ⟨q, hq, rfl⟩ := site.slidCircle_subset hzs
    obtain ⟨hy, hoff⟩ := site.alpha_slidCircle_cases hq hzs hzα
    obtain ⟨c, hc, hcq, hc0, hcm⟩ := site.exists_positiveChart hq
    have hlim : Tendsto (fun w => q + quarterTurn (c w)) (𝓝 (site.map q)) (𝓝 q) := by
      have := ((continuous_const.add quarterTurn.continuous).continuousAt.comp
        (c.continuousAt hcq) (g := fun v => q + quarterTurn v)).tendsto
      simp only [Function.comp_def] at this
      rwa [hc0, map_zero, add_zero] at this
    have hline : ∀ᶠ p in 𝓝 q, site.map p ∈ site.slidSystem.betaUnion ↔ p.2 = q.2 := by
      filter_upwards [(isOpen_bridgeDomain site.width).mem_nhds hq,
        continuousAt_fst.preimage_mem_nhds (Metric.ball_mem_nhds q.1 (half_pos site.width_pos)),
        continuousAt_snd.preimage_mem_nhds (Metric.ball_mem_nhds q.2 (show (0 : ℝ) < 1 / 4 by
          norm_num))] with p hp hp1 hp2
      have hp1' : |p.1 - q.1| < site.width / 2 := hp1
      have hp2' : |p.2 - q.2| < 1 / 4 := hp2
      obtain ⟨a, b⟩ := abs_lt.1 hp2'
      rw [site.mem_betaUnion_slidSystem_iff hd hp, site.mem_slidCircle_iff_of_forall hp fun n => by
        linarith [abs_sub_le q.1 p.1 n, hoff n, abs_sub_comm p.1 q.1]]
      rcases hy with hy | hy <;> rw [hy] at a b ⊢ <;>
        constructor <;> intro h
      · rcases h with h | h | h <;> linarith
      · exact Or.inr (Or.inl h)
      · rcases h with h | h | h <;> linarith
      · exact Or.inr (Or.inr h)
    have hy' : q.2 < 1 ∨ 2 < q.2 := by
      rcases hy with hy | hy <;> rw [hy] <;> norm_num
    refine nonempty_crossingChart hc hcq hc0 ?_ ?_
    · filter_upwards [c.open_source.mem_nhds hcq,
        hlim.eventually (site.eventually_alpha_iff hfin hy' hzα)] with w hw h
      show w ∈ H.alphaUnion ↔ _
      rw [(hcm w hw).2] at h
      rw [h]
      simp
    · filter_upwards [c.open_source.mem_nhds hcq, hlim.eventually hline] with w hw h
      rw [(hcm w hw).2] at h
      rw [h]
      simp
  · obtain ⟨l, hl, hls⟩ : ∃ l, z ∈ H.beta l ∧ l ≠ site.src := by
      obtain ⟨l, hl⟩ := mem_iUnion.1 hzβ
      simp only [slidSystem, beta_triple] at hl
      by_cases h : l = site.src
      · rw [h, update_self] at hl
        exact absurd hl hzs
      · exact ⟨l, by rwa [update_of_ne h] at hl, h⟩
    obtain ⟨d⟩ := hT z ⟨hzα, mem_iUnion.2 ⟨l, hl⟩⟩
    have hev : ∀ᶠ y in 𝓝 z, y ∉ site.slidCircle ∧ y ∉ H.beta site.src :=
      Filter.inter_mem (hslid.isClosed.isOpen_compl.mem_nhds hzs)
        ((hB _).isClosed.isOpen_compl.mem_nhds (Set.disjoint_left.1 (hd hls) hl))
    have hdz : ∀ᶠ y in 𝓝 z, y ∈ d.chart.source := d.chart.open_source.mem_nhds d.mem_source
    refine nonempty_crossingChart d.isPositive d.mem_source d.apply_eq_zero
      (hdz.mono fun y hy => d.alpha_iff y hy) ?_
    filter_upwards [hdz, hev] with y hy hy'
    rw [← d.beta_iff y hy]
    simp only [betaUnion, slidSystem, beta_triple, mem_iUnion]
    refine exists_congr fun l => ?_
    by_cases h : l = site.src
    · simp [h, hy']
    · rw [update_of_ne h]

end Canon.Floer.Heegaard.CurveSystem.SlideSite

end
