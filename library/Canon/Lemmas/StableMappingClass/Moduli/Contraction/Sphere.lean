/-
A sphere is a plane with one point added.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.DivisorDegree
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.InjectiveDeriv
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.PrincipalParts
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Ramification
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.Dimension
import Canon.Lemmas.StableMappingClass.Moduli.Necks.Plumbing

/-!
# Surfaces of genus zero

On a compact connected Riemann surface of genus zero there are no holomorphic forms, so some
meromorphic function has one simple pole.  It has degree one: off the pole it is a coordinate
with the whole plane as its image, and near the pole its reciprocal is one.

## Main results

* `StableMappingClass.Moduli.exists_coordinate_compl_singleton`
* `StableMappingClass.Moduli.exists_inverse_coordinate`
-/

open Set Function Metric Filter Topology Bornology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X]

/-- In genus zero some function has one simple pole at a given point and no other. -/
private theorem exists_simple_pole (hg : Surface.genus X = 0) (p : X) :
    ∃ f : X → ℂ, (∀ x ≠ p, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x) ∧
      RiemannSurface.MeromorphicOn f univ ∧
      RiemannSurface.order f p = ((-1 : ℤ) : WithTop ℤ) := by
  set c := chartAt ℂ p p
  have hforms : ∀ θ ∈ RiemannSurface.holomorphicOneForms X, θ = 0 := fun θ hθ => by
    have h0 : Module.finrank ℂ (RiemannSurface.holomorphicOneForms X) = 0 :=
      (finrank_holomorphicOneForms X).trans hg
    have := Module.finrank_zero_iff.1 h0
    exact congrArg Subtype.val
      (Subsingleton.elim (⟨θ, hθ⟩ : RiemannSurface.holomorphicOneForms X) 0)
  have hp : _root_.MeromorphicAt (fun w => (w - c)⁻¹) c :=
    (MeromorphicAt.id c).sub (MeromorphicAt.const c c) |>.inv
  obtain ⟨f, hfm, hfd, hfp⟩ := (exists_principalParts_iff (P := fun _ : Unit => p)
    (injective_of_subsingleton _) (fun _ => hp)).2 fun θ hθ => Eventually.of_forall fun r => by
      simp [hforms θ hθ, circleIntegral]
  refine ⟨f, fun x hx => hfd x fun ⟨_, h⟩ => hx h.symm, hfm, ?_⟩
  obtain ⟨h, hha, hhe⟩ := hfp ()
  rw [RiemannSurface.order, meromorphicOrderAt_eq_int_iff (hfm p trivial)]
  refine ⟨fun w => 1 + (w - c) * h w,
    analyticAt_const.add ((analyticAt_id.sub analyticAt_const).mul hha), by simp [c], ?_⟩
  filter_upwards [hhe, self_mem_nhdsWithin] with w hw hne
  rw [hw, smul_eq_mul, zpow_neg_one]
  have hc : w - c ≠ 0 := sub_ne_zero.2 hne
  change (w - c)⁻¹ + h w = (w - c)⁻¹ * (1 + (w - c) * h w)
  field_simp

/-- **Off a point, a surface of genus zero is the plane.** -/
theorem exists_coordinate_compl_singleton (hg : Surface.genus X = 0) (p : X) :
    ∃ ψ : OpenPartialHomeomorph X ℂ, ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X ∧
      ψ.source = {p}ᶜ ∧ ψ.target = univ ∧ Tendsto ψ (𝓝[≠] p) (cobounded ℂ) := by
  classical
  obtain ⟨f, hfd, hfm, hord⟩ := exists_simple_pole hg p
  have hne : ({p}ᶜ : Set X).Nonempty := by
    obtain ⟨w, hw, hwp⟩ := ((infinite_of_mem_nhds (chartAt ℂ p p)
      ((chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p))).sdiff
      (finite_singleton (chartAt ℂ p p))).nonempty
    exact ⟨(chartAt ℂ p).symm w, fun h => hwp (by
      rw [mem_singleton_iff, ← (chartAt ℂ p).right_inv hw, h])⟩
  have hpole : Tendsto f (𝓝[≠] p) (cobounded ℂ) := by
    have h := tendsto_cobounded_of_meromorphicOrderAt_neg (f := f ∘ (chartAt ℂ p).symm)
      (x := chartAt ℂ p p) (by
        change RiemannSurface.order f p < 0
        rw [hord]
        exact_mod_cast (by norm_num : (-1 : ℤ) < 0))
    refine (h.comp (f := chartAt ℂ p) ?_).congr' ?_
    · refine tendsto_nhdsWithin_iff.2 ⟨((chartAt ℂ p).continuousAt
        (mem_chart_source ℂ p)).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))] with x hx hxs he
      exact hx ((chartAt ℂ p).injOn hxs (mem_chart_source ℂ p) he)
    · filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))] with x hx
      simp [(chartAt ℂ p).left_inv hx]
  have hfo : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f {p}ᶜ := fun x hx =>
    (hfd x hx).mdifferentiableWithinAt
  -- the values are taken once
  have hinj : InjOn f {p}ᶜ := by
    intro a ha b hb hab
    by_contra hne'
    set g : X → ℂ := fun x => f x - f a
    have hgd : ∀ x ≠ p, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g x := fun x hx =>
      (hfd x hx).sub mdifferentiableAt_const
    have hgp : RiemannSurface.order g p = ((-1 : ℤ) : WithTop ℤ) := by
      change meromorphicOrderAt ((f ∘ (chartAt ℂ p).symm) + fun _ => -f a) _ = _
      rw [meromorphicOrderAt_add_eq_left_of_lt (MeromorphicAt.const _ _)]
      · exact hord
      · refine lt_of_lt_of_le ?_ analyticAt_const.meromorphicOrderAt_nonneg
        change RiemannSurface.order f p < 0
        rw [hord]
        exact_mod_cast (by norm_num : (-1 : ℤ) < 0)
    have hgm : RiemannSurface.MeromorphicOn g univ := meromorphicOn_of_finset (P := {p})
      (fun x hx => hgd x (by simpa using hx)) fun x hx => by
        rw [Finset.mem_singleton.1 hx, hgp]
        exact_mod_cast (by norm_num : (-1 : ℤ) < 0)
    have han : ∀ x ≠ p, AnalyticAt ℂ (g ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := fun x hx => by
      refine analyticAt_comp_symm (chartMem x) (mem_chart_target ℂ x) ?_
      rw [show (chartMem x).1.symm (chartAt ℂ x x) = x from
        (chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
      exact (isOpen_compl_singleton.eventually_mem hx).mono fun y hy => hgd y hy
    -- the function is nowhere locally zero
    have hnz : ∀ x, RiemannSurface.order g x ≠ ⊤ := by
      have hclopen : IsClopen {x | RiemannSurface.order g x = ⊤} := by
        refine ⟨?_, ?_⟩
        · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
          intro x hx
          filter_upwards [eventually_order_eq_zero hgm hx] with y hy
          by_cases hyx : y = x
          · exact hyx ▸ hx
          · simp [hy hyx]
        · rw [isOpen_iff_mem_nhds]
          intro x hx
          have hxp : x ≠ p := fun h => by simp [h, hgp] at hx
          have hz : ∀ᶠ y in 𝓝 x, g y = 0 := by
            rw [mem_ofPred, RiemannSurface.order, (han x hxp).meromorphicOrderAt_eq] at hx
            have h0 : analyticOrderAt (g ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) = ⊤ := by
              simpa using hx
            filter_upwards [((chartAt ℂ x).continuousAt (mem_chart_source ℂ x)).eventually
              (analyticOrderAt_eq_top.1 h0),
              (chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)] with y hy hys
            rwa [comp_apply, (chartAt ℂ x).left_inv hys] at hy
          filter_upwards [eventually_eventually_nhds.2 hz] with y hy
          change meromorphicOrderAt _ _ = ⊤
          rw [meromorphicOrderAt_eq_top_iff]
          have := ((chartAt ℂ y).continuousAt_symm (mem_chart_target ℂ y)).eventually
            (p := fun v => g v = 0) (by rwa [(chartAt ℂ y).left_inv (mem_chart_source ℂ y)])
          exact this.filter_mono nhdsWithin_le_nhds
      intro x hx
      rcases isClopen_iff.1 hclopen with h | h
      · exact h.subset hx
      · have : RiemannSurface.order g p = ⊤ := h.symm.subset (mem_univ p)
        simp [hgp] at this
    have hnn : ∀ x ≠ p, 0 ≤ (RiemannSurface.order g x).untop₀ := fun x hx => by
      rw [RiemannSurface.order, (han x hx).meromorphicOrderAt_eq]
      cases analyticOrderAt (g ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) <;> simp
    have hzero : ∀ x ≠ p, g x = 0 → 1 ≤ (RiemannSurface.order g x).untop₀ := fun x hx h0 => by
      have h1 := hnz x
      have h2 : analyticOrderAt (g ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0 :=
        analyticOrderAt_ne_zero.2 ⟨han x hx, by simpa using h0⟩
      rw [RiemannSurface.order, (han x hx).meromorphicOrderAt_eq] at h1 ⊢
      generalize analyticOrderAt (g ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) = k at h1 h2
      cases k with
      | top => simp at h1
      | coe k =>
        have : k ≠ 0 := fun h => h2 (by simp [h])
        simp only [ENat.map_natCast, WithTop.untop₀_coe]
        omega
    set S := (finite_setOf_order_ne_zero hgm hnz).toFinset ∪ {p, a, b} with hS
    have hsum := finsum_order_eq_zero hgm hnz
    rw [finsum_eq_sum_of_support_subset _ (s := S) (fun x hx => by
      refine Finset.mem_coe.2 (Finset.mem_union_left _ ?_)
      rw [Set.Finite.mem_toFinset, mem_ofPred]
      intro h0
      simp [h0] at hx)] at hsum
    have hpa : p ≠ a := Ne.symm ha
    have hpb : p ≠ b := Ne.symm hb
    have hsub : ({p, a, b} : Finset X) ⊆ S := Finset.subset_union_right
    rw [← Finset.sum_sdiff hsub, Finset.sum_insert (by simp [hpa, hpb]),
      Finset.sum_insert (by simpa using hne'), Finset.sum_singleton] at hsum
    have h1 := hzero a ha (sub_self _)
    have h2 := hzero b hb (by simp [g, hab])
    have h3 : 0 ≤ ∑ x ∈ S \ {p, a, b}, (RiemannSurface.order g x).untop₀ :=
      Finset.sum_nonneg fun x hx => hnn x fun h => by simp [h] at hx
    rw [hgp, WithTop.untop₀_coe] at hsum
    linarith
  -- and all values are taken
  obtain ⟨ψ, hψ, hψs, hψt, hψe⟩ := Necks.exists_chart_of_injOn isOpen_compl_singleton hfo hinj hne
  have hlim : Tendsto ψ (𝓝[≠] p) (cobounded ℂ) := hpole.congr fun x => (hψe x).symm
  refine ⟨ψ, hψ, hψs, ?_, hlim⟩
  have hclosed : IsClosed ψ.target := by
    refine isClosed_iff_frequently.2 fun w hw => ?_
    obtain ⟨U, hU, hUb⟩ : ∃ U ∈ 𝓝 p, ∀ x ∈ U, x ≠ p → ‖w‖ + 1 < ‖ψ x‖ := by
      have h := (tendsto_norm_cobounded_atTop.comp hlim).eventually (eventually_gt_atTop (‖w‖ + 1))
      rw [eventually_nhdsWithin_iff] at h
      exact ⟨_, h, fun x hx hne => hx hne⟩
    have hK : IsCompact ((interior U)ᶜ) := isOpen_interior.isClosed_compl.isCompact
    have hsub : (interior U)ᶜ ⊆ ψ.source := by
      rw [hψs]
      exact compl_subset_compl.2 (singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2 hU))
    have hKc : IsClosed (ψ '' (interior U)ᶜ) :=
      (hK.image_of_continuousOn (ψ.continuousOn.mono hsub)).isClosed
    have : w ∈ ψ '' (interior U)ᶜ := by
      refine hKc.closure_subset (mem_closure_iff_frequently.2 ?_)
      refine (hw.and_eventually (ball_mem_nhds w one_pos)).mono ?_
      rintro v ⟨hv, hvb⟩
      refine ⟨ψ.symm v, fun hU' => ?_, ψ.right_inv hv⟩
      have h := hUb _ (interior_subset hU') (by
        have := ψ.map_target hv
        rwa [hψs] at this)
      rw [ψ.right_inv hv] at h
      have h' := norm_sub_norm_le v w
      rw [dist_eq_norm] at hvb
      linarith
    exact image_subset_iff.2 (fun x hx => ψ.map_source (hsub hx)) this
  exact IsClopen.eq_univ ⟨hclosed, ψ.open_target⟩ ⟨_, ψ.map_source (hψs.symm.subset hne.some_mem)⟩

omit [RiemannSurface X] [CompactSpace X] [ConnectedSpace X] in
/-- **At the added point the reciprocal of the plane coordinate is a coordinate change**: read in a
coordinate vanishing there it is holomorphic, vanishes and has non-zero derivative. -/
theorem exists_inverse_coordinate {p : X} {ψ : OpenPartialHomeomorph X ℂ}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) (hs : ψ.source = {p}ᶜ)
    (hlim : Tendsto ψ (𝓝[≠] p) (cobounded ℂ)) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) (hp : p ∈ e.source) (he0 : e p = 0) :
    ∃ (R : ℝ) (q : ℂ → ℂ), 0 < R ∧ ball 0 R ⊆ e.target ∧ DifferentiableOn ℂ q (ball 0 R) ∧
      InjOn q (ball 0 R) ∧ q 0 = 0 ∧ deriv q 0 ≠ 0 ∧
      ∀ v ∈ ball (0 : ℂ) R, v ≠ 0 → ψ (e.symm v) ≠ 0 ∧ q v = (ψ (e.symm v))⁻¹ := by
  have h0t : (0 : ℂ) ∈ e.target := he0 ▸ e.map_source hp
  have he0' : e.symm 0 = p := by rw [← he0, e.left_inv hp]
  have hsymm : Tendsto e.symm (𝓝[≠] 0) (𝓝[≠] p) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := e.continuousAt_symm h0t
      rw [ContinuousAt, he0'] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (e.open_target.mem_nhds h0t)] with w hw hwt hwp
      exact hw (by rw [mem_singleton_iff, ← e.right_inv hwt, hwp, he0])
  have hbig := (tendsto_norm_cobounded_atTop.comp (hlim.comp hsymm)).eventually
    (eventually_gt_atTop (0 : ℝ))
  obtain ⟨R, hR, hRt⟩ := Metric.mem_nhds_iff.1 (inter_mem (e.open_target.mem_nhds h0t)
    (eventually_nhdsWithin_iff.1 hbig))
  have hmaps : ∀ v ∈ ball (0 : ℂ) R, v ≠ 0 → e.symm v ∈ ψ.source := fun v hv hv0 => by
    rw [hs]
    exact fun h => hv0 (by rw [← e.right_inv (hRt hv).1, h, he0])
  let q₀ : ℂ → ℂ := fun v => (ψ (e.symm v))⁻¹
  have hne : ∀ v ∈ ball (0 : ℂ) R, v ≠ 0 → ψ (e.symm v) ≠ 0 := fun v hv hv0 h => by
    have := (hRt hv).2 hv0
    simp [h] at this
  have hd : DifferentiableOn ℂ q₀ (ball 0 R \ {0}) := by
    refine DifferentiableOn.inv ?_ fun v hv => hne v hv.1 hv.2
    exact ((contMDiffOn_of_mem_maximalAtlas hψ).mdifferentiableOn (n := ω) (by simp) |>.comp
      (((contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (n := ω) (by simp)).mono
        fun v hv => (hRt hv.1).1) fun v hv => hmaps v hv.1 hv.2).differentiableOn
  have hq0 : Tendsto q₀ (𝓝[≠] 0) (𝓝 0) := tendsto_inv₀_cobounded.comp (hlim.comp hsymm)
  let q : ℂ → ℂ := update q₀ 0 0
  have hqd : DifferentiableOn ℂ q (ball 0 R) := by
    refine Complex.differentiableOn_compl_singleton_and_continuousAt_iff (ball_mem_nhds 0 hR)
      |>.1 ⟨hd.congr fun v hv => update_of_ne hv.2 _ _, ?_⟩
    exact continuousAt_update_same.2 hq0
  have hqinj : InjOn q (ball 0 R) := by
    intro v hv w hw h
    by_cases hv0 : v = 0 <;> by_cases hw0 : w = 0
    · rw [hv0, hw0]
    · rw [hv0] at h
      simp only [q, update_self, update_of_ne hw0] at h
      exact absurd h.symm (inv_ne_zero (hne w hw hw0))
    · rw [hw0] at h
      simp only [q, update_self, update_of_ne hv0] at h
      exact absurd h (inv_ne_zero (hne v hv hv0))
    · simp only [q, update_of_ne hv0, update_of_ne hw0, q₀, inv_inj] at h
      exact e.symm.injOn (hRt hv).1 (hRt hw).1
        (ψ.injOn (hmaps v hv hv0) (hmaps w hw hw0) h)
  exact ⟨R, q, hR, fun v hv => (hRt hv).1, hqd, hqinj, update_self _ _ _,
    deriv_ne_zero_of_injOn isOpen_ball hqd hqinj (mem_ball_self hR),
    fun v hv hv0 => ⟨hne v hv hv0, update_of_ne hv0 _ _⟩⟩

end StableMappingClass.Moduli
