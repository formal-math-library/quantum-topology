import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Limits
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Orbits reaching a level

The points whose orbit under the flow of a gradient-like field crosses a regular level form an
invariant open set, on which the time of crossing is smooth. A point below a level either flows up
to it or tends to a critical point in between, if that band is compact and its critical values are
distinct.

## Main definitions

* `Canon.levelReach f φ c`: the points whose orbit meets the level `c`;
* `Canon.levelTime f φ c`: the time of meeting it.

## Main results

* `Canon.IsGradientLike.mem_levelReach_or_tendsto_atTop`, and its reverse;
* `Canon.IsGradientLike.contMDiffOn_levelTime`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
  {f : X → ℝ} {v : X → EuclideanSpace ℝ (Fin n)} {φ : ℝ → X → X} {c : ℝ} {x : X}

/-- The points whose orbit meets the level `c`. -/
def levelReach (f : X → ℝ) (φ : ℝ → X → X) (c : ℝ) : Set X := {x | ∃ t, f (φ t x) = c}

/-- The time at which the orbit of a point meets the level `c`. -/
def levelTime (f : X → ℝ) (φ : ℝ → X → X) (c : ℝ) (x : X) : ℝ :=
  Classical.epsilon fun t => f (φ t x) = c

omit [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [TopologicalSpace X] in
/-- At the crossing time the orbit is on the level. -/
theorem apply_levelTime (hx : x ∈ levelReach f φ c) : f (φ (levelTime f φ c x) x) = c :=
  Classical.epsilon_spec hx

variable [IsManifold (𝓡 n) ∞ X] [T2Space X]

namespace IsFlowOf

omit [T2Space X] in
/-- The set of points reaching a level is invariant. -/
theorem flow_mem_levelReach_iff (hφ : IsFlowOf φ v) (t : ℝ) :
    φ t x ∈ levelReach f φ c ↔ x ∈ levelReach f φ c :=
  ⟨fun ⟨s, hs⟩ => ⟨s + t, by rwa [hφ.map_add]⟩,
    fun ⟨s, hs⟩ => ⟨s - t, by rwa [← hφ.map_add, sub_add_cancel]⟩⟩

omit [T2Space X] in
/-- A point of the level reaches it. -/
theorem mem_levelReach (hφ : IsFlowOf φ v) (hx : f x = c) : x ∈ levelReach f φ c :=
  ⟨0, by rwa [hφ.map_zero]⟩

end IsFlowOf

namespace IsGradientLike

variable (h : IsGradientLike f v) (hφ : IsFlowOf φ v) (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
  (hc : ∀ p, IsCriticalPoint (𝓡 n) f p → f p ≠ c)

include h hφ hc in
/-- A point reaching a regular level is not critical. -/
theorem not_isCriticalPoint_of_mem_levelReach (hx : x ∈ levelReach f φ c) :
    ¬ IsCriticalPoint (𝓡 n) f x := fun hp => by
  obtain ⟨t, ht⟩ := hx
  exact hc x hp (by rwa [h.flow_eq_self hφ hp] at ht)

include h hφ hf hc in
/-- The crossing time is the only one. -/
theorem levelTime_eq {t : ℝ} (ht : f (φ t x) = c) : levelTime f φ c x = t := by
  have hx : x ∈ levelReach f φ c := ⟨t, ht⟩
  exact (h.strictMono_height hφ hf (h.not_isCriticalPoint_of_mem_levelReach hφ hc hx)).injective
    ((apply_levelTime hx).trans ht.symm)

include h hφ hf hc in
/-- The crossing time along an orbit. -/
theorem levelTime_flow (hx : x ∈ levelReach f φ c) (t : ℝ) :
    levelTime f φ c (φ t x) = levelTime f φ c x - t :=
  h.levelTime_eq hφ hf hc (by rw [← hφ.map_add, sub_add_cancel, apply_levelTime hx])

omit [T2Space X] in
include h hφ hf in
omit hc in
/-- Near a point whose orbit meets a level away from the critical points, the orbits meet the
nearby levels at a time smooth in the point and the level. -/
theorem exists_time_nhds {t : ℝ} (ht : f (φ t x) = c) (hp : ¬ IsCriticalPoint (𝓡 n) f (φ t x)) :
    ∃ T : X × ℝ → ℝ, T (x, c) = t ∧ ContMDiffAt ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ T (x, c) ∧
      ∀ᶠ q : X × ℝ in 𝓝 (x, c), f (φ (T q) q.1) = q.2 := by
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x
  have hat : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ X := IsManifold.chart_mem_maximalAtlas x
  have hex : x ∈ e.source := mem_chart_source _ x
  let g : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) × ℝ :=
    fun q => (q.1, f (φ q.2 (e.symm q.1)))
  set q₀ : EuclideanSpace ℝ (Fin n) × ℝ := (e x, t)
  have he : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × ℝ) (𝓡 n) ∞
      (fun q : EuclideanSpace ℝ (Fin n) × ℝ => e.symm q.1) q₀ :=
    ((contMDiffOn_symm_of_mem_maximalAtlas hat).contMDiffAt
      (e.open_target.mem_nhds (e.map_source hex))).comp q₀
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ).contDiff.contMDiff.contMDiffAt)
  have hh : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × ℝ) 𝓘(ℝ, ℝ) ∞
      (fun q : EuclideanSpace ℝ (Fin n) × ℝ => f (φ q.2 (e.symm q.1))) q₀ :=
    (hf.comp hφ.contMDiff).contMDiffAt.comp q₀
      ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).contDiff.contMDiff.contMDiffAt
        |>.prodMk he)
  have hg : ContDiffAt ℝ ∞ g q₀ := contDiffAt_fst.prodMk hh.contDiffAt
  -- the derivative in time is positive
  have hpos : 0 < fderiv ℝ (fun q => (g q).2) q₀ (0, 1) := by
    have h1 : HasDerivAt (fun s : ℝ => (g (e x, s)).2)
        (fderiv ℝ (fun q => (g q).2) q₀ (0, 1)) t := by
      have hl : HasDerivAt (fun s : ℝ => (e x, s)) ((0, 1) : EuclideanSpace ℝ (Fin n) × ℝ) t :=
        (hasDerivAt_const t (e x)).prodMk (hasDerivAt_id t)
      exact ((contDiffAt_snd.comp q₀ hg).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
        hl
    have h2 : HasDerivAt (fun s : ℝ => (g (e x, s)).2)
        (differential (𝓡 n) 𝓘(ℝ, ℝ) f (φ t x) (v (φ t x))) t := by
      simpa only [g, e.left_inv hex] using hφ.hasDerivAt_comp (hf.mdifferentiable (by simp)) x t
    rw [h1.unique h2]
    exact h.2.1 _ hp
  set A := fderiv ℝ g q₀
  have hgd : HasFDerivAt g A q₀ := (hg.differentiableAt (by simp)).hasFDerivAt
  have hA1 : ∀ w, (A w).1 = w.1 := fun w =>
    DFunLike.congr_fun (hgd.fst.unique hasFDerivAt_fst) w
  have hA2 : (A (0, 1)).2 = fderiv ℝ (fun q => (g q).2) q₀ (0, 1) := by
    rw [hgd.snd.fderiv]
    rfl
  have hinj : Injective A := (injective_iff_map_eq_zero A).2 fun w hw => by
    have h0 : w.1 = 0 := by rw [← hA1 w, hw]; rfl
    have hw' : w = w.2 • ((0, 1) : EuclideanSpace ℝ (Fin n) × ℝ) := by ext <;> simp [h0]
    have h2 := congrArg Prod.snd hw
    rw [hw', map_smul, Prod.smul_snd, hA2, Prod.snd_zero, smul_eq_mul, mul_eq_zero] at h2
    rw [hw', h2.resolve_right hpos.ne', zero_smul]
  let L : (EuclideanSpace ℝ (Fin n) × ℝ) ≃L[ℝ] (EuclideanSpace ℝ (Fin n) × ℝ) :=
    (LinearEquiv.ofInjectiveEndo A.toLinearMap hinj).toContinuousLinearEquiv
  have hL : HasFDerivAt g (L : _ →L[ℝ] _) q₀ := (hg.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set G := hg.localInverse hL hn
  have hgq : g q₀ = (e x, c) := Prod.ext rfl (by simpa [g, q₀, e.left_inv hex] using ht)
  have hG : ContDiffAt ℝ ∞ G (e x, c) := hgq ▸ hg.to_localInverse hL hn
  have hr : ∀ᶠ w in 𝓝 (e x, c), g (G w) = w :=
    hgq ▸ (hg.hasStrictFDerivAt' hL hn).eventually_right_inverse
  have hleft : G (g q₀) = q₀ := hg.localInverse_apply_image hL hn
  refine ⟨fun q => (G (e q.1, q.2)).2, ?_, ?_, ?_⟩
  · show (G (e x, c)).2 = t
    rw [← hgq, hleft]
  · have hey : ContMDiffAt ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × ℝ) ∞
        (fun q : X × ℝ => (e q.1, q.2)) (x, c) :=
      ((contMDiffAt_of_mem_maximalAtlas hat hex).comp (x, c) contMDiffAt_fst).prodMk_space
        contMDiffAt_snd
    exact ((contDiffAt_snd.comp (e x, c) hG).contMDiffAt.comp (x, c) hey :)
  · have hey : Tendsto (fun q : X × ℝ => (e q.1, q.2)) (𝓝 (x, c)) (𝓝 (e x, c)) :=
      ((e.continuousAt hex).comp' continuousAt_fst).tendsto.prodMk_nhds continuousAt_snd
    filter_upwards [hey.eventually hr,
      (continuous_fst.tendsto (x, c)).eventually (e.open_source.mem_nhds hex)] with q hy hys
    have h1 : (G (e q.1, q.2)).1 = e q.1 := congrArg Prod.fst hy
    have h2 := congrArg Prod.snd hy
    simpa [g, h1, e.left_inv hys] using h2

omit [T2Space X] in
include h hφ hf hc in
/-- Near a point reaching a regular level all points do, at a time which is smooth. -/
theorem eventually_mem_levelReach (hx : x ∈ levelReach f φ c) :
    ∃ T : X → ℝ, ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ T x ∧ ∀ᶠ y in 𝓝 x, f (φ (T y) y) = c := by
  obtain ⟨t, ht⟩ := hx
  obtain ⟨T, -, hT, hev⟩ := h.exists_time_nhds hφ hf ht fun hp => hc _ hp ht
  exact ⟨fun y => T (y, c), hT.comp x (contMDiffAt_id.prodMk contMDiffAt_const),
    (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually hev⟩

omit [T2Space X] in
include h hφ hf hc in
/-- The points reaching a regular level form an open set. -/
theorem isOpen_levelReach : IsOpen (levelReach f φ c) := isOpen_iff_mem_nhds.2 fun _ hx => by
  obtain ⟨T, -, hT⟩ := h.eventually_mem_levelReach hφ hf hc hx
  filter_upwards [hT] with y hy using ⟨_, hy⟩

include h hφ hf hc in
/-- The crossing time of a regular level is smooth. -/
theorem contMDiffOn_levelTime :
    ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ (levelTime f φ c) (levelReach f φ c) := fun x hx => by
  obtain ⟨T, hTs, hT⟩ := h.eventually_mem_levelReach hφ hf hc hx
  exact (hTs.congr_of_eventuallyEq
    (hT.mono fun y hy => h.levelTime_eq hφ hf hc hy)).contMDiffWithinAt

include h hφ hf in
omit hc in
/-- A point below a level flows up to it or tends to a critical point in between. -/
theorem mem_levelReach_or_tendsto_atTop
    (hinj : InjOn f {p | IsCriticalPoint (𝓡 n) f p}) (hxc : f x ≤ c)
    (hK : IsCompact (f ⁻¹' Icc (f x) c)) :
    x ∈ levelReach f φ c ∨ ∃ p, IsCriticalPoint (𝓡 n) f p ∧ f p ∈ Icc (f x) c ∧
      Tendsto (fun t => φ t x) atTop (𝓝 p) := by
  refine or_iff_not_imp_left.2 fun hx => ?_
  have hm := h.monotone_height hφ hf x
  have hcont : Continuous fun t => f (φ t x) := hf.continuous.comp
    (hφ.continuous.comp (continuous_id.prodMk continuous_const))
  have hlt : ∀ t, 0 ≤ t → f (φ t x) ∈ Icc (f x) c := fun t ht => by
    refine ⟨by simpa [hφ.map_zero] using hm ht, le_of_not_gt fun hgt => hx ?_⟩
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc ht hcont.continuousOn
      ⟨by simpa [hφ.map_zero] using hxc, hgt.le⟩
    exact ⟨s, hs⟩
  have hev : ∀ᶠ t in atTop, φ t x ∈ f ⁻¹' Icc (f x) c := eventually_atTop.2 ⟨0, hlt⟩
  have hbdd : BddAbove (range fun t => f (φ t x)) := ⟨c, by
    rintro _ ⟨t, rfl⟩
    exact (hm (le_max_left t 0)).trans (hlt _ (le_max_right _ _)).2⟩
  have hL := tendsto_atTop_ciSup hm hbdd
  set L := ⨆ t, f (φ t x)
  have cluster : ∀ z, MapClusterPt z atTop (fun t => φ t x) →
      IsCriticalPoint (𝓡 n) f z ∧ f z = L := fun z hz => by
    have hval : ∀ s, f (φ s z) = L := fun s => by
      have hs : Continuous fun w => f (φ s w) :=
        hf.continuous.comp (hφ.contMDiff_time s).continuous
      have h1 : MapClusterPt (f (φ s z)) atTop (fun t => f (φ (s + t) x)) := by
        simp only [hφ.map_add]
        exact hz.continuousAt_comp (f := fun w => f (φ s w)) hs.continuousAt
      exact eq_of_nhds_neBot
        (ClusterPt.mono h1 (hL.comp (tendsto_atTop_add_const_left _ s tendsto_id)))
    refine ⟨by_contra fun hzc => ?_, by simpa [hφ.map_zero] using hval 0⟩
    exact absurd ((hval 0).trans (hval 1).symm)
      (h.strictMono_height hφ hf hzc zero_lt_one).ne
  obtain ⟨p, hpK, hp⟩ := hK.exists_clusterPt (f := map (fun t => φ t x) atTop)
    (le_principal_iff.2 hev)
  exact ⟨p, (cluster p hp).1, hpK, hK.tendsto_nhds_of_unique_mapClusterPt hev fun z _ hz =>
    hinj (cluster z hz).1 (cluster p hp).1 ((cluster z hz).2.trans (cluster p hp).2.symm)⟩

include h hφ hf in
omit hc in
/-- A point above a level flows down to it or tends backwards to a critical point in between. -/
theorem mem_levelReach_or_tendsto_atBot
    (hinj : InjOn f {p | IsCriticalPoint (𝓡 n) f p}) (hxc : c ≤ f x)
    (hK : IsCompact (f ⁻¹' Icc c (f x))) :
    x ∈ levelReach f φ c ∨ ∃ p, IsCriticalPoint (𝓡 n) f p ∧ f p ∈ Icc c (f x) ∧
      Tendsto (fun t => φ t x) atBot (𝓝 p) := by
  have hK' : IsCompact ((fun z => -f z) ⁻¹' Icc (-f x) (-c)) := by
    convert hK using 1
    ext z
    simp only [mem_preimage, mem_Icc, neg_le_neg_iff]
    exact and_comm
  rcases h.neg.mem_levelReach_or_tendsto_atTop hφ.reverse hf.neg
    (fun a ha b hb e => hinj (isCriticalPoint_neg_iff.1 ha) (isCriticalPoint_neg_iff.1 hb)
      (neg_injective e)) (neg_le_neg hxc) hK' with ⟨t, ht⟩ | ⟨p, hp, hpI, hl⟩
  · exact .inl ⟨-t, neg_injective ht⟩
  · exact .inr ⟨p, isCriticalPoint_neg_iff.1 hp,
      ⟨neg_le_neg_iff.1 hpI.2, neg_le_neg_iff.1 hpI.1⟩,
      by simpa [comp_def] using hl.comp tendsto_neg_atBot_atTop⟩

end IsGradientLike

end Canon

end
