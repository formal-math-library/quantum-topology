/-
The part of a coupon at which a band arrives.
-/
import Canon.Lemmas.RibbonGraph.Bands.SeamChart

/-!
# The strip of a coupon at which a band arrives

A band reaches a coupon along an arc `x` of a base of the square, with velocities `w` that point
across this base.  The coupon and its continuation beyond the base are parametrised here like the
band, by the time before or after the band reaches the base and by the coordinate across the band.

## Main definitions

* `RibbonGraphB.baseStrip x w e top`: the strip, a map of the plane into the plane of the square.

## Main results

* `RibbonGraphB.fderiv_comp_baseStrip_fst`: the velocity of a coupon along the strip.
* `RibbonGraphB.eventually_mem_plaque_iff`: in a chart of space in which the strip is a half-plane,
  the coupon is this half-plane near its base.
-/

open Set Filter Topology
open scoped ContDiff

namespace RibbonGraphB

/-- The strip of the square of a coupon at which a band arrives with its end `e`: the point over
`q.2` of the arc `x` of the base `top`, moved by the vector `w` for the time between the end and
`q.1`. -/
def baseStrip (x : ℝ → ℝ) (w : ℝ → ℝ × ℝ) (e top : Bool) (q : ℝ × ℝ) : ℝ × ℝ :=
  (x q.2, level top) + (-outward e * (q.1 - level e)) • w q.2

variable {x : ℝ → ℝ} {w : ℝ → ℝ × ℝ} {e top : Bool} {s : ℝ} {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V]

theorem contDiff_baseStrip (hx : ContDiff ℝ ∞ x) (hw : ContDiff ℝ ∞ w) (e top : Bool) :
    ContDiff ℝ ∞ (baseStrip x w e top) :=
  ((hx.comp contDiff_snd).prodMk contDiff_const).add
    ((contDiff_const.mul (contDiff_fst.sub contDiff_const)).smul (hw.comp contDiff_snd))

theorem baseStrip_level (x : ℝ → ℝ) (w : ℝ → ℝ × ℝ) (e top : Bool) (s : ℝ) :
    baseStrip x w e top (level e, s) = (x s, level top) := by
  simp [baseStrip]

theorem fderiv_baseStrip (hx : ContDiff ℝ ∞ x) (hw : ContDiff ℝ ∞ w) (v : ℝ × ℝ) :
    fderiv ℝ (baseStrip x w e top) (level e, s) v =
      (v.2 * deriv x s, 0) + (-outward e * v.1) • w s := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => x q.2) _ (level e, s) :=
    ((hx.differentiable (by simp) s).hasDerivAt.hasFDerivAt).comp (level e, s)
      (hasFDerivAt_snd (𝕜 := ℝ) (p := (level e, s)))
  have h2 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := (level e, s))).sub_const (level e)).const_mul
    (-outward e)
  have h3 : HasFDerivAt (fun q : ℝ × ℝ => w q.2) _ (level e, s) :=
    ((hw.differentiable (by simp) s).hasFDerivAt).comp (level e, s)
      (hasFDerivAt_snd (𝕜 := ℝ) (p := (level e, s)))
  have h4 : HasFDerivAt (baseStrip x w e top) _ (level e, s) :=
    (h1.prodMk (hasFDerivAt_const (level top) _)).add (h2.smul h3)
  rw [h4.fderiv]
  ext <;> simp

/-- The derivative of a coupon along the strip, at its base. -/
theorem fderiv_comp_baseStrip {κ : ℝ × ℝ → V} (hκ : ContDiff ℝ ∞ κ) (hx : ContDiff ℝ ∞ x)
    (hw : ContDiff ℝ ∞ w) (v : ℝ × ℝ) :
    fderiv ℝ (fun q => κ (baseStrip x w e top q)) (level e, s) v =
      fderiv ℝ κ (x s, level top) ((v.2 * deriv x s, 0) + (-outward e * v.1) • w s) := by
  rw [← fderiv_baseStrip hx hw, ← baseStrip_level x w e top s]
  exact congrArg (fun L => L v) (fderiv_comp (level e, s) (hκ.differentiable (by simp) _)
    ((contDiff_baseStrip hx hw _ _).differentiable (by simp) _))

/-- A surface that leaves a coupon with the velocities `w` has the same first partial derivative as
the coupon along the strip. -/
theorem fderiv_comp_baseStrip_fst {κ b : ℝ × ℝ → V} (hκ : ContDiff ℝ ∞ κ) (hx : ContDiff ℝ ∞ x)
    (hw : ContDiff ℝ ∞ w)
    (h : -outward e • fderiv ℝ b (level e, s) (1, 0) = fderiv ℝ κ (x s, level top) (w s)) :
    fderiv ℝ (fun q => κ (baseStrip x w e top q)) (level e, s) (1, 0) =
      fderiv ℝ b (level e, s) (1, 0) := by
  rw [fderiv_comp_baseStrip hκ hx hw]
  simp only [zero_mul, mul_one]
  rw [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, zero_add, map_smul, ← h, smul_smul, neg_mul_neg,
    outward_mul_self, one_smul]

/-- A surface that has an injective derivative, the same as that of the coupon along the strip, runs
along the base with nonzero speed. -/
theorem deriv_ne_zero_of_fderiv_eq {κ b : ℝ × ℝ → V} (hκ : ContDiff ℝ ∞ κ) (hx : ContDiff ℝ ∞ x)
    (hw : ContDiff ℝ ∞ w) (hb : Function.Injective (fderiv ℝ b (level e, s)))
    (h : fderiv ℝ b (level e, s) = fderiv ℝ (fun q => κ (baseStrip x w e top q)) (level e, s)) :
    deriv x s ≠ 0 := fun h0 => by
  have h1 := fderiv_comp_baseStrip (e := e) (top := top) (s := s) hκ hx hw (0, 1)
  rw [← h, h0, mul_zero, mul_zero, zero_smul, add_zero] at h1
  exact one_ne_zero (congrArg Prod.snd (hb (h1.trans ((map_zero _).trans (map_zero _).symm))))

/-- The side of the base `top` of the square on which a height near it lies. -/
theorem level_sub_mul_mem_iff {m b : ℝ} (hb : 0 < outward top * b) (h : |m * b| ≤ 1) :
    level top - m * b ∈ Icc (0 : ℝ) 1 ↔ 0 ≤ m := by
  rw [abs_le] at h
  cases top
  · simp only [outward, level, Bool.false_eq_true, if_false, zero_sub, mem_Icc] at hb ⊢
    refine ⟨fun h0 => ?_, fun h0 => ⟨?_, ?_⟩⟩ <;> nlinarith [h.1, h.2]
  · simp only [outward, level, if_true, mem_Icc] at hb ⊢
    refine ⟨fun h0 => ?_, fun h0 => ⟨?_, ?_⟩⟩ <;> nlinarith [h.1, h.2]

/-- Near the base of the coupon the strip has an open image. -/
theorem map_nhds_baseStrip (hx : ContDiff ℝ ∞ x) (hw : ContDiff ℝ ∞ w) (hx' : deriv x s ≠ 0)
    (hw' : 0 < outward top * (w s).2) :
    map (baseStrip x w e top) (𝓝 (level e, s)) = 𝓝 (x s, level top) := by
  have h := ((contDiff_baseStrip hx hw e top).contDiffAt (x := (level e, s))).hasStrictFDerivAt
    (by simp)
  rw [← baseStrip_level x w e top s]
  refine h.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 fun v => ?_)
  have hw2 : (w s).2 ≠ 0 := fun h0 => by simp [h0] at hw'
  refine ⟨(-outward e * (v.2 / (w s).2), (v.1 - v.2 / (w s).2 * (w s).1) / deriv x s), ?_⟩
  refine (fderiv_baseStrip hx hw _).trans ?_
  have h1 : -outward e * (-outward e * (v.2 / (w s).2)) = v.2 / (w s).2 := by
    linear_combination (v.2 / (w s).2) * outward_mul_self e
  simp only [h1]
  ext
  · simp [hx']
  · simp [hw2]

/-- A continuous map that is injective on a compact set takes values close to its value at a point
of the set only near this point. -/
theorem eventually_mem_image_inter {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {f : X → Y} {K S : Set X} (hK : IsCompact K) (hf : ContinuousOn f K)
    (hi : InjOn f K) {x : X} (hx : x ∈ K) (hS : S ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 (f x), y ∈ f '' K → y ∈ f '' (K ∩ S) := by
  have h1 : IsClosed (f '' (K \ interior S)) :=
    ((hK.diff isOpen_interior).image_of_continuousOn (hf.mono sdiff_subset)).isClosed
  have h2 : f x ∉ f '' (K \ interior S) := by
    rintro ⟨z, hz, hzx⟩
    exact hz.2 (hi hz.1 hx hzx ▸ mem_interior_iff_mem_nhds.2 hS)
  filter_upwards [h1.isOpen_compl.mem_nhds h2] with y hy
  rintro ⟨z, hz, rfl⟩
  exact ⟨z, ⟨hz, interior_subset (not_not.1 fun h => hy ⟨z, ⟨hz, h⟩, rfl⟩)⟩, rfl⟩

/-- **The coupon near its base.**  In a chart of space in which the strip beyond the end of a band
is a half-plane, a coupon is this half-plane near the base. -/
theorem eventually_mem_plaque_iff {κ : ℝ × ℝ → ℝ × ℝ × ℝ} (hκ : Continuous κ)
    (hi : InjOn κ unitSquare) (hx : ContDiff ℝ ∞ x) (hw : ContDiff ℝ ∞ w)
    (hxs : x s ∈ Ioo (0 : ℝ) 1) (hx' : deriv x s ≠ 0) (hw' : 0 < outward top * (w s).2)
    (c : OpenPartialHomeomorph (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)) (hc : (level e, s, 0) ∈ c.source)
    (hcκ : ∀ q : ℝ × ℝ, 0 ≤ outward e * (q.1 - level e) →
      c (q.1, q.2, 0) = κ (baseStrip x w e top q)) :
    ∀ᶠ p in 𝓝 (level e, s, 0), c p ∈ κ '' unitSquare ↔
      p.2.2 = 0 ∧ 0 ≤ outward e * (p.1 - level e) := by
  have hproj : Tendsto (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1)) (𝓝 (level e, s, 0)) (𝓝 (level e, s)) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => (p.1, p.2.1)).tendsto _
  have hbs := (contDiff_baseStrip hx hw e top).continuous
  have hsnd (q : ℝ × ℝ) : (baseStrip x w e top q).2 =
      level top - outward e * (q.1 - level e) * (w q.2).2 := by
    simp only [baseStrip, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    ring
  -- near the base the square is a half-plane of the strip
  have hside : ∀ᶠ q : ℝ × ℝ in 𝓝 (level e, s), (baseStrip x w e top q ∈ unitSquare ↔
      0 ≤ outward e * (q.1 - level e)) ∧ (q.1, q.2, 0) ∈ c.source := by
    have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 (level e, s), 0 < outward top * (w q.2).2 :=
      (by fun_prop : Continuous fun q : ℝ × ℝ => outward top * (w q.2).2).continuousAt.eventually
        (lt_mem_nhds hw')
    have h2 : ∀ᶠ q : ℝ × ℝ in 𝓝 (level e, s), |outward e * (q.1 - level e) * (w q.2).2| < 1 :=
      (by fun_prop : Continuous fun q : ℝ × ℝ =>
        |outward e * (q.1 - level e) * (w q.2).2|).continuousAt.eventually
        (gt_mem_nhds (by simp))
    have h3 : ∀ᶠ q : ℝ × ℝ in 𝓝 (level e, s), (baseStrip x w e top q).1 ∈ Ioo (0 : ℝ) 1 :=
      (continuous_fst.comp hbs).continuousAt.eventually
        (isOpen_Ioo.mem_nhds (by rw [Function.comp_apply, baseStrip_level]; exact hxs))
    have h4 : ∀ᶠ q : ℝ × ℝ in 𝓝 (level e, s), ((q.1, q.2, 0) : ℝ × ℝ × ℝ) ∈ c.source :=
      (by fun_prop : Continuous fun q : ℝ × ℝ =>
        ((q.1, q.2, 0) : ℝ × ℝ × ℝ)).continuousAt.eventually (c.open_source.mem_nhds hc)
    filter_upwards [h1, h2, h3, h4] with q h1 h2 h3 h4
    refine ⟨?_, h4⟩
    rw [← level_sub_mul_mem_iff h1 h2.le, ← hsnd]
    exact ⟨fun h => h.2, fun h => ⟨Ioo_subset_Icc_self h3, h⟩⟩
  -- the rest of the square is far away
  have hfar : ∀ᶠ p in 𝓝 (level e, s, 0), c p ∈ κ '' unitSquare → c p ∈
      κ '' (unitSquare ∩ baseStrip x w e top '' {q | (baseStrip x w e top q ∈ unitSquare ↔
        0 ≤ outward e * (q.1 - level e)) ∧ (q.1, q.2, 0) ∈ c.source}) := by
    have h1 : c (level e, s, 0) = κ (x s, level top) := by
      rw [hcκ (level e, s) (by simp), baseStrip_level]
    refine (c.continuousAt hc).eventually (h1 ▸ eventually_mem_image_inter
      (isCompact_Icc.prod isCompact_Icc) hκ.continuousOn hi ?_ ?_)
    · exact ⟨Ioo_subset_Icc_self hxs, by cases top <;> simp [level]⟩
    · rw [← map_nhds_baseStrip hx hw hx' hw']
      exact image_mem_map hside
  filter_upwards [hfar, hproj.eventually hside, c.open_source.mem_nhds hc] with p h1 h2 h3
  constructor
  · intro h
    obtain ⟨_, ⟨hq, q, hq', rfl⟩, hqp⟩ := h1 h
    have h4 := hq'.1.1 hq
    rw [← hcκ q h4] at hqp
    obtain rfl := c.injOn hq'.2 h3 hqp
    exact ⟨rfl, h4⟩
  · rintro ⟨h4, h5⟩
    refine ⟨_, h2.1.2 h5, ?_⟩
    rw [← hcκ _ h5]
    exact congrArg c (Prod.ext rfl (Prod.ext rfl h4.symm))

end RibbonGraphB
