/-
All colourings of a model of the twist-spun trefoil.
-/
import Canon.Lemmas.SurfaceKnot.TwistSpun.Colouring

/-!
# The colourings of a model

Every pair of numbers gives a colouring of a model by the dihedral quandle of order three, so the
colourings correspond to the pairs.

## Main definitions

* `SurfaceKnot.TwistSpun.sphereShift`: `sideShift` as a function on the sphere.
* `SurfaceKnot.TwistSpun.IsModel.colouringEquiv`: the bijection with the pairs.

## Main results

* `SurfaceKnot.TwistSpun.IsModel.toNumber_colour_colouringEquiv_symm`: the colours of a pair.
-/

noncomputable section

open Real Set Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace Quandles

namespace SurfaceKnot.TwistSpun

theorem sideShift_of_gt {ε : ℝ} {q : ℝ × ℝ} (h : 2 < |q.2|) : sideShift ε q = 0 := by
  have hb : ∀ w, ¬ IsBelow q.1 q.2 w := fun w hw =>
    absurd (abs_le.2 (isBelow_iff.1 hw).1) (not_le.2 h)
  rw [sideShift_eq_colourShift hb, colourShift, if_neg fun hI => ?_]
  exact absurd (abs_lt.2 hI) (not_lt.2 h.le)

/-- `sideShift` depends only on the point of the sphere. -/
theorem sideShift_eq_of_sheetPoint_eq {ε : ℝ} {p q : ℝ × ℝ} (hp : |p.2| ≤ 64 / 3)
    (hq : |q.2| ≤ 64 / 3) (h : sheetPoint p = sheetPoint q) : sideShift ε p = sideShift ε q := by
  have ht := eq_of_sheetPoint_eq hp hq h
  rcases lt_or_ge 2 |q.2| with h2 | h2
  · rw [sideShift_of_gt h2, sideShift_of_gt (ht ▸ h2)]
  · obtain ⟨-, k, hk⟩ := (sheetPoint_eq_iff (by rw [ht]; linarith) (by linarith)).1 h
    rw [show p = (q.1 + k * (4 * π), q.2) from Prod.ext hk ht, sideShift_add_period]

/-- `sideShift` as a function on the sphere. -/
def sphereShift (ε : ℝ) (a : S2) : ZMod 3 := sideShift ε (exists_sheetPoint a).choose

theorem sphereShift_sheetPoint {ε : ℝ} {q : ℝ × ℝ} (hq : |q.2| ≤ 64 / 3) :
    sphereShift ε (sheetPoint q) = sideShift ε q :=
  sideShift_eq_of_sheetPoint_eq (exists_sheetPoint (sheetPoint q)).choose_spec.1 hq
    (exists_sheetPoint (sheetPoint q)).choose_spec.2

/-- The parameter of the arc as a function on the sphere. -/
def sphereParam (a : S2) : ℝ :=
  (6 * arccos (-(a : EuclideanSpace ℝ (Fin 3)) 0) / π - 3) * 64 / 9

theorem continuous_sphereParam : Continuous sphereParam := by
  unfold sphereParam
  fun_prop

theorem sphereParam_sheetPoint {q : ℝ × ℝ} (hq : |q.2| ≤ 64 / 3) :
    sphereParam (sheetPoint q) = q.2 := by
  have hmem := polarAngle_mem_Icc hq
  simp only [sphereParam, sheetPoint, spherePoint, WithLp.ofLp_toLp, Matrix.cons_val_zero, neg_neg,
    arccos_cos hmem.1 hmem.2]
  simp only [polarAngle]
  field_simp
  ring

/-- A property near the parameters holds near the point. -/
theorem eventually_of_eventually_sheetPoint {q : ℝ × ℝ} (hq : |q.2| < 64 / 3) {P : S2 → Prop}
    (h : ∀ᶠ p in 𝓝 q, P (sheetPoint p)) : ∀ᶠ b in 𝓝 (sheetPoint q), P b := by
  set T : (ℝ × ℝ) ≃L[ℝ] E2 :=
    (LinearEquiv.ofBijective (chartDeriv sheetPoint q : ℝ × ℝ →ₗ[ℝ] E2)
      (bijective_of_injective (injective_chartDeriv_sheetPoint hq))).toContinuousLinearEquiv
  have hh : HasStrictFDerivAt (chartRead sheetPoint q) (T : ℝ × ℝ →L[ℝ] E2) q :=
    (contDiffAt_chartRead (contMDiff_sheetPoint q)).hasStrictFDerivAt'
      ((hasFDerivAt_chartRead (contMDiff_sheetPoint q)).congr_fderiv rfl) (by simp)
  set e := extChartAt (𝓡 2) (sheetPoint q)
  have hsrc : ∀ᶠ p in 𝓝 q, sheetPoint p ∈ e.source :=
    contMDiff_sheetPoint.continuous.continuousAt.eventually (extChartAt_source_mem_nhds _)
  have hmap : ∀ᶠ y in 𝓝 (e (sheetPoint q)), P (e.symm y) := by
    rw [show e (sheetPoint q) = chartRead sheetPoint q q from rfl, ← hh.map_nhds_eq_of_equiv]
    refine eventually_map.2 ?_
    filter_upwards [h, hsrc] with p hp hs
    rwa [show chartRead sheetPoint q p = e (sheetPoint p) from rfl, e.left_inv hs]
  filter_upwards [(continuousAt_extChartAt (I := 𝓡 2) (sheetPoint q)).eventually hmap,
    extChartAt_source_mem_nhds (I := 𝓡 2) (sheetPoint q)] with b hb hs
  rwa [e.left_inv hs] at hb

namespace IsModel

variable {L : SurfaceKnot (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)} {ε : ℝ}

/-- Near a point that is below no other the standard colours are constant off the points below
others. -/
theorem eventually_sphereShift (h : IsModel L ε) {a : S2} (ha : a ∉ L.underPoints) :
    ∀ᶠ b in 𝓝 a, b ∉ L.underPoints → sphereShift ε b = sphereShift ε a := by
  obtain ⟨⟨φ, t⟩, ht, rfl⟩ := exists_sheetPoint a
  rcases lt_or_ge 2 |t| with h2 | h2
  · filter_upwards [(continuous_abs.comp continuous_sphereParam).continuousAt.eventually
      (lt_mem_nhds (show 2 < |sphereParam (sheetPoint (φ, t))| by
        rwa [sphereParam_sheetPoint (q := (φ, t)) ht]))] with b hb _
    obtain ⟨p, hp, rfl⟩ := exists_sheetPoint b
    rw [Function.comp_apply, sphereParam_sheetPoint hp] at hb
    rw [sphereShift_sheetPoint hp, sphereShift_sheetPoint (q := (φ, t)) ht, sideShift_of_gt hb,
      sideShift_of_gt h2]
  · have hb : ∀ w, ¬ IsBelow φ t w := fun w hw =>
      ha ((h.mem_underPoints_iff ht).2 ⟨w, hw⟩)
    have hκ : ∀ᶠ p in 𝓝 ((φ, t) : ℝ × ℝ), colourShift p = colourShift (φ, t) := by
      by_cases hl : (φ, t) ∈ lowerSet
      · exact (eventually_colourShift_branch hl hb).2
      · exact isConstNear_colourShift _ hl
    refine eventually_of_eventually_sheetPoint (show |((φ, t) : ℝ × ℝ).2| < 64 / 3 by
      simp; linarith) ?_
    have habs : ∀ᶠ p : ℝ × ℝ in 𝓝 (φ, t), |p.2| ≤ 64 / 3 :=
      (continuous_abs.comp continuous_snd).continuousAt.eventually
        (eventually_le_nhds (show (Function.comp abs Prod.snd) ((φ, t) : ℝ × ℝ) < 64 / 3 by
          simp; linarith))
    filter_upwards [hκ, habs] with p hp hp' hu
    rw [sphereShift_sheetPoint hp', sphereShift_sheetPoint (q := (φ, t)) ht,
      sideShift_eq_colourShift (q := (φ, t)) hb,
      sideShift_eq_colourShift fun w hw => hu ((h.mem_underPoints_iff (φ := p.1) hp').2 ⟨w, hw⟩), hp]

theorem sphereShift_eq_of_mem_connectedComponentIn (h : IsModel L ε) {a b : S2}
    (ha : a ∉ L.underPoints) (hb : b ∈ connectedComponentIn L.underPointsᶜ a) :
    sphereShift ε b = sphereShift ε a := by
  have : PreconnectedSpace (connectedComponentIn L.underPointsᶜ a) :=
    Subtype.preconnectedSpace isPreconnected_connectedComponentIn
  have hl : IsLocallyConstant
      fun x : connectedComponentIn L.underPointsᶜ a => sphereShift ε x.1 :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
      have hx := connectedComponentIn_subset _ _ x.2
      filter_upwards [(continuous_subtype_val.tendsto x).eventually (h.eventually_sphereShift hx)]
        with y hy
      exact hy (connectedComponentIn_subset _ _ y.2)
  exact hl.apply_eq_of_preconnectedSpace ⟨b, hb⟩ ⟨a, mem_connectedComponentIn ha⟩

/-- A point below another is at parameters in the knotted part. -/
theorem exists_of_mem_underPoints (h : IsModel L ε) {a : S2} (ha : a ∈ L.underPoints) :
    ∃ φ t w, |t| ≤ 2 ∧ IsBelow φ t w ∧ sheetPoint (φ, t) = a := by
  obtain ⟨⟨φ, t⟩, ht, rfl⟩ := exists_sheetPoint a
  obtain ⟨w, hw⟩ := (h.mem_underPoints_iff ht).1 ha
  exact ⟨φ, t, w, abs_le.2 (isBelow_iff.1 hw).1, hw, rfl⟩

/-- A tangent vector at a point below another gives a curve in the parameters along which the
standard colours are those next to the point. -/
theorem exists_curve {φ t : ℝ} (ht : |t| ≤ 2) (v : E2) :
    ∃ (x : ℝ × ℝ) (γ : ℝ → ℝ × ℝ), chartDeriv sheetPoint (φ, t) x = v ∧ γ 0 = (φ, t) ∧
      HasDerivAt γ x 0 ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ), γ s ∉ lowerSet →
        sphereShift ε (nearby (sheetPoint (φ, t)) v s) = colourShift (γ s) := by
  have hinj := injective_chartDeriv_sheetPoint (q := (φ, t)) (by simp; linarith)
  obtain ⟨x, rfl⟩ := (bijective_of_injective hinj).2 v
  obtain ⟨γ, hγ0, hγ, hnear⟩ := exists_curve_nearby (contMDiff_sheetPoint (φ, t)) hinj x
  refine ⟨x, γ, rfl, hγ0, hγ, ?_⟩
  filter_upwards [nhdsWithin_le_nhds hnear,
    ((continuous_snd.tendsto _).comp (tendsto_of_hasDerivAt hγ0 hγ)).eventually
      ((continuous_abs.tendsto t).eventually (eventually_le_nhds (show |t| < 3 by linarith)))]
    with s hs hs' hl
  rw [hs, sphereShift_sheetPoint (by simp at hs'; linarith),
    sideShift_eq_colourShift fun w hw => hl (mem_lowerSet_iff.2 (Or.inl ⟨w, hw⟩))]

theorem crossRate_sign_of_inner (h : IsModel L ε) {φ t w : ℝ} (hw : IsBelow φ t w)
    {x : ℝ × ℝ} :
    (⟪L.normal (sheetPoint (φ, w)),
        L.shadowDeriv (sheetPoint (φ, t)) (chartDeriv sheetPoint (φ, t) x)⟫ < 0 →
      ε * crossRate φ t w x < 0) ∧
    (0 < ⟪L.normal (sheetPoint (φ, w)),
        L.shadowDeriv (sheetPoint (φ, t)) (chartDeriv sheetPoint (φ, t) x)⟫ →
      0 < ε * crossRate φ t w x) := by
  have ht : |t| ≤ 2 := abs_le.2 (isBelow_iff.1 hw).1
  obtain ⟨c, hc, e⟩ := h.exists_inner_eq (by linarith) hw
  rw [e]
  exact ⟨fun hn => neg_of_mul_neg_right hn hc.le, fun hp => (pos_iff_pos_of_mul_pos hp).1 hc⟩

/-- The colouring of a pair of numbers. -/
def pairColouring (h : IsModel L ε) (p : ZMod 3 × ZMod 3) :
    L.Colouring (Quandle.Dihedral 3) where
  colour a := ofNumber (p.1 + p.2 * sphereShift ε a)
  colour_sheet a ha b hb := by
    rw [h.sphereShift_eq_of_mem_connectedComponentIn ha hb]
  colour_negative a ha v hv := by
    obtain ⟨φ, t, w, ht, hw, rfl⟩ := h.exists_of_mem_underPoints ha
    obtain ⟨x, γ, rfl, hγ0, hγ, hs⟩ := exists_curve (ε := ε) (φ := φ) ht v
    have hneg : ∀ z, IsBelow φ t z → ε * crossRate φ t z x < 0 := fun z hz =>
      (h.crossRate_sign_of_inner hz).1
        (hv _ ((h.mem_overPoints_iff (by linarith)).2 ⟨z, hz, rfl⟩))
    filter_upwards [hs, eventually_sideShift h.sign ⟨w, hw⟩ hneg hγ0 hγ] with s hs ⟨hl, hk⟩
    rw [hs hl, hk, sphereShift_sheetPoint (q := (φ, t)) (by simp; linarith)]
  colour_positive a b hab v hv := by
    have ha : a ∈ L.underPoints := ⟨b, hab ▸ rfl⟩
    obtain ⟨φ, t, w, ht, hw, rfl⟩ := h.exists_of_mem_underPoints ha
    have hmem : ∀ z, IsBelow φ t z → sheetPoint (φ, z) = b := fun z hz => by
      have := (h.mem_overPoints_iff (by linarith)).2 ⟨z, hz, rfl⟩
      rwa [hab] at this
    obtain rfl := hmem w hw
    have hle : ∀ z, IsBelow φ t z → |z| ≤ 2 := fun z hz =>
      (chord_of_turnedY_eq (fun e => lt_irrefl _ (e ▸ hz.2.2)) hz.1 hz.2.1).2.1
    have huniq : ∀ z, IsBelow φ t z → z = w := fun z hz =>
      eq_of_sheetPoint_eq (p := (φ, z)) (q := (φ, w)) (by simp; linarith [hle z hz])
        (by simp; linarith [hle w hw]) (hmem z hz)
    obtain ⟨x, γ, rfl, hγ0, hγ, hs⟩ := exists_curve (ε := ε) (φ := φ) ht v
    have hpos := (h.crossRate_sign_of_inner hw).2 hv
    have hε' : -ε = 1 ∨ -ε = -1 := by rcases h.sign with r | r <;> simp [r]
    filter_upwards [hs, eventually_sideShift hε' ⟨w, hw⟩
      (fun z hz => by rw [huniq z hz]; linarith) hγ0 hγ] with s hs ⟨hl, hk⟩
    have hnot : ∀ z, ¬ IsBelow φ w z := fun z hz => by
      have hz' : IsBelow φ t z := ⟨hw.1.trans hz.1, hw.2.1.trans hz.2.1, hw.2.2.trans hz.2.2⟩
      exact lt_irrefl _ ((huniq z hz') ▸ hz.2.2)
    apply toNumber_injective
    rw [toNumber_act, toNumber_ofNumber, toNumber_ofNumber, toNumber_ofNumber, hs hl, hk,
      sphereShift_sheetPoint (q := (φ, t)) (by simp; linarith),
      sphereShift_sheetPoint (q := (φ, w)) (by simp; linarith [hle w hw]),
      sideShift_eq_colourShift (q := (φ, w)) hnot]
    have h3 : (3 : ZMod 3) = 0 := by decide
    linear_combination p.2 * sideShift_add_neg h.sign hw huniq + p.1 * h3

theorem notMem_lowerSet_base : ((2 * π, -√3) : ℝ × ℝ) ∉ lowerSet := by
  obtain ⟨hr2, h3, h31⟩ := sqrt_three_mem
  obtain ⟨-, ⟨p3', m3'⟩, -⟩ := decker_values
  have hpi := pi_pos
  exact (inStrip_of_mem (m := 1) (i := 0) ⟨by linarith, by linarith⟩ (by intro h; linarith)
    (by intro h; linarith) (by rw [p3']; push_cast; constructor <;> linarith)
    (by rw [m3']; push_cast; constructor <;> linarith)).1

/-- **The colourings of a model** correspond to the pairs of numbers. -/
def colouringEquiv (h : IsModel L ε) :
    L.Colouring (Quandle.Dihedral 3) ≃ ZMod 3 × ZMod 3 where
  toFun := colourPair
  invFun := h.pairColouring
  left_inv C := by
    ext a
    obtain ⟨q, hq, rfl⟩ := exists_sheetPoint a
    apply toNumber_injective
    rw [h.colour_sheetPoint C hq]
    simp only [pairColouring, toNumber_ofNumber, sphereShift_sheetPoint hq]
  right_inv p := by
    have h0 : colourAt (h.pairColouring p) (0, -3) = p.1 := by
      rw [colourAt, clampPoint_of_le (by norm_num)]
      simp only [pairColouring, toNumber_ofNumber]
      rw [sphereShift_sheetPoint (by norm_num), sideShift_of_gt (by norm_num), mul_zero, add_zero]
    have h1 : colourAt (h.pairColouring p) (2 * π, -√3) = p.1 + p.2 := by
      have hle : |((2 * π, -√3) : ℝ × ℝ).2| ≤ 64 / 3 := by
        simp only [abs_neg, abs_of_nonneg (sqrt_nonneg _)]
        nlinarith [sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), sqrt_nonneg 3]
      rw [colourAt, clampPoint_of_le hle]
      simp only [pairColouring, toNumber_ofNumber]
      rw [sphereShift_sheetPoint hle, sideShift_eq_colourShift fun w hw =>
        notMem_lowerSet_base (mem_lowerSet_iff.2 (Or.inl ⟨w, hw⟩)), colourShift_base, mul_one]
    simp [colourPair, h0, h1]

theorem toNumber_colour_colouringEquiv_symm (h : IsModel L ε) (p : ZMod 3 × ZMod 3) {q : ℝ × ℝ}
    (hq : |q.2| ≤ 64 / 3) :
    toNumber ((h.colouringEquiv.symm p).colour (sheetPoint q)) =
      p.1 + p.2 * sideShift ε q := by
  simp [colouringEquiv, pairColouring, toNumber_ofNumber, sphereShift_sheetPoint hq]

end IsModel

end SurfaceKnot.TwistSpun
