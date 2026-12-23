/-
The height of a positive band round a circle, as a map to the circle, and its degrees.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.DualClass
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.FrameExists.CoreBands

/-!
# The height of a band and the dual class of its core

An embedded circle of a compact Riemann surface is the core of a positive band.  The height across
the band gives a map of the surface to the circle that is constant off the band.  Its degree along
every embedded circle that crosses the core transversally is the number of crossings, counted with
sign: its class is dual to the core.

## Main results

* `Surface.CurveIntersection.isDualClass_height`: the class of the height is dual to the core.
* `Surface.CurveIntersection.exists_bandMap`: a positive band with its height.
-/

open Set Filter Topology Function HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.ClassMaslov
  FloerAnalysis FloerTheory.AbsoluteGrading
open FloerAnalysis.Isotopy (IsBand bandDeriv bandCut bandRamp)
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace Surface.CurveIntersection

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {G : ℝ × ℝ → S} {γ : Circle → S}
  {q : C(S, Circle)}

/-- One band is a band system. -/
theorem isBandSystem_unit (hG : IsBand G) : IsBandSystem fun _ : Unit => G :=
  Isotopy.isBandSystem (fun _ => hG) fun _ _ _ _ _ _ _ => rfl

/-- The height in band coordinates. -/
theorem height_apply (hG : IsBand G)
    (hq : ∀ x, q x = Circle.exp (2 * π * bandCut (fun _ : Unit => G) () x)) {p : ℝ × ℝ}
    (hp : p ∈ bandStrip) :
    q (G p) = Circle.exp (2 * π * (bandRamp p.2 - if 0 < p.2 then 1 else 0)) := by
  rw [hq, Isotopy.bandCut_apply (isBandSystem_unit hG) () hp]

/-- The height is half a turn on the core only. -/
theorem height_eq_neg_one_iff (hG : IsBand G)
    (hq : ∀ x, q x = Circle.exp (2 * π * bandCut (fun _ : Unit => G) () x)) (x : S) :
    q x = -1 ↔ ∃ θ, x = G (θ, 0) := by
  have hB := isBandSystem_unit hG
  rw [show (∃ θ, x = G (θ, 0)) ↔ x ∈ range fun θ => G (θ, 0) from
    exists_congr fun θ => eq_comm]
  by_cases hx : x ∈ G '' bandStrip
  · obtain ⟨p, hp, rfl⟩ := hx
    rw [height_apply hG hq hp, GenusDetection.exp_bandRamp_eq_neg_one_iff,
      Isotopy.mem_core_iff hB () hp]
  · rw [hq, Isotopy.bandCut_eq_zero hx, mul_zero, Circle.exp_zero]
    refine iff_of_false (fun h => ?_) fun ⟨θ, hθ⟩ => hx ⟨(θ, 0), ⟨mem_univ _, by norm_num⟩, hθ⟩
    have := congrArg (fun z : Circle => (z : ℂ).re) h
    norm_num at this

variable [RiemannSurface S]

/-- At a transverse crossing of a curve with the core the height passes half a turn in the direction
that the sign of the crossing prescribes. -/
theorem eventually_im_height (hG : IsBand G)
    (hpos : ∀ p : ℝ × ℝ, |p.2| < 1 → 0 < signedArea (bandDeriv G p (1, 0)) (bandDeriv G p (0, 1)))
    (hq : ∀ x, q x = Circle.exp (2 * π * bandCut (fun _ : Unit => G) () x))
    (hγ : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) 1 γ) (h0 : ∀ θ, G (θ, 0) = γ (Circle.exp θ))
    {δ : Circle → S} (hδ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => δ (Circle.exp θ))
    {a v : Circle} (hcv : γ a = δ v) (htr : (conj (velocity γ a) * velocity δ v).im ≠ 0) {t : ℝ}
    (ht : Circle.exp t = v) :
    ∀ᶠ w in 𝓝[≠] t, ((lineSign (velocity γ a) (velocity δ v) : ℤˣ) : ℤ) *
      (w - t) * (q (δ (Circle.exp w)) : ℂ).im < 0 := by
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective a
  set p : ℝ × ℝ := (θ, 0) with hp
  have hp1 : |p.2| < 1 := by simp [hp]
  have hGp : G p = δ (Circle.exp t) := by rw [hp, h0, ht, ← hcv, ← hθ]
  obtain ⟨Φ, hpΦ, hΦ⟩ := hG.isLocalDiffeomorphAt p hp1
  have hΦp : Φ p = δ (Circle.exp t) := (hΦ hpΦ).symm.trans hGp
  set r : ℝ → ℝ × ℝ := fun w => Φ.symm (δ (Circle.exp w)) with hr
  have hrt : r t = p := by
    show Φ.symm (δ (Circle.exp t)) = p
    rw [← hΦp]
    exact Φ.left_inv hpΦ
  have hnhds := Φ.open_target.mem_nhds (hΦp ▸ Φ.map_source hpΦ)
  have hrd : HasDerivAt r (deriv r t) t :=
    ((((Φ.contMDiffOn_invFun.contMDiffAt hnhds).of_le (by simp)).comp t
      (hδ t)).contDiffAt.differentiableAt one_ne_zero).hasDerivAt
  have hGr : (fun w => δ (Circle.exp w)) =ᶠ[𝓝 t] G ∘ r := by
    filter_upwards [hδ.continuous.continuousAt.eventually_mem hnhds] with w hw
    exact (Φ.right_inv hw).symm.trans (hΦ (Φ.map_target hw)).symm
  -- the velocities in the coordinates of the band
  have hvδ : velocity δ v = bandDeriv G p (deriv r t) := by
    rw [← ht, ← RegionIndex.curveVelocity_comp_exp hδ, hG.curveVelocity_eq hrd hGr, hrt]
  have hvc : velocity γ a = bandDeriv G p (1, 0) := by
    rw [← hθ, ← RegionIndex.curveVelocity_comp_exp (hγ.comp (contMDiff_circleExp.of_le le_top)),
      hG.curveVelocity_eq (q := fun s => (s, (0 : ℝ))) (v := ((1 : ℝ), (0 : ℝ)))
        ((hasDerivAt_id θ).prodMk (hasDerivAt_const θ (0 : ℝ)))
        (Eventually.of_forall fun s => (h0 s).symm)]
  have harea : (conj (velocity γ a) * velocity δ v).im =
      (deriv r t).2 * signedArea (bandDeriv G p (1, 0)) (bandDeriv G p (0, 1)) := by
    rw [Surgery.im_conj_mul_eq_signedArea, hvc, hvδ, Isotopy.signedArea_map]
    simp
  set τ := lineSign (velocity γ a) (velocity δ v) with hτ
  have hτb : 0 < ((τ : ℤ) : ℝ) * (deriv r t).2 := by
    have h1 := hpos p hp1
    rw [hτ, lineSign_eq, harea]
    rw [harea] at htr
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul htr) with hb | hb
    · rw [if_neg (by nlinarith)]
      push_cast
      linarith
    · rw [if_pos (by positivity)]
      simpa using hb
  have hy : HasDerivAt (fun w => (r w).2) (deriv r t).2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hrd
  have hy0 : (r t).2 = 0 := by rw [hrt]
  have hsmall : ∀ᶠ w in 𝓝 t, |(r w).2| < 1 / 2 :=
    (hy.continuousAt.abs).eventually
      (eventually_lt_nhds (by show |(r t).2| < _; rw [hy0]; norm_num))
  have hslope : ∀ᶠ w in 𝓝[≠] t, 0 < ((τ : ℤ) : ℝ) * ((w - t) * (r w).2) := by
    filter_upwards [((hasDerivAt_iff_tendsto_slope.1 hy).const_mul ((τ : ℤ) : ℝ)).eventually
      (eventually_gt_nhds hτb), self_mem_nhdsWithin] with w hw (hwt : w ≠ t)
    rw [slope_def_field, hy0, sub_zero] at hw
    have hne : w - t ≠ 0 := sub_ne_zero.2 hwt
    have := mul_pos hw (mul_self_pos.2 hne)
    rwa [show ((τ : ℤ) : ℝ) * ((r w).2 / (w - t)) * ((w - t) * (w - t)) =
      ((τ : ℤ) : ℝ) * ((w - t) * (r w).2) by field_simp] at this
  filter_upwards [hslope, hsmall.filter_mono nhdsWithin_le_nhds,
    hGr.filter_mono nhdsWithin_le_nhds] with w h1 h2 h3
  rw [show δ (Circle.exp w) = G (r w) from h3, height_apply hG hq
    ⟨mem_univ _, abs_lt.1 (h2.trans (by norm_num))⟩, GenusDetection.im_exp_bandRamp h2]
  have hπ := Real.pi_pos
  have hs : 0 < (r w).2 * Real.sin (2 * π * (r w).2) := by
    obtain ⟨a1, a2⟩ := abs_lt.1 h2
    rcases lt_trichotomy (r w).2 0 with hy | hy | hy
    · exact mul_pos_of_neg_of_neg hy
        (Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith) (by nlinarith))
    · simp [hy] at h1
    · exact mul_pos hy (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith))
  nlinarith [mul_pos h1 hs, mul_self_nonneg (r w).2]

/-- **The class of the height of a positive band is dual to the core.** -/
theorem isDualClass_height (hG : IsBand G)
    (hpos : ∀ p : ℝ × ℝ, |p.2| < 1 → 0 < signedArea (bandDeriv G p (1, 0)) (bandDeriv G p (0, 1)))
    (hq : ∀ x, q x = Circle.exp (2 * π * bandCut (fun _ : Unit => G) () x))
    (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ) (h0 : ∀ θ, G (θ, 0) = γ (Circle.exp θ)) :
    IsDualClass γ (Bruschlinsky.cls q) := by
  classical
  intro δ hδ htr
  have hfγ := Diag.isCurveFamily_of_isSmoothEmbedding (c := fun _ : Fin 1 => γ) (fun _ => hγ)
    Subsingleton.pairwise
  have hfδ := Diag.isCurveFamily_of_isSmoothEmbedding (c := fun _ : Fin 1 => δ) (fun _ => hδ)
    Subsingleton.pairwise
  have hfin : {p : Circle × Circle | γ p.1 = δ p.2}.Finite :=
    finite_crossings hfγ hfδ (fun _ _ s t e h0 => htr s t e (by simp [crossingSign, h0])) 0 0
  have hp : ∀ p : hfin.toFinset, γ p.1.1 = δ p.1.2 := fun p => hfin.mem_toFinset.1 p.2
  have hne : ∀ p : hfin.toFinset, (conj (velocity γ p.1.1) * velocity δ p.1.2).im ≠ 0 :=
    fun p h0 => htr _ _ (hp p) (by simp [crossingSign, h0])
  have hloc := fun (p : hfin.toFinset) (t : ℝ) (ht : Circle.exp t = p.1.2) =>
    eventually_im_height hG hpos hq (hγ.contMDiff.of_le (by simp)) h0
      (((hδ.comp_circleExp (by simp)).1).of_le (by simp)) (hp p) (hne p) ht
  rw [Bruschlinsky.degree_cls, BDC.degree_eq_sum_of_crossings (fun p : hfin.toFinset => p.1.2)
    (fun p p' h => Subtype.ext (Prod.ext (hγ.isEmbedding.injective
      ((hp p).trans ((congrArg δ h).trans (hp p').symm))) h)) (fun w => ?_)
    (fun p => lineSign (velocity γ p.1.1) (velocity δ p.1.2)) (fun p t ht => ?_)
    fun p t ht => ?_, algebraicIntersection, finsum_mem_eq_finite_toFinset_sum _ hfin,
    ← Finset.sum_coe_sort hfin.toFinset fun p => crossingSign γ δ p.1 p.2]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [lineSign_eq, crossingSign]
    rcases lt_or_gt_of_ne (hne p) with h | h
    · rw [if_neg (not_lt.2 h.le), sign_neg h]; rfl
    · rw [if_pos h, sign_pos h]; rfl
  · rw [ContinuousMap.comp_apply, height_eq_neg_one_iff hG hq]
    constructor
    · rintro ⟨θ, hθ⟩
      exact ⟨⟨(Circle.exp θ, w), hfin.mem_toFinset.2 ((h0 θ).symm.trans hθ.symm)⟩, rfl⟩
    · rintro ⟨p, rfl⟩
      obtain ⟨θ, hθ⟩ := Circle.exp_surjective p.1.1
      exact ⟨θ, by rw [h0, hθ, hp p]; rfl⟩
  · filter_upwards [nhdsGT_le_nhdsNE t (hloc p t ht), self_mem_nhdsWithin] with w hw (h : t < w)
    show _ * (q (δ (Circle.exp w)) : ℂ).im < 0
    nlinarith [sub_pos.2 h]
  · filter_upwards [nhdsLT_le_nhdsNE t (hloc p t ht), self_mem_nhdsWithin] with w hw (h : w < t)
    show 0 < _ * (q (δ (Circle.exp w)) : ℂ).im
    nlinarith [sub_pos.2 h]

/-- **A positive band and its height.**  An embedded circle has a positive band whose height gives a
map to the circle which is `1 / 2` on the circle only and whose class is dual to the circle. -/
theorem exists_bandMap [CompactSpace S] (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ) :
    ∃ (G : ℝ × ℝ → S) (q : C(S, UnitAddCircle)), IsBand G ∧
      (∀ θ, G (θ, 0) = γ (Circle.exp θ)) ∧
      (∀ p : ℝ × ℝ, |p.2| < 1 →
        0 < signedArea (bandDeriv G p (1, 0)) (bandDeriv G p (0, 1))) ∧
      (∀ θ y : ℝ, |y| < 1 / 2 → q (G (θ, y)) = ((y + 1 / 2 : ℝ) : UnitAddCircle)) ∧
      (∀ x, q x = ((1 / 2 : ℝ) : UnitAddCircle) → ∃ θ, x = G (θ, 0)) ∧
      IsDualClass γ (Bruschlinsky.cls
        ((⟨AddCircle.toCircle, AddCircle.continuous_toCircle⟩ :
          C(UnitAddCircle, Circle)).comp q)) := by
  have hf := Diag.isCurveFamily_of_isSmoothEmbedding (c := fun _ : Fin 1 => γ) (fun _ => hγ)
    Subsingleton.pairwise
  obtain ⟨G₀, hG₀, hG₀0, -, -⟩ := Isotopy.exists_isBand (γ := fun (_ : Unit) θ => γ (Circle.exp θ))
    (fun _ => hγ.contMDiff.comp contMDiff_circleExp)
    (fun _ θ => by simp only [Circle.periodic_exp θ])
    (fun _ s => by
      rw [RegionIndex.curveVelocity_comp_exp (hf.contMDiff 0)]
      exact hf.velocity_ne_zero 0 _)
    (fun _ s t h => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hf.injective 0 h)
      exact ⟨m, by linarith⟩)
    Subsingleton.pairwise isClosed_empty fun _ => disjoint_bot_right
  obtain ⟨G, hG, hpos, hG0, -⟩ :=
    FloerTheory.TorsionNonvanishing.exists_positive_sameCore (hG₀ ())
  replace hG0 : ∀ θ, G (θ, 0) = γ (Circle.exp θ) := fun θ => (hG0 θ).trans (hG₀0 () θ)
  have hB := isBandSystem_unit hG
  have hqc : ∀ x, AddCircle.toCircle ((bandCut (fun _ : Unit => G) () x : ℝ) : UnitAddCircle) =
      Circle.exp (2 * π * bandCut (fun _ : Unit => G) () x) := fun x => by
    rw [AddCircle.toCircle_apply_mk, div_one]
  refine ⟨G, (Isotopy.isCutFunction_bandCut hB ()).circleMap, hG, hG0, hpos, fun θ y hy => ?_,
    fun x hx => ?_, isDualClass_height hG hpos hqc hγ hG0⟩
  · obtain ⟨h1, h2⟩ := abs_lt.1 hy
    rw [Isotopy.IsCutFunction.circleMap_apply, Isotopy.bandCut_apply hB () (p := (θ, y))
      ⟨mem_univ _, by constructor <;> linarith⟩, bandRamp, min_eq_right (by linarith),
      max_eq_right (by linarith)]
    split_ifs
    · rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
    · rw [sub_zero]
  · refine (height_eq_neg_one_iff (q := (⟨AddCircle.toCircle, AddCircle.continuous_toCircle⟩ :
      C(UnitAddCircle, Circle)).comp (Isotopy.isCutFunction_bandCut hB ()).circleMap) hG hqc x).1 ?_
    rw [ContinuousMap.comp_apply, hx]
    show AddCircle.toCircle ((1 / 2 : ℝ) : UnitAddCircle) = -1
    rw [AddCircle.toCircle_apply_mk, Circle.exp_eq_neg_one_iff]
    exact ⟨0, by push_cast; ring⟩

end Surface.CurveIntersection

end
