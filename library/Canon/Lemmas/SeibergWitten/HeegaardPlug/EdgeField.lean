/-
Fields near the surface behind an edge of a page.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuideFrame

/-!
# Fields behind an edge

The surface of a holomorphic disc consists of a part over a page and of the surface of a guide
behind its edge. We take coordinates on this surface in which it continues that over the page, and
show that its normal planes have frames in which the almost complex structure is near its standard
form.

## Main definitions

* `SeibergWitten.HeegaardPlug.edgeTime`: the time and the place of a point.
* `SeibergWitten.HeegaardPlug.edgeStrip`: the domain of the coordinates.
* `SeibergWitten.HeegaardPlug.IsEdgeField`: the field near the surface.
-/

open Complex Set Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The time and the place of a point behind the edge, in the coordinate `c * z = s * I - t`. -/
def edgeTime (c : ℝ) (z : ℂ) : ℝ × ℝ := (c * z.im, -c * z.re)

/-- The point of the lines with the coordinates `x`. -/
def edgePlace (c : ℝ) (x : ℂ × ℂ) : ℝ × ℂ × ℝ := (c * x.1.im, x.2, -c * x.1.re)

/-- The coordinates of a part of the page and of the lines behind its edge. -/
def edgeStrip (ℓ c μ D : ℝ) : Set ℂ := {z | z.re ∈ Ioo (-D / c) (ℓ - 2 * μ)}

/-- In the page the curve of a guide is given by `X`. The field `U` near the curve has the length
one, and `J` is its almost complex structure. -/
structure IsEdgeField (σ K κ ℓ η k d δ c μ D : ℝ) (ν : ℂ × ℝ → ℂ) (r h : ℝ → ℝ) (X : ℂ → ℂ)
    (ξ : ℝ × ℝ → ℂ) (V U : ℝ × ℂ × ℝ → ℂ × ℝ) (W : Set (ℝ × ℂ × ℝ))
    (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) : Prop
    extends IsSqueezedGuide σ K κ ℓ η k d μ D ν r h ξ V where
  scale_mem : c ∈ Icc (1 / 2) 1
  two_mul_le : 2 * μ ≤ ℓ
  curve_eq (s t : ℝ) (ht : t ∈ Ioc (-ℓ) 0) : ξ (s, t) = X ((μ - t + s * I) / c)
  isOpen : IsOpen W
  contDiffOn_unit : ContDiffOn ℝ ∞ U W
  mem (s t : ℝ) (ht : t ∈ Ioo (-c * (ℓ - 2 * μ)) D) : (s, ξ (s, t), t) ∈ W
  im_lt (x : ℝ × ℂ × ℝ) (hx : x ∈ W) : |x.2.1.im| < δ
  unit_eq (x : ℝ × ℂ × ℝ) (hx : x ∈ W) : U x =
    if x.2.2 ≤ 0 then (0, 1) else (√(turnSq (stripTurn μ ν h x.2) (V x)))⁻¹ • V x
  contDiffOn_turn : ContDiffOn ℝ ∞ J (edgePlace c ⁻¹' W)
  turn_apply (x : ℂ × ℂ) (hx : edgePlace c x ∈ W) (a : ℂ × ℂ) : J x a =
    let y := lineTurn σ (stripTurn μ ν h (edgePlace c x).2) (U (edgePlace c x)) (c * a.1, a.2)
    (y.1 / c, y.2)

theorem contDiff_edgeTime (c : ℝ) : ContDiff ℝ ∞ (edgeTime c) :=
  (contDiff_const.mul imCLM.contDiff).prodMk (contDiff_const.mul reCLM.contDiff)

theorem fderiv_comp_edgeTime {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × ℝ → F}
    {c : ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f (edgeTime c z)) (a : ℂ) :
    fderiv ℝ (fun z => f (edgeTime c z)) z a = fderiv ℝ f (edgeTime c z) (edgeTime c a) := by
  have h1 : HasFDerivAt (edgeTime c) ((c • imCLM).prod (-c • reCLM)) z :=
    ((c • imCLM).prod (-c • reCLM)).hasFDerivAt
  exact congrArg (· a) (hf.hasFDerivAt.comp z h1).fderiv

theorem contDiff_edgePlace (c : ℝ) : ContDiff ℝ ∞ (edgePlace c) :=
  (contDiff_const.mul (imCLM.contDiff.comp contDiff_fst)).prodMk (contDiff_snd.prodMk
    (contDiff_const.mul (reCLM.contDiff.comp contDiff_fst)))

theorem isOpen_edgeStrip (ℓ c μ D : ℝ) : IsOpen (edgeStrip ℓ c μ D) :=
  isOpen_Ioo.preimage continuous_re

theorem eventually_edgeTime_mem {a b c : ℝ} {z : ℂ} (hz : (edgeTime c z).2 ∈ Ioo a b) :
    ∀ᶠ x in 𝓝 z, (edgeTime c x).2 ∈ Ioo a b :=
  (isOpen_Ioo.preimage (contDiff_edgeTime c).continuous.snd).mem_nhds hz

namespace IsEdgeField

variable {σ K κ ℓ η k d δ w c μ D : ℝ} {ν : ℂ × ℝ → ℂ} {r h : ℝ → ℝ} {X : ℂ → ℂ} {ξ : ℝ × ℝ → ℂ}
  {V U : ℝ × ℂ × ℝ → ℂ × ℝ} {W : Set (ℝ × ℂ × ℝ)} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {z : ℂ}
  {q : ℝ × ℝ} (N : IsEdgeField σ K κ ℓ η k d δ c μ D ν r h X ξ V U W J)

include N

theorem scale_pos : 0 < c := by linarith [N.scale_mem.1]

theorem edgeTime_mem (hz : z ∈ edgeStrip ℓ c μ D) :
    (edgeTime c z).2 ∈ Ioo (-c * (ℓ - 2 * μ)) D := by
  have hc := N.scale_pos
  obtain ⟨h1, h2⟩ := hz
  rw [div_lt_iff₀ hc] at h1
  simp only [edgeTime]
  constructor <;> nlinarith

theorem edgeTime_mem_pos (hz : z ∈ edgeStrip ℓ c μ D) (hz' : z.re < 0) :
    (edgeTime c z).2 ∈ Ioo 0 D := by
  refine ⟨?_, (N.edgeTime_mem hz).2⟩
  simp only [edgeTime]
  nlinarith [N.scale_pos]

theorem edgeTime_nonpos (hz : 0 ≤ z.re) : (edgeTime c z).2 ≤ 0 := by
  simp only [edgeTime]
  nlinarith [N.scale_pos]

theorem time_mem (hq : q.2 ∈ Ioo (-c * (ℓ - 2 * μ)) D) : q.2 ∈ Ioo (-ℓ) D ∧ (μ - q.2) / c < ℓ := by
  have hc := N.scale_mem
  have hμ := N.isStripHeight.pos
  have h1 := N.two_mul_le
  rw [div_lt_iff₀ N.scale_pos]
  refine ⟨⟨?_, hq.2⟩, ?_⟩ <;> nlinarith [hq.1, hc.1, hc.2]

theorem mem_of_pos (hq : q.2 ∈ Ioo 0 D) : q.2 ∈ Ioo (-c * (ℓ - 2 * μ)) D := by
  have h1 := N.two_mul_le
  have h2 := N.scale_pos
  exact ⟨by nlinarith [hq.1], hq.2⟩

theorem im_turn_pos (H : IsSqueezedStrip w δ k d ν r) (hq : q.2 ∈ Ioo (-c * (ℓ - 2 * μ)) D) :
    0 < (guideTurn (stripTurn μ ν h) ξ q).im :=
  H.stripTurn_pos N.isStripHeight (N.im_lt _ (N.mem q.1 q.2 hq)) _

theorem guideField_eq (hq : q.2 ∈ Ioo 0 D) : guideField ξ U q = guideField ξ V q := by
  have h1 := N.unit_eq _ (N.mem q.1 q.2 (N.mem_of_pos hq))
  rwa [if_neg (not_le.2 hq.1), N.isGuide.turnSq_eq_one q.1 q.2 hq, Real.sqrt_one, inv_one,
    one_smul] at h1

theorem guidePart_eq (hq : q.2 ∈ Ioo 0 D) :
    guidePart (stripTurn μ ν h) ξ U q = guidePart (stripTurn μ ν h) ξ V q := by
  rw [guidePart, guidePart, N.guideField_eq hq]

/-- Smoothness along the curve. -/
theorem contDiffOn (H : IsSqueezedStrip w δ k d ν r) :
    let ν' := stripTurn μ ν h
    let O := edgeStrip ℓ c μ D
    ContDiffOn ℝ ∞ (fun z => ξ (edgeTime c z)) O ∧
      ContDiffOn ℝ ∞ (fun z => guideTurn ν' ξ (edgeTime c z)) O ∧
      ContDiffOn ℝ ∞ (fun z => (guideField ξ U (edgeTime c z)).2) O ∧
      ContDiffOn ℝ ∞ (fun z => guidePart ν' ξ U (edgeTime c z)) O ∧
      ContDiffOn ℝ ∞ (fun z => guideSpeed ν' ξ (edgeTime c z)) O := by
  intro ν' O
  have h0 : IsOpen (univ ×ˢ Ioo (-ℓ) D : Set (ℝ × ℝ)) := isOpen_univ.prod isOpen_Ioo
  have h1 : MapsTo (edgeTime c) O (univ ×ˢ Ioo (-ℓ) D) := fun z hz =>
    ⟨trivial, (N.time_mem (N.edgeTime_mem hz)).1⟩
  have h2 := N.isGuide.contDiffOn_curve
  have h3 := (contDiff_edgeTime c).contDiffOn (s := O)
  have h4 : ContDiffOn ℝ ∞ (fun z => ξ (edgeTime c z)) O := h2.comp h3 h1
  have h5 : ContDiffOn ℝ ∞ (fun z => guideTurn ν' ξ (edgeTime c z)) O :=
    (H.contDiffOn_stripTurn N.isStripHeight).comp (h4.prodMk h3.snd) fun z hz =>
      ⟨N.im_lt _ (N.mem _ _ (N.edgeTime_mem hz)), trivial⟩
  have h6 : ContDiffOn ℝ ∞ (fun z => guideField ξ U (edgeTime c z)) O :=
    N.contDiffOn_unit.comp (h3.fst.prodMk (h4.prodMk h3.snd)) fun z hz =>
      N.mem _ _ (N.edgeTime_mem hz)
  have h7 : ContDiffOn ℝ ∞ (fun z => turnCoord (guideTurn ν' ξ (edgeTime c z))) O :=
    contDiffOn_turnCoord.comp h5 fun z hz => N.im_turn_pos H (N.edgeTime_mem hz)
  exact ⟨h4, h5, h6.snd, h7.clm_apply h6.fst, h7.clm_apply
    (((h2.fderiv_of_isOpen h0 (m := ∞) (by simp)).comp h3 h1).clm_apply contDiffOn_const)⟩

theorem curve_eq_page (hz : z ∈ edgeStrip ℓ c μ D) (hz' : 0 ≤ z.re) :
    ξ (edgeTime c z) = X (z + (μ / c : ℝ)) ∧ (z + (μ / c : ℝ)).re ∈ Ioo 0 ℓ := by
  have hc := N.scale_pos
  have hμ := N.isStripHeight.pos
  obtain ⟨h1, h2⟩ := N.time_mem (N.edgeTime_mem hz)
  have h3 := N.edgeTime_nonpos hz'
  have h4 : (μ - (edgeTime c z).2 + (edgeTime c z).1 * I : ℂ) / c = z + (μ / c : ℝ) := by
    have : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
    simp only [edgeTime]
    push_cast
    field_simp
    linear_combination (c : ℂ) * re_add_im z
  rw [← h4]
  refine ⟨N.curve_eq _ _ ⟨h1.1, h3⟩, ?_⟩
  rw [h4, add_re, ofReal_re]
  refine ⟨by positivity, ?_⟩
  have h5 : (μ - (edgeTime c z).2) / c = z.re + μ / c := by
    simp only [edgeTime]
    field_simp
    ring
  rwa [← h5]

theorem eventuallyEq_page (hz : z ∈ edgeStrip ℓ c μ D) (hz' : 0 < z.re) :
    (fun z => ξ (edgeTime c z)) =ᶠ[𝓝 z] fun z => X (z + (μ / c : ℝ)) := by
  filter_upwards [(isOpen_edgeStrip ℓ c μ D).mem_nhds hz, (isOpen_lt continuous_const
    continuous_re).mem_nhds hz'] with x hx hx' using (N.curve_eq_page hx (le_of_lt hx')).1

theorem stripTurn_page (H : IsSqueezedStrip w δ k d ν r) {x : ℂ} (hx : |x.im| < δ) {t : ℝ}
    (ht : t ≤ 0) : stripTurn μ ν h (x, t) = ν (x, 0) := by
  have h1 := N.isStripHeight
  have h2 : t / μ ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht h1.pos.le
  rw [H.stripTurn_eq h1 hx (by linarith [h1.lt, h1.pos]), H.turn_eq _ _ hx (by linarith)]

/-- In the page the field follows the lines. -/
theorem guideField_page (H : IsSqueezedStrip w δ k d ν r) (hz : z ∈ edgeStrip ℓ c μ D)
    (hz' : 0 ≤ z.re) :
    guideTurn (stripTurn μ ν h) ξ (edgeTime c z) = ν (X (z + (μ / c : ℝ)), 0) ∧
      guideField ξ U (edgeTime c z) = (0, 1) ∧
      guidePart (stripTurn μ ν h) ξ U (edgeTime c z) = 0 := by
  have h1 := N.mem (edgeTime c z).1 _ (N.edgeTime_mem hz)
  have h2 := N.edgeTime_nonpos hz'
  have h3 : guideField ξ U (edgeTime c z) = (0, 1) := (N.unit_eq _ h1).trans (if_pos h2)
  refine ⟨?_, h3, by rw [guidePart, h3, map_zero]⟩
  rw [guideTurn, N.stripTurn_page H (N.im_lt _ h1) h2, (N.curve_eq_page hz hz').1]

/-- The derivative of the curve, in the frame of the quarter turn. -/
theorem fderiv_curve (H : IsSqueezedStrip w δ k d ν r) (hz : z ∈ edgeStrip ℓ c μ D) (a : ℂ) :
    let ν' := stripTurn μ ν h
    let q := edgeTime c z
    fderiv ℝ (fun z => ξ (edgeTime c z)) z a = fderiv ℝ ξ q (edgeTime c a) ∧
    fderiv ℝ (fun z => ξ (edgeTime c z)) z a = turnFrame (guideTurn ν' ξ q) (c *
      (a.im * guideSpeed ν' ξ q - a.re * turnCoord (guideTurn ν' ξ q) (fderiv ℝ ξ q (0, 1)))) := by
  intro ν' q
  have h1 := N.edgeTime_mem hz
  have h4 := fderiv_comp_edgeTime (N.isGuide.hasFDerivAt_curve (N.time_mem h1).1).differentiableAt a
  refine ⟨h4, ?_⟩
  have h5 := N.im_turn_pos H h1
  rw [h4, map_eq_fst_snd, map_ofReal_mul, map_sub, map_ofReal_mul, map_ofReal_mul, guideSpeed,
    turnFrame_turnCoord h5, turnFrame_turnCoord h5]
  have h6 : ((edgeTime c a).1 : ℂ) = c * a.im := ofReal_mul _ _
  have h7 : ((edgeTime c a).2 : ℂ) = -c * a.re := by simp [edgeTime]
  simp only [h6, h7, q]
  ring

/-- The frames of the normal planes and the coefficients of the linearised equation are smooth. -/
theorem contDiffOn_frame (H : IsSqueezedStrip w δ k d ν r) (hσ : |σ| = 1) {C : ℝ} :
    let ν' := stripTurn μ ν h
    let O := edgeStrip ℓ c μ D
    (∀ z ∈ O, let q := edgeTime c z
      IsGraphPoint C σ (guideField ξ U q).2 (guidePart ν' ξ U q) (guideSpeed ν' ξ q)
        (turnCoord (guideTurn ν' ξ q) (fderiv ℝ ξ q (0, 1)))) →
    ContDiffOn ℝ ∞ (fun z => guideFrame σ ν' ξ U (edgeTime c z)) O ∧
      ContDiffOn ℝ ∞ (fun z => guideCoord σ ν' ξ U (edgeTime c z)) O ∧
      ContDiffOn ℝ ∞ (fun z => graphLead σ (guidePart ν' ξ U (edgeTime c z))
        (guideSpeed ν' ξ (edgeTime c z))) O ∧
      ContDiffOn ℝ ∞ (fun z => graphSide σ (guideField ξ U (edgeTime c z)).2
        (guidePart ν' ξ U (edgeTime c z)) (guideSpeed ν' ξ (edgeTime c z))) O := by
  intro ν' O h1
  obtain ⟨-, h2, h3, h4, h5⟩ := N.contDiffOn H
  obtain ⟨h6, h7⟩ := contDiffOn_graphFrame hσ h2 h3 h4 h5
    (fun z hz => N.im_turn_pos H (N.edgeTime_mem hz)) h1
  exact ⟨h6, h7, contDiffOn_graphSide hσ h3 h4 h5 h1⟩

end IsEdgeField

variable {σ K κ ℓ k d δ w : ℝ} {ν : ℂ × ℝ → ℂ} {r : ℝ → ℝ} {X : ℂ → ℂ}

/-- The normal planes of the surface have the frame `graphFrame`. -/
theorem IsSqueezedStrip.exists_isGraphPoint (H : IsSqueezedStrip w δ k d ν r) (hσ : |σ| = 1)
    (hK : 1 ≤ K) (hκ : 0 ≤ κ) (hℓ : 0 < ℓ) (hX : ∀ z : ℂ, z.re ∈ Ioo 0 ℓ →
      |(X z).im| ≤ δ / 2 ∧ ‖fderiv ℝ X z‖ ≤ K * Real.exp (-κ * |z.im|)) :
    ∃ C μ₀, 1 ≤ C ∧ 0 < μ₀ ∧ ∀ {η c μ D : ℝ} {h : ℝ → ℝ} {ξ : ℝ × ℝ → ℂ}
      {V U : ℝ × ℂ × ℝ → ℂ × ℝ} {W : Set (ℝ × ℂ × ℝ)} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ},
      IsEdgeField σ K κ ℓ η k d δ c μ D ν r h X ξ V U W J → μ ≤ μ₀ → ∀ z ∈ edgeStrip ℓ c μ D,
      let ν' := stripTurn μ ν h
      let q := edgeTime c z
      IsGraphPoint C σ (guideField ξ U q).2 (guidePart ν' ξ U q) (guideSpeed ν' ξ q)
        (turnCoord (guideTurn ν' ξ q) (fderiv ℝ ξ q (0, 1))) := by
  obtain ⟨A, μ₀, hA, hμ₀, h1⟩ := H.exists_isGraphPoint_guide hσ hK hκ hℓ
  obtain ⟨F, hF, h3⟩ := H.exists_front_bounds
  have hF0 : 0 ≤ F * (2 * K) := by positivity
  refine ⟨A + F * (2 * K), μ₀, by linarith, hμ₀, fun {η c μ D h ξ V U W J} N hμ z hz => ?_⟩
  have hc := N.scale_pos
  have hG := N.toIsSqueezedGuide
  intro ν' q
  obtain hz' | hz' := lt_or_ge z.re 0
  · have h5 : q.2 ∈ Ioo 0 D := N.edgeTime_mem_pos hz hz'
    have h6 : guidePart ν' ξ U q = guidePart ν' ξ V q := N.guidePart_eq h5
    rw [N.guideField_eq h5, h6]
    exact (h1 hG hμ q h5).1.mono (by linarith)
  · obtain ⟨h8, h6, h7⟩ := N.guideField_page H hz hz'
    obtain ⟨e1, e2⟩ := N.curve_eq_page hz hz'
    obtain ⟨e3, e4⟩ := hX _ e2
    have h9 (e : ℂ) : ‖turnCoord (guideTurn ν' ξ q) e‖ ≤ F * ‖e‖ := by
      rw [h8]
      exact (h3 _ 0 e3 (by simp)).2.1 e
    have h10 : ‖fderiv ℝ ξ q (1, 0)‖ ≤ 2 * K ∧ ‖fderiv ℝ ξ q (0, 1)‖ ≤ 2 * K := by
      have e5 (s : ℝ) : K * Real.exp (-κ * |s|) ≤ K := mul_le_of_le_one_right (by linarith)
        (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hκ) (abs_nonneg _)))
      obtain hz0 | hz0 := hz'.eq_or_lt
      · have e6 : q.2 = 0 := by simp [q, edgeTime, ← hz0]
        have e7 := N.length_pos H
        have e8 := hG.isStripHeight.pos
        obtain ⟨-, e9, e10⟩ := hG.isGuide.norm_curve_le q.1 q.2 ⟨e6.ge, by linarith⟩
        rw [if_pos (by linarith [hG.isStripHeight.lt])] at e10
        exact ⟨by linarith [e5 q.1, le_of_add_le_of_nonneg_left e9 (norm_nonneg _)],
          by linarith [e5 q.1, le_of_add_le_of_nonneg_left e10 (norm_nonneg _)]⟩
      · have e6 : fderiv ℝ (fun z => ξ (edgeTime c z)) z = fderiv ℝ X (z + (μ / c : ℝ)) := by
          rw [(N.eventuallyEq_page hz hz0).fderiv_eq, fderiv_comp_add_right]
        have e7 (a : ℂ) (ha : ‖a‖ = 1) : ‖fderiv ℝ ξ q (edgeTime c ((c⁻¹ : ℝ) * a))‖ ≤ 2 * K := by
          rw [← (N.fderiv_curve H hz _).1, e6, map_ofReal_mul]
          refine norm_mul_le_of_le ((norm_real _).trans_le ?_)
            ((ContinuousLinearMap.le_of_opNorm_le _ (e4.trans (e5 _)) a).trans_eq (by
              rw [ha, mul_one]))
          rw [Real.norm_eq_abs, abs_inv, abs_of_pos hc]
          exact inv_le_of_inv_le₀ (by norm_num) (by linarith [N.scale_mem.1])
        constructor
        · convert e7 I norm_I using 3
          simp [edgeTime, hc.ne']
        · convert e7 (-1) (by simp) using 3
          simp [edgeTime, hc.ne']
    rw [h6, h7]
    exact isGraphPoint_zero σ ((h9 _).trans ((mul_le_mul_of_nonneg_left h10.1 (by linarith)).trans
      (by linarith))) ((h9 _).trans ((mul_le_mul_of_nonneg_left h10.2 (by linarith)).trans
      (by linarith)))

end SeibergWitten.HeegaardPlug
