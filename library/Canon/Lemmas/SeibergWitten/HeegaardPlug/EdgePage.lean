/-
The linearised equation over the page near an edge.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeEstimate
import Mathlib.Analysis.Complex.ReImTopology

/-!
# The linearised equation over the page

Over the page the field follows the lines. So the linearised equation of the surface depends on its
part over the page only, and its term of order zero is bounded there.

## Main definitions

* `SeibergWitten.HeegaardPlug.pageFrame`: the frame of the normal planes.
* `SeibergWitten.HeegaardPlug.pageTerm`: the term of order zero.
-/

open Complex Set Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The almost complex structure over the page, where `n` gives the quarter turn. -/
def pageTurn (σ : ℝ) (n : ℂ) : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
  ((-(σ * I) : ℂ) • ContinuousLinearMap.fst ℝ ℂ ℂ).prod
    (turnFrame n ∘L (I • turnCoord n) ∘L ContinuousLinearMap.snd ℝ ℂ ℂ)

/-- The frame of the normal planes over the page. -/
def pageFrame (ν : ℂ × ℝ → ℂ) (X : ℂ → ℂ) (z : ℂ) : ℂ →L[ℝ] ℂ := turnFrame (ν (X z, 0))

/-- The term of order zero in the linearised equation over the page. -/
def pageTerm (σ : ℝ) (ν : ℂ × ℝ → ℂ) (X : ℂ → ℂ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  turnCoord (ν (X z, 0)) ∘L surfaceTerm (fun x => pageTurn σ (ν (x.2, 0))) X (pageFrame ν X) z

theorem pageTurn_apply {n : ℂ} (hn : 0 < n.im) (σ : ℝ) (a : ℂ × ℂ) :
    pageTurn σ n a = (-(σ * I) * a.1, quarterTurn n a.2) := by
  rw [quarterTurn_eq_turnFrame hn]
  rfl

theorem contDiffOn_pageTurn (σ : ℝ) : ContDiffOn ℝ ∞ (pageTurn σ) {n | 0 < n.im} := by
  refine contDiffOn_clm_apply.2 fun a => ?_
  refine contDiffOn_const.prodMk (contDiffOn_turnFrame.clm_apply (contDiffOn_const.mul
    (contDiffOn_turnCoord.clm_apply contDiffOn_const)))

variable {σ K κ ℓ k d δ w : ℝ} {ν : ℂ × ℝ → ℂ} {r : ℝ → ℝ} {X : ℂ → ℂ}

namespace IsSqueezedStrip

variable (H : IsSqueezedStrip w δ k d ν r) (hX : ContDiffOn ℝ ∞ X {z | z.re ∈ Ioo 0 ℓ})
  (hXK : ∀ z : ℂ, z.re ∈ Ioo 0 ℓ →
    |(X z).im| ≤ δ / 2 ∧ ‖fderiv ℝ X z‖ ≤ K * Real.exp (-κ * |z.im|))

include H hX hXK

theorem contDiffOn_pageFrame : ContDiffOn ℝ ∞ (pageFrame ν X) {z | z.re ∈ Ioo 0 ℓ} ∧
    ContDiffOn ℝ ∞ (pageTerm σ ν X) {z | z.re ∈ Ioo 0 ℓ} := by
  have hδ := H.width_pos
  have h0 (z : ℂ) (hz : z.re ∈ Ioo 0 ℓ) : |(X z).im| < δ := (hXK z hz).1.trans_lt (by linarith)
  have h1 : ContDiffOn ℝ ∞ (fun z => ν (X z, 0)) {z | z.re ∈ Ioo 0 ℓ} :=
    H.contDiffOn_turn.comp (hX.prodMk contDiffOn_const) fun z hz => ⟨h0 z hz, trivial⟩
  have h2 : MapsTo (fun z => ν (X z, 0)) {z | z.re ∈ Ioo 0 ℓ} {n | 0 < n.im} := fun z hz =>
    H.turn_pos _ _ (h0 z hz)
  have h3 : ContDiffOn ℝ ∞ (pageFrame ν X) {z | z.re ∈ Ioo 0 ℓ} := contDiffOn_turnFrame.comp h1 h2
  have h4 : ContDiffOn ℝ ∞ (fun x : ℂ × ℂ => pageTurn σ (ν (x.2, 0))) {x | |x.2.im| < δ} :=
    (contDiffOn_pageTurn σ).comp (H.contDiffOn_turn.comp (contDiffOn_snd.prodMk contDiffOn_const)
      fun x hx => ⟨hx, trivial⟩) fun x hx => H.turn_pos _ _ hx
  exact ⟨h3, (contDiffOn_turnCoord.comp h1 h2).clm_comp (contDiffOn_surfaceTerm
    (isOpen_lt (by fun_prop) continuous_const) (isOpen_Ioo.preimage continuous_re) h4 hX h3 h0)⟩

theorem exists_pageTerm_bound (hσ : |σ| = 1) (hK : 1 ≤ K) : ∃ C, 1 ≤ C ∧ ∀ z : ℂ, z.re ∈ Ioo 0 ℓ →
    ‖pageTerm σ ν X z‖ ≤ C * Real.exp (-κ * |z.im|) := by
  obtain ⟨F, hF, h1⟩ := H.exists_front_bounds
  refine ⟨5 * F ^ 3 * K, ?_, fun z hz =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b => ?_⟩
  · have := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hF (n := 3)) hK
    linarith
  have hδ := H.width_pos
  obtain ⟨h2, h3⟩ := hXK z hz
  obtain ⟨h4, h5, h6⟩ := h1 (X z) 0 h2 (by simp)
  have h7 : |(X z).im| < δ := h2.trans_lt (by linarith)
  have hn : 0 < (ν (X z, 0)).im := H.turn_pos _ _ h7
  have h8 : HasFDerivAt ν (fderiv ℝ ν (X z, 0)) (X z, 0) := ((H.contDiffOn_turn.contDiffAt
    ((isOpen_strip δ).mem_nhds (show (X z, 0) ∈ _ from ⟨h7, trivial⟩))).differentiableAt
      (by simp)).hasFDerivAt
  have h9 : {z : ℂ | z.re ∈ Ioo 0 ℓ} ∈ 𝓝 z := (isOpen_Ioo.preimage continuous_re).mem_nhds hz
  have h10 := ((hX.contDiffAt h9).differentiableAt (by simp)).hasFDerivAt
  -- the frame
  have h11 (a : ℂ) : fderiv ℝ (pageFrame ν X) z a b = turnFrame (ν (X z, 0)) (frameRate
      (turnRate (ν (X z, 0)) (fderiv ℝ ν (X z, 0) (fderiv ℝ X z a, 0))) b) := by
    have e1 := (((H.contDiffOn_pageFrame (σ := σ) hX hXK).1.contDiffAt h9).differentiableAt
      (by simp)).hasFDerivAt.hasLineDerivAt a
    have e2 : HasDerivAt (fun s : ℝ => pageFrame ν X (z + s • a) b) _ 0 :=
      HasDerivAt.clm_apply e1 (hasDerivAt_const 0 b)
    have e3 : HasDerivAt (fun s : ℝ => ν (X (z + s • a), 0))
        (fderiv ℝ ν (X z, 0) (fderiv ℝ X z a, 0)) 0 := HasFDerivAt.comp_hasDerivAt_of_eq 0 h8
          (HasDerivAt.prodMk (h10.hasLineDerivAt a) (hasDerivAt_const 0 0)) (by simp)
    have e4 := e2.unique (hasDerivAt_turnFrame e3 (hasDerivAt_const 0 b) (by simpa using hn))
    simpa using e4
  -- the almost complex structure
  have h12 (e : ℂ) : fderiv ℝ (fun x : ℂ × ℂ => pageTurn σ (ν (x.2, 0))) (z, X z) (0, e)
      (1, fderiv ℝ X z 1) = (0, turnFrame (ν (X z, 0)) (turnRate (ν (X z, 0))
        (fderiv ℝ ν (X z, 0) (e, 0)) * conj (turnCoord (ν (X z, 0)) (fderiv ℝ X z 1)))) := by
    have e1 : ContDiffAt ℝ ∞ (fun x : ℂ × ℂ => pageTurn σ (ν (x.2, 0))) (z, X z) := by
      have i1 : IsOpen {x : ℂ × ℂ | |x.2.im| < δ} := isOpen_lt (by fun_prop) continuous_const
      exact ((contDiffOn_pageTurn σ).comp (H.contDiffOn_turn.comp (contDiffOn_snd.prodMk
        contDiffOn_const) fun x hx => ⟨hx, trivial⟩) fun x hx => H.turn_pos _ _ hx).contDiffAt
          (i1.mem_nhds h7)
    have e2 : HasDerivAt (fun s : ℝ => pageTurn σ (ν (((z, X z) + s • ((0 : ℂ), e)).2, 0))
        (1, fderiv ℝ X z 1)) _ 0 := HasDerivAt.clm_apply ((e1.differentiableAt
          (by simp)).hasFDerivAt.hasLineDerivAt ((0 : ℂ), e)) (hasDerivAt_const 0 _)
    have e3 : HasDerivAt (fun s : ℝ => ν (X z + s • e, 0)) (fderiv ℝ ν (X z, 0) (e, 0)) 0 := by
      have := h8.hasLineDerivAt (e, (0 : ℝ))
      simpa only [HasLineDerivAt, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero] using this
    have e4 := hasDerivAt_quarterTurn e3 (hasDerivAt_const 0 (fderiv ℝ X z 1)) (by simpa using hn)
    have e5 := (hasDerivAt_const (0 : ℝ) (-(σ * I) * 1)).prodMk e4
    have e6 : ∀ᶠ s in 𝓝 (0 : ℝ), |(X z + s • e).im| < δ :=
      (Continuous.tendsto' (f := fun s : ℝ => |(X z + s • e).im|) (by fun_prop) 0 _
        (by simp)).eventually (gt_mem_nhds h7)
    have e7 := e2.unique (e5.congr_of_eventuallyEq (e6.mono fun s hs => by
      beta_reduce
      rw [Prod.snd_add, Prod.smul_snd, pageTurn_apply (H.turn_pos _ _ hs)]))
    simpa using e7
  have h13 : pageTerm σ ν X z b =
      turnRate (ν (X z, 0)) (fderiv ℝ ν (X z, 0) (pageFrame ν X z b, 0)) *
        conj (turnCoord (ν (X z, 0)) (fderiv ℝ X z 1)) + I * frameRate (turnRate (ν (X z, 0))
          (fderiv ℝ ν (X z, 0) (fderiv ℝ X z 1, 0))) b + σ * frameRate (turnRate (ν (X z, 0))
            (fderiv ℝ ν (X z, 0) (fderiv ℝ X z I, 0))) b := by
    have e1 : fderiv ℝ (pageFrame ν X) z (-(σ * I)) b = -(σ * fderiv ℝ (pageFrame ν X) z I b) := by
      have : (-(σ * I) : ℂ) = -σ • I := by simp
      rw [this, map_smul, smul_apply, neg_smul, real_smul]
    rw [pageTerm, ContinuousLinearMap.comp_apply, surfaceTerm_apply]
    simp only [h12, pageTurn_apply hn, mul_one, e1]
    simp [h11, quarterTurn_turnFrame hn, turnCoord_turnFrame hn, map_ofReal_mul]
  obtain ⟨E, hE, h14⟩ : ∃ E, 0 ≤ E ∧ E = K * Real.exp (-κ * |z.im|) := ⟨_, by positivity, rfl⟩
  rw [← h14] at h3
  have h15 (a : ℂ) (ha : ‖a‖ = 1) : ‖fderiv ℝ X z a‖ ≤ E :=
    ((fderiv ℝ X z).le_of_opNorm_le h3 a).trans_eq (by rw [ha, mul_one])
  have h16 (a : ℂ) (ha : ‖a‖ = 1) : ‖frameRate (turnRate (ν (X z, 0)) (fderiv ℝ ν (X z, 0)
      (fderiv ℝ X z a, 0))) b‖ ≤ 2 * (F * E) * ‖b‖ := by
    refine (norm_frameRate_le _ _).trans ?_
    gcongr
    exact (h6 _).trans (by simpa using by gcongr; exact h15 a ha)
  have h17 : ‖turnRate (ν (X z, 0)) (fderiv ℝ ν (X z, 0) (pageFrame ν X z b, 0))‖ ≤ F * (F * ‖b‖) :=
    (h6 _).trans (by simpa using by gcongr; exact h4 b)
  have h18 : ‖conj (turnCoord (ν (X z, 0)) (fderiv ℝ X z 1))‖ ≤ F * E := by
    rw [norm_conj]
    exact (h5 _).trans (by gcongr; exact h15 1 norm_one)
  have h19 : F * E * ‖b‖ ≤ F ^ 3 * E * ‖b‖ := by
    gcongr
    exact le_self_pow₀ hF (by norm_num)
  rw [h13]
  refine (norm_add_le_of_le (norm_add_le_of_le (norm_mul_le_of_le h17 h18) (norm_mul_le_of_le
    norm_I.le (h16 1 norm_one))) (norm_mul_le_of_le ((norm_real σ).trans_le hσ.le)
      (h16 I norm_I))).trans ?_
  rw [mul_assoc (5 * F ^ 3), ← h14]
  linarith

end IsSqueezedStrip

namespace IsEdgeField

variable {η c μ D : ℝ} {h : ℝ → ℝ} {ξ : ℝ × ℝ → ℂ} {V U : ℝ × ℂ × ℝ → ℂ × ℝ} {W : Set (ℝ × ℂ × ℝ)}
  {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {z : ℂ} (N : IsEdgeField σ K κ ℓ η k d δ c μ D ν r h X ξ V U W J)
  (H : IsSqueezedStrip w δ k d ν r)

include N H

/-- In the page the frame of the normal planes is that of the page. -/
theorem guideFrame_page (hz : z ∈ edgeStrip ℓ c μ D) (hz' : 0 ≤ z.re) :
    guideFrame σ (stripTurn μ ν h) ξ U (edgeTime c z) = pageFrame ν X (z + (μ / c : ℝ)) ∧
      guideCoord σ (stripTurn μ ν h) ξ U (edgeTime c z) =
        turnCoord (ν (X (z + (μ / c : ℝ)), 0)) := by
  obtain ⟨h1, h2, h3⟩ := N.guideField_page H hz hz'
  have h4 (x : ℂ) : graphShear σ 1 0 x = 0 := by simp [graphShear]
  constructor
  · rw [guideFrame, h1, h2, h3, h4]
    ext b
    simp [graphFrame_apply, pageFrame]
  · rw [guideCoord, h1, h2, h3, h4]
    ext b
    simp [graphCoord_apply]

theorem contDiffOn_edgeTerm (hσ : |σ| = 1) {C : ℝ} :
    let ν' := stripTurn μ ν h
    (∀ z ∈ edgeStrip ℓ c μ D, let q := edgeTime c z
      IsGraphPoint C σ (guideField ξ U q).2 (guidePart ν' ξ U q) (guideSpeed ν' ξ q)
        (turnCoord (guideTurn ν' ξ q) (fderiv ℝ ξ q (0, 1)))) →
    ContDiffOn ℝ ∞ (edgeTerm σ c ν' ξ U J) (edgeStrip ℓ c μ D) := by
  intro ν' h1
  obtain ⟨h2, h3, -⟩ := N.contDiffOn_frame H hσ h1
  exact h3.clm_comp (contDiffOn_surfaceTerm (N.isOpen.preimage (contDiff_edgePlace c).continuous)
    (isOpen_edgeStrip ℓ c μ D) N.contDiffOn_turn (N.contDiffOn H).1 h2 fun z hz =>
      N.mem _ _ (N.edgeTime_mem hz))

/-- In the page the term of order zero is that of the page. -/
theorem edgeTerm_page (hz : z ∈ edgeStrip ℓ c μ D) (hz' : 0 < z.re) :
    edgeTerm σ c (stripTurn μ ν h) ξ U J z = pageTerm σ ν X (z + (μ / c : ℝ)) := by
  have hc := N.scale_pos
  have h1 : {x : ℂ | 0 < x.re} ∈ 𝓝 z := (isOpen_lt continuous_const continuous_re).mem_nhds hz'
  have h2 : (fun z => guideFrame σ (stripTurn μ ν h) ξ U (edgeTime c z)) =ᶠ[𝓝 z]
      fun z => pageFrame ν X (z + (μ / c : ℝ)) := by
    filter_upwards [(isOpen_edgeStrip ℓ c μ D).mem_nhds hz, h1] with x hx hx'
      using (N.guideFrame_page H hx (le_of_lt hx')).1
  have h3 : J =ᶠ[𝓝 (z, ξ (edgeTime c z))] fun x => pageTurn σ (ν (x.2, 0)) := by
    have e1 : IsOpen (edgePlace c ⁻¹' W) := N.isOpen.preimage (contDiff_edgePlace c).continuous
    filter_upwards [e1.mem_nhds (show (z, ξ (edgeTime c z)) ∈ _ from N.mem _ _ (N.edgeTime_mem hz)),
      continuous_fst.continuousAt.preimage_mem_nhds h1] with x hx hx'
    have e2 : (edgePlace c x).2.2 ≤ 0 := by
      have : 0 < x.1.re := hx'
      simp only [edgePlace]
      nlinarith
    have e3 : |x.2.im| < δ := N.im_lt _ hx
    have e4 : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
    refine ContinuousLinearMap.ext fun a => ?_
    rw [N.turn_apply x hx, N.unit_eq _ hx, if_pos e2, pageTurn_apply (H.turn_pos _ _ e3)]
    have e5 : stripTurn μ ν h (edgePlace c x).2 = ν (x.2, 0) := N.stripTurn_page H e3 e2
    simp only [lineTurn, e5]
    ext
    · simp
      field_simp
    · simp [quarterTurn]
  rw [edgeTerm, (N.guideFrame_page H hz hz'.le).2,
    surfaceTerm_congr h3 (N.eventuallyEq_page hz hz') h2]
  exact congrArg _ (surfaceTerm_add (fun w => pageTurn σ (ν (w, 0))) X (pageFrame ν X) z _)

theorem edgeTerm_eqOn_page
    (hT : ContinuousOn (edgeTerm σ c (stripTurn μ ν h) ξ U J) (edgeStrip ℓ c μ D))
    (hX : ContinuousOn (pageTerm σ ν X) {z | z.re ∈ Ioo 0 ℓ}) :
    EqOn (edgeTerm σ c (stripTurn μ ν h) ξ U J) (fun z => pageTerm σ ν X (z + (μ / c : ℝ)))
      (edgeStrip ℓ c μ D ∩ {z | 0 ≤ z.re}) := by
  refine EqOn.of_subset_closure (s := edgeStrip ℓ c μ D ∩ {z | 0 < z.re})
    (fun z hz => N.edgeTerm_page H hz.1 hz.2) (hT.mono inter_subset_left)
      (hX.comp (by fun_prop) fun z hz => (N.curve_eq_page hz.1 hz.2).2)
        (inter_subset_inter_right _ fun z (hz : 0 < z.re) => hz.le) ?_
  rw [← closure_setOfPred_lt_re]
  exact (isOpen_edgeStrip ℓ c μ D).inter_closure

end IsEdgeField

end SeibergWitten.HeegaardPlug
