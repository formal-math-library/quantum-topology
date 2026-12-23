/-
The layers of the wall behind an edge.
-/
import Canon.Lemmas.SeibergWitten.DiscSurface.WallOperator
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeMass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeSide

/-!
# Layers of walls

The wall behind an edge is high except in two layers, one at the edge and one in the neck. We show
that the term of order zero in the linearised equation of the surface has this wall.

## Main definitions

* `SeibergWitten.HeegaardPlug.edgeLayer`: the layers.
* `SeibergWitten.HeegaardPlug.edgeLead`: the first coefficient of the linearised equation.

## Main result

* `SeibergWitten.HeegaardPlug.IsSqueezedStrip.exists_isWalled`
-/

open Complex Filter MeasureTheory Set Topology
open SeibergWitten.DiscSurface
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The layers of the wall behind an edge. -/
def edgeLayer (c d μ D : ℝ) : Set ℝ := (fun x => -c * x) ⁻¹' (Ioc 0 μ ∪ Ico (D - μ * (d + 1)) D)

theorem measurableSet_edgeLayer (c d μ D : ℝ) : MeasurableSet (edgeLayer c d μ D) :=
  (measurable_const_mul (-c)) (measurableSet_Ioc.union measurableSet_Ico)

theorem volume_edgeLayer_le {c d μ D : ℝ} (hc : 1 / 2 ≤ c) (hd : 0 ≤ d) (hμ : 0 ≤ μ) :
    volume (edgeLayer c d μ D) ≤ ENNReal.ofReal ((d + 2) * (2 * μ)) := by
  have h1 : volume (Ioc 0 μ ∪ Ico (D - μ * (d + 1)) D) ≤ ENNReal.ofReal (μ + μ * (d + 1)) := by
    refine (measure_union_le _ _).trans_eq ?_
    rw [Real.volume_Ioc, Real.volume_Ico, ENNReal.ofReal_add hμ (by positivity), sub_zero,
      sub_sub_cancel]
  rw [edgeLayer, Real.volume_preimage_mul_left (by linarith : -c ≠ 0)]
  refine (mul_le_mul_right h1 _).trans ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_inv, abs_neg, abs_of_pos (by linarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [inv_mul_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg hμ (by linarith : 0 ≤ d + 2)]

variable {σ K κ ℓ k d δ w : ℝ} {ν : ℂ × ℝ → ℂ} {r : ℝ → ℝ} {X : ℂ → ℂ}

theorem IsEdgeField.time_mem_of_notMem {η c μ D : ℝ} {h : ℝ → ℝ} {ξ : ℝ × ℝ → ℂ}
    {V U : ℝ × ℂ × ℝ → ℂ × ℝ} {W : Set (ℝ × ℂ × ℝ)} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {z : ℂ}
    (N : IsEdgeField σ K κ ℓ η k d δ c μ D ν r h X ξ V U W J) (hz : z ∈ edgeStrip ℓ c μ D)
    (hz' : z.re < 0) (hz'' : z.re ∉ edgeLayer c d μ D) :
    (edgeTime c z).2 ∈ Ioo μ (D - μ * (d + 1)) := by
  obtain ⟨h2, h1⟩ := N.edgeTime_mem_pos hz hz'
  constructor <;> by_contra! h3
  exacts [hz'' (.inl ⟨h2, h3⟩), hz'' (.inr ⟨h3, h1⟩)]

/-- The first coefficient of the linearised equation of the surface behind an edge. -/
def edgeLead (σ c : ℝ) (ν : ℂ × ℝ → ℂ) (ξ : ℝ × ℝ → ℂ) (U : ℝ × ℂ × ℝ → ℂ × ℝ) (z : ℂ) : ℂ :=
  graphLead σ (guidePart ν ξ U (edgeTime c z)) (guideSpeed ν ξ (edgeTime c z))

theorem IsEdgeField.contDiffOn_wallTerm {η c μ D C : ℝ} {h : ℝ → ℝ} {ξ : ℝ × ℝ → ℂ}
    {V U : ℝ × ℂ × ℝ → ℂ × ℝ} {W : Set (ℝ × ℂ × ℝ)} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
    (N : IsEdgeField σ K κ ℓ η k d δ c μ D ν r h X ξ V U W J) (H : IsSqueezedStrip w δ k d ν r)
    (hσ : |σ| = 1) :
    let ν' := stripTurn μ ν h
    (∀ z ∈ edgeStrip ℓ c μ D, let q := edgeTime c z
      IsGraphPoint C σ (guideField ξ U q).2 (guidePart ν' ξ U q) (guideSpeed ν' ξ q)
        (turnCoord (guideTurn ν' ξ q) (fderiv ℝ ξ q (0, 1)))) →
    ContDiffOn ℝ ∞ (fun z => (edgeLead σ c ν' ξ U z)⁻¹ • edgeTerm σ c ν' ξ U J z)
      (edgeStrip ℓ c μ D) := by
  intro ν' h1
  have h2 : ContDiffOn ℝ ∞ (fun z => (edgeLead σ c ν' ξ U z)⁻¹) (edgeStrip ℓ c μ D) :=
    (N.contDiffOn_frame H hσ h1).2.2.1.inv fun z hz h2 => by
      have h3 := (h1 z hz).norm_graphLead_sub_le hσ
      rw [h2, zero_sub, norm_neg, norm_one] at h3
      norm_num at h3
  refine contDiffOn_clm_apply.2 fun b => ?_
  exact h2.mul ((N.contDiffOn_edgeTerm H hσ h1).clm_apply contDiffOn_const)

/-- The surface behind an edge has walls. -/
theorem IsSqueezedStrip.exists_isWalled (H : IsSqueezedStrip w δ k d ν r) (hσ : |σ| = 1)
    (hK : 1 ≤ K) (hκ : 0 ≤ κ) (hℓ : 0 < ℓ) (hX : ContDiffOn ℝ ∞ X {z | z.re ∈ Ioo 0 ℓ})
    (hXK : ∀ z : ℂ, z.re ∈ Ioo 0 ℓ →
      |(X z).im| ≤ δ / 2 ∧ ‖fderiv ℝ X z‖ ≤ K * Real.exp (-κ * |z.im|)) :
    ∃ C μ₀, 1 ≤ C ∧ 0 < μ₀ ∧ ∀ {η c μ D : ℝ} {h : ℝ → ℝ} {ξ : ℝ × ℝ → ℂ}
      {V U : ℝ × ℂ × ℝ → ℂ × ℝ} {W : Set (ℝ × ℂ × ℝ)} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ},
      IsEdgeField σ K κ ℓ η k d δ c μ D ν r h X ξ V U W J → μ ≤ μ₀ →
      ∀ (T : Set ℝ) (K' κ' : ℝ), C ≤ K' → (∀ x ∈ T, K' * Real.exp (-κ / 2 * |x|) ≤ κ') →
      let ν' := stripTurn μ ν h
      IsWalled K' κ' ℓ (2 * μ) 1 (-1) {z | z ∈ edgeStrip ℓ c μ D ∧ z.im ∈ T} (edgeLayer c d μ D)
        (edgeMass c d μ D ν' ξ U) (edgeShear c ν' ξ)
        (fun z => (edgeLead σ c ν' ξ U z)⁻¹ • edgeTerm σ c ν' ξ U J z) := by
  obtain ⟨P, μ₁, hP, hμ₁, h1⟩ := H.exists_isGraphPoint hσ hK hκ hℓ hXK
  obtain ⟨A, μ₂, hA, hμ₂, h2⟩ := H.exists_edgeMass_bounds (X := X) hσ hK hκ hℓ
  obtain ⟨B, μ₃, hB, hμ₃, h3⟩ := H.exists_edgeTerm_bound hσ hK hκ hℓ hXK A
  obtain ⟨F, hF, h4⟩ := H.exists_pageTerm_bound hX hXK hσ hK
  refine ⟨2 * A + B + F + (d + 2), min μ₁ (min μ₂ μ₃), by linarith [H.one_le], by positivity,
    fun {η c μ D h ξ V U W J} N hμ T K' κ' hK' hT => ?_⟩
  obtain ⟨m1, m2, m3⟩ : μ ≤ μ₁ ∧ μ ≤ μ₂ ∧ μ ≤ μ₃ := by simpa using hμ
  have hc := N.scale_pos
  have hμ0 := N.isStripHeight.pos
  have hd := H.one_le
  have hK0 : 0 < K' := by linarith
  intro ν'
  have hP' := h1 N m1
  have h5 := (N.contDiffOn_wallTerm H hσ hP').continuousOn
  have h6 (x : ℝ) (hx : x ∈ edgeLayer c d μ D) : x < 0 := by
    have : 0 < -c * x := by
      obtain i1 | i1 := hx
      exacts [i1.1, by nlinarith [i1.1, N.isStripHeight.lt]]
    nlinarith
  obtain ⟨h7, h8⟩ := N.contDiffOn_edgeMass H fun z hz => by linarith [(hP' z hz).mem.1]
  have h9 (z : ℂ) (hz : z ∈ {z | z ∈ edgeStrip ℓ c μ D ∧ z.im ∈ T}) :
      K' * Real.exp (-κ / 2 * |z.im|) ≤ κ' := hT _ hz.2
  refine ⟨norm_one, by simp, measurableSet_edgeLayer c d μ D, ?_, h7.mono fun z hz => hz.1,
    h8.mono fun z hz => hz.1, h5.mono fun z hz => hz.1, ?_, ?_, ?_, ?_, ?_⟩
  · refine (volume_edgeLayer_le N.scale_mem.1 (by linarith) hμ0.le).trans
      (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    linarith
  · intro z hz hz'
    obtain ⟨e1, e2⟩ := N.edgeMass_page H hz.1 hz'.1
    obtain ⟨-, -, e3⟩ := N.guideField_page H hz.1 hz'.1
    refine ⟨e1, e2, ?_⟩
    have e4 : edgeLead σ c ν' ξ U z = 1 := by rw [edgeLead, e3]; simp [graphLead]
    have e5 : edgeTerm σ c ν' ξ U J z = pageTerm σ ν X (z + (μ / c : ℝ)) :=
      N.edgeTerm_eqOn_page H (N.contDiffOn_edgeTerm H hσ hP').continuousOn
        (H.contDiffOn_pageFrame hX hXK).2.continuousOn ⟨hz.1, hz'.1⟩
    rw [e4, inv_one, one_smul, e5]
    refine (h4 _ (N.curve_eq_page hz.1 hz'.1).2).trans (le_trans ?_ (h9 z hz))
    rw [add_im, ofReal_im, add_zero]
    gcongr <;> linarith
  · intro z hz hz'
    obtain ⟨-, -, e1, e2, e3, e4⟩ := h2 N m2 z hz.1 (h6 _ hz')
    have e5 : A / μ ≤ K' / (2 * μ) := by
      rw [← div_div]
      gcongr
      linarith
    have e6 : A / μ * Real.exp (-κ / 2 * |z.im|) ≤ κ' * (K' / (2 * μ)) := by
      have i1 : 0 ≤ K' / (2 * μ) := (div_nonneg (by linarith) hμ0.le).trans e5
      calc _ ≤ K' / (2 * μ) * Real.exp (-κ / 2 * |z.im|) := by gcongr
        _ ≤ K' / (2 * μ) * (K' * Real.exp (-κ / 2 * |z.im|)) := by
          gcongr
          exact le_mul_of_one_le_left (Real.exp_pos _).le (by linarith)
        _ ≤ K' / (2 * μ) * κ' := by gcongr; exact h9 z hz
        _ = _ := mul_comm _ _
    have e7 : 0 ≤ κ' := le_trans (by positivity) (h9 z hz)
    refine ⟨(neg_le_neg e5).trans (neg_le_of_abs_le e1), e2.trans e5, e3.trans (e6.trans ?_),
      (e4.trans e6).trans_eq (mul_div_assoc _ _ _).symm⟩
    gcongr
    exact le_add_of_nonneg_right (abs_nonneg _)
  · intro z hz hz1 hz2
    have e1 : z.re < 0 := by
      by_contra! i1
      exact hz2 ⟨i1, by linarith [hz.1.2]⟩
    have e2 := N.time_mem_of_notMem hz.1 e1 hz1
    obtain ⟨e3, e4⟩ := N.edgeMass_eq H e2
    have e5 : ∀ᶠ x in 𝓝 z, edgeMass c d μ D ν' ξ U x = c / μ ∧ edgeShear c ν' ξ x = 0 := by
      filter_upwards [eventually_edgeTime_mem e2] with x hx using N.edgeMass_eq H hx
    have e6 : fderiv ℝ (edgeMass c d μ D ν' ξ U) z = 0 := by
      rw [EventuallyEq.fderiv_eq (e5.mono fun x hx => hx.1)]
      simp
    have e7 : fderiv ℝ (edgeShear c ν' ξ) z = 0 := by
      rw [EventuallyEq.fderiv_eq (e5.mono fun x hx => hx.2)]
      simp
    have e8 : 0 ≤ κ' := le_trans (by positivity) (h9 z hz)
    rw [e3, e6, e7]
    refine ⟨?_, e4, by simpa using by positivity, rfl⟩
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hμ0]
    nlinarith [N.scale_mem.1]
  · intro z hz hz' b
    obtain ⟨e1, e2, -⟩ := h2 N m2 z hz.1 hz'
    have e3 := h3 N m3 z hz.1 hz' _ _ e1 e2 b
    have e4 : guidePart ν' ξ U (edgeTime c z) = guidePart ν' ξ V (edgeTime c z) :=
      N.guidePart_eq (N.edgeTime_mem_pos hz.1 hz')
    rw [one_mul, mul_one, edgeLead, e4]
    exact e3.trans (by gcongr; linarith)
  · intro z hz h
    linarith [hz.1.2]

end SeibergWitten.HeegaardPlug
