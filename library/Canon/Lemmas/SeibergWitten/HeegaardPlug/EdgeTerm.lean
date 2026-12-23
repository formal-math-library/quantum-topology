/-
The linearised equation of the surface behind an edge.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceTerm

/-!
# The linearised equation behind an edge

We find the term of order zero in the linearised equation of the surface behind an edge, in the
frames of the quarter turns.
-/

open Complex Set Topology
open scoped ComplexConjugate

noncomputable section

namespace SeibergWitten.HeegaardPlug

namespace IsEdgeField

variable {σ K κ ℓ η k d δ w c μ D : ℝ} {ν : ℂ × ℝ → ℂ} {r h : ℝ → ℝ} {X : ℂ → ℂ} {ξ : ℝ × ℝ → ℂ}
  {V U : ℝ × ℂ × ℝ → ℂ × ℝ} {W : Set (ℝ × ℂ × ℝ)} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {z : ℂ}
  {q : ℝ × ℝ} (N : IsEdgeField σ K κ ℓ η k d δ c μ D ν r h X ξ V U W J)

include N

/-- The derivative of the unit field along the curve. -/
theorem fderiv_unit (H : IsSqueezedStrip w δ k d ν r) (hq : q.2 ∈ Ioo 0 D) :
    fderiv ℝ U (q.1, ξ q, q.2) = fderiv ℝ V (q.1, ξ q, q.2) := by
  have h1 := N.mem q.1 q.2 (N.mem_of_pos hq)
  have h2 : U =ᶠ[𝓝 (q.1, ξ q, q.2)] fun x => (√(turnSq (stripTurn μ ν h x.2) (V x)))⁻¹ • V x := by
    filter_upwards [N.isOpen.mem_nhds h1, (isOpen_lt (f := fun _ => 0)
      (g := fun x : ℝ × ℂ × ℝ => x.2.2) (by fun_prop) (by fun_prop)).mem_nhds hq.1] with x hx hx'
    rw [N.unit_eq x hx, if_neg (not_le.2 hx')]
  have h4 := N.toIsSqueezedGuide.differentiableAt_field H hq
  have h5 := N.isGuide.hasFDerivAt_turnSq q.1 q.2 hq
  have h6 := N.isGuide.turnSq_eq_one q.1 q.2 hq
  have h7 : HasFDerivAt (fun x => (√(turnSq (stripTurn μ ν h x.2) (V x)))⁻¹) (0 : ℝ × ℂ × ℝ →L[ℝ] ℝ)
      (q.1, ξ q, q.2) := by
    have h8 : HasDerivAt (fun x => (√x)⁻¹) _ 1 :=
      ((Real.hasDerivAt_sqrt one_ne_zero).inv (by simp))
    exact (HasDerivAt.comp_hasFDerivAt_of_eq (q.1, ξ q, q.2) h8 h5 h6.symm).congr_fderiv (by simp)
  rw [h2.fderiv_eq]
  refine (h7.smul h4.hasFDerivAt).fderiv.trans ?_
  have h9 : turnSq (stripTurn μ ν h (ξ q, q.2)) (V (q.1, ξ q, q.2)) = 1 := h6
  simp [h9]

/-- The term of order zero in the linearised equation, in the frame of the quarter turn. -/
theorem turnCoord_surfaceTerm (H : IsSqueezedStrip w δ k d ν r) (hz : z ∈ edgeStrip ℓ c μ D)
    {E : ℂ → ℂ →L[ℝ] ℂ} {b e v v' δ₁ δ₂ : ℂ} {u u' : ℝ} (he : E z b = e) :
    let ν' := stripTurn μ ν h
    let q := edgeTime c z
    let n := guideTurn ν' ξ q
    let x := guideSpeed ν' ξ q
    let y := turnCoord n (fderiv ℝ ξ q (0, 1))
    guideField ξ U q = (turnFrame n v, u) →
    fderiv ℝ U (q.1, ξ q, q.2) (0, e, 0) = (turnFrame n v', u') →
    fderiv ℝ E z 1 b = turnFrame n δ₁ → fderiv ℝ E z I b = turnFrame n δ₂ →
    turnCoord n (surfaceTerm J (fun z => ξ (edgeTime c z)) E z b) = graphTurn σ u v x y δ₁ -
      (conj v * y).im * δ₁ + σ * (u + (conj v * y).re) * δ₂ +
        c * graphTerm σ u v x y (turnRate n (fderiv ℝ ν' (ξ q, q.2) (e, 0))) v' u' := by
  intro ν' q n x y hU hU' hE1 hE2
  have h1 := N.edgeTime_mem hz
  have hn : 0 < n.im := N.im_turn_pos H h1
  have h2 : edgePlace c (z, ξ q) ∈ W := N.mem q.1 q.2 h1
  have h2' : (q.1, ξ q, q.2) ∈ W := h2
  have h3 : IsOpen (edgePlace c ⁻¹' W) := N.isOpen.preimage (contDiff_edgePlace c).continuous
  have h4 : DifferentiableAt ℝ J (z, ξ q) :=
    (N.contDiffOn_turn.contDiffAt (h3.mem_nhds h2)).differentiableAt (by simp)
  have h6 (s : ℝ) : edgePlace c ((z, ξ q) + s • ((0 : ℂ), e)) = (q.1, ξ q + s • e, q.2) := by
    simp [edgePlace, q, edgeTime]
  have h7 (a : ℂ × ℂ) : J (z, ξ q) a =
      let y := lineTurn σ n (turnFrame n v, u) (c * a.1, a.2); (y.1 / c, y.2) := by
    rw [← hU]
    exact N.turn_apply _ h2 a
  have h8 : HasDerivAt (fun s : ℝ => ν' (ξ q + s • e, q.2)) (fderiv ℝ ν' (ξ q, q.2) (e, 0)) 0 := by
    have := ((H.contDiffAt_stripTurn N.isStripHeight (N.im_lt _ h2') q.2).differentiableAt
      (by simp)).hasFDerivAt.hasLineDerivAt (e, (0 : ℝ))
    simpa only [HasLineDerivAt, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero] using this
  have h9 : HasDerivAt (fun s : ℝ => U (q.1, ξ q + s • e, q.2)) (turnFrame n v', u') 0 := by
    have := ((N.contDiffOn_unit.contDiffAt (N.isOpen.mem_nhds h2')).differentiableAt
      (by simp)).hasFDerivAt.hasLineDerivAt ((0 : ℝ), e, (0 : ℝ))
    rw [← hU']
    simpa only [HasLineDerivAt, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero] using this
  have h10 : ν' (ξ q + (0 : ℝ) • e, q.2) = n := by rw [zero_smul, add_zero]; rfl
  have h11 : U (q.1, ξ q + (0 : ℝ) • e, q.2) = (turnFrame n v, u) := by
    rw [zero_smul, add_zero]
    exact hU
  have h12 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ a, J ((z, ξ q) + s • ((0 : ℂ), e)) a =
      let y := lineTurn σ (ν' (ξ q + s • e, q.2)) (U (q.1, ξ q + s • e, q.2)) (c * a.1, a.2)
      (y.1 / c, y.2) := by
    have h13 : ∀ᶠ s in 𝓝 (0 : ℝ), (z, ξ q) + s • ((0 : ℂ), e) ∈ edgePlace c ⁻¹' W :=
      (Continuous.tendsto' (f := fun s : ℝ => (z, ξ q) + s • ((0 : ℂ), e)) (by fun_prop) 0 _
        (by simp)).eventually (h3.mem_nhds h2)
    filter_upwards [h13] with s hs a
    rw [N.turn_apply _ hs, h6]
  have h13 := fderiv_structure h4 h12 h8 h9 h10 hn h11
  have h14 := lineTurn_equation (E' := (fderiv ℝ E z).flip b)
    (δ := fun a => turnCoord n (fderiv ℝ E z a b)) hn N.scale_pos.ne'
    (fun a => (N.fderiv_curve H hz a).2) h7 h13 (fun a => (turnFrame_turnCoord hn _).symm)
  rw [surfaceTerm_apply, he]
  refine (congrArg (turnCoord n) h14).trans ((turnCoord_turnFrame hn _).trans ?_)
  have h15 : turnCoord n (fderiv ℝ E z 1 b) = δ₁ := by rw [hE1, turnCoord_turnFrame hn]
  have h16 : turnCoord n (fderiv ℝ E z I b) = δ₂ := by rw [hE2, turnCoord_turnFrame hn]
  simp only [h15, h16]
  rfl

end IsEdgeField

end SeibergWitten.HeegaardPlug
