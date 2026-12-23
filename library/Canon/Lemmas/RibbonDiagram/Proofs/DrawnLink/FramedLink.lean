/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Links3.Proofs.RibbonGraph.DiagramImage
import Canon.Lemmas.RibbonDiagram.LinkCode
import Canon.Lemmas.RibbonDiagram.NoCoupon
import Canon.Lemmas.SurgeredRibbon.Surgery.DiagramTube

/-!
# A closed ribbon diagram without coupons is a framed link

The ribbons of a closed ribbon diagram without coupons are annuli.  They are the components of a
framed link in space, with the directions, the framings and the colours of the ribbons.

## Main definitions and results

* `RibbonGraphB.Diagram.framedLink`: the framed link.
* `RibbonGraphB.Diagram.isUnionWithLink_framedLink`: it is the ribbon diagram in space.
* `RibbonDiagramB.exists_isUnionWithLink_of_figure`: the figure of an expression without coupons is
  a framed link in space.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB
open Skein (ofCoords3)
open scoped ContDiff Manifold

noncomputable section

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (E : Diagram (Boundary.empty : Boundary C) Boundary.empty)

/-- The parameter of a ribbon at an angle: it runs in the direction of the ribbon. -/
def angle (r : Fin E.graph.ribbons) (t : ℝ) : ℝ :=
  outward (E.graph.dir r) / (2 * Real.pi) * t

theorem contDiff_angle (r : Fin E.graph.ribbons) : ContDiff ℝ ∞ (E.angle r) :=
  contDiff_const.mul contDiff_id

theorem hasDerivAt_angle (r : Fin E.graph.ribbons) (t : ℝ) :
    HasDerivAt (E.angle r) (outward (E.graph.dir r) / (2 * Real.pi)) t := by
  have h := (hasDerivAt_id t).const_mul (outward (E.graph.dir r) / (2 * Real.pi))
  rw [mul_one] at h
  exact h

/-- A curve of period one at the angle. -/
theorem periodic_angle (r : Fin E.graph.ribbons) {f : ℝ → ℝ × ℝ × ℝ} (hf : Function.Periodic f 1) :
    Function.Periodic (fun t => ofCoords3 (f (E.angle r t))) (2 * Real.pi) := fun t => by
  have h : E.angle r (t + 2 * Real.pi) = E.angle r t + outward (E.graph.dir r) := by
    rw [angle, mul_add, div_mul_cancel₀ _ (by positivity)]
    rfl
  change ofCoords3 _ = ofCoords3 _
  rw [h]
  cases E.graph.dir r
  · exact congrArg ofCoords3 ((congrArg f (sub_eq_add_neg _ 1).symm).trans (hf.sub_eq _))
  · exact congrArg ofCoords3 (hf _)

theorem angle_slope_ne_zero (r : Fin E.graph.ribbons) :
    outward (E.graph.dir r) / (2 * Real.pi) ≠ 0 := by
  refine div_ne_zero (fun h => ?_) (by positivity)
  have := outward_mul_self (E.graph.dir r)
  rw [h, mul_zero] at this
  exact zero_ne_one this

theorem hasDerivAt_strand_angle (r : Fin E.graph.ribbons) (t : ℝ) :
    HasDerivAt (fun t => ofCoords3 (E.strand r (E.angle r t)))
      ((outward (E.graph.dir r) / (2 * Real.pi)) •
        ofCoords3 (deriv (E.strand r) (E.angle r t))) t := by
  have h := (((E.strand_contDiff r).differentiable (by simp)) (E.angle r t)).hasDerivAt
  have h' := ofCoords3.hasFDerivAt.comp_hasDerivAt _ (h.scomp t (E.hasDerivAt_angle r t))
  rwa [map_smul] at h'

variable {E} in
/-- The velocity of an annulus has period one. -/
theorem deriv_strand_periodic {r : Fin E.graph.ribbons} (hr : E.graph.annular r = true) :
    Function.Periodic (deriv (E.strand r)) 1 :=
  deriv_add_one_of_periodic (E.annular_periodic r hr).1

/-- **A closed ribbon diagram without coupons as a framed link**, in its graph and with its
directions. -/
def framedLink (h : ∀ r, E.graph.annular r = true) :
    Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) E.graph.ribbons where
  toFun r t := ofCoords3 (E.strand r (E.angle r t))
  contMDiff' r := (ofCoords3.contDiff.comp
    ((E.strand_contDiff r).comp (E.contDiff_angle r))).contMDiff
  periodic' r := E.periodic_angle r (E.annular_periodic r (h r)).1
  mfderiv_ne_zero' r t h' := by
    rw [mfderiv_eq_fderiv] at h'
    have h₁ : deriv (fun t => ofCoords3 (E.strand r (E.angle r t))) t = 0 := by
      rw [← fderiv_apply_one_eq_deriv, h']
      rfl
    rw [(E.hasDerivAt_strand_angle r t).deriv, ← map_smul, ← map_zero ofCoords3] at h₁
    exact (E.linearIndependent_of_annular (h r) _).ne_zero 0 ((smul_eq_zero.mp
      (RibbonGraphB.injective_ofCoords3 h₁)).resolve_left (E.angle_slope_ne_zero r))
  injective' r r' t t' h' := by
    obtain ⟨rfl, k, hk⟩ := E.strand_eq_of_annular h (RibbonGraphB.injective_ofCoords3 h')
    refine ⟨rfl, ?_⟩
    have e : t - t' = outward (E.graph.dir r) * k * (2 * Real.pi) := by
      rw [← hk, angle, angle]
      field_simp
      linear_combination (t' - t) * outward_mul_self (E.graph.dir r)
    rcases hd : E.graph.dir r
    · exact ⟨-k, by rw [e, hd]; simp [outward]⟩
    · exact ⟨k, by rw [e, hd]; simp [outward]⟩
  framing r t := ofCoords3 (E.framing r (E.angle r t))
  contDiff_framing' r := ofCoords3.contDiff.comp ((E.framing_contDiff r).comp (E.contDiff_angle r))
  periodic_framing' r := E.periodic_angle r (E.annular_periodic r (h r)).2
  not_tangent' r t c h' := by
    rw [(E.hasDerivAt_strand_angle r t).deriv, smul_smul, ← map_smul] at h'
    have := E.linearIndependent_of_annular (h r) (E.angle r t)
    rw [LinearIndependent.pair_iff] at this
    exact one_ne_zero (neg_eq_zero.mp (this _ (-1) (by
      rw [← RibbonGraphB.injective_ofCoords3 h', neg_one_smul, add_neg_cancel])).2)

/-- The strands of a closed ribbon diagram in space. -/
theorem strands_spaceGraph : (Published3.Links.spaceGraph E).strands =
    (fun z => ⟨ofCoords3 z.1, ofCoords3 z.2.1, ofCoords3 z.2.2.1, z.2.2.2⟩) '' E.strandFigure := by
  have hd (p a : ℝ × ℝ × ℝ) :
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ofCoords3 p a = ofCoords3 a := by
    rw [mfderiv_eq_fderiv, ofCoords3.fderiv]
    rfl
  exact image_congr fun z _ => sigma_tangent_ext rfl (Prod.ext (hd _ _) (Prod.ext (hd _ _) rfl))

/-- **A closed ribbon diagram without coupons is a framed link** in space, with the colours of its
ribbons. -/
theorem isUnionWithLink_framedLink (h : ∀ r, E.graph.annular r = true) (hE : E.figure.2 = ∅) :
    Export.IsUnionWithLink (InManifold.void _) (E.framedLink h) E.colouring.ribbon
      (Published3.Links.spaceGraph E) := by
  have hv (r t) : deriv ((E.framedLink h).toFun r) t =
      (outward (E.graph.dir r) / (2 * Real.pi)) • ofCoords3 (deriv (E.strand r) (E.angle r t)) :=
    (E.hasDerivAt_strand_angle r t).deriv
  have hπ : 2 * Real.pi ≠ 0 := by positivity
  refine ⟨fun i t => ?_, ?_, ?_⟩
  · rw [InManifold.void_support]
    exact notMem_empty _
  · change {w | ∃ w₀ ∈ E.figure.2, _} = ∅
    rw [hE]
    simp
  rw [strands_spaceGraph]
  refine Eq.trans (Set.ext fun z => ⟨?_, ?_⟩) (empty_union _).symm
  · rintro ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
    have ho := outward_mul_self (E.graph.dir r)
    have e : E.angle r (2 * Real.pi * outward (E.graph.dir r) * s) = s := by
      rw [angle]
      field_simp
      linear_combination s * ho
    refine ⟨r, 2 * Real.pi * outward (E.graph.dir r) * s, a * (2 * Real.pi), by positivity, b, hb,
      c * outward (E.graph.dir r) * (2 * Real.pi),
      sigma_tangent_ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl))⟩
    · exact congrArg (fun s => ofCoords3 (E.strand r s)) e.symm
    · change ofCoords3 _ = (a * (2 * Real.pi)) • deriv ((E.framedLink h).toFun r) _
      rw [hv, e, map_smul, smul_smul]
      congr 1
      field_simp
    · change ofCoords3 (b • E.framing r s + c • _) = b • ofCoords3 (E.framing r (E.angle r _)) +
        (c * outward (E.graph.dir r) * (2 * Real.pi)) • deriv ((E.framedLink h).toFun r) _
      rw [hv, e, map_add, map_smul, map_smul, smul_smul]
      congr 2
      field_simp
      linear_combination -c * ho
  · rintro ⟨r, t, x, hx, y, hy, w, rfl⟩
    refine ⟨_, ⟨r, Int.fract (E.angle r t), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
      x / (2 * Real.pi), by positivity, y, hy, w * outward (E.graph.dir r) / (2 * Real.pi), rfl⟩,
      sigma_tangent_ext (congrArg ofCoords3 (periodic_fract (E.annular_periodic r (h r)).1 _))
        (Prod.ext ?_ (Prod.ext ?_ rfl))⟩
    · change ofCoords3 _ = x • deriv ((E.framedLink h).toFun r) _
      rw [hv, periodic_fract (deriv_strand_periodic (h r)), map_smul, smul_smul]
      congr 1
      field_simp
    · change ofCoords3 (y • E.framing r _ + _ • _) = y • ofCoords3 (E.framing r (E.angle r _)) +
        w • deriv ((E.framedLink h).toFun r) _
      rw [hv, periodic_fract (deriv_strand_periodic (h r)),
        periodic_fract (E.annular_periodic r (h r)).2, map_add, map_smul, map_smul, smul_smul]
      congr 2
      field_simp

end RibbonGraphB.Diagram

namespace RibbonDiagramB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
  {E : Diagram (Boundary.empty : Boundary C) Boundary.empty}

/-- A ribbon diagram without coupons draws a framed link with coloured components. -/
theorem exists_isUnionWithLink_of_figure (hL : L.linkCode.isSome) (hE : E.figure = L.figure) :
    ∃ (n : ℕ) (N : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) (κ : Fin n → C),
      Export.IsUnionWithLink (InManifold.void _) N κ (Published3.Links.spaceGraph E) := by
  have h : E.figure.2 = ∅ :=
    hE ▸ figure_snd_eq_empty L (LinkPicture.noCoupon_of_linkCode_isSome L hL)
  exact ⟨_, _, _, E.isUnionWithLink_framedLink (E.annular_of_closed h) h⟩

end RibbonDiagramB
