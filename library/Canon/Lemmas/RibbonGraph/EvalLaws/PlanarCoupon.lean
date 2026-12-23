/-
The value of a planar coupon between two ribbons.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.CutMark
import Canon.Lemmas.RibbonGraph.EvalLaws.RecolourValue
import Canon.Lemmas.RibbonGraph.EvalLaws.Prolongation
import Canon.Lemmas.RibbonGraph.EvalLaws.FigureVal
import Canon.Lemmas.RibbonGraph.EvalLaws.PlanarValue

/-!
# The value of a planar coupon

Let a ribbon diagram between centred boundaries consist of one coupon, a ribbon from the bottom
of the cube to the bottom base of the coupon and a ribbon from the top base of the coupon to the
top of the cube, all in the plane of the centres, with the ribbons framed towards the viewer.
The value of the diagram is, as an arrow, the colour of the coupon
(`RibbonGraphB.Diagram.IsSingleCoupon.arrow_val_eq_coupon_of_planar`).

The diagram has the figure of a diagram whose curves and squares lie in the plane for all
parameters; the value of that diagram is the value of the same diagram with the coupon coloured
by an identity, followed by the colour of the coupon; and in the latter the coupon is a mark, so
that its value is the value of a single planar ribbon, an identity.
-/

open CategoryTheory MonoidalCategory Set Autonomous

universe v u

noncomputable section

namespace RibbonGraphB

open TangleB.RibbonCat

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]
  {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ)

namespace Diagram

variable {A B : Boundary V} {D : Diagram A B}

namespace IsSingleCoupon

variable {c : Fin D.graph.coupons} {r r' : Fin D.graph.ribbons} (h : D.IsSingleCoupon c r r')

include h

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- A coupon between two ribbons that lies in a plane of constant depth, with the ribbons framed
by the depth direction: the diagram is planar. -/
theorem isPlanar {x₀ : ℝ}
    (hpl : ∀ ρ, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand ρ s).1 = x₀ ∧ D.framing ρ s = (1, 0, 0))
    (hpq : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, (D.plaque c q).1 = x₀) : D.IsPlanar x₀ where
  strand ρ s hs := (hpl ρ s hs).1
  framing ρ s hs := (hpl ρ s hs).2
  plaque c' q hq := by
    rw [h.coupon_eq c']
    exact hpq q hq

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The planar prolongation of a planar coupon between two ribbons has the same shape. -/
theorem isSingleCoupon_flat {x₀ : ℝ} (hP : D.IsPlanar x₀) : hP.flat.IsSingleCoupon c r r' :=
  ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩

/-- **The value of a planar coupon between two ribbons.** Let the diagram lie in a plane of
constant depth, with its ribbons framed by the depth direction. Then the value of the diagram
is, as an arrow, the colour of the coupon. -/
theorem arrow_val_eq_coupon_of_planar (hA : A.IsCentred) (hB : B.IsCentred) {x₀ : ℝ}
    (hpl : ∀ ρ, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand ρ s).1 = x₀ ∧ D.framing ρ s = (1, 0, 0))
    (hpq : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, (D.plaque c q).1 = x₀) :
    Arrow.mk (D.val hθ hA hB) = Arrow.mk (D.colouring.coupon c) := by
  -- the diagram may be taken in the plane for all parameters
  have hP := h.isPlanar hpl hpq
  have hflat := h.isSingleCoupon_flat hP
  have hfig : D.val hθ hA hB = hP.flat.val hθ hA hB :=
    val_eq_of_figure_eq hθ hP.figure_flat.symm h.annular_eq hA hB
  rw [hfig]
  have hmark := hflat.isSingleCoupon_mark
  have hB' : (B.recolour fun _ => hP.flat.colouring.ribbon r).IsCentred := hB.recolour _
  -- the bottom and the top of the diagram with the coupon coloured by an identity
  obtain ⟨a₀, hApts, -, hcola, hdira⟩ := hflat.exists_bot
  obtain ⟨b₀, hBpts, -, -, hdirb⟩ := hflat.exists_top
  have hB'pts : (B.recolour fun _ => hP.flat.colouring.ribbon r).pts =
      {(b₀.1, b₀.2.1, hP.flat.colouring.ribbon r, b₀.2.2.2)} := by
    show (fun a : (ℝ × ℝ) × (ℝ × ℝ) × V × Bool =>
      (a.1, a.2.1, hP.flat.colouring.ribbon r, a.2.2.2)) '' B.pts = _
    rw [hBpts, image_singleton]
  have hw : A.pointList.map Boundary.ptObj =
      (B.recolour fun _ => hP.flat.colouring.ribbon r).pointList.map Boundary.ptObj := by
    rw [Boundary.pointList_of_pts_eq_singleton hApts,
      Boundary.pointList_of_pts_eq_singleton hB'pts]
    simp [Boundary.ptObj, hcola, hdira, hdirb]
  -- a cutting of that diagram off the square of the mark, and the joined ribbon
  obtain ⟨Mb, hM0, hM1, hMlt⟩ := A.exists_forall_snd_lt
  obtain ⟨X, -, hoff⟩ := hflat.mark.exists_cutting_off_squares hMlt
    (show Mb < (Mb + 1) / 2 by linarith) (by linarith) (by linarith)
  obtain ⟨Y, h0, hval, hrib, hannY, hplanar⟩ := hflat.isMark_mark.exists_joined hθ hmark.coupons
    hmark.annular_eq
    (fun b t hb ht => by
      have e1 : b = (r, true) := List.singleton_inj.1 (hb.symm.trans hmark.legs_bot)
      have e2 : t = (r', false) := List.singleton_inj.1 (ht.symm.trans hmark.legs_top)
      rw [e1, e2]
      exact h.ne)
    X (fun q hq hq0 => hoff c c q hq hq0) hA hB'
  have hY := hplanar x₀ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
  have h1 : Y.graph.ribbons = 1 := by
    have := hmark.ribbons
    omega
  have hfree := Y.freeVal_eq_of_planar hθ h0 h1 hannY hA hB'
    (by rw [hApts]; exact singleton_nonempty _) (by rw [hB'pts]; exact singleton_nonempty _)
    (fun ρ s hs => (hY ρ s hs).1) (fun ρ s hs => (hY ρ s hs).2) hw
  -- the value of the diagram with the coupon coloured by an identity is an identity
  have hm : hflat.mark.val hθ hA hB' = eqToHom (congrArg tensorList hw) := by
    rw [val_eq_cutting_val hθ hmark.annular_eq hA hB' X, hval, hfree]
  exact hflat.arrow_val_eq_of_val_mark hθ hA hB (congrArg tensorList hw) hm

end IsSingleCoupon

end Diagram

end RibbonGraphB
