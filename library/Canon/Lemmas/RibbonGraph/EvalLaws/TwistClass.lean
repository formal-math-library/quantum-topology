/-
The tangles of the ribbon twisted by a full turn have the class of the twist.
-/
import Canon.Lemmas.RibbonGraph.TangleBridge.Ends
import Canon.Lemmas.RibbonGraph.FullTwistTube
import Canon.Lemmas.Tangle.Ribbon.TwistClass

/-!
# The class of the twisted ribbon

A ribbon diagram whose figure is the figure of the twist of the object with one centred point,
the vertical ribbon carried along the full turn of the square, has tangles in the class of the
twist of the presented ribbon category at the letter of the direction of the point.

* `RibbonGraphB.angleStrand`: a vertical strand framed by a horizontal unit vector at a given
  angle from the blackboard vector.
* `RibbonGraphB.Diagram.IsTangle.of_figure_eq`: the tangles of a diagram depend only on its
  figure.
* `RibbonGraphB.Diagram.IsTangle.isClassOf_twistApp`: the class of the tangles of a diagram with
  the figure of the twist.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

/-- The vertical strand of the letter `s`, in the box of width and height `1`, framed at the
parameter `t` by the horizontal unit vector at the angle `φ t` from the blackboard vector
`(0, -1, 0)`, towards `(-1, 0, 0)`. The angle is a multiple of a full turn at both ends. -/
def angleStrand (s : Bool) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (h0 : Real.sin (φ 0) = 0 ∧ Real.cos (φ 0) = 1)
    (h1 : Real.sin (φ 1) = 0 ∧ Real.cos (φ 1) = 1) : FramedTangleB 1 0 where
  toTangleB := TangleB.strands [s]
  arcFrame := fun _ t => (-Real.sin (φ t), -Real.cos (φ t), 0)
  circleFrame := fun _ _ => (0, -1, 0)
  arcFrame_not_tangent := fun i t _ c hc => by
    have hd : deriv ((TangleB.strands [s]).arc i) t =
        (0, 0, if [s].get i then -1 else 1) := TangleB.Curve.deriv_strand _ _ _ t
    rw [hd] at hc
    have e1 : -Real.sin (φ t) = c * 0 := congrArg Prod.fst hc
    have e2 : -Real.cos (φ t) = c * 0 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hc
    nlinarith [Real.sin_sq_add_cos_sq (φ t)]
  arcFrame_zero := fun _ => by rw [h0.1, h0.2, neg_zero]
  arcFrame_one := fun _ => by rw [h1.1, h1.2, neg_zero]
  arcFrame_contDiff := fun _ =>
    (Real.contDiff_sin.comp hφ).neg.prodMk ((Real.contDiff_cos.comp hφ).neg.prodMk contDiff_const)
  circleFrame_not_tangent := fun j => j.elim0
  circleFrame_periodic := fun j => j.elim0
  circleFrame_contDiff := fun j => j.elim0

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

/-- The tangles of a diagram depend only on the ribbons of its figure. -/
theorem IsTangle.of_figure_eq {A' B' : Boundary C} {D : Diagram A B} {D' : Diagram A' B'}
    (h : D.figure.1 = D'.figure.1) {a c : ℕ} {T : FramedTangleB a c} (hT : D.IsTangle T) :
    D'.IsTangle T := by
  unfold IsTangle at hT ⊢
  rw [← h]
  exact hT

/-- The angle of the framing of the tangle of the twisted ribbon, from the blackboard vector. -/
def twistTangleAngle (d : Bool) (t : ℝ) : ℝ :=
  if d then 2 * Real.pi - twistAngle (1 - t) else -twistAngle t

/-- The angle of the framing of the tangle of the twisted ribbon is smooth. -/
theorem contDiff_twistTangleAngle (d : Bool) : ContDiff ℝ ∞ (twistTangleAngle d) := by
  cases d
  · exact contDiff_twistAngle.neg
  · exact contDiff_const.sub (contDiff_twistAngle.comp (contDiff_const.sub contDiff_id))

/-- The angle of the framing of the twisted ribbon vanishes at the bottom. -/
theorem twistAngle_zero : twistAngle 0 = 0 := by
  simp [twistAngle, smoothStep_of_le (by norm_num : (4 / 9 : ℝ) < 5 / 9)
    (by norm_num : (0 : ℝ) ≤ 4 / 9)]

/-- The angle of the framing of the twisted ribbon is a full turn at the top. -/
theorem twistAngle_one : twistAngle 1 = 2 * Real.pi := by
  simp [twistAngle, smoothStep_of_ge (by norm_num : (4 / 9 : ℝ) < 5 / 9)
    (by norm_num : (5 / 9 : ℝ) ≤ 1)]

/-- The angle of the framing of the tangle of the twisted ribbon vanishes at the start. -/
theorem twistTangleAngle_zero (d : Bool) : twistTangleAngle d 0 = 0 := by
  cases d <;> simp [twistTangleAngle, twistAngle_zero, twistAngle_one]

/-- The angle of the framing of the tangle of the twisted ribbon is one full turn at the end: a
positive one for the strand directed downwards and a negative one for the strand directed
upwards. -/
theorem twistTangleAngle_one (d : Bool) :
    twistTangleAngle d 1 = 2 * Real.pi * ((if d then 1 else -1 : ℤ) : ℝ) := by
  cases d <;> simp [twistTangleAngle, twistAngle_zero, twistAngle_one]

/-- The angle of the turning frame `TangleB.Curve.turningFrame` with one turn, positive for the
strand directed downwards and negative for the strand directed upwards. -/
def turnAngle (d : Bool) (t : ℝ) : ℝ :=
  2 * Real.pi * ((if d then 1 else -1 : ℤ) : ℝ) * TangleB.Curve.smoothStep t

/-- The angle of the turning frame is smooth. -/
theorem contDiff_turnAngle (d : Bool) : ContDiff ℝ ∞ (turnAngle d) :=
  contDiff_const.mul TangleB.Curve.smoothStep_contDiff

/-- The angle of the turning frame vanishes at the start. -/
theorem turnAngle_zero (d : Bool) : turnAngle d 0 = 0 := by
  simp [turnAngle, TangleB.Curve.smoothStep_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)]

/-- The angle of the turning frame is one full turn at the end. -/
theorem turnAngle_one (d : Bool) :
    turnAngle d 1 = 2 * Real.pi * ((if d then 1 else -1 : ℤ) : ℝ) := by
  simp [turnAngle, TangleB.Curve.smoothStep_of_ge (by norm_num : (2 / 3 : ℝ) ≤ 1)]

/-- The numbering of the one ribbon of the twisted ribbon. -/
def fullTwistArcs (d : Bool) :
    Fin 1 ≃ {r : Fin (strandGraph d).ribbons // (strandGraph d).annular r = false} where
  toFun i := ⟨i, rfl⟩
  invFun r := r.1
  left_inv _ := rfl
  right_inv _ := rfl

/-- The twisted ribbon has no annulus. -/
def fullTwistCircles (d : Bool) :
    Fin 0 ≃ {r : Fin (strandGraph d).ribbons // (strandGraph d).annular r = true} where
  toFun i := i.elim0
  invFun r := absurd r.2 (by simp)
  left_inv i := i.elim0
  right_inv r := absurd r.2 (by simp)

/-- The tangle of the twisted ribbon is, up to its parametrisation, the vertical strand framed at
the angle `twistTangleAngle`. -/
theorem fullTwist_tangleVia_isReparam (X : C) (d : Bool) (h0 hA hB)
    (hφ0 : Real.sin (twistTangleAngle d 0) = 0 ∧ Real.cos (twistTangleAngle d 0) = 1)
    (hφ1 : Real.sin (twistTangleAngle d 1) = 0 ∧ Real.cos (twistTangleAngle d 1) = 1) :
    ((fullTwist X d).tangleVia h0 hA hB (fullTwistArcs d) (fullTwistCircles d)).IsReparam
      (angleStrand d (twistTangleAngle d) (contDiff_twistTangleAngle d) hφ0 hφ1) := by
  refine FramedTangleB.isReparam_of_eqOn ?_ rfl (fun i t _ => ?_) (fun j => j.elim0)
    (fun i t _ => ?_) (fun j => j.elim0)
  · show (1 : ℝ) = max 1 (([d] : List Bool).length : ℝ)
    simp
  · show TangleB.Curve.strand (1 / 2 + ((i : Fin 1) : ℕ)) 1 ([d].get i) t =
      toBox (vsegment (1 / 2, 1 / 2) 0 1 (dirParam (!d) t))
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    cases d <;> simp [TangleB.Curve.strand, toBox, vsegment, dirParam]
  · show (-Real.sin (twistTangleAngle d t), -Real.cos (twistTangleAngle d t), (0 : ℝ)) =
      toBoxL (twistFraming (dirParam (!d) t))
    cases d
    · simp [twistTangleAngle, twistFraming, dirParam]
    · have e : dirParam (!true) t = 1 - t := by simp [dirParam]
      rw [e]
      simp [twistTangleAngle, twistFraming, Real.sin_two_pi_sub, Real.cos_two_pi_sub]

/-- **The tangle of the twisted ribbon has the class of the twist.** -/
theorem fullTwist_isClassOf_twistApp (G : TangleB.FramedHom.Stacking) (X : C) (d : Bool)
    (h0 hA hB) :
    (G.real (TangleB.RibbonCat.twistApp (TangleB.RibbonCat.pt d))).IsClassOf
      ((fullTwist X d).tangleVia h0 hA hB (fullTwistArcs d) (fullTwistCircles d)) := by
  have hφ0 : Real.sin (twistTangleAngle d 0) = 0 ∧ Real.cos (twistTangleAngle d 0) = 1 := by
    rw [twistTangleAngle_zero]
    simp
  have hφ1 : Real.sin (twistTangleAngle d 1) = 0 ∧ Real.cos (twistTangleAngle d 1) = 1 := by
    rw [twistTangleAngle_one]
    cases d <;> simp
  have hψ0 : Real.sin (turnAngle d 0) = 0 ∧ Real.cos (turnAngle d 0) = 1 := by
    rw [turnAngle_zero]
    simp
  have hψ1 : Real.sin (turnAngle d 1) = 0 ∧ Real.cos (turnAngle d 1) = 1 := by
    rw [turnAngle_one]
    cases d <;> simp
  have hre := fullTwist_tangleVia_isReparam X d h0 hA hB hφ0 hφ1
  -- the library's twisted strand
  have hcl : (G.real (TangleB.RibbonCat.twistApp (TangleB.RibbonCat.pt d))).IsClassOf
      (angleStrand d (turnAngle d) (contDiff_turnAngle d) hψ0 hψ1) := by
    have h := G.isClassOf_real_twistAut_zpow d 1
      (V := angleStrand d (turnAngle d) (contDiff_turnAngle d) hψ0 hψ1) rfl (fun t _ => by
        cases d <;> rfl)
    rw [zpow_one] at h
    rw [TangleB.RibbonCat.twistApp_pt]
    exact h
  have hiso : (angleStrand d (twistTangleAngle d) (contDiff_twistTangleAngle d)
      hφ0 hφ1).FixedEndIsotopic
        (angleStrand d (turnAngle d) (contDiff_turnAngle d) hψ0 hψ1) := by
    refine FramedTangleB.fixedEndIsotopic_of_angle rfl (fun t _ => ?_)
      (contDiff_twistTangleAngle d) (contDiff_turnAngle d)
      ((twistTangleAngle_zero d).trans (turnAngle_zero d).symm)
      ((twistTangleAngle_one d).trans (turnAngle_one d).symm) (fun _ _ => rfl) (fun _ _ => rfl)
    have hd : deriv ((TangleB.strands [d]).arc 0) t =
        (0, 0, if [d].get 0 then -1 else 1) := TangleB.Curve.deriv_strand _ _ _ t
    exact ⟨congrArg Prod.fst hd, congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hd⟩
  exact hcl.of_freeEndIsotopic
    (hre.fixedEndIsotopic.trans hiso).symm.isotopic.freeEndIsotopic

/-- **The class of the twist diagram.** Let `P` be the object with one point at the centre of
the square, framed by the first coordinate direction, coloured by `X` and of direction `d`, and
let `E` be a diagram whose figure is the figure of the twist of `P`: the vertical ribbon over
the point carried along the full turn of the square. Then every tangle of `E` is in the class
of the twist of the presented ribbon category at the letter `d`. -/
theorem IsTangle.isClassOf_twistApp (G : TangleB.FramedHom.Stacking) {P : Boundary C} {X : C}
    {d : Bool} (hP : P.pts = {((1 / 2, 1 / 2), (1, 0), X, d)}) {E : Diagram P P}
    (hE : E.figure = P.tubeFigure Block.fullTurn) {a c : ℕ} {T : FramedTangleB a c}
    (hT : E.IsTangle T) :
    (G.real (TangleB.RibbonCat.twistApp (TangleB.RibbonCat.pt d))).IsClassOf T := by
  obtain rfl : P = Boundary.single (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp) X d :=
    Boundary.eq_of_pts_eq hP
  have hfig : E.figure = (fullTwist X d).figure := hE.trans (fullTwist_figure X d).symm
  have hT' : (fullTwist X d).IsTangle T := hT.of_figure_eq (congrArg Prod.fst hfig)
  have hA : (Boundary.single (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp) X
      d).IsCentred := by
    rintro a ha
    have ha' : a = ((1 / 2, 1 / 2), (1, 0), X, d) := ha
    subst ha'
    exact ⟨rfl, rfl⟩
  have h0 : (fullTwist X d).graph.coupons = 0 := rfl
  have hT₀ := (fullTwist X d).isTangle_tangleVia h0 hA hA (fullTwistArcs d) (fullTwistCircles d)
  obtain ⟨rfl, rfl⟩ := hT'.components_eq hT₀
  exact (fullTwist_isClassOf_twistApp G X d h0 hA hA).of_freeEndIsotopic
    (hT₀.fixedEndIsotopic hT').isotopic.freeEndIsotopic

end Diagram

end RibbonGraphB

end
