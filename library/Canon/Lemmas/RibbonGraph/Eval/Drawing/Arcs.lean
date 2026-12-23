/-
The values of the drawings of cups and caps.
-/
import Canon.Lemmas.RibbonGraph.Eval.Drawing.PlanarTangle
import Canon.Lemmas.RibbonGraph.Eval.Drawing.Structure
import Canon.Lemmas.RibbonGraph.Eval.Drawing.Words
import Canon.Lemmas.RibbonGraph.EvalLaws.PresentedVal
import Canon.Lemmas.RibbonGraph.EvalLaws.ValFree
import Canon.Lemmas.RibbonGraph.StructureDiagrams
import Canon.Lemmas.Tangle.Coloured.ValueCup

/-!
# The values of the drawings of cups and caps

A cup or a cap, of either direction, is drawn as one arc in the plane of the centres with one
turning point at the height `1 / 2`. So its tangle reads as a cup, respectively a cap, of that
direction without passive strands, and its value is the value of this generator; for the
direction from left to right it is the coevaluation, respectively the evaluation, of the colour.

* `RibbonGraphB.Diagram.isMorseWord_arcsDiagram`: the word of the drawing.
* `RibbonDiagramB.hasValue_cup`, `RibbonDiagramB.hasValue_cap`: the values.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB Autonomous Autonomous.WordCat
open scoped ContDiff

noncomputable section

namespace RibbonGraphB

/-- The second derivative of the height profile of an arc is negative at the middle. -/
theorem iteratedDeriv_two_arcHeight_half_neg : iteratedDeriv 2 arcHeight (1 / 2) < 0 := by
  have hS : ContDiff ℝ ∞ (smoothStep (1 / 3) (2 / 3)) := contDiff_smoothStep _ _
  have h1 : HasDerivAt (smoothStep (1 / 3) (2 / 3)) (deriv (smoothStep (1 / 3) (2 / 3)) (1 / 2))
      (1 / 2) := (hS.differentiable (by simp) _).hasDerivAt
  have h2 : HasDerivAt (deriv (smoothStep (1 / 3) (2 / 3)))
      (deriv (deriv (smoothStep (1 / 3) (2 / 3))) (1 / 2)) (1 / 2) :=
    (((contDiff_infty_iff_deriv.1 hS).2).differentiable (by simp) _).hasDerivAt
  have h3 : HasDerivAt (fun s : ℝ => 2 * s - 1) 2 (1 / 2) := by
    simpa using ((hasDerivAt_id (1 / 2 : ℝ)).const_mul 2).sub_const 1
  have e : deriv arcHeight = fun s => 1 - 2 * smoothStep (1 / 3) (2 / 3) s -
      (2 * s - 1) * deriv (smoothStep (1 / 3) (2 / 3)) s :=
    funext fun s => (hasDerivAt_arcHeight s).deriv
  have h := ((h1.const_mul 2).const_sub 1).fun_sub (h3.fun_mul h2)
  rw [iteratedDeriv_succ, iteratedDeriv_one, e, h.deriv]
  have hpos := deriv_smoothStep_midpoint_pos (show (1 / 3 : ℝ) < 2 / 3 by norm_num)
  norm_num at hpos ⊢
  linarith

namespace Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

variable (top d : Bool) (X : C) (A B : Boundary C) (hfar : (if top then A else B).pts = ∅)
  (hnear : (if top then B else A).pts = ⋃ _ : Fin 1,
    {(((1 / 2 : ℝ), (1 / 2 : ℝ) / 2), ((1 : ℝ), (0 : ℝ) / 2), X, d == top),
      (((1 / 2 : ℝ), (1 + (1 / 2 : ℝ)) / 2), ((1 : ℝ), (0 : ℝ) / 2), X, !d == top)})

/-- The diagram of one arc over the centre of the square, coloured by `X` and directed against
its parameter for `d = true` and along it for `d = false`. -/
abbrev centreArc : Diagram A B :=
  arcsDiagram top le_rfl (fun _ : Fin 1 => ((1 / 2 : ℝ), (1 / 2 : ℝ))) (fun _ => (1, 0))
    (fun _ => RibbonDiagramB.centre_mem_openSquare) (fun _ => by simp)
    (fun _ => by norm_num) (fun i j _ => Subsingleton.elim i j) (fun _ => X) (fun _ => d)
    A B hfar hnear

/-- The arc over the centre lies in the centre plane. -/
theorem inCentrePlane_centreArc : (centreArc top d X A B hfar hnear).InCentrePlane := by
  intro r s _
  refine ⟨?_, ?_⟩
  · show (1 / 2 : ℝ) + 0 * _ * arcBump s = 1 / 2
    ring
  · show 0 < (arcFraming (1, 0) s).1
    rw [arcFraming_one_zero]
    exact one_pos

/-- The arc over the centre, run and rotated into the box. -/
theorem course_centreArc (r : Fin (centreArc top d X A B hfar hnear).graph.ribbons) :
    (centreArc top d X A B hfar hnear).course r =
      fun t => toBox (arc top 0 (1 / 2, 1 / 2) (dirParam d t)) := by
  funext t
  show toBox (arc top 0 (1 / 2, 1 / 2) (dirParam (!!d) t)) = _
  rw [Bool.not_not]

/-- The velocity of the arc over the centre, run and rotated into the box. -/
theorem deriv_toBox_arc (t : ℝ) :
    deriv (fun t => toBox (arc top 0 (1 / 2, 1 / 2) t)) t =
      (deriv (smoothStep (1 / 3) (2 / 3)) t / 2, 0, -(outward top * deriv arcHeight t)) := by
  have h := hasDerivAt_arc top 0 (1 / 2, 1 / 2) t
  refine ((hasFDerivAt_toBox _).comp_hasDerivAt t h).deriv.trans ?_
  simp

/-- **The word of the arc over the centre**: one turning point, passed from left to right for
`d = true` and from right to left for `d = false`, a minimum for the ends on the top face and a
maximum for the ends on the bottom face. -/
theorem isMorseWord_arcsDiagram (h0 : (centreArc top d X A B hfar hnear).graph.coupons = 0)
    (hA : A.IsCentred) (hB : B.IsCentred) :
    ((centreArc top d X A B hfar hnear).tangle h0 hA hB).toTangleB.IsMorseWord
      [⟨[], if top then Gen.cup (S := TangleB.RibbonCat.sig) d
        else Gen.cap (S := TangleB.RibbonCat.sig) d, []⟩] := by
  set D := centreArc top d X A B hfar hnear with hDdef
  set T := (D.tangle h0 hA hB).toTangleB with hT
  have hann : ∀ r, D.graph.annular r = false := fun _ => rfl
  have harc : ∀ i, T.arc i = fun t => toBox (arc top 0 (1 / 2, 1 / 2) (dirParam d t)) := fun i =>
    course_centreArc top d X A B hfar hnear _
  have hdiff : Differentiable ℝ fun t => toBox (arc top 0 (1 / 2, 1 / 2) t) := fun t =>
    ((hasFDerivAt_toBox _).comp_hasDerivAt t (hasDerivAt_arc top 0 (1 / 2, 1 / 2) t)
      ).differentiableAt
  have hvel : ∀ i t, deriv (T.arc i) t =
      outward d • deriv (fun t => toBox (arc top 0 (1 / 2, 1 / 2) t)) (dirParam d t) := fun i t => by
    rw [harc i]
    exact deriv_comp_dirParam hdiff d t
  have hmid : dirParam d (1 / 2) = 1 / 2 := by cases d <;> norm_num [dirParam]
  have hjets : ∀ j ∈ T.jets, ∃ t ∈ Icc (0 : ℝ) 1, j = (toBox (arc top 0 (1 / 2, 1 / 2) t),
      outward d • deriv (fun t => toBox (arc top 0 (1 / 2, 1 / 2) t)) t) := by
    rintro j (⟨i, t, ht, rfl⟩ | ⟨k, -⟩)
    · exact ⟨dirParam d t, dirParam_mem_Icc ht, by rw [hvel i, harc i]⟩
    · exact (InCentrePlane.isEmpty_circles (D := D) hann).elim k
  have hlevel : level top - outward top * (1 / 2 : ℝ) = 1 / 2 := by
    cases top <;> norm_num [level, outward]
  have hhalf : arc top 0 (1 / 2, 1 / 2) (1 / 2) = (1 / 2, 1 / 2, 1 / 2) := by
    have hs := smoothStep_midpoint (show (1 / 3 : ℝ) < 2 / 3 by norm_num)
    norm_num at hs
    simp only [arc, arcHeight_half, hlevel, hs]
    norm_num
  have hbox : toBox (arc top 0 (1 / 2, 1 / 2) (1 / 2)) = (1 / 2, 0, 1 / 2) := by
    rw [hhalf]
    simp [toBox]
  have heq : ∀ t : ℝ, (toBox (arc top 0 (1 / 2, 1 / 2) t)).2.2 = 1 / 2 → t = 1 / 2 := by
    intro t ht
    have h1 : level top - outward top * arcHeight t = 1 / 2 := ht
    have h2 : outward top * arcHeight t = outward top * arcHeight (1 / 2) := by
      rw [arcHeight_half]
      linarith
    rcases eq_or_eq_one_sub_of_arcHeight_eq (mul_left_cancel₀ (outward_ne_zero top) h2) with h | h
    · linarith
    · linarith
  obtain ⟨i⟩ : Nonempty (Fin D.graph.numArcs) :=
    ⟨D.graph.arcEquiv.symm ⟨⟨0, Nat.one_pos⟩, rfl⟩⟩
  refine TangleB.isMorseWord_singleton T (x := 1 / 2) (z₀ := 1 / 2) ?_ ?_ ?_ ?_ ?_
  · show (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1
    norm_num
  · show (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1
    norm_num
  · have hturn : T.IsTurn (1 / 2, 1 / 2) (!top) d := by
      refine ⟨Sum.inl i, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_, ?_, ?_, ?_, ?_, fun j hj hq => ?_⟩
      · show TangleB.proj (T.arc i (1 / 2)) = _
        rw [harc i]
        show TangleB.proj (toBox (arc top 0 (1 / 2, 1 / 2) (dirParam d (1 / 2)))) = _
        rw [hmid, hbox]
        rfl
      · show (deriv (T.arc i) (1 / 2)).2.2 = 0
        rw [hvel i, hmid, deriv_toBox_arc, deriv_arcHeight_half]
        simp
      · show if (!top) = true then iteratedDeriv 2 (fun τ => (T.arc i τ).2.2) (1 / 2) < 0
          else 0 < iteratedDeriv 2 (fun τ => (T.arc i τ).2.2) (1 / 2)
        have e : (fun τ => (T.arc i τ).2.2) = fun τ => level top - outward top * arcHeight τ := by
          rw [harc i]
          funext τ
          show level top - outward top * arcHeight (dirParam d τ) = _
          cases d
          · rw [show dirParam false τ = 1 - τ from rfl, arcHeight_one_sub]
          · rfl
        rw [e, iteratedDeriv_const_sub two_pos, iteratedDeriv_neg, iteratedDeriv_const_mul_field]
        have h2 := iteratedDeriv_two_arcHeight_half_neg
        cases top <;> simp [outward] <;> linarith
      · show (deriv (T.arc i) (1 / 2)).1 ≠ 0
        rw [hvel i, hmid, deriv_toBox_arc]
        have hpos := deriv_smoothStep_midpoint_pos (show (1 / 3 : ℝ) < 2 / 3 by norm_num)
        norm_num at hpos
        exact mul_ne_zero (outward_ne_zero d) (half_pos hpos).ne'
      · show d = true ↔ 0 < (deriv (T.arc i) (1 / 2)).1
        rw [hvel i, hmid, deriv_toBox_arc]
        have hpos := deriv_smoothStep_midpoint_pos (show (1 / 3 : ℝ) < 2 / 3 by norm_num)
        norm_num at hpos
        cases d <;> simp [outward] <;> linarith
      · obtain ⟨t, -, rfl⟩ := hjets j hj
        show toBox (arc top 0 (1 / 2, 1 / 2) t) = T.arc i (1 / 2)
        simp only [harc i, hmid, heq t (congrArg Prod.snd hq)]
    cases top
    · exact hturn
    · exact hturn
  · intro j hj hz
    obtain ⟨t, -, rfl⟩ := hjets j hj
    rw [heq t hz, hbox]
  · intro j hj hz
    obtain ⟨t, -, rfl⟩ := hjets j hj
    refine ⟨?_, fun j' hj' hp => TangleB.eq_of_proj_eq_of_depth_eq hp ?_⟩
    · have ht : t ≠ 1 / 2 := by
        rintro rfl
        rw [hbox] at hz
        exact hz rfl
      rw [deriv_toBox_arc]
      refine mul_ne_zero (outward_ne_zero d)
        (neg_ne_zero.2 (mul_ne_zero (outward_ne_zero top) ?_))
      rcases lt_or_gt_of_ne ht with h | h
      · exact (deriv_arcHeight_pos h).ne'
      · exact (deriv_arcHeight_neg h).ne
    · have h := inCentrePlane_centreArc top d X A B hfar hnear
      exact (h.jets_snd_fst h0 hA hB hann hj').trans (h.jets_snd_fst h0 hA hB hann hj).symm

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C]

open TangleB.RibbonCat in
/-- **The value of the arc over the centre** is the value of the cup, respectively of the cap,
of its colour. -/
theorem presentedVal_centreArc {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) (hA : A.IsCentred)
    (hB : B.IsCentred) :
    (centreArc top d X A B hfar hnear).presentedVal hθ hA hB =
      A.evalObjIso.hom ≫ (genClass (if top then Gen.cup (S := sig) d
        else Gen.cap (S := sig) d)).cval hθ A.colWord B.colWord ≫ B.evalObjIso.inv := by
  have hann : ∀ r, (centreArc top d X A B hfar hnear).graph.annular r = false := fun _ => rfl
  have h0 : (centreArc top d X A B hfar hnear).graph.coupons = 0 := rfl
  rw [presentedVal_eq_val hθ hA hB hann, val_eq_freeVal hθ h0 hA hB]
  exact (inCentrePlane_centreArc top d X A B hfar hnear).freeVal_eq_cval_genClass hθ h0 hA hB hann
    (isMorseWord_arcsDiagram top d X A B hfar hnear h0 hA hB)

end Diagram

end RibbonGraphB

namespace RibbonDiagramB

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V] {θ : 𝟭 V ≅ 𝟭 V}

/-- **The drawing of a cup has the coevaluation as value.** -/
theorem hasValue_cup (hθ : TensorCat.IsRibbon θ) (X : V) :
    HasValue θ (fun hA hB D => D.presentedVal hθ hA hB) (RibbonDiagramB.cup X) := by
  intro E hE
  have hnear : (if true then boundary ((FreeMonoidalCategory.of (X, true)).tensor
      (FreeMonoidalCategory.of (X, false))) else boundary FreeMonoidalCategory.unit).pts =
      ⋃ _ : Fin 1,
        {(((1 / 2 : ℝ), (1 / 2 : ℝ) / 2), ((1 : ℝ), (0 : ℝ) / 2), X, true == true),
          (((1 / 2 : ℝ), (1 + (1 / 2 : ℝ)) / 2), ((1 : ℝ), (0 : ℝ) / 2), X, !true == true)} := by
    rw [iUnion_const]
    ext z
    simp only [if_true, boundary]
    rw [Boundary.mem_tensor_pts_iff]
    simp [point]
  have hfar : (if true then boundary FreeMonoidalCategory.unit else
      boundary ((FreeMonoidalCategory.of (X, true)).tensor
        (FreeMonoidalCategory.of (X, false)))).pts = ∅ := rfl
  have hfig : (Diagram.centreArc true true X _ _ hfar hnear).figure = E.figure := by
    rw [hE]
    refine (figure_arcsDiagram true le_rfl _ _ _ _ _ _ _ _ _ _ hfar hnear).trans ?_
    simp [figure, Boundary.arcsFigure, point]
  show E.presentedVal hθ _ _ = _
  rw [Diagram.presentedVal_eq_of_figure_eq hθ _ _ hfig.symm,
    Diagram.presentedVal_centreArc true true X _ _ hfar hnear hθ, if_pos rfl]
  rw [evalObjIso_conj_boundary (fun vb vt =>
    (TangleB.RibbonCat.genClass (Gen.cup (S := TangleB.RibbonCat.sig) true)).cval hθ vb vt)]
  refine congrArg (fun m => (rowEval _).hom ≫ m ≫ (rowEval _).inv) ?_
  show (rowListIso FreeMonoidalCategory.unit).hom ≫
    (TangleB.FramedHom.cup true).cval hθ [] [(X, true), (X, false)] ≫ _ = η_ X (Xᘁ : V)
  have e : (TangleB.FramedHom.cup true).cval hθ [] [(X, true), (X, false)] = _ :=
    TangleB.FramedHom.cval_cup hθ true X
  refine (congrArg (fun m => (rowListIso FreeMonoidalCategory.unit).hom ≫ m ≫
    (rowListIso ((FreeMonoidalCategory.of (X, true)).tensor
      (FreeMonoidalCategory.of (X, false)))).inv) e).trans ?_
  have er : rowListIso ((FreeMonoidalCategory.of (X, true)).tensor
      (FreeMonoidalCategory.of (X, false))) = whiskerLeftIso X (ρ_ (Xᘁ : V)).symm := by
    ext
    show ((𝟙 X ⊗ₘ 𝟙 (Xᘁ : V)) ≫ 𝟙 _) ≫ 𝟙 _ ≫
      𝟙 _ ≫ X ◁ ((ρ_ (Xᘁ : V)).inv ≫ (Xᘁ : V) ◁ 𝟙 (𝟙_ V)) = X ◁ (ρ_ (Xᘁ : V)).inv
    simp
  rw [er]
  show (𝟙 (𝟙_ V) ≫ 𝟙 _ ≫ 𝟙 _) ≫ (η_ X (Xᘁ : V) ≫ X ◁ (ρ_ (Xᘁ : V)).inv) ≫
    X ◁ (ρ_ (Xᘁ : V)).hom = _
  simp

/-- **The drawing of a cap has the evaluation as value.** -/
theorem hasValue_cap (hθ : TensorCat.IsRibbon θ) (X : V) :
    HasValue θ (fun hA hB D => D.presentedVal hθ hA hB) (RibbonDiagramB.cap X) := by
  intro E hE
  have hnear : (if false then boundary FreeMonoidalCategory.unit else
      boundary ((FreeMonoidalCategory.of (X, false)).tensor
      (FreeMonoidalCategory.of (X, true)))).pts =
      ⋃ _ : Fin 1,
        {(((1 / 2 : ℝ), (1 / 2 : ℝ) / 2), ((1 : ℝ), (0 : ℝ) / 2), X, true == false),
          (((1 / 2 : ℝ), (1 + (1 / 2 : ℝ)) / 2), ((1 : ℝ), (0 : ℝ) / 2), X, !true == false)} := by
    rw [iUnion_const]
    ext z
    simp only [Bool.false_eq_true, if_false, boundary]
    rw [Boundary.mem_tensor_pts_iff]
    simp [point]
  have hfar : (if false then boundary ((FreeMonoidalCategory.of (X, false)).tensor
        (FreeMonoidalCategory.of (X, true))) else
      boundary FreeMonoidalCategory.unit).pts = ∅ := rfl
  have hfig : (Diagram.centreArc false true X _ _ hfar hnear).figure = E.figure := by
    rw [hE]
    refine (figure_arcsDiagram false le_rfl _ _ _ _ _ _ _ _ _ _ hfar hnear).trans ?_
    simp [figure, Boundary.arcsFigure, point]
  show E.presentedVal hθ _ _ = _
  rw [Diagram.presentedVal_eq_of_figure_eq hθ _ _ hfig.symm,
    Diagram.presentedVal_centreArc false true X _ _ hfar hnear hθ, if_neg Bool.false_ne_true]
  rw [evalObjIso_conj_boundary (fun vb vt =>
    (TangleB.RibbonCat.genClass (Gen.cap (S := TangleB.RibbonCat.sig) true)).cval hθ vb vt)]
  refine congrArg (fun m => (rowEval _).hom ≫ m ≫ (rowEval _).inv) ?_
  show _ ≫ (TangleB.FramedHom.cap true).cval hθ [(X, false), (X, true)] [] ≫
    (rowListIso FreeMonoidalCategory.unit).inv = ε_ X (Xᘁ : V)
  have e : (TangleB.FramedHom.cap true).cval hθ [(X, false), (X, true)] [] = _ :=
    TangleB.FramedHom.cval_cap hθ true X
  refine (congrArg (fun m => (rowListIso ((FreeMonoidalCategory.of (X, false)).tensor
    (FreeMonoidalCategory.of (X, true)))).hom ≫ m ≫
      (rowListIso FreeMonoidalCategory.unit).inv) e).trans ?_
  have er : rowListIso ((FreeMonoidalCategory.of (X, false)).tensor
      (FreeMonoidalCategory.of (X, true))) = whiskerLeftIso (Xᘁ : V) (ρ_ X).symm := by
    ext
    show ((𝟙 (Xᘁ : V) ⊗ₘ 𝟙 X) ≫ 𝟙 _) ≫ 𝟙 _ ≫
      𝟙 _ ≫ (Xᘁ : V) ◁ ((ρ_ X).inv ≫ X ◁ 𝟙 (𝟙_ V)) = (Xᘁ : V) ◁ (ρ_ X).inv
    simp
  rw [er]
  show (Xᘁ : V) ◁ (ρ_ X).inv ≫ ((Xᘁ : V) ◁ (ρ_ X).hom ≫ ε_ X (Xᘁ : V)) ≫
    ((𝟙 (𝟙_ V) ≫ 𝟙 _) ≫ 𝟙 _) = _
  simp

end RibbonDiagramB

end
