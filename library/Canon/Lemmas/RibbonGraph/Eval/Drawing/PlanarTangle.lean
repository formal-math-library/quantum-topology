/-
The tangles of a ribbon diagram whose ribbons lie in the plane of the centres.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.FreeValue
import Canon.Lemmas.RibbonGraph.EvalLaws.Monotone
import Canon.Lemmas.RibbonGraph.TangleBridge.Stack
import Canon.Lemmas.Tangle.MorseWordStandard
import Canon.Lemmas.Tangle.Ribbon.WordClassBlackboard

/-!
# Diagrams in the plane of the centres

Let a ribbon diagram without coupons and without annular ribbons between centred boundaries have
its ribbons in the plane `x = 1 / 2`, framed towards the viewer
(`RibbonGraphB.Diagram.InCentrePlane`). Its ribbons neither cross nor touch in the plane of
projection of tangles, so a level is regular as soon as no ribbon is horizontal there, and the
framing of its tangle is joined to the blackboard framing by nowhere tangent fields. Hence its
class is the class of every word of slabs that its tangle reads as.

* `RibbonGraphB.Diagram.InCentrePlane.exists_isLevelWord`: the regular levels.
* `RibbonGraphB.Diagram.InCentrePlane.exists_tangleClass_eq_wordClass`: the class of the tangles.
* `RibbonGraphB.Diagram.InCentrePlane.freeVal_eq_cval_genClass`: the value of a diagram that
  reads as one generator.
-/

open CategoryTheory MonoidalCategory Set Autonomous Autonomous.WordCat
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

namespace Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- The ribbons of the diagram lie in the plane `x = 1 / 2`, and their framing vectors point to
the side of the viewer. -/
def InCentrePlane (D : Diagram A B) : Prop :=
  ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).1 = 1 / 2 ∧ 0 < (D.framing r s).1

namespace InCentrePlane

variable {D : Diagram A B}

/-- A run ribbon of a diagram in the centre plane lies in the plane of projection of tangles. -/
theorem course_snd_fst (hD : D.InCentrePlane) (r : Fin D.graph.ribbons) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (D.course r t).2.1 = 0 := by
  show 1 / 2 - (D.strand r (dirParam (!D.graph.dir r) t)).1 = 0
  rw [(hD r _ (dirParam_mem_Icc ht)).1, sub_self]

/-- The velocity of a run ribbon of a diagram in the centre plane is parallel to the plane of
projection of tangles. -/
theorem deriv_course_snd_fst (hD : D.InCentrePlane) (r : Fin D.graph.ribbons) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (deriv (D.course r) t).2.1 = 0 := by
  have hd : DifferentiableAt ℝ (D.course r) t :=
    (D.contDiff_course r).differentiable (by simp) t
  have h1 : HasDerivWithinAt (fun t => (D.course r t).2.1) (deriv (D.course r) t).2.1
      (Icc 0 1) t :=
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
      |>.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).hasDerivWithinAt
  have h2 : HasDerivWithinAt (fun t => (D.course r t).2.1) 0 (Icc 0 1) t :=
    (hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (0 : ℝ)).congr
      (fun x hx => hD.course_snd_fst r hx) (hD.course_snd_fst r ht)
  exact (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _ h1 h2

/-- A run ribbon of a diagram in the centre plane has a nonzero velocity in the plane of
projection of tangles. -/
theorem deriv_course_ne_zero' (hD : D.InCentrePlane) (r : Fin D.graph.ribbons) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (deriv (D.course r) t).1 ≠ 0 ∨ (deriv (D.course r) t).2.2 ≠ 0 := by
  by_contra h
  push Not at h
  exact D.deriv_course_ne_zero r ht
    (Prod.ext h.1 (Prod.ext (hD.deriv_course_snd_fst r ht) h.2))

/-- The rotated framing vectors of a diagram in the centre plane point to the side of the
blackboard vector. -/
theorem courseFrame_snd_fst (hD : D.InCentrePlane) (r : Fin D.graph.ribbons) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (D.courseFrame r t).2.1 < 0 := by
  show -(D.framing r (dirParam (!D.graph.dir r) t)).1 < 0
  exact neg_lt_zero.2 (hD r _ (dirParam_mem_Icc ht)).2

variable (h0 : D.graph.coupons = 0) (hA : A.IsCentred) (hB : B.IsCentred)
  (hann : ∀ r, D.graph.annular r = false)

include hann in
/-- The tangle of a diagram without annular ribbons has no closed curve. -/
theorem isEmpty_circles : IsEmpty (Fin D.graph.numCircles) :=
  ⟨fun j => by
    have := (D.graph.circleEquiv j).2
    rw [hann] at this
    exact Bool.false_ne_true this⟩

include hann in
/-- The points of the tangle of a diagram in the centre plane lie in the plane of projection. -/
theorem jets_snd_fst (hD : D.InCentrePlane) {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hj : j ∈ (D.tangle h0 hA hB).toTangleB.jets) : j.1.2.1 = 0 := by
  rcases hj with ⟨i, t, ht, rfl⟩ | ⟨k, -⟩
  · exact hD.course_snd_fst _ ht
  · exact (isEmpty_circles hann).elim k

include hann in
/-- **The regular levels.** A level at which no ribbon of a diagram in the centre plane is
horizontal is a regular level of its tangle. -/
theorem exists_isLevelWord (hD : D.InCentrePlane) {z : ℝ}
    (hz : ∀ j ∈ (D.tangle h0 hA hB).toTangleB.jets, j.1.2.2 = z → j.2.2.2 ≠ 0) :
    ∃ l, (D.tangle h0 hA hB).toTangleB.IsLevelWord 0 (D.tangle h0 hA hB).width z l :=
  TangleB.exists_isLevelWord_of_alone _ fun j hj hjz => ⟨hz j hj hjz, fun _ hj' hp =>
    TangleB.eq_of_proj_eq_of_depth_eq hp
      ((hD.jets_snd_fst h0 hA hB hann hj').trans (hD.jets_snd_fst h0 hA hB hann hj).symm)⟩

include hann in
/-- A tangle of a diagram in the centre plane is fixed-end isotopic to the same tangle with the
blackboard framing. -/
theorem exists_isBlackboard (hD : D.InCentrePlane) :
    ∃ T : FramedTangleB D.graph.numArcs D.graph.numCircles,
      T.toTangleB = (D.tangle h0 hA hB).toTangleB ∧
        (D.tangle h0 hA hB).FixedEndIsotopic T ∧ T.IsBlackboard := by
  have hc := isEmpty_circles hann (D := D)
  obtain ⟨S, hS⟩ : ∃ S : FramedTangleB D.graph.numArcs D.graph.numCircles,
    S = D.tangle h0 hA hB := ⟨_, rfl⟩
  have harc : ∀ i, S.arc i = D.course (D.graph.arcEquiv i).1 := fun i => by rw [hS]; rfl
  have hfr : ∀ i t, S.arcFrame i t = D.courseFrame (D.graph.arcEquiv i).1 t :=
    fun i t => by rw [hS]; rfl
  refine ⟨FramedTangleB.blackboard S.toTangleB
    (fun i t ht => by rw [harc]; exact hD.deriv_course_ne_zero' _ ht)
    (fun j => hc.elim j), ?_, ?_, ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩⟩
  · rw [← hS]
    rfl
  · rw [← hS]
    refine FramedTangleB.fixedEndIsotopic_of_segment rfl (fun i t ht s hs r e => ?_)
      (fun j => hc.elim j)
    have e1 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e
    simp only [FramedTangleB.blackboard_arcFrame, Prod.snd_add, Prod.fst_add, Prod.smul_snd,
      Prod.smul_fst, Prod.snd_sub, Prod.fst_sub, smul_eq_mul] at e1
    rw [harc, hD.deriv_course_snd_fst _ ht, hfr, mul_zero] at e1
    have h1 := hD.courseFrame_snd_fst (D.graph.arcEquiv i).1 ht
    have h2 : (1 - s) * (D.courseFrame (D.graph.arcEquiv i).1 t).2.1 = s := by linarith
    have h3 : (1 - s) * (D.courseFrame (D.graph.arcEquiv i).1 t).2.1 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hs.2) h1.le
    have h4 : s = 0 := le_antisymm (h2 ▸ h3) hs.1
    rw [h4, sub_zero, one_mul] at h2
    exact h1.ne h2

include hann in
/-- **The class of a diagram in the centre plane.** If the tangle of the diagram reads as a word
of slabs, the class of its tangles is the class of the word. -/
theorem exists_tangleClass_eq_wordClass (hD : D.InCentrePlane)
    {W : List (Slab TangleB.RibbonCat.sig)}
    (hW : (D.tangle h0 hA hB).toTangleB.IsMorseWord W) :
    ∃ hp : IsPath A.signs W B.signs,
      D.tangleClass h0 hA hB = TangleB.FramedHom.stacking.wordClass W hp := by
  obtain ⟨T, hT, hiso, hbb⟩ := hD.exists_isBlackboard h0 hA hB hann
  have hends : T.HasEnds A.signs B.signs := by
    have h := D.hasEnds_tangleVia h0 hA hB D.graph.arcEquiv D.graph.circleEquiv
    exact ⟨(congrArg TangleB.botWord hT).trans h.1, (congrArg TangleB.topWord hT).trans h.2⟩
  have hW' : T.toTangleB.IsMorseWord W := by rwa [hT]
  have hv : T.toTangleB.HasVerticalEnds := by
    rw [hT]
    exact D.hasVerticalEnds_tangleVia h0 hA hB _ _
  have hp : IsPath A.signs W B.signs := by
    have hp0 := hW'.isPath
    rw [show T.toTangleB.botWord = A.signs from hends.1,
      show T.toTangleB.topWord = B.signs from hends.2] at hp0
    exact hp0
  refine ⟨hp, ?_⟩
  have hcl := TangleB.FramedHom.stacking.isClassOf_wordClass_of_botWord_eq W T hbb hv hW' hp
    hends.1
  exact (TangleB.FramedHom.isClassOf_mk (D.tangle h0 hA hB)
    (D.hasEnds_tangleVia h0 hA hB _ _)).eq
      (hcl.of_freeEndIsotopic hiso.symm.isotopic.freeEndIsotopic)

end InCentrePlane

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C]

/-- The value of the class of a word of one generator without vertical strands beside it is the
value of the class of the generator. -/
theorem cval_wordClass_gen {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ)
    (g : Gen TangleB.RibbonCat.sig) {v w : List Bool}
    (hp : IsPath v [(⟨[], g, []⟩ : Slab TangleB.RibbonCat.sig)] w) (vb vt : List (C × Bool)) :
    (TangleB.FramedHom.stacking.wordClass _ hp).cval hθ vb vt =
      (TangleB.RibbonCat.genClass g).cval hθ vb vt := by
  have key : ∀ {v' w' v'' w'' : List Bool} (f : TangleB.FramedHom v' w')
      (f' : TangleB.FramedHom v'' w''), v' = v'' → w' = w'' → HEq f f' →
      f.cval hθ vb vt = f'.cval hθ vb vt := by
    intro v' w' v'' w'' f f' hv hw h
    subst hv hw
    rw [eq_of_heq h]
  obtain ⟨rfl, h2⟩ := hp
  have h3 : (⟨[], g, []⟩ : Slab TangleB.RibbonCat.sig).tgt = w := h2
  subst h3
  refine (congrArg (fun f => TangleB.FramedHom.cval hθ f vb vt)
    (TangleB.FramedHom.stacking.wordClass_singleton _ _)).trans ?_
  show (TangleB.FramedHom.stacking.tensor (TangleB.FramedHom.strands [])
    (TangleB.FramedHom.stacking.tensor (TangleB.RibbonCat.genClass g)
      (TangleB.FramedHom.strands []))).cval hθ vb vt = _
  rw [TangleB.FramedHom.stacking.strands_nil_tensor]
  exact key _ _ (List.append_nil _) (List.append_nil _)
    (TangleB.FramedHom.stacking.tensor_strands_nil _)

/-- **The value of a diagram in the centre plane that reads as one generator** is the value of
the class of the generator. -/
theorem InCentrePlane.freeVal_eq_cval_genClass {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ)
    {D : Diagram A B} (hD : D.InCentrePlane) (h0 : D.graph.coupons = 0) (hA : A.IsCentred)
    (hB : B.IsCentred) (hann : ∀ r, D.graph.annular r = false)
    {g : Gen TangleB.RibbonCat.sig}
    (hW : (D.tangle h0 hA hB).toTangleB.IsMorseWord [⟨[], g, []⟩]) :
    D.freeVal hθ h0 hA hB =
      A.evalObjIso.hom ≫ (TangleB.RibbonCat.genClass g).cval hθ A.colWord B.colWord ≫
        B.evalObjIso.inv := by
  obtain ⟨hp, h⟩ := hD.exists_tangleClass_eq_wordClass h0 hA hB hann hW
  rw [freeVal, h, cval_wordClass_gen hθ g hp]

end Diagram

end RibbonGraphB

end
