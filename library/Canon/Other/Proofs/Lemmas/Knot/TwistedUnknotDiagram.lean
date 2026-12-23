import Canon.Other.Proofs.Knot.Tangle.BottomTangleClosure
import Canon.Other.Proofs.Lemmas.Knot.BlackboardWrithe
import Canon.Other.Proofs.Lemmas.Knot.BottomTangleExamples
import Canon.Other.Proofs.Lemmas.Knot.CircleFraming
import Canon.Other.Proofs.Lemmas.Knot.CirclePlusFraming
import Canon.Other.Proofs.Lemmas.Knot.FramedUnoriented
import Canon.Other.Proofs.Lemmas.Knot.FramingClassification
import Canon.Other.Proofs.Lemmas.Knot.SplitCurl

/-!
# Diagrams of the twisted unknot

The curl of writhe `-1`, with its blackboard framing, draws the unknot framed `-1`; so do the
closed diagram with one negative kink and the closure of one arch with one negative curl, while
the plain closure of the arch draws the flat unknot. With the positive curl they draw the
unknot framed `1`.
-/

noncomputable section

open scoped Real

namespace Canon

open CircleFraming SlicedTangle

namespace KnotExample

/-- The negative curl represents the unknot with framing `-1`. -/
theorem curlMirror_representsFramed_twistedUnknot :
    LinkDiagram.curl.mirror.RepresentsFramed twistedUnknot := by
  refine ⟨curlKnot, curlMirror_isProjectionOf_curlKnot, ?_⟩
  refine (SpatialFramedLink.isIsotopic_blackboard_of_framingNumber_eq _ ?_ (fun i => ?_)
    (fun i j => ?_)).symm
  · have h := unlink_isIsotopic_curlBesideUnlink 0
    have e : curlBesideUnlink 0 = curlKnot := by
      simp [curlBesideUnlink, curlKnot]
    rwa [e] at h
  · refine ⟨1 / 4, fun s hs => ?_⟩
    have h := congrArg Prod.snd hs
    simp [Link.shadow, curlKnot, curlCurve] at h
    rw [show 2 * π * (4 : ℝ)⁻¹ = π / 2 by ring, Real.sin_pi_div_two] at h
    refine exists_int_of_cos_sin ?_ ?_ <;>
      rw [show 2 * π * (1 / 4 : ℝ) = π / 2 by ring]
    · rw [Real.cos_pi_div_two]
      have := Real.sin_sq_add_cos_sq (2 * π * s)
      nlinarith
    · rw [Real.sin_pi_div_two, h]
  · rw [framingNumber_twistedUnknot,
      curlMirror_isProjectionOf_curlKnot.framingNumber_blackboard_eq_writhe rfl j]
    decide

/-- The positive curl represents the unknot with framing `1`. -/
theorem curl_representsFramed_plusUnknot :
    LinkDiagram.curl.RepresentsFramed plusUnknot := by
  have hp : LinkDiagram.curl.IsProjectionOf curlKnot.mirror :=
    curlMirror_isProjectionOf_curlKnot.mirror.of_isIso
      ⟨rfl, Equiv.refl _, fun c => by revert c; decide, fun x => by revert x; decide⟩
  refine ⟨curlKnot.mirror, hp, ?_⟩
  refine (SpatialFramedLink.isIsotopic_blackboard_of_framingNumber_eq _ ?_ (fun i => ?_)
    (fun i j => ?_)).symm
  · refine Link.IsIsotopic.trans (L' := (Link.unlink 1).mirror) ⟨Equiv.refl _, .refl,
      fun _ => .id, fun i t => ?_⟩ unlink_one_isIsotopic_curlKnot.mirror
    ext j
    fin_cases j <;> simp [Link.unlink, Link.unitCircleAt, Link.mirror, Link.zReflection,
      AmbientIsotopy.refl, CircleReparam.id, plusUnknot]
    exact Nat.lt_one_iff.1 i.2
  · refine ⟨1 / 4, fun s hs => ?_⟩
    have h := congrArg Prod.snd hs
    simp [Link.shadow, Link.mirror, Link.zReflection, curlKnot, curlCurve] at h
    rw [show 2 * π * (4 : ℝ)⁻¹ = π / 2 by ring, Real.sin_pi_div_two] at h
    refine exists_int_of_cos_sin ?_ ?_ <;>
      rw [show 2 * π * (1 / 4 : ℝ) = π / 2 by ring]
    · rw [Real.cos_pi_div_two]
      have := Real.sin_sq_add_cos_sq (2 * π * s)
      nlinarith
    · rw [Real.sin_pi_div_two, h]
  · rw [framingNumber_plusUnknot, hp.framingNumber_blackboard_eq_writhe rfl j]
    decide

end KnotExample

namespace BottomTangleDiagram

theorem HasZeroLinkingMatrix.exists_isZeroFramed {n : ℕ} {T : BottomTangleDiagram n}
    (h : T.HasZeroLinkingMatrix) :
    ∃ L₀ : SpatialFramedLink, L₀.IsZeroFramed ∧
      (T.framedClosure 0).linkDiagram.toUnorientedDiagram.RepresentsFramed L₀ := by
  obtain ⟨L₀, h0, hrep⟩ := h
  exact ⟨L₀, fun i => (dif_pos rfl).symm.trans (congrFun (congrFun h0 i) i), hrep⟩

end BottomTangleDiagram

namespace BottomTangleExamples

open KnotExample

/-- One arch, as a bottom tangle. -/
def archTangle : BottomTangleDiagram 1 :=
  ⟨⟨[⟨[], .cap ((), false), []⟩], rfl, rfl⟩, by decide, by decide⟩

theorem kink_false_representsFramed :
    (kink false).linkDiagram.toUnorientedDiagram.RepresentsFramed twistedUnknot := by
  refine ⟨LinkDiagram.curl.mirror,
    ⟨by decide +kernel, finCongr (by decide +kernel), fun _ => false, by decide +kernel⟩,
    fun _ => false, ?_⟩
  rw [SpatialFramedLink.reverseComponents_false]
  exact curlMirror_representsFramed_twistedUnknot

theorem anticlockwiseKink_false_representsFramed :
    (anticlockwiseKink false).linkDiagram.toUnorientedDiagram.RepresentsFramed twistedUnknot := by
  refine ⟨LinkDiagram.curl.mirror,
    ⟨by decide +kernel, finCongr (by decide +kernel), fun _ => false, by decide +kernel⟩,
    fun _ => false, ?_⟩
  rw [SpatialFramedLink.reverseComponents_false]
  exact curlMirror_representsFramed_twistedUnknot

theorem framedClosure_neg_representsFramed :
    (archTangle.framedClosure ![-1]).linkDiagram.toUnorientedDiagram.RepresentsFramed
      twistedUnknot := by
  refine ⟨LinkDiagram.curl.mirror, ?_, fun _ => false, ?_⟩
  · exact ⟨by decide +kernel, finCongr (by decide +kernel), fun _ => false, by decide +kernel⟩
  · rw [SpatialFramedLink.reverseComponents_false]
    exact curlMirror_representsFramed_twistedUnknot

/-- A free circle draws the unknot framed `0`. -/
theorem circles_one_representsFramed :
    (LinkDiagram.circles 1).RepresentsFramed flatUnknot := by
  refine ⟨Link.unlink 1, circles_isProjectionOf_unlink 1,
    (SpatialFramedLink.isIsotopic_blackboard_of_framingNumber_eq (F := flatUnknot)
      (L := Link.unlink 1) _ (Link.isIsotopic_refl _) (fun i => ⟨0, fun s hs => ?_⟩)
      (fun i j => ?_)).symm⟩
  · have h₁ := congrArg Prod.fst hs
    have h₂ := congrArg Prod.snd hs
    simp [Link.shadow, Link.unlink, Link.unitCircleAt] at h₁ h₂
    exact exists_int_of_cos_sin (by simpa using h₁.symm) (by simpa using h₂.symm)
  · rw [framingNumber_flatUnknot,
      (circles_isProjectionOf_unlink 1).framingNumber_blackboard_eq_writhe rfl j]
    rfl

theorem framedClosure_zero_representsFramed :
    (archTangle.framedClosure 0).linkDiagram.toUnorientedDiagram.RepresentsFramed flatUnknot := by
  refine ⟨LinkDiagram.circles 1, ⟨by decide +kernel, finCongr (by decide +kernel),
    fun c => c.elim0, fun x => x.1.elim0⟩, fun _ => false, ?_⟩
  rw [SpatialFramedLink.reverseComponents_false]
  exact circles_one_representsFramed

theorem linkingMatrix_flatUnknot : flatUnknot.linkingMatrix = 0 := by
  ext i j
  obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j
  exact (dif_pos rfl).trans (framingNumber_flatUnknot i)

theorem hasZeroLinkingMatrix_arch : archTangle.HasZeroLinkingMatrix :=
  ⟨flatUnknot, linkingMatrix_flatUnknot, framedClosure_zero_representsFramed⟩

theorem isFramedPresentation_arch_neg :
    archTangle.IsFramedPresentation ![-1] twistedUnknot :=
  ⟨fun i => by simp, hasZeroLinkingMatrix_arch, framedClosure_neg_representsFramed⟩

theorem anticlockwiseKink_true_representsFramed :
    (anticlockwiseKink true).linkDiagram.toUnorientedDiagram.RepresentsFramed plusUnknot := by
  refine ⟨LinkDiagram.curl,
    ⟨by decide +kernel, finCongr (by decide +kernel), fun _ => false, by decide +kernel⟩,
    fun _ => false, ?_⟩
  rw [SpatialFramedLink.reverseComponents_false]
  exact curl_representsFramed_plusUnknot

theorem circle_anticlockwise_representsFramed :
    (circle false).linkDiagram.toUnorientedDiagram.RepresentsFramed flatUnknot :=
  framedClosure_zero_representsFramed

theorem framedClosure_pos_representsFramed :
    (archTangle.framedClosure ![1]).linkDiagram.toUnorientedDiagram.RepresentsFramed
      plusUnknot := by
  refine ⟨LinkDiagram.curl, ?_, fun _ => false, ?_⟩
  · exact ⟨by decide +kernel, finCongr (by decide +kernel), fun _ => false, by decide +kernel⟩
  · rw [SpatialFramedLink.reverseComponents_false]
    exact curl_representsFramed_plusUnknot

theorem isFramedPresentation_arch_pos :
    archTangle.IsFramedPresentation ![1] plusUnknot :=
  ⟨fun i => by simp, hasZeroLinkingMatrix_arch, framedClosure_pos_representsFramed⟩

end BottomTangleExamples

end Canon

end
