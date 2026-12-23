import Canon.Bridge.Proofs.Surgery.Framing
import Canon.Knot.Standard
import Canon.Lemmas.Hennings.Bracket
import Canon.Lemmas.ReshetikhinTuraev.LinkingMatrix
import Canon.Lyubashenko.Proofs.Contraction.KinkValue
import Canon.Lyubashenko.Proofs.Contraction.KirbyInvariance
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryExamples

/-!
# The contraction of the unknots with framing `±1`

A framed link of period one whose link of the sphere is the unknot with framing `1` or `-1` is a
blow-up of the empty link, so its contraction is the value of a circle with one kink, the sign of
which is read off the linking matrix.

## Main results

* `Lyubashenko.Contraction.linkVal_of_isotopicB_unknot`
-/

open CategoryTheory MonoidalCategory Limits
open scoped Manifold
open Canon Canon.SlicedTangle TensorCat

noncomputable section

namespace Lyubashenko.Contraction

universe w v u

/-- The framing `1` of a positive kink, `-1` of a negative one. -/
abbrev kinkFraming (o : Bool) : ℤ := bif o then 1 else -1

/-- Some framed link of period one is the horizontal unit circle with framing `±1`, is a blow-up
of the empty link and gives the unknot with this framing. -/
theorem exists_unitCircle (o : Bool) : ∃ (F : SpatialFramedLink) (e : Fin 1 ≃ Fin F.numComponents),
    Knot.IntFramedLink.ofPeriodOne F e = ⟨Knot.unknot, fun _ => kinkFraming o⟩ ∧
      SurgeryExamples.emptyLink.IsUnitCircleAdded F := by
  obtain ⟨F, e, h⟩ :=
    Knot.IntFramedLink.exists_eq_ofPeriodOne ⟨Knot.unknot, fun _ : Fin 1 => kinkFraming o⟩
  have : Unique (Option (Fin SurgeryExamples.emptyLink.numComponents)) :=
    inferInstanceAs (Unique (Option (Fin 0)))
  let E : Option (Fin SurgeryExamples.emptyLink.numComponents) ≃ Fin F.numComponents :=
    (Equiv.ofUnique _ (Fin 1)).trans e
  have hE : E none = e 0 := congrArg e (Subsingleton.elim _ _)
  refine ⟨F, e, h, E, ?_, ?_, fun k => k.elim0⟩
  · have hc : ∀ t, F.curve (e 0) ((2 * Real.pi)⁻¹ * t) = Knot.unknotCurve t := fun t =>
      congrArg (fun L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 => L.toLink 0 t) h
    rw [hE, horizontalUnitCircle,
      ← SurgeryExamples.range_horizontalCircle]
    refine congrArg Set.range (funext fun t => ?_)
    have := hc (2 * Real.pi * t)
    rw [inv_mul_cancel_left₀ (by positivity)] at this
    rw [this]
    simp [Knot.unknotCurve, HopfPair.horizontalCircle]
  · have hf : F.framingNumber (e 0) = kinkFraming o :=
      congrArg (fun L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 => L.framing 0) h
    rw [hE, hf]
    cases o <;> simp [kinkFraming]

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] [Canon.RibbonCategory C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F}

omit [Linear k C] in
/-- The contraction of the empty link is the identity. -/
theorem linkVal_emptyLink : linkVal j α SurgeryExamples.emptyLink = 𝟙 (𝟙_ C) := by
  rw [linkVal]
  generalize SurgeryExamples.emptyLink.exists_isNumberedDiagram.choose = d
  have hd : d.slices = [] := by
    rcases hs : d.slices with _ | ⟨⟨l, g, r⟩, rest⟩
    · rfl
    · cases g with
      | crossing a b o => exact a.1.elim0
      | cup a => exact a.1.elim0
      | cap a => exact a.1.elim0
      | coupon box => exact nomatch box
  rw [hd]
  exact single_self [] (𝟙 _)

omit [Linear k C] in
/-- The framed links of the unknot with framing `±1` have the value of a circle with one kink. -/
theorem linkVal_of_isotopicB_unknot (hj : IsRightDualCoend F j) (hα : IsReversalFixed j α)
    (o : Bool) {L : SpatialFramedLink} {e : Fin 1 ≃ Fin L.numComponents}
    (h : (⟨Knot.unknot.toSphere, fun _ => kinkFraming o⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1).IsotopicB
      (Knot.IntFramedLink.ofPeriodOne L e).toSphere) :
    linkVal j α L = kinkVal j α o := by
  obtain ⟨F', e', hF', hadd⟩ := exists_unitCircle o
  have hLF : L.IsIsotopicUnoriented F' :=
    ((Knot.IntFramedLink.isIsotopicUnoriented_iff_isotopicB_toSphere e' e).2
      (by rw [hF']; exact h)).symm
  rw [linkVal_congr hj hα hLF]
  obtain ⟨d, hd⟩ := SurgeryExamples.emptyLink.exists_isNumberedDiagram
  obtain ⟨o', B', hB, hrep, hp, hn⟩ := hadd.exists_stackLabelled hd.representsFramed
  have ho : o' = o := by
    have hp' := hB.sigma_eq.1.symm.trans hp
    have h0 : SurgeryExamples.emptyLink.sigmaPos = 0 := by
      rw [← Knot.IntFramedLink.posInertia_linkingMatrix_ofPeriodOne SurgeryExamples.emptyLink
        (Equiv.refl (Fin 0))]
      exact Matrix.posInertia_of_isEmpty _
    rw [h0, ← Knot.IntFramedLink.posInertia_linkingMatrix_ofPeriodOne F' e', hF',
      Hennings.posInertia_linkingMatrix_fin_one] at hp'
    cases o <;> cases o' <;> simp_all [Knot.IntFramedLink.toSphere]
  rw [linkVal_congr hj hα hB, linkVal_eq hj hα
    (hd.isComponentLabelled.stack (isComponentLabelled_kinkCircleDiagram o')) hrep, ← ho]
  have e : evs (d.stackLabelled (kinkCircleDiagram (0 : Fin 1) o')).slices =
      evs d.slices ++ evs (kinkCircleDiagram (0 : Fin 1) o').slices := by
    rw [← evs_colourStrands (Fin.castAdd 1) d.slices,
      ← evs_colourStrands (Fin.natAdd SurgeryExamples.emptyLink.numComponents)
        (kinkCircleDiagram (0 : Fin 1) o').slices, ← evs_append]
    rfl
  rw [e, zv_append hj (valid_evs d.isPath) [] rfl,
    ← linkVal_eq hj hα hd.isComponentLabelled hd.representsFramed, linkVal_emptyLink]
  exact Category.id_comp _

end Lyubashenko.Contraction
