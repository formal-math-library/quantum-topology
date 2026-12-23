/-
Models of gluing data along a cylinder of the Picard 2-group.
-/
import Canon.Lemmas.TensorCat.GradedExtension.Classify.CylinderChart
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.ClassifyBased
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.ClassifyCylinderFrame
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.ClassifyModelMap
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.ModelExists
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.Swap
import Mathlib.CategoryTheory.Opposites

/-!
# Models along a cylinder

Exchanging factors turns data of the Picard 2-group on a category into data of the Brauer–Picard
2-group on the opposite category, and a model of the gluing data of the end `1` of a cylinder
into a chart.  The chart that it gives over the end `0` is made of frames, since the frame of `C`
and comparisons carry frames to frames.  So models of the two ends lie in one extension with
central structure.

* `TensorCat.BimodClass.NerveData.exchange`: the data with exchanged factors.
* `TensorCat.ModuleGluingData.exists_modelIn_of_cylinder`: a model of the end `1` and one of the
  end `0` in one extension.
* `TensorCat.ModuleGluingData.nonempty_modelIn_of_cylinder`: a model of the end `0` in an
  extension with central structure gives one of the end `1`.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory Opposite SemisimpleModuleCat Published5

open FurtherTheory.PicardClosure

open scoped CategoryTheory.Prod

universe w t v' u'

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [BraidedCategory C.carrier] [IsFusion k C.carrier]

/-- Data of the Picard 2-group as data of the Brauer–Picard 2-group on the opposite category,
through the reversed braiding. -/
def BimodClass.NerveData.exchange {J : Type u'} [Category.{v'} J]
    (D : (picardTwoGroup k C).NerveData J) : (brauerPicardClass k C).NerveData Jᵒᵖ where
  obj f := ⟨(D.obj f.unop).1.revBimod,
    @isInvertible_toBimod_of_fusion k _ C (reverseBraiding C.carrier) _ _
      (isInvertible_reverse_iff_of_fusion.2 (D.obj f.unop).2)⟩
  comp p := swapComposite (D.comp (congrArg Quiver.Hom.unop p))
  isComposite _ := trivial
  assoc p q p' q' := swapAssocIso (D.assoc (congrArg Quiver.Hom.unop q)
    (congrArg Quiver.Hom.unop p) (congrArg Quiver.Hom.unop q') (congrArg Quiver.Hom.unop p'))
  pentagon _ _ _ _ _ _ _ _ _ _ a b c d :=
    swap_pentagon _ _ _ _ _ (D.pentagon _ _ _ _ _ _ _ _ _ _) a b c d

variable {G : Type t} [Group G]

/-- The cylinder over the opposite category, to the opposite of the cylinder with the ends
exchanged. -/
private def flipCylinder : (SingleObj G)ᵒᵖ × Fin 2 ⥤ (SingleObj G × Fin 2)ᵒᵖ where
  obj x := op (x.1.unop, x.2.rev)
  map f := ((f.1.unop, homOfLE (Fin.rev_le_rev.2 (leOfHom f.2))) :
    (_, Fin.rev _) ⟶ (_, Fin.rev _)).op
  map_id _ := rfl
  map_comp _ _ := rfl

namespace ModuleGluingData

open GradedExtension

/-- If the module category on the line over the object of a cylinder is equivalent to `C`, a model
of the end `1` in an extension gives a model of the end `0` in it with the same central
structure. -/
theorem exists_modelIn_of_cylinder {D : (picardTwoGroup k C).NerveData (SingleObj G × Fin 2)}
    (hD : (D.obj (𝟙 (SingleObj.star G) ×ₘ homOfLE (Fin.zero_le (1 : Fin 2)))).1.IsEquivalent
      (SemisimpleModuleCat.self C)) {E : GradedExtension C G} {κ : E.CentralStructure}
    (m : (ofNerveData (D.comap (Prod.sectL (SingleObj G) 1))).ModelIn κ) :
    Nonempty ((ofNerveData (D.comap (Prod.sectL (SingleObj G) 0))).ModelIn κ) := by
  have : Simple (𝟙_ C.carrier) := IsFusion.simple_unit k C.carrier
  let D' := D.exchange.comap flipCylinder
  let deg : ∀ {a b : (SingleObj G)ᵒᵖ}, (a ⟶ b) → G := fun f => f.unop
  let K : E.Chart deg (D'.comap (Prod.sectL (SingleObj G)ᵒᵖ 0)) :=
    { map := fun f => m.comp f.unop
      full := fun f => m.comp_full f.unop
      faithful := fun f => m.comp_faithful f.unop
      essImage := fun f => m.comp_essImage f.unop
      cmp := fun p => m.comparison (congrArg Quiver.Hom.unop p)
      assoc_eq := fun p q p' q' => BimodClass.AssocIso.ext' fun u v x =>
        m.assocMap_eq (congrArg Quiver.Hom.unop p) (congrArg Quiver.Hom.unop q)
          (congrArg Quiver.Hom.unop p') (congrArg Quiver.Hom.unop q') u v x }
  obtain ⟨U, u, hU, hF, ⟨e⟩⟩ := κ.exists_isFrame_of_isEquivalent hD
  obtain ⟨K', q, hq⟩ :=
    exists_chart_comparisons_of_cylinder (D := D') (fun _ => U) (fun _ => hU) K
  have hframe : ∀ g : G, κ.IsFrame (M := ((ofNerveData
      (D.comap (Prod.sectL (SingleObj G) 0))).module g))
      (K'.map (a := op (SingleObj.star G)) (b := op (SingleObj.star G)) (Quiver.Hom.op g)) := by
    intro g
    obtain ⟨-, -, ⟨τ⟩, ⟨σ⟩⟩ :=
      hq (a := op (SingleObj.star G)) (b := op (SingleObj.star G)) (Quiver.Hom.op g)
    have hqF := CentralStructure.IsFrame.of_comparison
      (isModuleComposite_swapComposite (D.isComposite _)) (m.isFrame g) τ hF
    exact CentralStructure.IsFrame.of_comparison_right
      (isModuleComposite_swapComposite (D.isComposite _)) hF σ hqF e
  exact ⟨{
    comp := fun g => K'.map (a := op (SingleObj.star G)) (b := op (SingleObj.star G))
      (Quiver.Hom.op g)
    comp_full := fun g => K'.full _
    comp_faithful := fun g => K'.faithful _
    comp_essImage := fun g => K'.essImage _
    isFrame := hframe
    comparison := fun p => K'.cmp (congrArg Quiver.Hom.op p)
    assocMap_eq := fun p q p' q' a b c =>
      congrArg Iso.hom (K'.assocMap_eq (congrArg Quiver.Hom.op p) (congrArg Quiver.Hom.op q)
        (congrArg Quiver.Hom.op p') (congrArg Quiver.Hom.op q') a b c) }⟩

/-- **A model of one end of a cylinder in an extension with central structure gives a model of
the other end**, if the module category on the line over the object is equivalent to `C`. -/
theorem nonempty_modelIn_of_cylinder [Finite G] {E : GradedExtension C G} {κ : E.CentralStructure}
    {D : (picardTwoGroup k C).NerveData (SingleObj G × Fin 2)}
    (hD : (D.obj (𝟙 (SingleObj.star G) ×ₘ homOfLE (Fin.zero_le (1 : Fin 2)))).1.IsEquivalent
      (SemisimpleModuleCat.self C))
    (m : (ofNerveData (D.comap (Prod.sectL (SingleObj G) 0))).ModelIn κ) :
    Nonempty ((ofNerveData (D.comap (Prod.sectL (SingleObj G) 1))).ModelIn κ) := by
  obtain ⟨P⟩ := nonempty_model (inferInstance : IsFusion k C.carrier)
    (ofNerveData (D.comap (Prod.sectL (SingleObj G) 1)))
  obtain ⟨m'⟩ := exists_modelIn_of_cylinder hD P.toModelIn
  obtain ⟨e, he⟩ := m'.exists_carriesCentral m
  exact ModelIn.nonempty_map e he P.toModelIn

end ModuleGluingData

end TensorCat

end
