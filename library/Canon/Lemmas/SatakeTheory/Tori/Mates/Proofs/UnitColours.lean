import Canon.Lemmas.InfinityCat.CorrespondenceSimplex
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Proofs.TrivialColour
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.GivenColours
import Canon.Lemmas.SatakeTheory.Tori.Mates.UnitWords

/-!
# The word of the structure sheaf

The structure sheaf of the spread prestack, as a colour beside a module with the same labels, is the
value of the section of trivial representations.  So its word is its own square, in an associative
way.

See more: Lurie, *Higher algebra*, Section 4.2.1.

## Main results

* `SatakeTheory.structureSheaf_colour`: the structure sheaf as a colour.
* `SatakeTheory.exists_act_structureSheaf_iso`: its word is its own square.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits DerivedGeometry
  DerivedGeometry.Prestack InfinityCat LanglandsStatement SSet LanglandsSpectral SegalAction
open LanglandsTheory (unitRepresentations unitRepresentations_proj unitRepresentations_wholeVertex
  isCoCartesianEdge_unitRepresentations)
open LanglandsTheory.RanTuples (Labels wholeObj)
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace SatakeTheory

open LabelledOperator

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {n : ℕ}

/-- The structure sheaf gives the value of the section of trivial representations. -/
theorem fromSpreadSheaves_structureSheaf :
    ((fromSpreadSheaves X W n).app _ (structureSheaf (spreadPrestack X W (Labels.{u} n)))).1 =
      (unitRepresentations X W).app (op ⦋0⦌) (nerveEquiv.symm (wholeObj.{u} n)) := by
  refine InfinityCat.CorrespondenceSimplex.mk_congr ?_ _ _
  have h (Y : Prestack k) : sectionMap Y (structureSheaf Y) = dgPoints.algebra Y ≫ unitSection k :=
    (InfinityCat.homVertexEquiv _ _).symm_apply_apply _
  have h' : sectionMap _ (structureSheaf (spreadPrestack X W (Labels.{u} n))) =
      dgPointsMap (spreadValues X W n) ≫ sectionMap _ (structureSheaf (prestackPower W (n + 1))) :=
    (h _).trans ((congrArg (· ≫ unitSection k)
      (dgPointsMap_algebra (spreadValues X W n)).symm).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (h _).symm)))
  refine (fromSpreadSheaves_section _).trans (Eq.trans ?_ (unitRepresentations_wholeVertex n).symm)
  rw [markedEvaluation_eq, h', Category.assoc, Category.assoc]

/-- The structure sheaf, as a colour beside a module, is the value of a section. -/
theorem structureSheaf_colour
    {P : (QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (representationFamily.proj X W)
        (nerveMap (relabel ⋙ PlainOperator.colours)))
          (nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ n) n))}
    (hP : P ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X W n ≫ (fibre _ _).ι) :
    (P.app _ (structureSheaf _)).1 = (relabelledSection (unitRepresentations_proj X W)).app (op ⦋0⦌)
      (nerveEquiv.symm (labelled (withModule.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ n) n)) := by
  have hO : withModule.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ n = wholeObj.{u} n :=
    congrArg (FactorisationOperad.mk (FinPtd.of 1)) (funext fun i => by fin_cases i; rfl)
  refine app_ext_of_isPullback (IsPullback.of_hasPullback (representationFamily.proj X W)
    (nerveMap (relabel ⋙ PlainOperator.colours))) ?_ ?_
  · have h₁ := congrArg (fun g : (QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1}) ⟶
      representationFamily X W => g.app _ (structureSheaf _)) hP
    have h₂ : relabelledSection (unitRepresentations_proj X W) ≫ pullback.fst _ _ = _ :=
      pullback.lift_fst _ _ _
    have h₃ := congrArg (fun g : nerve LabelledOperator.{u + 1} ⟶ representationFamily X W =>
      g.app (op ⦋0⦌) (nerveEquiv.symm
        (labelled (withModule.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ n) n))) h₂
    refine h₁.trans (fromSpreadSheaves_structureSheaf.trans (Eq.trans ?_ h₃.symm))
    exact congrArg (fun Y => (unitRepresentations X W).app (op ⦋0⦌) (nerveEquiv.symm Y)) hO.symm
  · have h₂ : relabelledSection (unitRepresentations_proj X W) ≫ pullback.snd _ _ = _ :=
      pullback.lift_snd _ _ _
    exact (app_fibre_vertex (P.app _ (structureSheaf _))).trans
      (congrArg (fun g : nerve LabelledOperator.{u + 1} ⟶ nerve LabelledOperator.{u + 1} =>
        g.app (op ⦋0⦌) (nerveEquiv.symm
          (labelled (withModule.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ n) n))) h₂).symm

/-- **The word of the structure sheaf is its own square**, in an associative way. -/
theorem exists_act_structureSheaf_iso {𝒳 : Type*} [Category* 𝒳]
    {r' : 𝒳 ⥤ ((truncation 2).obj
      (relabelledColours (representationFamily.proj X W))).HomotopyCategory}
    (hten : IsTensored (indexFunctor (pullback.snd (representationFamily.proj X W)
      (nerveMap (relabel ⋙ PlainOperator.colours)))) r' (labelled ⟨FinPtd.of 0, Fin.elim0⟩ n)
        (ForgetsColours n))
    {P : (QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (representationFamily.proj X W)
        (nerveMap (relabel ⋙ PlainOperator.colours)))
          (nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ n) n))}
    (hP : P ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X W n ≫ (fibre _ _).ι)
    (ht : ForgetsColours n (toModuleAlone
      (labelled (withModule.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ n) n))) :
    let E := act hten (((mapHo P ⋙ fibreToFiber _ _) ⋙
      fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ n) ht).obj (hoObj (structureSheaf _)))
    ∃ μ : E ⋙ E ≅ E, ∀ x, E.map (μ.hom.app x) = μ.hom.app (E.obj x) := by
  have hσ := isCoCartesianEdge_unitRepresentations X W
  have e : (mapHo P ⋙ fibreToFiber _ _).obj (hoObj (structureSheaf _)) = Functor.Fiber.mk
      (obj_section_obj (fun f => isStronglyCocartesian_sectionColours
        (isCoCartesianFibration_representationFamily X W) (unitRepresentations_proj X W) hσ f)
          (labelled (withModule.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ n) n)) :=
    Subtype.ext (congrArg (fun v : (relabelledColours (representationFamily.proj X W)) _⦋0⦌ =>
      hoObj v) (structureSheaf_colour hP))
  intro E
  have hE : E = _ := congrArg (fun v => act hten
    ((fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ n) ht).obj v)) e
  rw [hE]
  exact exists_act_sectionColours_iso (isCoCartesianFibration_representationFamily X W)
    (unitRepresentations_proj X W) hσ hten ht

end SatakeTheory

end
