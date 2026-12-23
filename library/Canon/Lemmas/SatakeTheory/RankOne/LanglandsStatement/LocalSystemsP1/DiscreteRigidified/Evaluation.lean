import Canon.Lemmas.InfinityCat.Filtered.ColimitComparison
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.ChartExtension
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.Rigidification

/-!
# Evaluation at a section as restriction to a pair

Through currying, evaluation of maps into a mapping object at a section of its source is
restriction along the triples of a point, its constant arrow and the value of the section.  Over
a vertex `a` the fibre of the mapping object is the space of maps out of the pairs of a point
and an arrow out of `a`, and evaluation is restriction to the pair of the value of the section
and the constant arrow, so it is a Kan fibration.

## Main results

* `InfinityCat.mappingFibration.postcomp_evalSection`
* `InfinityCat.mappingFibration.fibrePairs`, with `fibrePairs_precomp_sectionPair`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet.ArrowRetraction HomotopicalAlgebra SSet.modelCategoryQuillen
open InfinityCat.LeftLocalization (sliceEnd)

noncomputable section

namespace SatakeTheory.RankOne.InfinityCat.mappingFibration

open _root_.InfinityCat _root_.InfinityCat.mappingFibration

variable {S : SSet.{u}} {N W : Over S}

/-- The triple of a point, its constant arrow and the value of a section. -/
def sectionTriple (T : Over S) (σ : Over.mk (𝟙 S) ⟶ N) :
    T.left ⟶ arrowTriples T.hom N.hom :=
  pullback.lift (𝟙 _) (T.hom ≫ σ.left) (by
    rw [Category.assoc, Over.w σ, Category.id_comp]
    exact (Category.comp_id _).symm) ≫ constTriple T.hom N.hom

/-- It lies over the point. -/
theorem sectionTriple_hom (T : Over S) (σ : Over.mk (𝟙 S) ⟶ N) :
    sectionTriple T σ ≫ arrowTriples.hom T.hom N.hom = T.hom := by
  rw [sectionTriple, Category.assoc, constTriple_hom, pullback.lift_snd_assoc, Category.assoc,
    Over.w σ]
  exact Category.comp_id _

/-- The triples of a cylinder at a section are the cylinder of those triples. -/
theorem sectionTriple_cylinder (T : Over S) (σ : Over.mk (𝟙 S) ⟶ N) (A : SSet.{u}) :
    (sectionTriple T σ ▷ A) ≫ cylinderTriple T.hom N.hom A =
      sectionTriple (cylinderOver T A) σ := by
  rw [sectionTriple, sectionTriple, comp_whiskerRight, Category.assoc, constTriple_cylinderTriple,
    ← Category.assoc]
  congr 1
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, cylinderPair, pullback.lift_fst, comp_lift,
      whiskerRight_fst_assoc, pullback.lift_fst, whiskerRight_snd, Category.comp_id]
    exact lift_fst_snd.trans (pullback.lift_fst _ _ _).symm
  · rw [Category.assoc, cylinderPair, pullback.lift_snd, whiskerRight_fst_assoc, pullback.lift_snd]
    exact (Category.assoc _ _ _).symm.trans (pullback.lift_snd _ _ _).symm

/-- **Evaluation at a section is restriction along its triples.** -/
theorem postcomp_evalSection (T : Over S) (σ : Over.mk (𝟙 S) ⟶ N) :
    mapOver.postcomp T.hom (evalSection σ W).left (Over.w (evalSection σ W)) =
      curriedMap T N W ≫
        mapOver.precomp (sectionTriple T σ) (sectionTriple_hom T σ) W.hom :=
  SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun h ↦ Subtype.ext <| by
    change (cylinderHom h ≫ evalSection σ W).left =
      (sectionTriple T σ ▷ _) ≫ cylinderAdjunct (cylinderHom h)
    rw [comp_evalSection_left, ← constTriple_adjunctMap, cylinderAdjunct, ← Category.assoc]
    exact (congrArg (· ≫ adjunctMap (cylinderHom h)) (sectionTriple_cylinder T σ _).symm).trans
      (Category.assoc _ _ _)

section Fibre

variable (a : S _⦋0⦌) (σ : Over.mk (𝟙 S) ⟶ N)

/-- The fibre of a mapping object as the maps out of pairs of a point and an arrow out of `a`. -/
def fibrePairs : pullback (mappingFibration N W).hom (SSet.const (X := Δ[0]) a) ⟶
    mapOver (pullback.snd N.hom (sliceEnd a) ≫ sliceEnd a) W.hom :=
  (mapOver.pointIso (mappingFibration N W).hom a).inv ≫
    curriedMap (Over.mk (SSet.const a : (Δ[0] : SSet.{u}) ⟶ S)) N W ≫
      mapOver.precomp (pairsSliceIso a N.hom).hom (pairsSliceIso_hom_hom a N.hom) W.hom

instance isIso_fibrePairs : IsIso (fibrePairs (N := N) (W := W) a) := by
  have : IsIso (mapOver.precomp (pairsSliceIso a N.hom).hom (pairsSliceIso_hom_hom a N.hom)
    W.hom) :=
    ⟨mapOver.precomp (pairsSliceIso a N.hom).inv
      ((Iso.inv_comp_eq _).2 (pairsSliceIso_hom_hom a N.hom).symm) W.hom,
      by rw [precomp_comp]; exact precomp_id W.hom _ _ (pairsSliceIso a N.hom).inv_hom_id,
      by rw [precomp_comp]; exact precomp_id W.hom _ _ (pairsSliceIso a N.hom).hom_inv_id⟩
  unfold fibrePairs
  infer_instance

/-- The pair of the value of a section at `a` and the constant arrow. -/
def sectionPair : (Δ[0] : SSet.{u}) ⟶ pullback N.hom (sliceEnd a) :=
  sectionTriple (Over.mk (SSet.const a : (Δ[0] : SSet.{u}) ⟶ S)) σ ≫ (pairsSliceIso a N.hom).inv

/-- It lies over `a`. -/
theorem sectionPair_hom :
    sectionPair a σ ≫ pullback.snd N.hom (sliceEnd a) ≫ sliceEnd a = SSet.const a := by
  rw [← pairsSliceIso_hom_hom, sectionPair, Category.assoc, Iso.inv_hom_id_assoc]
  exact sectionTriple_hom _ _

/-- **Evaluation on a fibre is restriction to the pair of the value.** -/
theorem fibrePairs_precomp_sectionPair :
    fibrePairs a ≫ mapOver.precomp (sectionPair a σ) (sectionPair_hom a σ) W.hom ≫
        (mapOver.pointIso W.hom a).hom =
      SSet.pullbackFibreMap (evalSection σ W).left (Over.w (evalSection σ W))
        (SSet.const (X := Δ[0]) a) := by
  have e : (mapOver.pointIso (mappingFibration N W).hom a).inv ≫
      mapOver.postcomp (SSet.const a : (Δ[0] : SSet.{u}) ⟶ S) (evalSection σ W).left
        (Over.w (evalSection σ W)) ≫ (mapOver.pointIso W.hom a).hom =
      SSet.pullbackFibreMap (evalSection σ W).left (Over.w (evalSection σ W))
        (SSet.const (X := Δ[0]) a) := by
    rw [mapOver.pointIso_hom_naturality, Iso.inv_hom_id_assoc]
  rw [← e, fibrePairs, Category.assoc, Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  refine Eq.trans ?_ (congrArg (fun m ↦ m ≫ (mapOver.pointIso W.hom a).hom)
    (postcomp_evalSection (Over.mk (SSet.const a : (Δ[0] : SSet.{u}) ⟶ S)) σ)).symm
  rw [Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  rw [← Category.assoc, precomp_comp]
  congr 1
  congr 1
  rw [sectionPair, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Evaluation at a section is a Kan fibration on the fibres. -/
theorem fibration_pullbackFibreMap_evalSection (hW : SSet.leftFibrations W.hom) :
    Fibration (SSet.pullbackFibreMap (evalSection σ W).left (Over.w (evalSection σ W))
      (SSet.const (X := Δ[0]) a)) := by
  have : Mono (sectionPair a σ) := SSet.stdSimplex.isTerminalObj₀.mono_from _
  have := hW.fibration_precomp (sectionPair a σ) (sectionPair_hom a σ)
  rw [← fibrePairs_precomp_sectionPair]
  infer_instance

end Fibre

end SatakeTheory.RankOne.InfinityCat.mappingFibration

end
