import Canon.Lemmas.InfinityCat.MappingFibrationPaths
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.DiscreteRigidified.Evaluation

/-!
# Evaluation of paths of families

Evaluation at a section is natural in the target, and it turns a path of families into the path
of their values: it commutes with the identification of families of paths with paths of families.

## Main results

* `InfinityCat.mappingFibration.postcomp_comp_evalSection`
* `InfinityCat.mappingFibration.ofPaths_evalSection_homotopy`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet.ArrowRetraction

noncomputable section

namespace SatakeTheory.RankOne.InfinityCat.mappingFibration

open _root_.InfinityCat _root_.InfinityCat.mappingFibration

variable {S : SSet.{u}} {N W W' T X U V : Over S} (σ : Over.mk (𝟙 S) ⟶ N)

/-- A family is evaluated by restriction to the triples at the section. -/
theorem comp_evalSection_eq_sectionTriple (c : T ⟶ mappingFibration N W) :
    (c ≫ evalSection σ W).left = sectionTriple T σ ≫ adjunctMap c := by
  rw [comp_evalSection_left, ← constTriple_adjunctMap]
  exact (Category.assoc _ _ _).symm

/-- **Evaluation is natural in the target.** -/
theorem postcomp_comp_evalSection (g : W ⟶ W') :
    postcomp N g ≫ evalSection σ W' = evalSection σ W ≫ g := by
  refine Over.OverMorphism.ext ?_
  have h := comp_evalSection_eq_sectionTriple σ (𝟙 (mappingFibration N W) ≫ postcomp N g)
  rw [Category.id_comp] at h
  rw [h, show adjunctMap (postcomp N g) = adjunctMap (𝟙 (mappingFibration N W)) ≫ g.left from
    (congrArg adjunctMap (Category.id_comp _)).symm.trans
      (congrArg CommaMorphism.left (adjunct_postcomp (𝟙 _) g)), ← Category.assoc,
    ← comp_evalSection_eq_sectionTriple, Category.id_comp, ← Over.comp_left]

variable (N) (f : X ⟶ V) (g : U ⟶ V)

/-- The first end of the evaluation of a path of families. -/
theorem ofPaths_evalSection_fst :
    (ofPaths N f g ≫ evalSection σ _) ≫ pathFibreProduct.fst f g =
      pathFibreProduct.fst (postcomp N f) (postcomp N g) ≫ evalSection σ X := by
  rw [Category.assoc, ← postcomp_comp_evalSection, ← Category.assoc, ofPaths_fst]

/-- The second end of the evaluation of a path of families. -/
theorem ofPaths_evalSection_snd :
    (ofPaths N f g ≫ evalSection σ _) ≫ pathFibreProduct.snd f g =
      pathFibreProduct.snd (postcomp N f) (postcomp N g) ≫ evalSection σ U := by
  rw [Category.assoc, ← postcomp_comp_evalSection, ← Category.assoc, ofPaths_snd]

/-- **The evaluation of a path of families is the path of the values.** -/
theorem ofPaths_evalSection_homotopy :
    ((ofPaths N f g ≫ evalSection σ _).left ▷ Δ[1]) ≫ pathFibreProduct.homotopy f g =
      pathFibreProduct.homotopy (postcomp N f) (postcomp N g) ≫ (evalSection σ V).left := by
  rw [comp_evalSection_eq_sectionTriple, ofPaths, adjunctMap_ofAdjunct, comp_whiskerRight,
    Category.assoc, ofPathsAdjunct]
  refine (congrArg (_ ≫ ·) (pathFibreProduct.ofPath_homotopy _ _ _ _ _ _)).trans ?_
  rw [cylinderAdjunct, ← Category.assoc, sectionTriple_cylinder,
    ← comp_evalSection_eq_sectionTriple]
  rfl

end SatakeTheory.RankOne.InfinityCat.mappingFibration

end
