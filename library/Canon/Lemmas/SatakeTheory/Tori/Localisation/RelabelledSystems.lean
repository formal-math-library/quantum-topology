import Canon.Lemmas.SatakeTheory.Tori.Localisation.Evaluation
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Structure

/-!
# The spectral family over modules with new labels

Objects of the spectral family over operators without scalars, where the labels of the module are
replaced by new ones.  Evaluation of colours on local systems takes values in them.

## Main definitions

* `SatakeTheory.relabelledSystems`, `SatakeTheory.toRelabelled`: the objects.
* `SatakeTheory.relabelledEvaluation`: the values of colours on local systems.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits DerivedGeometry InfinityCat LanglandsStatement

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k]

/-- The spectral family over the modules with new labels of operators without scalars. -/
abbrev relabelledSystems (X : Over (Spec (CommRingCat.of k))) (W : Prestack k) : SSet.{u + 1} :=
  relabelled (pullback.snd (spectralFamily.proj X W) (nerveMap PlainOperator.toHecke.{u + 1}))

section Objects

variable {X : Over (Spec (CommRingCat.of k))} {W : Prestack k} {K : SSet.{u + 1}}
  (F : K ⟶ nerve LabelledOperator.{u + 1})
  (h : K ⟶ spectralFamily X W) (w : h ≫ spectralFamily.proj X W =
    F ≫ nerveMap (LabelledOperator.relabel ⋙ PlainOperator.toHecke))

/-- Maps to the modules with new labels agree if their labels and their objects do. -/
theorem relabelledSystems_hom_ext {a b : K ⟶ relabelledSystems X W}
    (h₁ : a ≫ pullback.snd _ _ = b ≫ pullback.snd _ _)
    (h₂ : a ≫ pullback.fst _ _ ≫ pullback.fst _ _ = b ≫ pullback.fst _ _ ≫ pullback.fst _ _) :
    a = b := by
  refine pullback.hom_ext (pullback.hom_ext ?_ ?_) h₁
  · rw [Category.assoc, h₂, Category.assoc]
  · rw [Category.assoc, pullback.condition, reassoc_of% h₁, ← pullback.condition, Category.assoc]

/-- Objects of the spectral family over modules with new labels. -/
def toRelabelled : K ⟶ relabelledSystems X W :=
  pullback.lift (pullback.lift h (F ≫ nerveMap LabelledOperator.relabel) w) F
    (pullback.lift_snd _ _ _)

/-- Their labels. -/
theorem toRelabelled_snd : toRelabelled F h w ≫ pullback.snd _ _ = F :=
  pullback.lift_snd _ _ _

/-- They are the given objects. -/
theorem toRelabelled_fst : toRelabelled F h w ≫ pullback.fst _ _ ≫ pullback.fst _ _ = h :=
  (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_fst _ _ _)

end Objects

variable {X : Over (Spec (CommRingCat.of k))} (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
  (W : Prestack k)

/-- **The values of colours on local systems**, over the modules with new labels. -/
def relabelledEvaluation :
    pullback (nerveMap LabelledOperator.coloursLast.{u + 1}) (representationFamily.proj X W) ⟶
      relabelledSystems X W :=
  toRelabelled (pullback.fst _ _) (evaluation x₀ W) (evaluation_proj x₀ W)

/-- The labels stay. -/
theorem relabelledEvaluation_snd :
    relabelledEvaluation x₀ W ≫ pullback.snd _ _ = pullback.fst _ _ :=
  toRelabelled_snd _ _ _

/-- The values are those of evaluation. -/
theorem relabelledEvaluation_fst :
    relabelledEvaluation x₀ W ≫ pullback.fst _ _ ≫ pullback.fst _ _ = evaluation x₀ W :=
  toRelabelled_fst _ _ _

end SatakeTheory

end
