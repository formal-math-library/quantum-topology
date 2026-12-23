import Canon.Lemmas.SatakeTheory.PowerFamily.Edges
import Canon.Lemmas.SatakeTheory.PowerFamily.Values

/-!
# Families of the functors of sections

A functor from `L` to the sections along a space `K` is a section along `K` of the functors from
`L`, and both are families on `K` and `L`.

## Main results

* `SatakeTheory.whiskerLeft_functorAt_family`, `SatakeTheory.familyAt_eq_of_functorAt`
* `SatakeTheory.functorAt_sectionsPullback`
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat LanglandsSpectral LanglandsTheory

noncomputable section

namespace SatakeTheory

variable {B E K K' L : SSet.{w}} {p : E ⟶ B ⊗ NFin.{w}} {a : K ⟶ B} {a' : K' ⟶ B}
  [Quasicategory (B ⊗ NFin.{w})] (hp : IsCoCartesianFibration p)

/-- The functor of an object, as a family. -/
theorem whiskerLeft_functorAt_family (y : (sectionsOn (powerProj p L) a) _⦋0⦌) :
    K ◁ functorAt hp y ≫ familiesMap p (a ▷ NFin.{w}) =
      lift (snd K L) (fst K L) ≫ relativeDiagrams.diagram (familyAt y) := by
  rw [functorAt, MonoidalCategory.whiskerLeft_comp, Category.assoc, evalSections_family, familyAt,
    relativeDiagrams.diagram_natural]
  rfl

/-- The family of an object is determined by its functor. -/
theorem familyAt_eq_of_functorAt {y : (sectionsOn (powerProj p L) a) _⦋0⦌}
    {ψ : K ⟶ relativeDiagrams p L}
    (hψ : ψ ≫ powerProj p L = lift a (SSet.const (pointedSetAt (powerProj p L) a y)))
    (h : K ◁ functorAt hp y ≫ familiesMap p (a ▷ NFin.{w}) =
      lift (snd K L) (fst K L) ≫ relativeDiagrams.diagram ψ) : familyAt y = ψ := by
  refine relativeDiagrams.hom_ext ?_ ((familyAt_comp y).trans hψ.symm)
  rw [whiskerLeft_functorAt_family] at h
  have e : lift (snd L K) (fst L K) ≫ lift (snd K L) (fst K L) = 𝟙 _ := by
    ext : 1 <;> simp
  simpa only [reassoc_of% e] using congrArg (lift (snd L K) (fst L K) ≫ ·) h

/-- The functor of a pulled back object. -/
theorem functorAt_sectionsPullback (f : K' ⟶ K) (hf : f ≫ a = a')
    (y : (sectionsOn (powerProj p L) a) _⦋0⦌) :
    functorAt hp ((sectionsPullback (powerProj p L) f hf).app _ y) =
      functorAt hp y ≫ sectionsPullback p f hf := by
  rw [functorAt, functorAt, Category.assoc, ← sectionsPullback_evalSections, ← SSet.const_comp,
    lift_whiskerLeft_assoc]

end SatakeTheory

end
