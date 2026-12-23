import Canon.Bridge.Proofs.HigherCat.Morita.PredicateSpace
import Canon.Lemmas.InfinityCat.CoherentQuasicategory
import Canon.Lemmas.InfinityCat.Multilinear.Basic
import Canon.Lemmas.InfinityCat.NerveInnerFibration

/-!
# Mapping objects of families of presentable quasicategories

Over a map of pointed finite sets, the mapping object between two families of presentable
quasicategories is the product of the cores of the quasicategories of multilinear maps.  It is a
Kan complex, so the operad of presentable quasicategories is a quasicategory, inner fibred over
the nerve of pointed finite sets.

See more: Lurie, *Higher algebra*, Notation 4.8.1.2.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed SimplicialCategory
  Simplicial Opposite SSet
open CobordismGeneral.Localisation

noncomputable section

namespace SatakeTheory.RankOne.InfinityCat

open _root_.InfinityCat

/-- A product of Kan complexes is a Kan complex. -/
theorem kanComplex_piSSet {ι : Type} (X : ι → SSet.{u}) [∀ i, KanComplex (X i)] :
    KanComplex (piSSet X) := by
  refine KanComplex.iff.2 fun n i f hf => ?_
  choose σ hσ using fun q => KanComplex.hornFilling (hf.desc ≫ piSSetProj q)
  refine ⟨piSSetLift σ, fun j hj => piSSet_hom_ext fun q => ?_⟩
  rw [Category.assoc, piSSetLift_proj, ← horn.ι_ι i j hj, Category.assoc, ← hσ,
    ← Category.assoc, hf.ι_desc]

end SatakeTheory.RankOne.InfinityCat
