import Canon.DerivedGeometry.ClassicalDeRham
import Canon.LanglandsStatement.Hecke.Stack
import Canon.LanglandsStatement.RanPrestack

/-!
# The de Rham prestack of the tuples of points of a curve

The tuples of points of a curve over algebras form a prestack in groupoids.  Its de Rham prestack is
the one whose points over an animated algebra are the tuples over its reduced algebra.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.1.

## Main definitions and results

* `SatakeTheory.stackTuples`, `SatakeTheory.isIso_stackTuples`: the isomorphism.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement

noncomputable section

namespace SatakeTheory

variable {k : Type u} [CommRing k]

/-- The elements of a functor of sets in a larger universe. -/
def liftedElements (F : CommAlgCat.{u} k ⥤ Type u) :
    F.Elements ⥤ (F ⋙ uliftFunctor.{u + 1}).Elements where
  obj x := ⟨x.1, ⟨x.2⟩⟩
  map f := ⟨f.1, congrArg ULift.up f.2⟩

/-- Nothing changes but the universe. -/
theorem isIso_nerveMap_liftedElements (F : CommAlgCat.{u} k ⥤ Type u) :
    IsIso (nerveMap (liftedElements F)) :=
  let G : (F ⋙ uliftFunctor.{u + 1}).Elements ⥤ F.Elements :=
    { obj := fun x => ⟨x.1, x.2.down⟩
      map := fun f => ⟨f.1, congrArg ULift.down f.2⟩ }
  ⟨nerveMap G, rfl, rfl⟩

variable (X : Over (Spec (CommRingCat.of k))) (ι : Type u)

/-- **The de Rham prestack of the tuples of points**: the tuples over reduced algebras. -/
def stackTuples : ClassicalPrestack.deRham (k := k) (pointsStack X ι) ⟶ tuplesDeRham X ι :=
  ObjectProperty.homMk (Over.homMk (pullback.lift (pointsStack X ι).deRham.proj
    ((fibreProduct (pointsStack X ι).pointsProjection (animatedAlgebras.reducedPiZero k)).ι ≫
      fst _ _ ≫ nerveMap (liftedElements _))
    (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.2.symm)))
    (pullback.lift_fst _ _ _))

/-- The tuples are the same. -/
theorem stackTuples_chains :
    Prestack.Hom.points (stackTuples X ι) ≫ pullback.snd _ _ =
      (fibreProduct (pointsStack X ι).pointsProjection (animatedAlgebras.reducedPiZero k)).ι ≫
        fst _ _ ≫ nerveMap (liftedElements _) :=
  pullback.lift_snd _ _ _

/-- It is an isomorphism. -/
theorem isIso_stackTuples : IsIso (stackTuples X ι) := by
  let F := specOver ⋙ ClassicalLanglands.markedPoints X ι
  have := isIso_nerveMap_liftedElements F
  have h := ((isPullback_fibreProduct (pointsStack X ι).pointsProjection
    (animatedAlgebras.reducedPiZero k)).paste_horiz (IsPullback.of_horiz_isIso
      (fst := nerveMap (liftedElements F)) (snd := (pointsStack X ι).pointsProjection)
      (f := nerveMap (CategoryOfElements.π _)) (g := 𝟙 _) ⟨rfl⟩)).flip
  rw [Category.comp_id] at h
  have hp : IsIso (Prestack.Hom.points (stackTuples X ι)) := by
    have : Prestack.Hom.points (stackTuples X ι) = h.isoPullback.hom :=
      pullback.hom_ext ((pullback.lift_fst _ _ _).trans h.isoPullback_hom_fst.symm)
        ((pullback.lift_snd _ _ _).trans h.isoPullback_hom_snd.symm)
    rw [this]
    exact h.isoPullback.isIso_hom
  have : IsIso ((Over.forget _).map (stackTuples X ι).hom) := hp
  have : IsIso (stackTuples X ι).hom := isIso_of_reflects_iso _ (Over.forget _)
  have : IsIso ((ObjectProperty.ι _).map (stackTuples X ι)) :=
    inferInstanceAs (IsIso (stackTuples X ι).hom)
  exact isIso_of_reflects_iso _ (ObjectProperty.ι _)

end SatakeTheory

end
