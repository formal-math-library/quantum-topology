import Canon.DerivedGeometry.PointPrestack
import Canon.Lemmas.SatakeTheory.DisjointAction.LocusIso
import Canon.Lemmas.SatakeTheory.Existence.Middle.ConstantPower
import Canon.Lemmas.SatakeTheory.Existence.MiddleSpace
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Space

/-!
# Trivial bundles over the tuples

A point of `W` gives, over every tuple of moving points, the point of the spectral space whose
values at all classes of labels are this point.  For `W = pt/G` these are the trivial bundles.  A
section of a space over the tuples gives one of the middle space over the local Hecke spaces, along
which sheaves are pulled back.

## Main definitions

* `SatakeTheory.spectralSpace.ofPoint`: the point of `W` at all classes of labels.
* `SatakeTheory.middleSpace.ofSection`, `SatakeTheory.middleSheaves.toChains`: the section of the middle
  space and pullback along it.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k]

/-- The points of the spectral spaces with one point of `W` at all classes of labels. -/
def spectralSpace.ofPoint (X : Over (Spec (CommRingCat.of k))) {W : Prestack k}
    (π : Prestack.point k ⟶ W) : (operationTuples X).left ⟶ (spectralSpace X W).left :=
  variablePower.constant _ _ (Prestack.Hom.points π) (Over.w π.hom)

/-- They are a section over the tuples. -/
theorem spectralSpace.ofPoint_hom (X : Over (Spec (CommRingCat.of k))) {W : Prestack k}
    (π : Prestack.point k ⟶ W) : spectralSpace.ofPoint X π ≫ (spectralSpace X W).hom = 𝟙 _ :=
  rfl

variable (k) (H : Type u) [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {V : Over (operationTuples X).left}
  {s : (operationTuples X).left ⟶ V.left} (hs : s ≫ V.hom = 𝟙 _)

/-- The chains of modifications with the point of `V` over their tuple that a section gives. -/
def middleSpace.ofSection : (automorphicPoints k H X).left ⟶ middleSpace k H V :=
  pullback.lift (automorphicPoints.toTuples k H X ≫ s) (𝟙 _)
    (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp])

/-- They are a section over the chains. -/
@[reassoc]
theorem middleSpace.ofSection_toChains :
    middleSpace.ofSection k H hs ≫ middleSpace.toChains k H V = 𝟙 _ :=
  pullback.lift_snd _ _ _

variable [CharZero k]

/-- Pullback of sheaves along the section of the middle space. -/
def middleSheaves.toChains : middleSheaves k H V ⟶ localHeckeSheaves k H X :=
  sheafFamily.pullback (middleSpace.ofSection k H hs)
    (middleSpace.ofSection_toChains_assoc k H hs _)
    (middleSpace.ofSection_toChains_assoc k H hs _)

/-- It lies over the operators. -/
theorem middleSheaves.toChains_proj :
    middleSheaves.toChains k H hs ≫ sheafFamily.proj _ _ = middleSheaves.proj k H V :=
  sheafFamily.pullback_proj _ _ _

/-- **Pullback to the middle space and along the section is the identity.** -/
theorem middleSheaves.fromChains_toChains :
    middleSheaves.fromChains k H V ≫ middleSheaves.toChains k H hs = 𝟙 _ := by
  refine DisjointAction.pullback_pullback _ _ (pullback.lift_snd _ _ _) _ (pullback.lift_snd _ _ _)
    (pullback.hom_ext ?_ ?_)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((pullback.lift_fst_assoc _ _ _ _).trans ?_))
    rw [Category.assoc, middleSpace.ofSection_toChains, Category.comp_id, Category.id_comp]
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((pullback.lift_snd _ _ _).trans (Category.id_comp _).symm))

end SatakeTheory

end
