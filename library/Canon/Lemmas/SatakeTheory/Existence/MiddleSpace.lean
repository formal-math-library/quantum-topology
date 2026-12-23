import Canon.LanglandsStatement.SatakeFunctor.BaseColours

/-!
# The local Hecke spaces with a point of a space over the tuples

Let `V` be a space over the tuples of points of the curve.  Over an operation the middle space has a
chain of modifications around a tuple and a point of `V` over this tuple.  Sheaves on it carry the
kernels of functors from the sheaves on `V` to those on the local Hecke spaces.

## Main definitions and results

* `SatakeTheory.middleSpace`: the spaces, with `toChains`, `toSpace`, `toOperation`, `toAlgebras`.
* `SatakeTheory.middleSheaves`: the sheaves on them, with the pullbacks `fromChains` and `fromSpace`.
* `SatakeTheory.isPullback_dgPointsOverMap`: the dg points of a space over another.
* `SatakeTheory.leftFibrations_middlePoints`: the dg points of the middle space over the chains.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement

noncomputable section

namespace SatakeTheory

section Points

variable {k : Type u} [CommRing k] {W W' : SSet.{u + 1}} {a : W ⟶ animatedAlgebras k}
  {a' : W' ⟶ animatedAlgebras k} (g : W' ⟶ W) (ha : g ≫ a = a')

/-- The dg points of a space over another are its points over dg points of the other. -/
theorem isPullback_dgPointsOverMap :
    IsPullback (dgPointsOverMap g ha) (pullback.fst a' (toAnimated k))
      (pullback.fst a (toAnimated k)) g := by
  subst ha
  refine IsPullback.of_right (h₁₂ := pullback.snd a (toAnimated k)) ?_ (pullback.lift_fst _ _ _)
    (IsPullback.of_hasPullback a (toAnimated k)).flip
  rw [dgPointsOverMap, pullback.lift_snd]
  exact (IsPullback.of_hasPullback (g ≫ a) (toAnimated k)).flip

/-- A left fibration of spaces is one of dg points. -/
theorem leftFibrations_dgPointsOverMap (hg : SSet.leftFibrations g) :
    SSet.leftFibrations (dgPointsOverMap g ha) :=
  MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
    (isPullback_dgPointsOverMap g ha).flip hg

end Points

variable (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] (V : Over (operationTuples X).left)

/-- The chains of modifications with a point of `V` over the tuple around which they are. -/
abbrev middleSpace : SSet.{u + 1} :=
  pullback V.hom (automorphicPoints.toTuples k H X)

namespace middleSpace

/-- The chain of such a pair. -/
abbrev toChains : middleSpace k H V ⟶ (automorphicPoints k H X).left :=
  pullback.snd _ _

/-- The point of `V` of such a pair. -/
abbrev toSpace : middleSpace k H V ⟶ V.left :=
  pullback.fst _ _

/-- The operation of such a pair. -/
abbrev toOperation : middleSpace k H V ⟶ nerve FactorisationOperation.{u + 1} :=
  toChains k H V ≫ automorphicPoints.toOperation k H X

/-- The algebra of such a pair. -/
abbrev toAlgebras : middleSpace k H V ⟶ animatedAlgebras k :=
  toChains k H V ≫ automorphicPoints.toAlgebras k H X

/-- The two points of such a pair lie over one operation and one algebra. -/
theorem toSpace_hom : toSpace k H V ≫ V.hom ≫ (operationTuples X).hom =
    toChains k H V ≫ (automorphicPoints k H X).hom := by
  rw [← automorphicPoints.toTuples_hom]
  exact pullback.condition_assoc _

end middleSpace

variable {V} in
/-- **The dg points of the middle space are a left fibration over those of the chains** when `V` is
one over the tuples. -/
theorem leftFibrations_middlePoints (hV : SSet.leftFibrations V.hom) :
    SSet.leftFibrations (dgPointsOverMap (middleSpace.toChains k H V)
      (rfl : _ = middleSpace.toAlgebras k H V)) :=
  leftFibrations_dgPointsOverMap _ _ (MorphismProperty.of_isPullback
    (P := SSet.leftHornInclusions.rlp) (IsPullback.of_hasPullback _ _) hV)

variable [CharZero k]

/-- **The sheaves on the middle spaces**, over the operators. -/
abbrev middleSheaves : SSet.{u + 1} :=
  sheafFamily (middleSpace.toOperation k H V) (middleSpace.toAlgebras k H V)

namespace middleSheaves

/-- The projection to the operators. -/
abbrev proj : middleSheaves k H V ⟶ nerve FactorisationOperad.{u + 1} :=
  sheafFamily.proj _ _

/-- Pullback of sheaves on the local Hecke spaces. -/
def fromChains : localHeckeSheaves k H X ⟶ middleSheaves k H V :=
  sheafFamily.pullback (middleSpace.toChains k H V) rfl rfl

/-- Pullback of sheaves on the spaces over the tuples. -/
def fromSpace : sheafFamily (V.hom ≫ operationTuples.toOperation X)
    (V.hom ≫ operationTuples.toAlgebras X) ⟶ middleSheaves k H V :=
  sheafFamily.pullback (middleSpace.toSpace k H V)
    (by simpa only [Category.assoc] using middleSpace.toSpace_hom k H V =≫ fst _ _)
    (by simpa only [Category.assoc] using middleSpace.toSpace_hom k H V =≫ snd _ _)

/-- Pullback from the local Hecke spaces lies over the operators. -/
theorem fromChains_proj : fromChains k H V ≫ proj k H V = sheafFamily.proj _ _ :=
  sheafFamily.pullback_proj _ _ _

/-- Pullback from the spaces over the tuples lies over the operators. -/
theorem fromSpace_proj : fromSpace k H V ≫ proj k H V = sheafFamily.proj _ _ :=
  sheafFamily.pullback_proj _ _ _

end middleSheaves

end SatakeTheory

end
