import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.DerivedPointClass.Proofs.DerivedPointTriangle

/-!
# The closed point of a prestack over a derived point

A derived point is an affine prestack `O` whose pushforward of the structure sheaf is the sum of
the unit and its shift by one, with a point over the ground field and an initial dg point.  For a
prestack `W` over `O` the base change of the slice under that point is an affine left fibration
`closedPoint v ⟶ W`, functorial in `W` over `O`: for `W = Y × O` it is `Y`.

## Main definitions and results

* `LanglandsSpectral.RankOne.DerivedPoint`;
* `DerivedPoint.closedPoint`, `DerivedPoint.incl`, `DerivedPoint.map`.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet InfinityCat InfinityFoundations
  CommDGAlgCat DerivedGeometry DerivedGeometry.Prestack SatakeTheory.RankOne.DerivedGeometry.Prestack
open LanglandsSpectral.RankOne

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k))

/-- A derived point with a chosen point over the ground field. -/
structure DerivedPoint (O : Prestack k) where
  /-- The point. -/
  point : O.points _⦋0⦌
  initial_proj : IsStronglyInitial (O.proj.app _ point)
  affine : IsAffineMorphism O.proj
  splits : UnitPushforwardSplits hm O
  exists_initial : ∃ y : O.points _⦋0⦌, IsStronglyInitial y
  /-- An initial dg point. -/
  dgPoint : (dgPoints O : SSet.{u + 1}) _⦋0⦌
  isStronglyInitial_dgPoint : IsStronglyInitial dgPoint
  /-- The algebra of the initial dg point. -/
  algebra : {R : CommDGAlgCat.{u} k // IsSemifree R}
  algebra_eq : (dgPoints.algebra O).app _ dgPoint = algebraVertex algebra

variable {hm} {O : Prestack k} (D : DerivedPoint hm O) {W W₂ : Prestack k}

namespace DerivedPoint

/-- The slice under the point. -/
abbrev base : Prestack k := pointSlice O D.point

/-- The map of the slice to `O`. -/
abbrev baseIncl : D.base ⟶ O := pointSlice.toBase O D.point

/-- The closed point of a prestack over `O`. -/
abbrev closedPoint (v : W ⟶ O) : Prestack k :=
  strictPullback v D.baseIncl (pointSlice.leftFibrations_points O D.point)

/-- The inclusion of the closed point. -/
abbrev incl (v : W ⟶ O) : D.closedPoint v ⟶ W :=
  strictPullback.fst v D.baseIncl _

/-- The map of the closed point to the slice. -/
abbrev toBase (v : W ⟶ O) : D.closedPoint v ⟶ D.base :=
  strictPullback.snd v D.baseIncl _

/-- The closed point is the pullback of the slice. -/
theorem isPullback (v : W ⟶ O) :
    IsPullback (Hom.points (D.toBase v)) (Hom.points (D.incl v)) (Hom.points D.baseIncl)
      (Hom.points v) :=
  (strictPullback.isPullback_points v D.baseIncl _).flip

/-- The inclusion of the closed point is a left fibration. -/
theorem leftFibrations_incl (v : W ⟶ O) : leftFibrations (Hom.points (D.incl v)) :=
  MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) (D.isPullback v)
    (pointSlice.leftFibrations_points O D.point)

/-- The inclusion of the closed point is an affine morphism. -/
theorem isAffineMorphism_incl (v : W ⟶ O) : IsAffineMorphism (Hom.points (D.incl v)) :=
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base O
  (isAffineMorphism_pointSlice_toBase O D.point D.exists_initial).of_isPullback_over
    (pointSlice.leftFibrations_points O D.point) O.property
    (by rw [Hom.points_proj v]; exact W.property) (D.isPullback v)

variable {v : W ⟶ O} {v₂ : W₂ ⟶ O}

/-- The map of closed points of a map over `O`. -/
def map (f : W₂ ⟶ W) (hf : f ≫ v = v₂) : D.closedPoint v₂ ⟶ D.closedPoint v :=
  ObjectProperty.homMk (Over.homMk
    (Limits.pullback.lift (Hom.points (D.incl v₂) ≫ Hom.points f) (Hom.points (D.toBase v₂)) (by
      subst hf
      exact (Category.assoc _ _ _).trans (D.isPullback (f ≫ v)).w.symm))
    (by
      change Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _ ≫ W.proj =
        Hom.points (D.incl v₂) ≫ W₂.proj
      rw [pullback.lift_fst_assoc, Category.assoc, Hom.points_proj f]))

/-- Maps of closed points commute with the inclusions. -/
theorem map_incl (f : W₂ ⟶ W) (hf : f ≫ v = v₂) :
    D.map f hf ≫ D.incl v = D.incl v₂ ≫ f :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_fst _ _ _))

/-- Maps of closed points lie over the slice. -/
theorem map_toBase (f : W₂ ⟶ W) (hf : f ≫ v = v₂) : D.map f hf ≫ D.toBase v = D.toBase v₂ :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_snd _ _ _))

/-- The square of the closed points of a map over `O` is a pullback. -/
theorem isPullback_map (f : W₂ ⟶ W) (hf : f ≫ v = v₂) :
    IsPullback (Hom.points (D.map f hf)) (Hom.points (D.incl v₂)) (Hom.points (D.incl v))
      (Hom.points f) := by
  subst hf
  refine IsPullback.of_right ?_ (congrArg Hom.points (D.map_incl f rfl)) (D.isPullback v)
  convert D.isPullback (f ≫ v) using 1
  · exact congrArg Hom.points (D.map_toBase f rfl)
  · rfl

end DerivedPoint

end SatakeTheory.RankOne.LanglandsSpectral.RankOne

end
