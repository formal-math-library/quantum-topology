import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.QCohComparison.PointPullback

/-!
# Pullbacks to points keep coCartesian maps

Tuples on fewer schemes keep their strongly coCartesian maps, as these are given by universal
multilinear maps; so pullback to points sends a map whose tuple part is strongly coCartesian to a
strongly coCartesian map.

## Main results

* `AlgebraicGeometry.Scheme.KFlatTuple.isStronglyCocartesian_ofLE_map`;
* `DerivedGeometry.TuplePoint.isStronglyCocartesian_pullback`.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry InfinityCat
  InfinityCat.RelativeLocalization

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme.KFlatTuple

open _root_.AlgebraicGeometry.Scheme _root_.AlgebraicGeometry.Scheme.KFlatTuple
open _root_.AlgebraicGeometry.Scheme.Modules _root_.AlgebraicGeometry.Scheme.ComplexMultilinearMap
  SatakeTheory.RankOne.AlgebraicGeometry.Scheme.ComplexMultilinearMap

variable {S : Scheme.{u}} {P Q : ObjectProperty (Over S)}

/-- Tuples on fewer schemes keep their strongly coCartesian maps. -/
theorem isStronglyCocartesian_ofLE_map (h : P ≤ Q) {A B : KFlatTuple P} (φ : A ⟶ B)
    (hφ : (proj.{u} (P := P)).IsStronglyCocartesian ((proj.{u} (P := P)).map φ) φ) :
    (proj.{u} (P := Q)).IsStronglyCocartesian ((proj.{u} (P := Q)).map ((ofLE h).map φ))
      ((ofLE h).map φ) := by
  let p := proj.{u} (P := P)
  let α : Fin A.arity → Option (Fin B.arity) := φ.index
  choose T u hT hu using fun j => exists_isUniversal φ.base.left
    (fun a : {a : Fin A.arity // α a = some j} => (A.complex a.1).obj)
    fun a => (A.complex a.1).property
  let B' : KFlatTuple P := ⟨B.base, B.arity, fun j => ⟨T j, hT j⟩⟩
  let ψ : A ⟶ B' := ⟨φ.base, α, u⟩
  have hψ : p.IsStronglyCocartesian (p.map φ) ψ := isStronglyCocartesian_of_isUniversal ψ hu
  let χ := Functor.IsCocartesian.codomainUniqueUpToIso p (p.map φ) ψ φ
  have hfac : ψ ≫ χ.hom = φ := Functor.IsCocartesian.fac p (p.map φ) ψ φ
  have := isStronglyCocartesian_of_isUniversal (A := (ofLE h).obj A) (B := (ofLE h).obj B')
    ((ofLE h).map ψ) hu
  rw [← hfac, (ofLE h).map_comp, (proj.{u} (P := Q)).map_comp]
  infer_instance

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme.KFlatTuple

namespace SatakeTheory.RankOne.DerivedGeometry.TuplePoint

open _root_.DerivedGeometry

variable {k : Type u} [CommRing k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}
  (hP : P ≤ qcsSchemes k) (c : CocartesianLifts (Scheme.KFlatTuple.proj (P := qcsSchemes k)))

/-- A map of tuples with points whose tuple part is strongly coCartesian pulls back to a strongly
coCartesian map. -/
theorem isStronglyCocartesian_pullback {z w : TuplePoint hP} (θ : z ⟶ w)
    (hθ : (Scheme.KFlatTuple.proj.{u} (P := P)).IsStronglyCocartesian
      ((Scheme.KFlatTuple.proj.{u} (P := P)).map θ.left) θ.left) :
    (Scheme.KFlatTuple.proj (P := qcsSchemes k)).IsStronglyCocartesian ((arrow hP).map θ).right
      ((pullback hP c).map θ) := by
  let p := Scheme.KFlatTuple.proj (P := qcsSchemes k)
  let θ' := (arrow hP).map θ
  have := Scheme.KFlatTuple.isStronglyCocartesian_ofLE_map hP θ.left hθ
  have hw : p.IsStronglyCocartesian (p.map θ'.left ≫ ((arrow hP).obj w).hom)
      (θ'.left ≫ c.lift ((arrow hP).obj w)) :=
    @Functor.IsStronglyCocartesian.comp _ _ _ _ p _ _ _ _ _ _ _ _ _ _ this (c.cocartesian _)
  have h : p.IsStronglyCocartesian (((arrow hP).obj z).hom ≫ θ'.right)
      (c.lift ((arrow hP).obj z) ≫ c.mapLift θ') := by
    rw [c.lift_mapLift, show ((arrow hP).obj z).hom ≫ θ'.right =
      p.map θ'.left ≫ ((arrow hP).obj w).hom from θ'.w.symm]
    exact hw
  have hl : p.IsHomLift θ'.right ((pullback hP c).map θ) :=
    inferInstanceAs (p.IsHomLift θ'.right (c.mapLift θ'))
  exact @Functor.IsStronglyCocartesian.of_comp _ _ _ _ p _ _ _ _ _ _ ((arrow hP).obj z).hom
    θ'.right (c.lift ((arrow hP).obj z)) (c.mapLift θ') (c.cocartesian _) h hl

end SatakeTheory.RankOne.DerivedGeometry.TuplePoint

end
