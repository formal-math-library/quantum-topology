import Canon.Lemmas.LanglandsTheory.PuncturedDiscSeries
import Canon.Lemmas.LanglandsTheory.Tori.PointId
import Canon.Lemmas.RingTheory.LaurentSmooth
import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.ConnectedPullback
import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.ConstantFunctions
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.DeterminedPowers
import Canon.Lemmas.SatakeTheory.Tori.Fibres.StackTuples

/-!
# Functions on the product of a curve with a torus are constant

Families of units of algebras are the points of a torus.  So functions on the de Rham prestack of
tuples of points of a smooth projective curve with families of units are constant.

## Main results

* `SatakeTheory.unitFamilies I`: families of units, with `SatakeTheory.unitsToScheme` to a torus.
* `SatakeTheory.hasConstantFunctions_unitPoints`.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry LanglandsStatement LanglandsSpectral
open DerivedGeometry.Prestack hiding deRham deRhamMap

noncomputable section

namespace SatakeTheory

variable {k : Type u} (I : Type)

/-- Families of units of algebras. -/
def unitFamilies (k : Type u) [CommRing k] (I : Type) : CommAlgCat.{u} k ⥤ Type u where
  obj R := I → (R : Type u)ˣ
  map f := ↾fun v i => Units.map f.hom.toRingHom.toMonoidHom (v i)

section Scheme

variable (k) [CommRing k]

/-- The torus of families of units. -/
@[reducible] def torusAlgebra : CommAlgCat.{u} k := CommAlgCat.of k (AddMonoidAlgebra k (I →₀ ℤ))

/-- Families of units are points of a torus. -/
def unitsToScheme : unitFamilies k I ⟶ (Scheme.schemePoints (CommRingCat.of k)).obj
    ((algSpec (CommRingCat.of k)).obj (op (torusAlgebra k I))) where
  app R := ↾fun v => (algSpec (CommRingCat.of k)).map
    (CommAlgCat.ofHom (Algebra.exists_algHom_laurent (R := k) v).choose).op
  naturality R S f := ConcreteCategory.hom_ext _ _ fun v => by
    refine Eq.trans ?_ ((algSpec (CommRingCat.of k)).map_comp f.op (CommAlgCat.ofHom
      (Algebra.exists_algHom_laurent (R := k) v).choose).op)
    refine congrArg (fun g => (algSpec (CommRingCat.of k)).map (Quiver.Hom.op g))
      (CommAlgCat.hom_ext (Algebra.algHom_ext_laurent fun i => ?_))
    refine ((Algebra.exists_algHom_laurent (R := k) _).choose_spec i).trans ?_
    exact congrArg f.hom ((Algebra.exists_algHom_laurent (R := k) v).choose_spec i).symm

instance : IsIso (unitsToScheme k I) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun R => ?_
  rw [isIso_iff_bijective]
  refine ⟨fun v w h => funext fun i => Units.ext ?_, fun x => ?_⟩
  · have h' := congrArg Quiver.Hom.unop (algSpec.fullyFaithful.map_injective h)
    exact ((Algebra.exists_algHom_laurent (R := k) v).choose_spec i).symm.trans
      ((DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom h') _).trans
        ((Algebra.exists_algHom_laurent (R := k) w).choose_spec i))
  · obtain ⟨f, rfl⟩ := algSpec.fullyFaithful.map_surjective x
    let v (i : I) : (R : Type u)ˣ := Units.map (f.unop.hom.toRingHom.toMonoidHom.comp
      (AddMonoidAlgebra.of k (I →₀ ℤ))) (toUnits (Multiplicative.ofAdd (Finsupp.single i 1)))
    exact ⟨v, congrArg (fun g => (algSpec (CommRingCat.of k)).map (Quiver.Hom.op g))
      (CommAlgCat.hom_ext (Algebra.algHom_ext_laurent fun i =>
        (Algebra.exists_algHom_laurent (R := k) v).choose_spec i))⟩

end Scheme

/-- An element over the base ring gives a point of the de Rham prestack of a functor. -/
theorem nonempty_point_functorDeRham [CommRing k] (F : CommAlgCat.{u} k ⥤ Type u)
    (x : F.obj (CommAlgCat.of k k)) : Nonempty (point k ⟶ (functorDeRham k).obj F) := by
  obtain ⟨s⟩ := LanglandsTheory.nonempty_pointToBase k
  let c (R : CommAlgCat.{u} k) : CommAlgCat.of k k ⟶ R := CommAlgCat.ofHom (Algebra.ofId k R)
  let G : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.ofFunctor F).toBasedCategory :=
    { obj := fun R => ⟨R, F.map (c R) x⟩
      map := fun {R S} f => ⟨f, (Functor.map_comp_apply F (c R) f x).symm.trans
        (congrArg (fun g => F.map g x) (CommAlgCat.hom_ext (Subsingleton.elim _ _)))⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl
      w := rfl }
  exact ⟨s ≫ ClassicalPrestack.deRhamMap G⟩

variable [Field k] [IsAlgClosed k] [CharZero k] (X : Over (Spec (CommRingCat.of k)))
  [IsSmoothProjectiveCurve X.hom] [Finite I] (J : Type u) [Finite J] [Nonempty J]

/-- Tuples of points of a scheme with families of units. -/
@[reducible] def unitPoints : CommAlgCat.{u} k ⥤ Type u :=
  FunctorToTypes.prod (unitFamilies k I)
    ((algSpec (CommRingCat.of k)).rightOp ⋙ ClassicalLanglands.markedPoints X J)

/-- **Functions on tuples of points of a curve with families of units are constant.** -/
theorem hasConstantFunctions_unitPoints :
    HasConstantFunctions ((functorDeRham k).obj (unitPoints I X J)) := by
  let T := (algSpec (CommRingCat.of k)).obj (op (torusAlgebra k I))
  have hT : Algebra.Smooth k (torusAlgebra k I) := Algebra.smooth_addMonoidAlgebra_finsupp k I
  have : Smooth T.hom := HasRingHomProperty.Spec_iff.2 (RingHom.smooth_algebraMap.2 hT)
  have : IsAffineHom T.hom := inferInstanceAs (IsAffineHom (Spec.map _))
  have : IsIntegral T.left :=
    inferInstanceAs (IsIntegral (Spec (CommRingCat.of (AddMonoidAlgebra k (I →₀ ℤ)))))
  have := IsSmoothProjectiveCurve.connectedSpace (f := X.hom)
  let Ψ := (algSpec (CommRingCat.of k)).rightOp ⋙ ClassicalLanglands.markedPoints X J
  obtain ⟨x⟩ := LanglandsTheory.nonempty_rationalPoint X
  obtain ⟨s⟩ := nonempty_point_affineDeRham (torusAlgebra k I)
  obtain ⟨z⟩ := nonempty_point_functorDeRham Ψ fun _ => x
  obtain ⟨c, hc, -, -⟩ := exists_iso_functorDeRham_prod (unitFamilies k I) Ψ
  have := isIso_stackTuples X J
  let a := (functorDeRham k).map (unitsToScheme k I)
  let m := prod.map a (stackTuples X J)
  have hm : IsIso m := ⟨prod.map (inv a) (inv (stackTuples X J)), by
    rw [prod.map_map, IsIso.hom_inv_id, IsIso.hom_inv_id, prod.map_id_id], by
    rw [prod.map_map, IsIso.inv_hom_id, IsIso.inv_hom_id, prod.map_id_id]⟩
  have : IsIso (c ≫ m) := @IsIso.comp_isIso _ _ _ _ _ c m hc hm
  have h := (Tori.isDeterminedAt_schemeDeRham (X := T) s).prod_tuplesDeRham X J
    (Tori.isDeterminedAt_tuplesDeRham (z ≫ stackTuples X J))
  exact .of_isDeterminedAt (x := prod.lift s (z ≫ stackTuples X J) ≫ inv (c ≫ m))
    (.of_isIso (c ≫ m) (by simpa using h))

end SatakeTheory

end
