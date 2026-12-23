import Canon.Lemmas.MainEquivalence.Zeros.Proofs.DivisorTuples
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.RationalPoints
import Canon.Lemmas.SatakeTheory.DerivedFoundations.QuotientPrestacks

/-!
# Constant tuples of points of a curve

A map from the point to the de Rham prestack of a scheme comes from a rational point, and the tuples
that repeat it are those of the constant families of the rational point.

## Main result

* `MainEquivalence.exists_tupleMap_eq`: constant tuples.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite DerivedGeometry DerivedGeometry.ClassicalPrestack
  LanglandsStatement LanglandsSpectral SatakeTheory SatakeTheory.Tori SatakeTheory.CoarseFunctor
open DerivedGeometry.Prestack (point toPoint toPoint_ext)
open DerivedGeometry.ReductionPoint (schemePointsPrestack)

noncomputable section

namespace MainEquivalence

/-- The elements of a functor with one value at each object are the objects. -/
theorem isIso_nerveMap_π {C : Type (u + 1)} [Category.{u} C] (F : C ⥤ Type u)
    [∀ c, Unique (F.obj c)] : IsIso (nerveMap (CategoryOfElements.π F)) := by
  let G : C ⥤ F.Elements :=
    { obj := fun c => ⟨c, default⟩
      map := fun f => ⟨f, Subsingleton.elim _ _⟩ }
  have h : CategoryOfElements.π F ⋙ G = 𝟭 _ :=
    InfinityCat.elementsFunctor_ext rfl fun x => congrArg (Sigma.mk x.1) (Subsingleton.elim _ _)
  exact ⟨nerveMap G, congrArg nerveMap h, rfl⟩

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

/-- **Constant tuples** at a point of a scheme. -/
theorem exists_tupleMap_eq (x : point k ⟶ schemeDeRham X) :
    ∃ (x₀ : (algSpec (.of k)).obj (op (.of k k)) ⟶ X)
      (p : point k ≅ (schemePointsPrestack ((algSpec (.of k)).obj (op (.of k k)))).deRham)
      (x' : point k ⟶ tuplesDeRham X PUnit.{u + 1}), x' ≫ entryPoint X default = x ∧ ∀ ι : Type u,
        p.hom ≫ tupleMap (fun _ : ι => x₀) = x' ≫ tuplesDiagonal X fun _ => default := by
  obtain ⟨x', q, hx, hq⟩ := exists_withConstant_entryPoint (ι := PUnit.{u + 1}) x
  let S := schemePointsPrestack ((algSpec (.of k)).obj (op (.of k k)))
  have (A : CommAlgCat.{u} k) : Unique (((Scheme.schemePoints (.of k)).obj
      ((algSpec (.of k)).obj (op (.of k k)))).obj A) :=
    ⟨⟨testHom (CommAlgCat.ofHom (Algebra.ofId k A))⟩, fun _ => hom_ground_ext _ _⟩
  have hS : IsIso S.pointsProjection := isIso_nerveMap_π _
  have hp := (isPullback_fibreProduct S.pointsProjection
    (animatedAlgebras.reducedPiZero k)).isIso_snd_of_isIso
  let e : S.deRham ≅ point k :=
    ObjectProperty.isoMk _ (Over.isoMk (@asIso _ _ _ _ _ hp) (Category.comp_id _))
  refine ⟨q default, e.symm, x', hx default, fun ι => ?_⟩
  have h₁ : (constantPoints q S).comp (pointsStackMap X fun _ : ι => default) =
      schemeTuple fun _ => q default :=
    @DerivedFoundations.basedFunctor_ext _ _ _ _
      (inferInstanceAs (CategoryOfElements.π _).Faithful) _ _ fun x =>
        congrArg (Sigma.mk _) (funext fun _ => congrArg (· ≫ q default) (hom_ground_ext _ _))
  refine (Iso.inv_comp_eq e).2 ?_
  have h₂ : deRhamMap (withConstant q S) ≫ deRhamMap (fiberProductSnd _ _) =
      deRhamMap (constantPoints q S) := (deRhamMap_comp' _ _).symm
  rw [toPoint_ext e.hom (toPoint _), ← Category.assoc, ← hq S, Tori.tuplePart, Category.assoc,
    Category.assoc, ← pointsStackMap_stackTuples, reassoc_of% h₂, ← Category.assoc,
    ← deRhamMap_comp', h₁, tupleMap]

end MainEquivalence

end
