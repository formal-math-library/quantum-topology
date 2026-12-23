import Canon.Lemmas.MainEquivalence.Families.Proofs.Comparisons
import Canon.Lemmas.MainEquivalence.Families.Proofs.ImagedLifts
import Canon.Lemmas.MainEquivalence.Families.Proofs.SheafValues

/-!
# Inverse images along equivalences of operations

If the objects over reduced algebras correspond along a map of operations, then inverse images of
tuples of sheaves along it are an equivalence.

## Main results

* `SatakeTheory.MainEquivalence.isEquivalence_pullValues`: equivalences of prestacks.
* `SatakeTheory.MainEquivalence.isEquivalence_pullImaged`: maps of operations.
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry LanglandsSpectral SatakeTheory.CoarseFunctor
  _root_.MainEquivalence
open DerivedGeometry.ClassicalPrestack (fiberInclusion_comp_eq isWeakEquivalence_fibre_deRhamMap)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- **Inverse images of tuples of values along an equivalence** are an equivalence. -/
theorem isEquivalence_pullValues {k : Type u} [Field k] [CharZero k] {X Y : Prestack k} {f : X ⟶ Y}
    (hf : Prestack.IsPointwiseEquivalence f) : InfinityCat.IsEquivalence (pullValues f) := by
  have := quasicategory_dgAlgebra k
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have hp := (isCoCartesianFamily_moduleFamilyProj k).1
  have hpart := hasPartitionExtensions_moduleFamilyProj k
  have hE (Z : Prestack k) : InfinityCat.IsEquivalence
      (underlyingMap (toValues Z) (isSymmetricMonoidalFunctor_toValues Z).1) :=
    isEquivalence_underlyingMap_of_ofSections (Prestack.leftFibrations_dgPointsAlgebra Z) hp hpart
      _ ((exists_constantTuples hp hpart).choose_spec.2.2.2 _)
  refine IsSymMonFunctor.isEquivalence_of_underlying (isSymmetricMonoidalFunctor_pullValues f)
    (valueTensor Y).isSymmetricMonoidal (valueTensor X).isSymmetricMonoidal ?_
  have key : underlyingMap (toValues Y) (isSymmetricMonoidalFunctor_toValues Y).1 ≫
      underlyingMap (pullValues f) (isSymmetricMonoidalFunctor_pullValues f).1 =
        underlyingMap (Prestack.pullback f) (Prestack.pullback_proj f) ≫
          underlyingMap (toValues X) (isSymmetricMonoidalFunctor_toValues X).1 := by
    refine (cancel_mono (underlying (valueTensor X).proj).ι).1 ?_
    rw [Category.assoc, Category.assoc, underlyingMap_ι, underlyingMap_ι, underlyingMap_ι_assoc,
      underlyingMap_ι_assoc, toValues_pullValues]
  exact (hE Y).of_comp_left
    (key ▸ (Prestack.isEquivalence_underlying_pullback_of_fibrewise f hf).comp (hE X))

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g} {ρ σ : Operation π}

/-- **Inverse images along a map of operations** are an equivalence if the objects over reduced
algebras correspond along it. -/
theorem isEquivalence_pullImaged (o : ρ ⟶ σ) (h : ∀ R : CommAlgCat.{u} k, IsReduced R →
    (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq
      (operationTransport q hlift hfac o) R)).IsEquivalence) :
    (pullImaged (hlift := hlift) (hfac := hfac) o).IsEquivalence := by
  refine isEquivalence_hoFunctor_map (isEquivalence_pullValues
    (isWeakEquivalence_fibre_deRhamMap _ fun R hR => ?_))
  refine (isPointEquivalence_forgetImages q hlift hfac σ).isEquivalence_fibre_of_comp_hom
    (invTransformation (imagedArrows o).toTransport) ?_
  have := h R hR
  have := (isPointEquivalence_forgetImages q hlift hfac ρ).isEquivalence_fibre R
  exact inferInstanceAs (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq
    (forgetImages q hlift hfac ρ) R) ⋙ Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq
      (operationTransport q hlift hfac o) R)).IsEquivalence

end SatakeTheory.MainEquivalence

end
