/-
Quotients of integrable and of irregular modules.
-/
import Canon.Lemmas.CategoryTheory.Triangulated.LinearTruncations
import Canon.Lemmas.MainEquivalence.Covectors.ModuleRules
import Canon.Lemmas.MainEquivalence.Crystals.InverseImageLocal
import Canon.Lemmas.MainEquivalence.Irregular.BorelAction

/-!
# Quotients of integrable and of irregular modules

Integrable and irregular modules over the differential operators of a space with an action of a
reductive group are stable under quotients.

## Main results

* `CategoryTheory.exists_algHom_end_of_epi`: actions of an algebra on quotients.
* `HopfAlgebra.TriangularFrame.IsIntegrable.of_surjective`
* `HopfAlgebra.TriangularFrame.IsIrregular.of_surjective`
-/

universe u

open scoped TensorProduct
open CategoryTheory RootPairing DerivedGeometry DerivedGeometry.SmoothCrystals

/-- An algebra that acts on an object acts on its stable quotients. -/
theorem CategoryTheory.exists_algHom_end_of_epi {k C A : Type*} [CommSemiring k] [Category* C]
    [Preadditive C] [Linear k C] [Semiring A] [Algebra k A] {X Y : C} (β : A →ₐ[k] End X)
    (f : X ⟶ Y) [Epi f] (h : ∀ a, ∃ b, β a ≫ f = f ≫ b) :
    ∃ β' : A →ₐ[k] End Y, ∀ a, β a ≫ f = f ≫ β' a := by
  choose b hb using h
  have h1 (c : k) : algebraMap k (End Y) c = c • 𝟙 Y := Algebra.algebraMap_eq_smul_one c
  have h2 (c : k) : algebraMap k (End X) c = c • 𝟙 X := Algebra.algebraMap_eq_smul_one c
  refine ⟨
    { toFun := b
      map_one' := ?_
      map_mul' := fun x y => ?_
      map_zero' := ?_
      map_add' := fun x y => ?_
      commutes' := fun c => ?_ }, hb⟩ <;> rw [← cancel_epi f, ← hb]
  · rw [map_one]
    exact (Category.id_comp f).trans (Category.comp_id f).symm
  · rw [map_mul]
    change (β y ≫ β x) ≫ f = f ≫ b y ≫ b x
    rw [Category.assoc, hb, ← Category.assoc, hb, Category.assoc]
  · rw [map_zero, Limits.zero_comp, Limits.comp_zero]
  · rw [map_add, Preadditive.add_comp, Preadditive.comp_add, hb, hb]
  · rw [AlgHom.commutes, h1, h2, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
      Category.comp_id]

namespace HopfAlgebra.TriangularFrame

attribute [local instance] functionsModule

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X ι Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : RootDatum ι X Y}
  {φ : H →ₐc[k] AddMonoidAlgebra k X} {b : D.Base} {F : TriangularFrame φ b}
  {R : Type u} [CommRing R] [Algebra k R] {P : RightComodule k H R} {hP : P.IsAlgebraCoaction}

/-- **Quotients of integrable modules** are integrable. -/
theorem IsIntegrable.of_surjective {L L' : Type*} [AddCommGroup L]
    [Module (differentialOperators k R) L] [AddCommGroup L'] [Module (differentialOperators k R) L']
    (hL : F.IsIntegrable hP L) (f : L →ₗ[differentialOperators k R] L')
    (hf : Function.Surjective f) : F.IsIntegrable hP L' where
  weight y := by
    obtain ⟨x, rfl⟩ := hf y
    induction hL.weight x using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨χ, hχ⟩ := hx
      exact AddSubgroup.subset_closure ⟨χ, fun l => by rw [← map_smul, hχ, map_smul]⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | neg x _ hx => rw [map_neg]; exact neg_mem hx
  nilpotent y := by
    obtain ⟨x, rfl⟩ := hf y
    obtain ⟨N, hN⟩ := hL.nilpotent x
    exact ⟨N, fun w hw => by rw [← map_smul, hN w hw, map_zero]⟩

variable [CharZero k] {A : Type u} [CommRing A] [Algebra k A] [Fintype b.support]
  [Algebra.Smooth k R]

/-- **Quotients of irregular modules** are irregular. -/
theorem IsIrregular.of_surjective {L L' : ModuleCat.{u} (differentialOperators k R)}
    {β : A →ₐ[k] End L} {β' : A →ₐ[k] End L'} (hβ : F.IsIrregular hP β) {f : L ⟶ L'}
    (hf : ∀ a, β a ≫ f = f ≫ β' a) (hf' : Function.Surjective f) : F.IsIrregular hP β' := by
  intro g B _ _ _ _ _ n e β₁ v K _ q η h1 hv hη
  refine hβ g B n e (((inverseImage k R B).mapEndAlgHom L).comp β) v K q η (fun _ => rfl) hv
    (hη.of_surjective (f := (inverseImage k R B).map f) (fun a => ?_) ?_)
  · rw [h1, ← Functor.map_comp, ← hf, Functor.map_comp]
    rfl
  · exact LinearMap.lTensor_surjective B (g := functionsMap f) hf'

end HopfAlgebra.TriangularFrame
