/-
Locally finite and finite linear abelian categories are invariant under linear equivalences.
-/
import Canon.Lemmas.TensorCat.Equivalence.Basic
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Linear equivalences preserve local finiteness and finiteness

Let `e : C ≌ D` be an equivalence of `k`-linear categories whose functor is additive and
`k`-linear.

* `TensorCat.exists_abelian_of_equivalence`: if the preadditive structure of `C` is that of
  an abelian category, so is that of `D` (no linearity is needed for this).
* `TensorCat.finite_hom_of_equivalence`: finite-dimensional morphism spaces pass to `D`.
* `TensorCat.IsLocallyFinite.of_equivalence`, `TensorCat.isLocallyFinite_congr`.
* `TensorCat.finite_simples_of_equivalence`: a finite list of all simple objects passes
  to `D`.
* `TensorCat.IsFiniteAbelian.of_equivalence`, `TensorCat.isFiniteAbelian_congr`.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe w v₁ v₂ u₁ u₂

section Abelian

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D]

/-- If the preadditive structure of a category is that of an abelian category, then the
preadditive structure of every equivalent category is that of an abelian category too. -/
theorem exists_abelian_of_equivalence (e : C ≌ D)
    (h : ∃ a : Abelian C, a.toPreadditive = ‹Preadditive C›) :
    ∃ a : Abelian D, a.toPreadditive = ‹Preadditive D› := by
  obtain ⟨a, ha⟩ := h
  subst ha
  have : HasFiniteProducts D :=
    ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence e.inverse⟩
  exact ⟨abelianOfEquivalence e.inverse, rfl⟩

end Abelian

section Linear

variable (k : Type w) [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]

/-- A linear equivalence carries finite-dimensional morphism spaces to finite-dimensional
morphism spaces. -/
theorem finite_hom_of_equivalence (e : C ≌ D) [e.functor.Additive] [e.functor.Linear k]
    (h : ∀ X Y : C, Module.Finite k (X ⟶ Y)) (X Y : D) : Module.Finite k (X ⟶ Y) := by
  have := h (e.inverse.obj X) (e.inverse.obj Y)
  have h1 : Module.Finite k (e.functor.obj (e.inverse.obj X) ⟶ e.functor.obj (e.inverse.obj Y)) :=
    Module.Finite.of_surjective (e.functor.mapLinearMap k) (fun f => e.functor.map_surjective f)
  exact Module.Finite.equiv (M := e.functor.obj (e.inverse.obj X) ⟶ e.functor.obj (e.inverse.obj Y))
    (Linear.homCongr k (e.counitIso.app X) (e.counitIso.app Y))

/-- A category equivalent to a locally finite category by a linear functor is locally
finite. -/
theorem IsLocallyFinite.of_equivalence (e : C ≌ D) [e.functor.Additive] [e.functor.Linear k]
    [IsLocallyFinite k C] : IsLocallyFinite k D where
  abelian := exists_abelian_of_equivalence e (IsLocallyFinite.abelian k)
  finite_hom := finite_hom_of_equivalence k e (IsLocallyFinite.finite_hom)
  hasFiniteLength Y :=
    (IsLocallyFinite.hasFiniteLength k (e.inverse.obj Y)).of_map_iso e.functor
      (e.counitIso.app Y)

/-- Linearly equivalent categories are locally finite together. -/
theorem isLocallyFinite_congr (e : C ≌ D) [e.functor.Additive] [e.functor.Linear k] :
    IsLocallyFinite k C ↔ IsLocallyFinite k D :=
  haveI : e.symm.functor.Additive := e.inverse_additive
  haveI : e.symm.functor.Linear k := Equivalence.inverseLinear (R := k) e
  ⟨fun _ => IsLocallyFinite.of_equivalence k e, fun _ => IsLocallyFinite.of_equivalence k e.symm⟩

end Linear

section Simples

variable {C : Type u₁} [Category.{v₁} C] [HasZeroMorphisms C]
  {D : Type u₂} [Category.{v₂} D] [HasZeroMorphisms D]

/-- If finitely many simple objects represent all simple objects of a category up to
isomorphism, then their images represent all simple objects of an equivalent category. -/
theorem finite_simples_of_equivalence (e : C ≌ D)
    (h : ∃ (n : ℕ) (S : Fin n → C),
      (∀ i, Simple (S i)) ∧ ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)) :
    ∃ (n : ℕ) (S : Fin n → D),
      (∀ i, Simple (S i)) ∧ ∀ X : D, Simple X → ∃ i, Nonempty (X ≅ S i) := by
  obtain ⟨n, S, hS, hall⟩ := h
  refine ⟨n, fun i => e.functor.obj (S i), fun i => ?_, fun X hX => ?_⟩
  · have := hS i
    exact simple_obj e.functor (S i)
  · obtain ⟨i, ⟨f⟩⟩ := hall (e.inverse.obj X) (simple_obj e.inverse X)
    exact ⟨i, ⟨(e.counitIso.app X).symm ≪≫ e.functor.mapIso f⟩⟩

end Simples

section Finite

variable (k : Type w) [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]

/-- A category equivalent to a finite linear abelian category by a linear functor is a
finite linear abelian category. -/
theorem IsFiniteAbelian.of_equivalence (e : C ≌ D) [e.functor.Additive] [e.functor.Linear k]
    [IsFiniteAbelian k C] : IsFiniteAbelian k D :=
  { IsLocallyFinite.of_equivalence k e with
    enoughProjectives := e.enoughProjectives_iff.1 (IsFiniteAbelian.enoughProjectives k)
    finite_simples := finite_simples_of_equivalence e (IsFiniteAbelian.finite_simples k) }

/-- Linearly equivalent categories are finite linear abelian categories together. -/
theorem isFiniteAbelian_congr (e : C ≌ D) [e.functor.Additive] [e.functor.Linear k] :
    IsFiniteAbelian k C ↔ IsFiniteAbelian k D :=
  haveI : e.symm.functor.Additive := e.inverse_additive
  haveI : e.symm.functor.Linear k := Equivalence.inverseLinear (R := k) e
  ⟨fun _ => IsFiniteAbelian.of_equivalence k e, fun _ => IsFiniteAbelian.of_equivalence k e.symm⟩

end Finite

end TensorCat
