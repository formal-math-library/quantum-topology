import Canon.Lemmas.MainEquivalence.Doubled.UnipotentExchange
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# The exchange of values

If an endomorphism of an object that is unipotent on the values of a functor `V` exchanges two maps
to this object, then the values of `V` along both maps agree.

## Main results

* `SatakeTheory.MainEquivalence.exists_map_eq_of_exchange`: the values along both maps.
-/

universe v

open CategoryTheory

namespace SatakeTheory.MainEquivalence

/-- **The exchange of values**: if a conjugate of an endomorphism `u`, which is unipotent on the
values of `V`, exchanges two maps to an object, then the values along both maps agree. -/
theorem exists_map_eq_of_exchange {k C : Type*} [Field k] [CharZero k] [Category* C]
    (V : C ⥤ ModuleCat.{v} k) {W W₁ W₂ : C} {r₁ : W₁ ⟶ W} {r₂ : W₂ ⟶ W} (g : W ≅ W) {u : W ⟶ W}
    (h₁ : ∃ t, t ≫ r₂ = r₁ ≫ g.hom ≫ u ≫ g.inv) (h₂ : ∃ t, t ≫ r₁ = r₂ ≫ g.hom ≫ u ≫ g.inv)
    (hu : Module.End.maxGenEigenspace (V.map u).hom 1 = ⊤) (x : V.obj W₁) :
    ∃ y : V.obj W₂, V.map r₂ y = V.map r₁ x := by
  let e := (V.mapIso g).toLinearEquiv
  let U := e.symm.conjRingEquiv (V.map u).hom
  have hU {W₁ W₂ : C} {r₁ : W₁ ⟶ W} {r₂ : W₂ ⟶ W}
      (h : ∃ t, t ≫ r₂ = r₁ ≫ g.hom ≫ u ≫ g.inv) :
      ∀ y ∈ LinearMap.range (V.map r₁).hom, U y ∈ LinearMap.range (V.map r₂).hom := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨t, ht⟩ := h
    have h := congrArg (fun f => V.map f y) ht
    simp only [V.map_comp, ModuleCat.comp_apply] at h
    exact ⟨V.map t y, h⟩
  obtain ⟨m, hm⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1
    (hu.ge (Submodule.mem_top (x := e (V.map r₁ x))))
  refine mem_of_exchange (hU h₁) (hU h₂) ⟨x, rfl⟩ (n := m) ?_
  have h : (U - 1) ^ m = e.symm.conjRingEquiv (((V.map u).hom - 1) ^ m) := by
    rw [map_pow, map_sub, map_one]
  rw [h]
  exact (congrArg e.symm (by simpa using hm)).trans (map_zero _)

end SatakeTheory.MainEquivalence
