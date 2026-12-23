/-
The submodule killed by `ε` of a module over the dual numbers, as a functor.
-/
import Canon.Lemmas.TensorCat.DualNumberModules
import Mathlib.Algebra.Module.Torsion.Basic

/-!
# The submodule killed by `ε`

For a finitely generated module over the dual numbers `k[ε]`, the elements killed by `ε` form
a submodule. This is functorial, additive, linear and preserves monomorphisms, but not
epimorphisms: it is an example of a linear functor between finite linear categories that is
not right exact.
-/

namespace TensorCat

open CategoryTheory FiniteModules DualNumber

universe w

variable (k : Type w) [Field k]

attribute [local instance] finite_dualNumber isNoetherianRing_dualNumber

/-- The functor sending a module over the dual numbers to its submodule killed by `ε`. -/
noncomputable def epsTorsion :
    FGModuleCat.{w} (DualNumber k) ⥤ FGModuleCat.{w} (DualNumber k) where
  obj X :=
    FGModuleCat.of (DualNumber k) (Submodule.torsionBy (DualNumber k) X (ε : DualNumber k))
  map {X Y} f := FGModuleCat.ofHom <| f.hom.hom.restrict fun x hx => by
    change (ε : DualNumber k) • f.hom.hom x = 0
    rw [← map_smul, show (ε : DualNumber k) • x = 0 from hx, map_zero]
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Taking the submodule killed by `ε` is additive, linear and preserves monomorphisms. -/
theorem epsTorsion_additive_linear_mono :
    (epsTorsion k).Additive ∧ (epsTorsion k).Linear k ∧
      (epsTorsion k).PreservesMonomorphisms :=
  ⟨⟨fun {_ _ _ _} => rfl⟩, ⟨fun _ _ => rfl⟩, ⟨fun f _ =>
    mono_of_injective _ fun _ _ h => Subtype.ext
      (FiniteModules.injective_of_mono f (congrArg Subtype.val h))⟩⟩

/-- Taking the submodule killed by `ε` does not preserve the epimorphism `k[ε] ⟶ (ε)`. -/
theorem not_preservesEpimorphisms_epsTorsion : ¬ (epsTorsion k).PreservesEpimorphisms := by
  intro h
  let p : FGModuleCat.of (DualNumber k) (DualNumber k) ⟶ epsObj k :=
    FGModuleCat.ofHom (LinearMap.toSpanSingleton (DualNumber k) _ (epsGen k))
  have : Epi p := epi_of_surjective p fun x => by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp x.2
    exact ⟨a, Subtype.ext ha⟩
  let y : Submodule.torsionBy (DualNumber k) (epsObj k) (ε : DualNumber k) :=
    ⟨epsGen k, eps_smul_epsGen k⟩
  obtain ⟨x, hpa⟩ := FiniteModules.surjective_of_epi ((epsTorsion k).map p) y
  let a : DualNumber k :=
    (show Submodule.torsionBy (DualNumber k) (DualNumber k) (ε : DualNumber k) from x).1
  have h₁ : a • (ε : DualNumber k) = ε :=
    congrArg (fun t : Submodule.torsionBy (DualNumber k) (epsObj k) (ε : DualNumber k) =>
      (show Submodule.span (DualNumber k) {(ε : DualNumber k)} from t.1).1) hpa
  have h₂ : (ε : DualNumber k) • a = 0 :=
    (show Submodule.torsionBy (DualNumber k) (DualNumber k) (ε : DualNumber k) from x).2
  rw [smul_eq_mul, mul_comm, ← smul_eq_mul, h₂] at h₁
  exact epsGen_ne_zero k (Subtype.ext h₁.symm)

end TensorCat
