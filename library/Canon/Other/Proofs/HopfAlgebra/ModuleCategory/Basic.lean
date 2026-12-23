import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.RingTheory.Bialgebra.Basic

/-!
# Finite-dimensional modules over a bialgebra

An object of `FinDimModule k H` is a finite-dimensional space over the field `k` with an algebra
map from the bialgebra `H` to its endomorphisms.
-/

open CategoryTheory

namespace Canon

noncomputable section

universe u v

variable (k : Type u) [Field k] (H : Type v) [Ring H] [Bialgebra k H]

/-- A module over `H` of finite dimension over `k`.

-/
structure FinDimModule where
  /-- The underlying finite-dimensional space. -/
  toFGModuleCat : FGModuleCat.{u} k
  /-- The action of `H`. -/
  action : H →ₐ[k] Module.End k toFGModuleCat

namespace FinDimModule

variable {k H}

instance : CoeSort (FinDimModule k H) (Type u) :=
  ⟨fun X => X.toFGModuleCat⟩

instance (X : FinDimModule k H) : Module H X :=
  Module.compHom X X.action.toRingHom

@[simp] lemma smul_def (X : FinDimModule k H) (h : H) (x : X) : h • x = X.action h x := rfl

instance (X : FinDimModule k H) : IsScalarTower k H X :=
  ⟨fun c h x => by simp⟩

variable (k H) in
/-- A finite-dimensional module as an object of `FinDimModule k H`. -/
def of (V : Type u) [AddCommGroup V] [Module k V] [Module H V] [IsScalarTower k H V]
    [FiniteDimensional k V] : FinDimModule k H :=
  ⟨FGModuleCat.of k V, Algebra.lsmul k k V⟩

end FinDimModule

end

end Canon
