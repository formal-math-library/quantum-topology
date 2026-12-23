/-
Cycles and homology classes.
-/
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Cycles and homology classes

* `Torsion.iCycles_injective`: the inclusion of the cycles into the chains is injective.
* `Torsion.homologyπ_eq_zero_iff`: a cycle has zero homology class exactly when it is a boundary.
-/

/-!
## Cycles and homology of a chain complex of modules, in terms of linear maps

For `C : ChainComplex (ModuleCat R) ℕ` Mathlib gives abstract objects `C.cycles i` and
`C.homology i` with maps `C.iCycles i : C.cycles i ⟶ C.X i` and
`C.homologyπ i : C.cycles i ⟶ C.homology i`. The lemmas below say what these are in terms of the
linear maps `(C.d i j).hom`: the first is injective with range the kernel of the differential, the
second is surjective and kills exactly the cycles that are boundaries.
-/

section Bridge

open CategoryTheory

namespace Torsion

universe u v

variable {R : Type u} [Ring R] (C : ChainComplex (ModuleCat.{v} R) ℕ)

/-- The inclusion of the cycles into the chains is injective. -/
theorem iCycles_injective (i : ℕ) : Function.Injective (C.iCycles i).hom :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

/-- A cycle has zero homology class exactly when it is a boundary. -/
theorem homologyπ_eq_zero_iff (i : ℕ) (y : C.cycles i) :
    (C.homologyπ i).hom y = 0 ↔
      (C.iCycles i).hom y ∈ LinearMap.range (C.d (i + 1) i).hom := by
  have hex : (ShortComplex.mk (C.toCycles (i + 1) i) (C.homologyπ i)
      (C.toCycles_comp_homologyπ (i + 1) i)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (C.homologyIsCokernel (i + 1) i (by simp))
  have hker := hex.moduleCat_range_eq_ker
  have hti : ∀ x, (C.iCycles i).hom ((C.toCycles (i + 1) i).hom x) = (C.d (i + 1) i).hom x := by
    intro x
    have h := C.toCycles_i (i + 1) i
    exact congrArg (fun f => f.hom x) h
  constructor
  · intro hy
    have : y ∈ LinearMap.range (C.toCycles (i + 1) i).hom := by
      rw [hker]; exact hy
    obtain ⟨x, rfl⟩ := this
    exact ⟨x, (hti x).symm⟩
  · rintro ⟨x, hx⟩
    have : y = (C.toCycles (i + 1) i).hom x :=
      iCycles_injective C i (by rw [hti, hx])
    have hmem : y ∈ LinearMap.range (C.toCycles (i + 1) i).hom := ⟨x, this.symm⟩
    rw [hker] at hmem
    exact hmem

end Torsion

end Bridge
