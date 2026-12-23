/-
Operators on the quotient of a module by the left kernel of a bilinear pairing.
-/
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.BilinearMap

/-!
# Descent of a module structure to the quotient by the kernel of a pairing

Let `B : S →ₗ[R] T →ₗ[R] P` be a bilinear pairing.  Its left kernel is `LinearMap.ker B`, the
submodule of all `u` with `B u v = 0` for every `v`.  An endomorphism `f` of `S` that has an
adjoint with respect to `B`, that is a map `g : T → T` with `B (f u) v = B u (g v)`, preserves
the left kernel and so acts on the quotient `S ⧸ LinearMap.ker B`.  If an `R`-algebra `K` acts on
`S` by endomorphisms that all have adjoints, the quotient becomes a `K`-module: there is an
algebra homomorphism from `K` to the endomorphisms of the quotient that is compatible with the
action on `S` (`WRT.exists_algHom_quotient_ker`).

This is the algebraic step in the construction of the spaces of a topological quantum field
theory as quotients of skein modules by the kernel of a pairing.
-/

namespace WRT

variable {R K S T P : Type*} [CommRing R] [Ring K] [Algebra R K]
  [AddCommGroup S] [Module R S] [AddCommGroup T] [Module R T] [AddCommGroup P] [Module R P]

/-- An endomorphism `f` of `S` with an adjoint `g` for the pairing `B`, in the sense that
`B (f u) v = B u (g v)` for all `u` and `v`, maps the left kernel of `B` into itself. -/
theorem ker_le_comap_of_adjoint (B : S →ₗ[R] T →ₗ[R] P) (f : S →ₗ[R] S) (g : T → T)
    (h : ∀ u v, B (f u) v = B u (g v)) :
    LinearMap.ker B ≤ (LinearMap.ker B).comap f := by
  intro u hu
  rw [Submodule.mem_comap, LinearMap.mem_ker]
  ext v
  rw [h u v, LinearMap.mem_ker.mp hu]
  rfl

/-- The endomorphism of the quotient `S ⧸ LinearMap.ker B` induced by an endomorphism of `S`
that has an adjoint for the pairing `B`. -/
noncomputable def quotKerMap (B : S →ₗ[R] T →ₗ[R] P) (f : S →ₗ[R] S)
    (h : ∃ g : T → T, ∀ u v, B (f u) v = B u (g v)) :
    (S ⧸ LinearMap.ker B) →ₗ[R] (S ⧸ LinearMap.ker B) :=
  (LinearMap.ker B).mapQ (LinearMap.ker B) f
    (ker_le_comap_of_adjoint B f h.choose h.choose_spec)

/-- The induced endomorphism of the quotient sends the class of `u` to the class of `f u`. -/
@[simp]
theorem quotKerMap_mk (B : S →ₗ[R] T →ₗ[R] P) (f : S →ₗ[R] S)
    (h : ∃ g : T → T, ∀ u v, B (f u) v = B u (g v)) (u : S) :
    quotKerMap B f h (Submodule.Quotient.mk u) = Submodule.Quotient.mk (f u) :=
  rfl

/-- Let the algebra `K` act on `S` through a bilinear map `act`, unitally and multiplicatively,
and let every `act x` have an adjoint for the pairing `B`.  Then there is an algebra homomorphism
from `K` to the endomorphisms of `S ⧸ LinearMap.ker B` which sends `x` to the operator
`[u] ↦ [act x u]`. -/
theorem exists_algHom_quotient_ker (B : S →ₗ[R] T →ₗ[R] P) (act : K →ₗ[R] S →ₗ[R] S)
    (h_one : ∀ u, act 1 u = u) (h_mul : ∀ x y u, act (x * y) u = act x (act y u))
    (h_adj : ∀ x, ∃ g : T → T, ∀ u v, B (act x u) v = B u (g v)) :
    ∃ ρ : K →ₐ[R] Module.End R (S ⧸ LinearMap.ker B),
      ∀ x u, ρ x (Submodule.Quotient.mk u) = Submodule.Quotient.mk (act x u) := by
  refine ⟨AlgHom.ofLinearMap
    { toFun := fun x => quotKerMap B (act x) (h_adj x)
      map_add' := ?_
      map_smul' := ?_ } ?_ ?_, fun x u => rfl⟩
  · intro x y
    refine LinearMap.ext fun q => ?_
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp [quotKerMap_mk, map_add]
  · intro c x
    refine LinearMap.ext fun q => ?_
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp [quotKerMap_mk, map_smul]
  · refine LinearMap.ext fun q => ?_
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp [quotKerMap_mk, h_one]
  · intro x y
    refine LinearMap.ext fun q => ?_
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp [quotKerMap_mk, h_mul]

end WRT
