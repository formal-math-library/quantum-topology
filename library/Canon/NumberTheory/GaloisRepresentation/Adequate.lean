import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.LinearAlgebra.Trace
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
import Mathlib.RepresentationTheory.Subrepresentation

open CategoryTheory

universe u

variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]

namespace Representation

variable {G : Type*} [Group G]

/-- `ad⁰ ρ`: for a representation `ρ` of `G` on `V`, the endomorphisms of `V` of trace zero, a
subrepresentation of `ad ρ = Representation.linHom ρ ρ` (`G` acting on `End(V)` by conjugation
`f ↦ ρ g ∘ f ∘ ρ g⁻¹`, which preserves the trace).

See more: J. Thorne, On the automorphy of l-adic Galois representations with small residual image
(2012).
Catalogue: nt-def-adequate-subgroup. -/
noncomputable def adZero (ρ : Representation k G V) : Subrepresentation (linHom ρ ρ) where
  toSubmodule := LinearMap.ker (LinearMap.trace k V)
  apply_mem_toSubmodule g f hf := by
    rw [LinearMap.mem_ker] at hf ⊢
    rw [linHom_apply, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp,
      LinearMap.trace_mul_comm (R := k) (M := V) (ρ g), mul_assoc, ← map_mul ρ, inv_mul_cancel,
      map_one, mul_one, hf]

end Representation

namespace Subgroup

/-- The tautological representation of a subgroup `H ≤ GL(V)` on `V`: `h ∈ H` acts as the
linear automorphism `h` itself. An alias of Mathlib's `Representation.ofDistribMulAction k H V`
(`H` acts on `V` through the units of `Module.End k V`), kept as a name for readability.

See more: J. Thorne, On the automorphy of l-adic Galois representations with small residual image
(2012).
Catalogue: nt-def-adequate-subgroup. -/
def glRep (H : Subgroup (LinearMap.GeneralLinearGroup k V)) : Representation k H V :=
  Representation.ofDistribMulAction k H V

/-- A subgroup `H` of `GL(V)`, `V` a finite-dimensional vector space over a field `k`, is
*adequate* (Thorne) when `V ≠ 0`, `H⁰(H, ad⁰ V) = 0`, `H¹(H, ad V) = 0`, and `End(V)` is
spanned over `k` by the semisimple elements of `H`. Here `ad V = End(V)` with `H` acting by
conjugation and `ad⁰ V` is its trace-zero part. The clause `H⁰(H, ad⁰ V) = 0` forces
`char k ∤ dim V`; the spanning clause and `V ≠ 0` make `V` absolutely irreducible.

See more: J. Thorne, On the automorphy of l-adic Galois representations with small residual image
(2012).
Catalogue: nt-def-adequate-subgroup. -/
structure IsAdequate [FiniteDimensional k V] (H : Subgroup (LinearMap.GeneralLinearGroup k V)) :
    Prop where
  /-- `V ≠ 0` (part of the definition of adequacy). -/
  nontrivial : Nontrivial V
  /-- `H⁰(H, ad⁰ V) = 0`. -/
  isZero_H0_adZero : Limits.IsZero (groupCohomology (Rep.of H.glRep.adZero.toRepresentation) 0)
  /-- `H¹(H, ad V) = 0`. -/
  isZero_H1_ad :
    Limits.IsZero (groupCohomology (Rep.of (Representation.linHom H.glRep H.glRep)) 1)
  /-- `End(V)` is spanned over `k` by the semisimple elements of `H`. -/
  span_semisimple : Submodule.span k {f : Module.End k V |
    ∃ h ∈ H, ((h : LinearMap.GeneralLinearGroup k V) : Module.End k V) = f ∧ f.IsSemisimple} = ⊤

end Subgroup
