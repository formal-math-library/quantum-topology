/-
Linear maps on chains of given generators.
-/
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Linear maps on chains of given generators

## Main results

* `MonopoleFloer.eqOn_supported`: linear maps that agree on some generators.
* `MonopoleFloer.map_mem_supported`: the values of a linear map on chains of some generators.
-/

open Finsupp

namespace MonopoleFloer

variable {R G : Type*} [CommRing R] {s : Set G} {x : G →₀ R}

/-- Two linear maps which agree on the generators in `s` agree on the chains on `s`. -/
theorem eqOn_supported {M : Type*} [AddCommGroup M] [Module R M] {f g : (G →₀ R) →ₗ[R] M}
    (h : ∀ x ∈ s, f (single x 1) = g (single x 1)) (hx : x ∈ supported R R s) : f x = g x := by
  rw [supported_eq_span_single] at hx
  exact LinearMap.eqOn_span (by rintro _ ⟨y, hy, rfl⟩; exact h y hy) hx

/-- A linear map takes the chains on `s` to chains on `t` if it does so on the generators. -/
theorem map_mem_supported {G' : Type*} {t : Set G'} {f : (G →₀ R) →ₗ[R] (G' →₀ R)}
    (h : ∀ x ∈ s, f (single x 1) ∈ supported R R t) (hx : x ∈ supported R R s) :
    f x ∈ supported R R t := by
  suffices supported R R s ≤ (supported R R t).comap f from this hx
  rw [supported_eq_span_single, Submodule.span_le]
  rintro _ ⟨y, hy, rfl⟩
  exact h y hy

end MonopoleFloer
