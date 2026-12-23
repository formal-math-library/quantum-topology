/-
The traces of the elements `K_ν` on the Weyl modules of the restricted quantum group.
-/
import Canon.Lemmas.RootSystem.WeylCharacterValue
import Canon.Lemmas.Tilting.Character.Trace
import Canon.Lemmas.Tilting.Ribbon.WeylLattice

/-!
# The traces of `K_ν` on a Weyl module

Let `C` be a Cartan datum of finite type, `ζ` a unit of a field `k` and `x` a dominant weight.
The Weyl module of highest weight `x` is finite-dimensional of type 1, so the trace of `K_ν` on
it is the value of its formal character at `ν`.  The statement below takes as a hypothesis that
this formal character is the Weyl character of `x`.

* `Tilting.trace_K_weylModule_of_character_eq`: the trace of `K_ν` is the value of the Weyl
  character at `e^μ ↦ ζ ^ (μ | ν)`.
-/

universe u

namespace Tilting

open QuantumGroup

variable {I : Type*} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] (ζ : kˣ)

/-- The trace of `K_ν` on the Weyl module of a dominant highest weight `x`, when the formal
character of the module is the Weyl character of `x`: the value of the Weyl character at
`e^μ ↦ ζ ^ (μ | ν)`. -/
theorem trace_K_weylModule_of_character_eq (hC : C.IsFiniteType) {x : I → ℤ}
    (hx : C.IsDominant x)
    (hchar : RestrictedUq.character (WeylModule.action C k ζ x) = C.weylCharacter x)
    (ν : I →₀ ℤ) :
    LinearMap.trace k (WeylModule C k ζ x)
        (WeylModule.action C k ζ x (RestrictedUq.K (RootDatum.rootLattice C) k ζ ν)) =
      ∑ᶠ μ : I → ℤ, ((C.weylCharacter x).coeff μ : k) * ((ζ ^ C.weight μ ν : kˣ) : k) := by
  have := finite_weylModule C hC ζ hx
  rw [RestrictedUq.trace_K_eq_finsum _ (WeylModule.isTypeOne C k ζ x), hchar]

end Tilting
