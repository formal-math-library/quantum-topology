/-
Orbit sums over the Weyl group from the characters of the Weyl modules.
-/
import Canon.Lemmas.Tilting.Linkage.WeylWeights
import Canon.Lemmas.RootSystem.OrbitSums
import Canon.QuantumGroup.RestrictedBraiding

/-!
# Orbit sums from the characters of the Weyl modules

Let `C` be a Cartan datum of finite type with Weyl group `W`, `k` a field of characteristic
zero and `s` a unit of `k`.  The weight multiplicities of the Weyl modules `Δ(ν)` at `ζ = s ^ D`
are invariant under `W`, the weight `ν` has multiplicity one and the other weights lie below
`ν` (`Canon.Lemmas.Tilting.Linkage.WeylWeights`), so that the sums against them determine the
orbit sums (`QuantumGroup.CartanDatum.IsFiniteType.finsum_weylGroup_eq_of_forall_finsum_eq`).

* `Tilting.finsum_weylGroup_eq_of_forall_finsum_eq`: for the characters
  `μ ↦ s ^ (2 D (μ, x + ρ))` of the weight lattice: if the scalars
  `χ_ν(x) = ∑_μ dim Δ(ν)_μ · s ^ (2 D (μ, x + ρ))` and `χ_ν(y)` agree for all dominant `ν`, then
  the sums over `W` of the characters of `x` and of `y` agree.
-/

namespace Tilting

open QuantumGroup

universe u

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  [Algebra ℚ k] (s : kˣ)

/-- If the scalars `χ_ν(x) = ∑_μ dim Δ(ν)_μ · s ^ (2 D (μ, x + ρ))` and `χ_ν(y)` agree for all
dominant `ν`, then the sums over the Weyl group of the characters `μ ↦ s ^ (2 D (μ, x + ρ))` and
`μ ↦ s ^ (2 D (μ, y + ρ))` of the weight lattice agree.  Here `Δ(ν)` is the Weyl module of
highest weight `ν` at `ζ = s ^ D`: its weight multiplicities are invariant under the Weyl group,
`ν` has multiplicity one and the other weights lie below `ν`. -/
theorem finsum_weylGroup_eq_of_forall_finsum_eq (hC : C.IsFiniteType) {x y : I → ℤ}
    (h : ∀ ν : I → ℤ, C.IsDominant ν →
      (∑ᶠ μ : I → ℤ, (Module.finrank k
          (RestrictedUq.weightSpace (WeylModule.action C k (s ^ C.index) ν) μ) : k) *
          ((s ^ (2 * C.scaledWeightForm μ (x + C.rho)) : kˣ) : k)) =
        ∑ᶠ μ : I → ℤ, (Module.finrank k
          (RestrictedUq.weightSpace (WeylModule.action C k (s ^ C.index) ν) μ) : k) *
          ((s ^ (2 * C.scaledWeightForm μ (y + C.rho)) : kˣ) : k))
    (μ : I → ℤ) :
    (∑ᶠ w : C.weylGroup, ((s ^ (2 * C.scaledWeightForm (w.1 μ) (x + C.rho)) : kˣ) : k)) =
      ∑ᶠ w : C.weylGroup, ((s ^ (2 * C.scaledWeightForm (w.1 μ) (y + C.rho)) : kˣ) : k) := by
  have : CharZero k := algebraRat.charZero k
  refine hC.finsum_weylGroup_eq_of_forall_finsum_eq
    (fun ν μ => Module.finrank k
      (RestrictedUq.weightSpace (WeylModule.action C k (s ^ C.index) ν) μ))
    (fun ν hν => ?_)
    (fun ν hν w hw μ => finrank_weightSpace_weylModule_apply C _ hC hν hw μ)
    (fun ν hν => finrank_weightSpace_weylModule_self C _ hC hν)
    (fun ν hν μ hμ => exists_of_finrank_weightSpace_weylModule_ne_zero C _ hC hν hμ)
    (fun μ => ((s ^ (2 * C.scaledWeightForm μ (x + C.rho)) : kˣ) : k))
    (fun μ => ((s ^ (2 * C.scaledWeightForm μ (y + C.rho)) : kˣ) : k)) h μ
  have := finite_weylModule C hC (s ^ C.index) hν
  refine (RestrictedUq.finite_setOf_weightSpace_ne_bot
    (WeylModule.action C k (s ^ C.index) ν)).subset fun μ hμ hbot => hμ ?_
  show Module.finrank k _ = 0
  rw [hbot, finrank_bot]

end Tilting
