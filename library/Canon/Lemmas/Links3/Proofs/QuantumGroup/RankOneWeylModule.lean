/-
Weyl modules of quantum `sl₂`.
-/
import Canon.Bridge.Proofs.QuantumGroup.WeylModules
import Canon.Bridge.Proofs.QuantumLie.TypeA
import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.Simple

/-!
# Weyl modules of quantum `sl₂`

At a unit `ζ` of a field of characteristic zero, the Weyl module `rankOneWeyl ζ j` of the proofs is
the official Weyl module `Tilting.WeylModule` of highest weight `j` for the Cartan datum of type
`A₁`.  The two quantum groups are identified by `QuantumGroup.RestrictedUq.otherEquiv`, which takes
`E^(n)`, `F^(n)` and `K` to `E^(n)`, `F^(n)` and `K`.

## Main result

* `Published3.Links.existsUnique_weylModule_equiv_rankOneWeyl`
-/

noncomputable section

open Canon.LusztigSpecialisation QuantumGroup

namespace Published3.Links

/-- **The Weyl modules of quantum `sl₂` agree.**  There is exactly one linear bijection from the
official Weyl module of highest weight `j` onto that of the proofs that takes the highest weight
vector to the highest weight vector and respects the action of the quantum group. -/
theorem existsUnique_weylModule_equiv_rankOneWeyl {k : Type} [Field k] [CharZero k] (ζ : kˣ)
    (j : ℕ) :
    ∃! e : Tilting.WeylModule (CartanDatum.typeA 1) k ζ (fun _ => (j : ℤ)) ≃ₗ[k] rankOneWeyl ζ j,
      e (Tilting.WeylModule.highestWeightVector (CartanDatum.typeA 1) k ζ fun _ => (j : ℤ)) =
          rankOneTop ζ j ∧
        ∀ u w, e (u • w) =
          (rankOneWeyl ζ j).action (RestrictedUq.otherEquiv (CartanDatum.typeA 1) k ζ u) (e w) := by
  obtain ⟨e, he⟩ := Tilting.exists_weylModuleOtherEquiv (CartanDatum.typeA 1) k ζ fun _ => j
  refine ⟨e, he, fun e' he' => LinearEquiv.ext fun w => ?_⟩
  obtain ⟨u, rfl⟩ := Submodule.mem_span_singleton.1
    ((Tilting.WeylModule.span_highestWeightVector (CartanDatum.typeA 1) k ζ
      fun _ => (j : ℤ)).ge (Submodule.mem_top (x := w)))
  exact (he'.2 u _).trans ((congrArg _ (he'.1.trans he.1.symm)).trans (he.2 u _).symm)

end Published3.Links
