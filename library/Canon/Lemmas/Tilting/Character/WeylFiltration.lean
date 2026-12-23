/-
The formal character of a module with a filtration by Weyl modules.
-/
import Canon.Lemmas.Tilting.Character.Filtration
import Canon.Lemmas.Tilting.Character.Weyl

/-!
# The character of a module with a Weyl filtration

The formal character of a finite-dimensional module of type 1 over the restricted quantum group
which has a filtration by Weyl modules of dominant highest weights is the sum of the Weyl
characters of the highest weights of the factors: the formal character is additive on
filtrations (`Tilting.exists_character_eq_sum_of_hasFiltration_of`) and the formal character of
a Weyl module is the Weyl character (`Tilting.character_weylModule`).

* `Tilting.exists_character_eq_sum_of_hasFiltration`: the formal character of a module with a
  filtration by Weyl modules.
-/

namespace Tilting

open QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type*} [Field k]
  (ζ : kˣ)

/-- The formal character of a representation of type 1 with a filtration by Weyl modules of
highest weights in a set `p` of dominant weights is the sum of the Weyl characters of a finite
family of weights in `p`, the highest weights of the factors. -/
theorem exists_character_eq_sum_of_hasFiltration (hC : C.IsFiniteType)
    (p : (I → ℤ) → Prop) (hp : ∀ y, p y → C.IsDominant y)
    (M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ))
    (hM : RestrictedUq.IsTypeOne M.ρ)
    (h : letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) M.V :=
        Module.compHom M.V M.ρ.toRingHom
      HasFiltration (RestrictedUq (RootDatum.rootLattice C) k ζ)
        (fun y : {y : I → ℤ // p y} => WeylModule C k ζ y.1) M.V) :
    ∃ (n : ℕ) (y : Fin n → I → ℤ), (∀ j, p (y j)) ∧
      RestrictedUq.character M.ρ = ∑ j, C.weylCharacter (y j) :=
  exists_character_eq_sum_of_hasFiltration_of C ζ p
    (fun y hy => character_weylModule C ζ hC (hp y hy)) M hM h

end Tilting
