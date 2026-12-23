import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.Topology.Sheaves.Presheaf

/-!
# The Lie algebra of the group of a based root datum

The derivations of the operators and of the cocharacters are the whole Lie algebra. The operators
have a triangular decomposition, so a derivation of weight zero moves each simple root vector
along its own line; after subtracting a vector of the torus it centralises the operators.
-/

noncomputable section

open Function

attribute [local instance 100] LieRing.ofAssociativeRing

namespace SatakePackage.RootPairing.Base

universe u

variable {ι X Y : Type u} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}
  {k : Type u} [Field k] {b : P.Base}

/-- Additive maps to a field of characteristic zero take arbitrary values on the simple roots. -/
theorem exists_addMonoidHom_root [CharZero k] (a : b.support → k) :
    ∃ l : X →+ k, ∀ i : b.support, l (P.root i) = a i := by
  classical
  let _ : DivisibleBy k ℤ :=
    { div := fun x n => x / (n : k)
      div_zero := fun x => by simp
      div_cancel := fun {n} x hn => by
        rw [zsmul_eq_mul, mul_div_cancel₀ x (Int.cast_ne_zero.2 hn)] }
  let φ : (b.support →₀ ℤ) →+ X :=
    (Finsupp.linearCombination ℤ fun i : b.support => P.root i).toAddMonoidHom
  have hφ : Injective φ :=
    LinearIndependent.finsuppLinearCombination_injective b.linearIndepOn_root
  let g : (b.support →₀ ℤ) →+ k := Finsupp.liftAddHom fun i => (zmultiplesHom k) (a i)
  obtain ⟨l, hl⟩ := (Module.Baer.of_divisible k).extension_property_addMonoidHom φ hφ g
  refine ⟨l, fun i => ?_⟩
  have h := DFunLike.congr_fun hl (Finsupp.single i 1)
  simpa [φ, g] using h

end SatakePackage.RootPairing.Base
