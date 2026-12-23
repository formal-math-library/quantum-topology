/-
The double braiding of the natural module of quantum `sl₂` on the tensors of its basis vectors.
-/
import Canon.Lemmas.Tilting.RankOneRibbon
import Canon.Lemmas.Tilting.TwistBalanced
import Canon.Lemmas.Tilting.RankOneMonoidal
import Canon.Lemmas.Tilting.RankOneTilting
import Canon.Lemmas.Tilting.RankOneSpherical
import Canon.Lemmas.Tilting.RankOneBraided
import Canon.Lemmas.Tilting.RankOneTwist
import Canon.Lemmas.TensorCat.TwistKink
import Canon.Lemmas.TensorCat.QuotientRibbonTrace

/-!
# The double braiding of the natural module of quantum `sl₂`

For quantum `sl₂` at `q = s ^ 2` over a field of characteristic zero, `W` the natural module,
`c` its braiding with itself and `v₀`, `v₁` its basis:

* `Tilting.natural_twist_tensorRep`: the twist of `W ⊗ W` is `s ^ 6` times `c ∘ c`, so the
  balancing of any twist that acts as the R-matrix's fixes the double braiding;
* `Tilting.natural_hw_tmul_hw_ne_zero`, `Tilting.natural_doubleBraiding_hw_hw`: `c ∘ c`
  multiplies `v₀ ⊗ v₀`, which is not zero, by `s ^ 2`;
* `Tilting.natural_doubleBraiding_hw_low`, `Tilting.natural_doubleBraiding_low_hw`: its values
  on the other two mixed tensors.
-/

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory TensorProduct

variable {k : Type} [Field k] [Algebra ℚ k] (s : kˣ)

/-- The twist of the tensor square of the natural module of quantum `sl₂` at `q = s ^ 2` is
`s ^ 6` times the double braiding. -/
theorem natural_twist_tensorRep :
    RestrictedUq.twist (CartanDatum.typeA 1) s
        (Hopf.tensorRep (WeylModule.action (CartanDatum.typeA 1) k (s ^ (CartanDatum.typeA 1).index)
            (fun _ => ((1 : ℕ) : ℤ))) (WeylModule.action (CartanDatum.typeA 1) k (s ^
            (CartanDatum.typeA 1).index) (fun _ => ((1 : ℕ) : ℤ)))) [0] =
      (s : k) ^ 6 • ((RestrictedUq.braiding (CartanDatum.typeA 1) s (WeylModule.action
          (CartanDatum.typeA 1) k (s ^ (CartanDatum.typeA 1).index) (fun _ => ((1 : ℕ) : ℤ)))
          (WeylModule.action (CartanDatum.typeA 1) k (s ^ (CartanDatum.typeA 1).index) (fun _ => ((1
          : ℕ) : ℤ))) [0]) ∘ₗ (RestrictedUq.braiding (CartanDatum.typeA 1) s (WeylModule.action
          (CartanDatum.typeA 1) k (s ^ (CartanDatum.typeA 1).index) (fun _ => ((1 : ℕ) : ℤ)))
          (WeylModule.action (CartanDatum.typeA 1) k (s ^ (CartanDatum.typeA 1).index) (fun _ => ((1
          : ℕ) : ℤ))) [0])) := by
  have : Module.Finite k (WeylModule (CartanDatum.typeA 1) k (s ^ (CartanDatum.typeA 1).index) (fun
      _ => ((1 : ℕ) : ℤ))) :=
    Module.Finite.equiv (WeylModule.rankOneCoord (CartanDatum.typeA 1) k (s ^ (CartanDatum.typeA
        1).index) (fun _ => ((1 : ℕ) : ℤ)) 1 rfl).symm
  have h := RestrictedUq.twist_typeA_one_tensorRep s
    (isTypeOne_weylModule_of_unique (CartanDatum.typeA 1) k (s ^ (CartanDatum.typeA 1).index) (fun _
        => ((1 : ℕ) : ℤ)) 1 rfl)
    (isTypeOne_weylModule_of_unique (CartanDatum.typeA 1) k (s ^ (CartanDatum.typeA 1).index) (fun _
        => ((1 : ℕ) : ℤ)) 1 rfl)
  refine h.trans ?_
  rw [RestrictedUq.twist_typeA_one_natural k s (fun _ => ((1 : ℕ) : ℤ)) Nat.cast_one]
  refine LinearMap.ext fun t => ?_
  rw [show (1 : Module.End k (WeylModule (CartanDatum.typeA 1) k (s ^ (CartanDatum.typeA 1).index)
      (fun _ => ((1 : ℕ) : ℤ)))) = LinearMap.id from rfl,
    TensorProduct.map_smul_left, TensorProduct.map_smul_right, TensorProduct.map_id, smul_smul,
    ← pow_add]
  rfl

omit [Algebra ℚ k] in
/-- The double braiding of the natural module multiplies `v₀ ⊗ v₀` by `s ^ 2`. -/
theorem natural_doubleBraiding_hw_hw :
    (RestrictedUq.braiding (CartanDatum.typeA 1) s (WeylModule.action (CartanDatum.typeA 1) k (s ^
        (CartanDatum.typeA 1).index) (fun _ => ((1 : ℕ) : ℤ))) (WeylModule.action (CartanDatum.typeA
        1) k (s ^ (CartanDatum.typeA 1).index) (fun _ => ((1 : ℕ) : ℤ))) [0])
        ((RestrictedUq.braiding (CartanDatum.typeA 1) s (WeylModule.action (CartanDatum.typeA 1) k
        (s ^ (CartanDatum.typeA 1).index) (fun _ => ((1 : ℕ) : ℤ))) (WeylModule.action
        (CartanDatum.typeA 1) k (s ^ (CartanDatum.typeA 1).index) (fun _ => ((1 : ℕ) : ℤ))) [0])
        ((WeylModule.highestWeightVector (CartanDatum.typeA 1) k (s ^ (CartanDatum.typeA 1).index)
        (fun _ => ((1 : ℕ) : ℤ))) ⊗ₜ[k] (WeylModule.highestWeightVector (CartanDatum.typeA 1) k (s ^
        (CartanDatum.typeA 1).index) (fun _ => ((1 : ℕ) : ℤ))))) = (s : k) ^ 2 •
        ((WeylModule.highestWeightVector (CartanDatum.typeA 1) k (s ^ (CartanDatum.typeA 1).index)
        (fun _ => ((1 : ℕ) : ℤ))) ⊗ₜ[k] (WeylModule.highestWeightVector (CartanDatum.typeA 1) k (s ^
        (CartanDatum.typeA 1).index) (fun _ => ((1 : ℕ) : ℤ)))) := by
  rw [RestrictedUq.braiding_typeA_one_natural_hw_hw k s (fun _ => ((1 : ℕ) : ℤ)) Nat.cast_one,
      map_smul,
    RestrictedUq.braiding_typeA_one_natural_hw_hw k s (fun _ => ((1 : ℕ) : ℤ)) Nat.cast_one,
        smul_smul, sq]

omit [Algebra ℚ k] in
/-- The tensor square of the highest weight vector of the natural module is not zero. -/
theorem natural_hw_tmul_hw_ne_zero : (WeylModule.highestWeightVector (CartanDatum.typeA 1) k (s ^
    (CartanDatum.typeA 1).index) (fun _ => ((1 : ℕ) : ℤ))) ⊗ₜ[k] (WeylModule.highestWeightVector
    (CartanDatum.typeA 1) k (s ^ (CartanDatum.typeA 1).index) (fun _ => ((1 : ℕ) : ℤ))) ≠ (0 : _
    ⊗[k] WeylModule (CartanDatum.typeA 1) k (s ^ (CartanDatum.typeA 1).index) (fun _ => ((1 : ℕ) :
    ℤ))) := by
  intro h
  have := congrArg (WeylModule.naturalTensorCoord (CartanDatum.typeA 1) k (s ^ (CartanDatum.typeA
      1).index) (fun _ => ((1 : ℕ) : ℤ)) Nat.cast_one 0 0) h
  simp [WeylModule.naturalTensorCoord_tmul, WeylModule.naturalCoord_highestWeightVector] at this

omit [Algebra ℚ k] in
/-- The double braiding of the natural module on `v₀ ⊗ v₁`. -/
theorem natural_doubleBraiding_hw_low :
    (RestrictedUq.braiding (CartanDatum.typeA 1) s (WeylModule.action (CartanDatum.typeA 1) k (s ^
        (CartanDatum.typeA 1).index) (fun _ => ((1 : ℕ) : ℤ))) (WeylModule.action (CartanDatum.typeA
        1) k (s ^ (CartanDatum.typeA 1).index) (fun _ => ((1 : ℕ) : ℤ))) [0])
        ((RestrictedUq.braiding (CartanDatum.typeA 1) s (WeylModule.action (CartanDatum.typeA 1) k
        (s ^ (CartanDatum.typeA 1).index) (fun _ => ((1 : ℕ) : ℤ))) (WeylModule.action
        (CartanDatum.typeA 1) k (s ^ (CartanDatum.typeA 1).index) (fun _ => ((1 : ℕ) : ℤ))) [0])
        ((WeylModule.highestWeightVector (CartanDatum.typeA 1) k (s ^ (CartanDatum.typeA 1).index)
        (fun _ => ((1 : ℕ) : ℤ))) ⊗ₜ[k] (WeylModule.lowVector (CartanDatum.typeA 1) k (s ^
        (CartanDatum.typeA 1).index) (fun _ => ((1 : ℕ) : ℤ))))) = ((s⁻¹ : kˣ) : k) ^ 2 •
        ((WeylModule.highestWeightVector (CartanDatum.typeA 1) k (s ^ (CartanDatum.typeA 1).index)
        (fun _ => ((1 : ℕ) : ℤ))) ⊗ₜ[k] (WeylModule.lowVector (CartanDatum.typeA 1) k (s ^
        (CartanDatum.typeA 1).index) (fun _ => ((1 : ℕ) : ℤ)))) +
      (((s⁻¹ : kˣ) : k) * ((s : k) - ((s⁻¹ : kˣ) : k) ^ 3)) • ((WeylModule.lowVector
          (CartanDatum.typeA 1) k (s ^ (CartanDatum.typeA 1).index) (fun _ => ((1 : ℕ) : ℤ))) ⊗ₜ[k]
          (WeylModule.highestWeightVector (CartanDatum.typeA 1) k (s ^ (CartanDatum.typeA 1).index)
          (fun _ => ((1 : ℕ) : ℤ)))) := by
  rw [RestrictedUq.braiding_typeA_one_natural_hw_low k s (fun _ => ((1 : ℕ) : ℤ)) Nat.cast_one,
      map_smul,
    RestrictedUq.braiding_typeA_one_natural_low_hw k s (fun _ => ((1 : ℕ) : ℤ)) Nat.cast_one,
        smul_add, smul_smul,
    smul_smul, sq]

omit [Algebra ℚ k] in
/-- The double braiding of the natural module on `v₁ ⊗ v₀`. -/
theorem natural_doubleBraiding_low_hw :
    (RestrictedUq.braiding (CartanDatum.typeA 1) s (WeylModule.action (CartanDatum.typeA 1) k (s ^
        (CartanDatum.typeA 1).index) (fun _ => ((1 : ℕ) : ℤ))) (WeylModule.action (CartanDatum.typeA
        1) k (s ^ (CartanDatum.typeA 1).index) (fun _ => ((1 : ℕ) : ℤ))) [0])
        ((RestrictedUq.braiding (CartanDatum.typeA 1) s (WeylModule.action (CartanDatum.typeA 1) k
        (s ^ (CartanDatum.typeA 1).index) (fun _ => ((1 : ℕ) : ℤ))) (WeylModule.action
        (CartanDatum.typeA 1) k (s ^ (CartanDatum.typeA 1).index) (fun _ => ((1 : ℕ) : ℤ))) [0])
        ((WeylModule.lowVector (CartanDatum.typeA 1) k (s ^ (CartanDatum.typeA 1).index) (fun _ =>
        ((1 : ℕ) : ℤ))) ⊗ₜ[k] (WeylModule.highestWeightVector (CartanDatum.typeA 1) k (s ^
        (CartanDatum.typeA 1).index) (fun _ => ((1 : ℕ) : ℤ))))) =
      (((s : k) - ((s⁻¹ : kˣ) : k) ^ 3) * ((s⁻¹ : kˣ) : k)) • ((WeylModule.highestWeightVector
          (CartanDatum.typeA 1) k (s ^ (CartanDatum.typeA 1).index) (fun _ => ((1 : ℕ) : ℤ))) ⊗ₜ[k]
          (WeylModule.lowVector (CartanDatum.typeA 1) k (s ^ (CartanDatum.typeA 1).index) (fun _ =>
          ((1 : ℕ) : ℤ)))) +
      (((s⁻¹ : kˣ) : k) ^ 2 + ((s : k) - ((s⁻¹ : kˣ) : k) ^ 3) ^ 2) • ((WeylModule.lowVector
          (CartanDatum.typeA 1) k (s ^ (CartanDatum.typeA 1).index) (fun _ => ((1 : ℕ) : ℤ))) ⊗ₜ[k]
          (WeylModule.highestWeightVector (CartanDatum.typeA 1) k (s ^ (CartanDatum.typeA 1).index)
          (fun _ => ((1 : ℕ) : ℤ)))) := by
  rw [RestrictedUq.braiding_typeA_one_natural_low_hw k s (fun _ => ((1 : ℕ) : ℤ)) Nat.cast_one,
      map_add, map_smul,
    map_smul, RestrictedUq.braiding_typeA_one_natural_low_hw k s (fun _ => ((1 : ℕ) : ℤ))
        Nat.cast_one,
    RestrictedUq.braiding_typeA_one_natural_hw_low k s (fun _ => ((1 : ℕ) : ℤ)) Nat.cast_one]
  module

end Tilting
