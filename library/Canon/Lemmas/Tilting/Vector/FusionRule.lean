/-
The fusion rule of the vector representation in the category of a quantum group at a root of unity.
-/
import Canon.Lemmas.Tilting.Vector.ClosedAlcove
import Canon.Lemmas.Tilting.Vector.Multiplicity

/-!
# The fusion rule of the vector representation

Let `C` be the Cartan datum of a simple Lie algebra with standard coordinates in `ℤ ^ n`, and `ζ` a
complex unit with `ζ ^ 2` of order `ℓ` such that the Weyl alcove at `ℓ` contains `0`.  A unit vector
changes the pairing with the coroot of the upper wall of the alcove by at most `1`, unless it is the
root of the wall itself, so the summands of the tensor product of the vector representation with a
module of the alcove lie in the closed alcove.

* `Tilting.quantumGroupCategory.fusionCoeff_vector_of_minuscule`: when no simple root is a unit
  vector, the fusion coefficient of the vector representation with the simple object of a weight `x`
  is `1` at the weights `x + v` of the alcove, `v` a unit vector, and `0` at the others.
* `Tilting.quantumGroupCategory.fusionCoeff_vector_of_short`: the same when exactly one simple root
  `α_i` is a unit vector, with the further summand `x` if `⟨x, α_i^∨⟩` is not zero.
-/

open Matrix

namespace QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- The multiplicity of a simple module in a tensor product does not depend on the order of the
factors. -/
theorem IsFiniteType.tensorMultiplicity_swap (hC : C.IsFiniteType) {x y : I → ℤ}
    (hx : C.IsDominant x) (hy : C.IsDominant y) (z : I → ℤ) :
    C.tensorMultiplicity x y z = C.tensorMultiplicity y x z := by
  rw [← C.weylMultiplicity_weylCharacter_mul hC hx hy, mul_comm,
    C.weylMultiplicity_weylCharacter_mul hC hy hx]

/-- A weight that is not dominant has multiplicity zero in every tensor product. -/
theorem isDominant_of_tensorMultiplicity_ne_zero {x y z : I → ℤ}
    (h : C.tensorMultiplicity x y z ≠ 0) : C.IsDominant z := by
  by_contra hz
  exact h (if_neg fun h => hz h.2.2)

namespace StandardCoordinates

variable {n : ℕ} (K : C.StandardCoordinates n)

/-- A weight `x` of the Weyl alcove plus the weight of a unit vector `v` lies in the closed alcove,
unless `v` is the root of the upper wall. -/
theorem corootPairing_add_weight_le (hC : C.IsSimple) {ℓ : ℕ} {x : I → ℤ} (hx : x ∈ C.alcove ℓ)
    {v : Fin n → ℤ} (hv : v ⬝ᵥ v = 1)
    (hβ : v = K.vector (C.alcoveRoot ℓ) →
      C.corootPairing (C.alcoveRoot ℓ) (x + C.rho) + 2 ≤ C.alcoveLevel ℓ) :
    C.corootPairing (C.alcoveRoot ℓ) (x + K.weight v + C.rho) ≤ C.alcoveLevel ℓ := by
  classical
  have hroot : C.alcoveRoot ℓ ∈ C.roots := (hC.isWallAt_alcoveRoot ℓ).1.1
  rw [add_right_comm, C.corootPairing_add_of_mem_roots hroot]
  rw [alcove_eq_alcoveOf] at hx
  have hlt := hx.2.2.2
  rcases K.corootPairing_weight_le_one hC.2.1 hroot hv with h | h
  · omega
  · have h1 := hβ h
    have h2 := K.corootPairing_weight_mul hC.2.1 hroot v
    rw [← h, hv] at h2
    omega

end StandardCoordinates

end QuantumGroup.CartanDatum

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} (ζ : ℂˣ) {n : ℕ}
  (K : C.StandardCoordinates n) (hC : C.IsSimple)
  (h0 : (0 : I → ℤ) ∈ C.alcove (orderOf (ζ ^ 2)))
  (hinj : Function.Injective K.weight) {e : Fin n → ℤ} (he : e ⬝ᵥ e = 1)
  (hdom : ∀ v, v ⬝ᵥ v = 1 → C.IsDominant (K.weight v) → v = e)
  (hea : K.weight e ∈ C.alcove (orderOf (ζ ^ 2)))
  {x z : I → ℤ} (hx : x ∈ C.alcove (orderOf (ζ ^ 2))) (hz : z ∈ C.alcove (orderOf (ζ ^ 2)))
  {Tx Te Tz : (quantumGroupCategory.tilting C ζ).FullSubcategory}
  (hTx : IsIndecomposableTilting C ζ x Tx.obj)
  (hTe : IsIndecomposableTilting C ζ (K.weight e) Te.obj)
  (hTz : IsIndecomposableTilting C ζ z Tz.obj)
include hC h0 hinj he hdom hea hx hz hTx hTe hTz

open scoped Classical in
/-- **The fusion rule of a minuscule vector representation.** -/
theorem quantumGroupCategory.fusionCoeff_vector_of_minuscule
    (hK : ∀ i, K.root i ⬝ᵥ K.root i ≠ 1) :
    TensorCat.fusionCoeff ℂ ((quantumGroupCategory.functor C ζ).obj Tx)
      ((quantumGroupCategory.functor C ζ).obj Te) ((quantumGroupCategory.functor C ζ).obj Tz) =
      if ∃ v, v ⬝ᵥ v = 1 ∧ z = x + K.weight v then 1 else 0 := by
  have hxd := C.isDominant_of_mem_alcove hx
  have hed := C.isDominant_of_mem_alcove hea
  have hmul : ∀ κ, C.IsDominant κ → C.tensorMultiplicity x (K.weight e) κ =
      if ∃ v, v ⬝ᵥ v = 1 ∧ κ = x + K.weight v then 1 else 0 := fun κ hκ => by
    rw [hC.1.tensorMultiplicity_swap hxd hed,
      K.tensorMultiplicity_of_minuscule hC.1 hinj he hed hdom hK hxd hκ]
  have h := quantumGroupCategory.fusionCoeff_eq_tensorMultiplicity C ζ hC h0 hx hea hz
    (fun κ hκ => by
      have hκ' := hκ
      rw [hmul κ (CartanDatum.isDominant_of_tensorMultiplicity_ne_zero hκ)] at hκ'
      obtain ⟨v, hv, rfl⟩ := not_not.1 fun h => hκ' (if_neg h)
      refine K.corootPairing_add_weight_le hC hx hv fun hβ => ?_
      obtain ⟨i, hi⟩ := K.exists_vector_dotProduct_eq hC.2.1 (hC.isWallAt_alcoveRoot _).1.1
      exact absurd (hi.symm.trans (hβ ▸ hv)) (hK i)) hTx hTe hTz
  rw [hmul z (C.isDominant_of_mem_alcove hz)] at h
  split_ifs at h ⊢
  · exact_mod_cast h
  · exact_mod_cast h

open scoped Classical in
/-- **The fusion rule of the vector representation with one short simple root.**  The weight `x` is
required not to be next to the upper wall when this is the wall of a unit vector. -/
theorem quantumGroupCategory.fusionCoeff_vector_of_short {i : I}
    (hi : K.root i ⬝ᵥ K.root i = 1) (hK : ∀ j, j ≠ i → K.root j ⬝ᵥ K.root j ≠ 1)
    (hxw : K.vector (C.alcoveRoot (orderOf (ζ ^ 2))) ⬝ᵥ
        K.vector (C.alcoveRoot (orderOf (ζ ^ 2))) = 1 →
      C.corootPairing (C.alcoveRoot (orderOf (ζ ^ 2))) (x + C.rho) + 2 ≤
        C.alcoveLevel (orderOf (ζ ^ 2))) :
    TensorCat.fusionCoeff ℂ ((quantumGroupCategory.functor C ζ).obj Tx)
      ((quantumGroupCategory.functor C ζ).obj Te) ((quantumGroupCategory.functor C ζ).obj Tz) =
      if (∃ v, v ⬝ᵥ v = 1 ∧ z = x + K.weight v) ∨ z = x ∧ x i ≠ 0 then 1 else 0 := by
  have hxd := C.isDominant_of_mem_alcove hx
  have hed := C.isDominant_of_mem_alcove hea
  have hmul : ∀ κ, C.IsDominant κ → C.tensorMultiplicity x (K.weight e) κ =
      if (∃ v, v ⬝ᵥ v = 1 ∧ κ = x + K.weight v) ∨ κ = x ∧ x i ≠ 0 then 1 else 0 := fun κ hκ => by
    rw [hC.1.tensorMultiplicity_swap hxd hed,
      K.tensorMultiplicity_of_short hC.1 hinj he hed hdom hi hK hxd hκ]
  have h := quantumGroupCategory.fusionCoeff_eq_tensorMultiplicity C ζ hC h0 hx hea hz
    (fun κ hκ => by
      have hκ' := hκ
      rw [hmul κ (CartanDatum.isDominant_of_tensorMultiplicity_ne_zero hκ)] at hκ'
      rcases not_not.1 fun h => hκ' (if_neg h) with ⟨v, hv, rfl⟩ | ⟨rfl, -⟩
      · exact K.corootPairing_add_weight_le hC hx hv fun hβ => hxw (hβ ▸ hv)
      · rw [CartanDatum.alcove_eq_alcoveOf] at hx
        exact hx.2.2.2.le) hTx hTe hTz
  rw [hmul z (C.isDominant_of_mem_alcove hz)] at h
  split_ifs at h ⊢
  · exact_mod_cast h
  · exact_mod_cast h

end Tilting
