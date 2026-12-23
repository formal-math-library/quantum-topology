/-
The exchange of the factors of a tensor product of chain complexes.
-/
import Canon.Lemmas.FieldTheoryResults.BlobAction.Pairing

/-!
# The exchange of factors

The two factors of a tensor product of chain complexes are exchanged with the sign of Koszul.

## Main definitions

* `StatementNotions.ChainPairing.swap X Y`: the map `X ⊗ Y ⟶ Y ⊗ X`.
-/

open CategoryTheory MonoidalCategory
open FieldTheoryResults.BlobAction

universe u

noncomputable section

namespace StatementNotions.ChainPairing

variable {R : Type u} [CommRing R]

/-- The exchange `x ⊗ y ↦ (-1)^(deg x deg y) y ⊗ x` of the factors of a tensor product. -/
def swap (X Y : ChainComplex (ModuleCat.{u} R) ℕ) : X ⊗ Y ⟶ Y ⊗ X :=
  pairingHom (fun {p q n} h => (-1 : R) ^ (p * q) •
    (pairing (𝟙 (Y ⊗ X)) ((add_comm q p).trans h)).flip) fun {p q n m} h hm x y => by
    simp only [LinearMap.smul_apply, LinearMap.flip_apply, map_smul]
    rw [pairing_leibniz _ _ hm, smul_add, add_comm, smul_smul]
    rcases p with _ | p <;> rcases q with _ | q
    · omega
    · simp
    · simp [pow_add]
    · have e : (-1 : R) ^ ((p + 1) * (q + 1)) * (-1) ^ (q + 1) = (-1) ^ (p * (q + 1)) := by
        rw [add_one_mul, pow_add, mul_assoc, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, mul_one]
      have e' : (-1 : R) ^ (p + 1) * (-1) ^ ((p + 1) * q) = (-1) ^ ((p + 1) * (q + 1)) := by
        rw [← pow_add, mul_add_one, add_comm]
      simp [show p + (q + 1) = m by omega, show p + 1 + q = m by omega,
        show q + 1 + p = m by omega, show q + (p + 1) = m by omega, smul_smul, e, e']

variable {X Y Z : ChainComplex (ModuleCat.{u} R) ℕ}

/-- The exchange of factors, on homogeneous elements. -/
theorem pairing_swap (f : Y ⊗ X ⟶ Z) {p q n : ℕ} (h : p + q = n) (h' : q + p = n) (x : X.X p)
    (y : Y.X q) : pairing (swap X Y ≫ f) h x y = (-1 : R) ^ (p * q) • pairing f h' y x := by
  rw [pairing_comp, swap, pairing_pairingHom, LinearMap.smul_apply, LinearMap.smul_apply, map_smul]
  exact congrArg _ (pairing_comp (𝟙 _) f _ y x).symm

/-- Exchanging the factors twice changes nothing. -/
theorem swap_swap : swap X Y ≫ swap Y X = 𝟙 (X ⊗ Y) := pairing_ext fun {p q n} h x y => by
  rw [pairing_swap _ h ((add_comm q p).trans h), ← Category.comp_id (swap Y X),
    pairing_swap _ _ h, smul_smul, mul_comm q p, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_smul]

end StatementNotions.ChainPairing

end
