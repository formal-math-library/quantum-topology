import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.PrefixTwist
import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.SectorLetters

/-!
# Prefix words on singular vectors

On the singular vectors of one weight of `L ⊗ Z^{⊗n}` the words of the prefixes in the values of
the letters are the extensions of the compressed prefix words.

## Main results

* `Canon.WeightRepresentation.prefixWord_singular_eq_prefixLift`
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace Canon

universe u

namespace WeightRepresentation

variable {I : Type} {D : CartanDatum I} {k : Type u} [Field k] {q : kˣ}

/-- The restriction of morphisms to the singular vectors of a weight, as a map of algebras. -/
def singularHom (V : WeightRepresentation D.weightLattice q) (ν : I → ℤ) :
    CategoryTheory.End V →ₐ[k] Module.End k (singular V ν) where
  toFun f := singularMap f ν
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

variable {Y Z L : WeightRepresentation D.weightLattice q} {R : Type} [Fintype R]
  {iL : L ⟶ Y} {iZ : Z ⟶ Y} {pL : Y ⟶ L} {pZ : Y ⟶ Z} {c : Y.tensor Y ⟶ Y.tensor Y}
  {cZ : Z.tensor Z ⟶ Z.tensor Z} {gZ : R → (Z ⟶ Z)} {s : ℕ → Finset (I → ℤ)}
  {θ : ∀ m, (Fin m → R) → (I → ℤ) → k}

/-- The word of a prefix in the values of the letters on singular vectors is the restriction of
the extended compressed word. -/
theorem prefixWord_singular_eq_prefixLift (hZ : iZ ≫ pZ = 𝟙 Z) {n m : ℕ} (h : m ≤ n)
    (ν ν₀ : I → ℤ) :
    prefixWord s θ (singularMap (prefixLoop iL iZ pL pZ c n) ν₀) (singularPair L cZ n ν₀)
        (fun r j => singularPlace L (gZ r) n ν₀ j) m ν =
      singularMap (prefixLift (fun j μ => compressedPrefixWord iL iZ pL pZ c cZ gZ s θ j j μ)
        m ν n) ν₀ := by
  rw [prefixLift_compressedPrefixWord hZ m ν n h]
  change _ = singularHom _ ν₀ _
  rw [compressedPrefixWord, map_prefixWord]
  refine prefixWord_congr s θ (fun _ => rfl) (fun i hi => ?_) (fun r j hj => ?_) ν
  · rw [singularPair, pairSeq, dif_pos (by omega), dif_pos (by omega)]
    rfl
  · rw [singularPlace, singleSeq, dif_pos (by omega), dif_pos (by omega)]
    rfl

end WeightRepresentation

end Canon
