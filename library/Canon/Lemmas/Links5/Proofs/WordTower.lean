/-
Two versions of quantum Schur–Weyl duality for the vector comodule of quantum `SL_n`.
-/
import Canon.Lemmas.KazhdanWenzl.WordPieri
import Canon.Lemmas.Links5.Proofs.HeckeTower
import Canon.Lemmas.Published5.VectorDeterminant
import Canon.Published5.VectorTower

/-!
# Two versions of the Hecke tower of the vector comodule

Let `V` be the vector comodule of `O_q(SL_n)`. In `Published5.OqSL.vectorTower` the Hecke algebras
act on the tensor powers of `V`, and in `QuantumGroup.OqSL.wordTower` on the comodules of words,
whose bases are the words in `n` letters. The two are the same Hecke tower.

## Main results

* `Links5.Hecke.powIso_wordTower`: the isomorphisms of the comodules of words with the tensor powers
  are those given by the tower of words.
* `Links5.Hecke.powHom_wordTower`: under these isomorphisms the two actions of the Hecke algebras
  agree.
-/

universe u

namespace Links5.Hecke

open CategoryTheory MonoidalCategory KazhdanWenzl HeckeAlgebraB HeckeAlgebraB.Seminormal
  QuantumGroup QuantumGroup.OqSL Published5.OqSL

variable {k : Type u} [Field k] {q : kˣ} {n : ℕ} (ht : ContentRep.Admissible (q ^ 2))

/-- The comodules of words are the tensor powers of the vector comodule, by adding one letter at a
time on the right. -/
theorem powIso_wordTower : ∀ m, powIso (wordTower q n ht) m = wordPowIso q n m
  | 0 => by
    ext
    rfl
  | m + 1 => by
    ext
    rw [wordPowIso_succ, ← powIso_wordTower m]
    rfl

/-- **The two towers of the vector comodule agree**: the Hecke algebras act on the tensor powers as
they act on words. -/
theorem powHom_wordTower (hq : IsGeneric ((q : k) ^ 2)) (m : ℕ) :
    powHom (wordTower q n ht) m = (vectorTower n hq).hom m := by
  refine AlgHom.ext fun x => ?_
  rw [powHom_apply, powIso_wordTower, vectorTower_hom]
  exact (heckeAction_eq_conj q n m x).symm

end Links5.Hecke
