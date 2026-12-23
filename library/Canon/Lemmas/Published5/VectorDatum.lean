/-
The vector comodule of `O_q(SL_n)` has a Hecke datum.
-/
import Canon.Lemmas.Published5.VectorDeterminant
import Canon.Published5.KazhdanWenzl.HeckeDatum
import Canon.Published5.VectorTower

/-!
# The Hecke datum of the vector comodule

Let `V` be the vector comodule of `O_q(SL_n)` over a field, with `q ^ 2` generic and `n ≥ 2`. The
Hecke algebras with the parameter `q ^ 2` act on the tensor powers of `V` through Jimbo's R-matrix,
and the quantum determinant, the sign vector in the words with `n` letters, is invariant.

* `Published5.OqSL.exists_heckeDatum`: this gives a Hecke datum on `V`, with twist `q ^ (n + 1)`.
-/

universe u

namespace Published5

namespace OqSL

open CategoryTheory MonoidalCategory QuantumGroup QuantumGroup.OqSL HeckeAlgebraB
  HeckeAlgebraB.Seminormal

variable {k : Type u} [Field k] {q : kˣ} {n : ℕ}

/-- **The vector comodule has a Hecke datum.** For `q ^ 2` generic and `n ≥ 2` the action of the
Hecke algebras on the tensor powers of the vector comodule of `O_q(SL_n)` is part of a Hecke datum
of rank `n` with the twist `q ^ (n + 1)`. -/
theorem exists_heckeDatum (hn : 2 ≤ n) (hq : IsGeneric ((q : k) ^ 2)) :
    ∃ D : Published5.KazhdanWenzl.HeckeDatum hq n (vectorComodule q n),
      D.op = heckeOperator q n ∧ D.hom = heckeAction q n ∧ D.twist = (q : k) ^ (n + 1) := by
  have ht : ContentRep.Admissible (q ^ 2) := (isGeneric_iff_admissible (q ^ 2)).1 hq
  exact ⟨{
    vectorTower n hq with
    two_le := hn
    det := detIn q n ≫ (wordPowIso q n n).hom
    codet := (wordPowIso q n n).inv ≫ detOut q n
    det_comp_codet := by rw [Category.assoc, Iso.hom_inv_id_assoc, detIn_detOut ht]
    det_comp_hom_T := fun i => by
      rw [vectorTower_hom, heckeAction_eq_conj, Category.assoc, Iso.hom_inv_id_assoc,
        ← Category.assoc, detIn_comp_heckeEnd_T hq, Preadditive.neg_comp]
    hom_T_comp_codet := fun i => by
      rw [vectorTower_hom, heckeAction_eq_conj, Category.assoc, Category.assoc,
        Iso.hom_inv_id_assoc, heckeEnd_T_comp_detOut hq, Preadditive.comp_neg]
    twist := (q : k) ^ (n + 1)
    twist_pow := by
      rw [← pow_mul, ← pow_mul, Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd, mul_comm]
    det_comp_hom_braidElt := by
      rw [vectorTower_hom]
      exact detIn_crossing (by omega) hq
    eq_zero := hom_tensorPow_eq_zero
    dominates := dominates_tensorPow hq },
    vectorTower_op n hq, vectorTower_hom n hq, rfl⟩

end OqSL

end Published5
