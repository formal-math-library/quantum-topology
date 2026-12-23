import Canon.Lemmas.QuantumGroup.QuantumWeyl.RankTwoWords
import Canon.Lemmas.RootSystem.Matsumoto

/-!
# Matsumoto's lemma for Cartan data of finite type

The braid relations of a Cartan datum of finite type are those of length 2, 3, 4 and 6, for the
pairs of indices with `a_ij a_ji` equal to 0, 1, 2 and 3.

* `QuantumGroup.CartanDatum.IsFiniteType.prod_map_eq_of_isReducedWord`: elements with these
  relations have the same product along two reduced words with the same product.
-/

namespace QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- **Matsumoto's lemma** for a Cartan datum of finite type: if the elements `f i` of a monoid
satisfy the braid relations, two reduced words with the same product have the same product
under `f`. -/
theorem IsFiniteType.prod_map_eq_of_isReducedWord (hC : C.IsFiniteType) {G : Type*} [Monoid G]
    {f : I → G} (hf : ∀ i j, i ≠ j →
      (C.cartan i j * C.cartan j i = 0 → f i * f j = f j * f i) ∧
        (C.cartan i j * C.cartan j i = 1 → f i * f j * f i = f j * f i * f j) ∧
        (C.cartan i j * C.cartan j i = 2 → f i * f j * f i * f j = f j * f i * f j * f i) ∧
        (C.cartan i j * C.cartan j i = 3 →
          f i * f j * f i * f j * f i * f j = f j * f i * f j * f i * f j * f i))
    {u v : List I} (hu : C.IsReducedWord u) (hv : C.IsReducedWord v)
    (h : C.wordProd u = C.wordProd v) : (u.map f).prod = (v.map f).prod := by
  refine CartanDatum.prod_map_eq_of_isReducedWord (fun a b hab => ?_) (fun i j => ?_) hu hv h
  · rcases IsFiniteType.cartan_mul_cartan_cases C hC hab with h | h | h | h <;> omega
  by_cases hij : i = j
  · rw [hij]
  obtain ⟨h0, h1, h2, h3⟩ := hf i j hij
  rw [CoxeterSystem.braidWord, CoxeterSystem.braidWord, C.coxeterMatrix.symmetric j i]
  have hm : C.coxeterMatrix i j = _ := Matrix.of_apply _ i j
  rw [if_neg hij] at hm
  rw [hm]
  rcases IsFiniteType.cartan_mul_cartan_cases C hC hij with h | h | h | h
  · rw [if_pos h]
    simpa [CoxeterSystem.alternatingWord, mul_assoc] using h0 h
  · rw [if_neg (by omega), if_pos h]
    simpa [CoxeterSystem.alternatingWord, mul_assoc] using (h1 h).symm
  · rw [if_neg (by omega), if_neg (by omega), if_pos h]
    simpa [CoxeterSystem.alternatingWord, mul_assoc] using h2 h
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h]
    simpa [CoxeterSystem.alternatingWord, mul_assoc] using h3 h

end QuantumGroup.CartanDatum
