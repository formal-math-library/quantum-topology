import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.PairMap
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Polynomials

/-!
# `χ₀` and `χ₁` at a pair of rows

If two factorizations differ only in one pair of rows, which is that of two arcs in one and that of
a wide edge on the same four points in the other, then `χ₀` and `χ₁` at that pair are chain maps
between them.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky.PairMap

variable {N K : ℕ} {R : Type*} [CommRing R]

/-- `χ₀` and `χ₁` at a pair commute with the differentials; `P` says that the wide edge is in the
target. -/
theorem koszulDifferential_map_chi (n : ℕ) (c : Fin N) (x : Fin 4 → R) {P : Prop} [Decidable P]
    {a b a' b' : Fin (N * 2 + K) → R}
    (ha : ∀ t, a (row c t) = (if P then ![arcPolynomial n (x 0) (x 3), arcPolynomial n (x 1) (x 2)]
      else ![wideEdgeFirst n (x 0) (x 1) (x 2) (x 3), wideEdgeSecond n (x 0) (x 1) (x 2) (x 3)]) t)
    (hb : ∀ t, b (row c t) = (if P then ![x 0 - x 3, x 1 - x 2]
      else ![x 0 + x 1 - x 2 - x 3, x 0 * x 1 - x 2 * x 3]) t)
    (ha' : ∀ t, a' (row c t) = (if P then
        ![wideEdgeFirst n (x 0) (x 1) (x 2) (x 3), wideEdgeSecond n (x 0) (x 1) (x 2) (x 3)]
      else ![arcPolynomial n (x 0) (x 3), arcPolynomial n (x 1) (x 2)]) t)
    (hb' : ∀ t, b' (row c t) = (if P then ![x 0 + x 1 - x 2 - x 3, x 0 * x 1 - x 2 * x 3]
      else ![x 0 - x 3, x 1 - x 2]) t)
    (hother : ∀ i, (∀ t, row c t ≠ i) → a' i = a i ∧ b' i = b i)
    (f : Finset (Fin (N * 2 + K)) → R) :
    koszulDifferential a' b'
        (map c (if P then chiZero n (x 0) (x 1) (x 2) (x 3) else chiOne n (x 0) (x 1) (x 2) (x 3))
          f) =
      map c (if P then chiZero n (x 0) (x 1) (x 2) (x 3) else chiOne n (x 0) (x 1) (x 2) (x 3))
        (koszulDifferential a b f) := by
  rw [koszulDifferential_eq_sum, koszulDifferential_eq_sum, LinearMap.sum_apply,
    LinearMap.sum_apply, ← Finset.sum_add_sum_compl (Finset.univ.image (row c)),
    ← Finset.sum_add_sum_compl (Finset.univ.image (row c)), map_add,
    map_sum _ _ (Finset.univ.image (row c))ᶜ,
    Finset.sum_image fun u _ v _ e => (row_inj.1 e).2,
    Finset.sum_image fun u _ v _ e => (row_inj.1 e).2]
  refine congrArg₂ (fun u v : Finset (Fin (N * 2 + K)) → R => u + v)
    (pairTerms_map c _ _ _ _ _ (fun e => ?_) f) (Finset.sum_congr rfl fun i hi => ?_)
  · simp only [ha, hb, ha', hb']
    split
    · have := chiZero_comm n (x 0) (x 1) (x 2) (x 3) e
      simp only [arcMatrices, wideMatrices] at this
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_sub]
      convert this using 3
      ring_nf
    · have := chiOne_comm n (x 0) (x 1) (x 2) (x 3) e
      simp only [arcMatrices, wideMatrices] at this
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_sub]
      convert this using 3
      ring_nf
  · simp only [Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hi
    exact koszulTerm_map c hi (hother i hi).1 (hother i hi).2 _ f

/-- A map at a pair whose even matrix has no entry from both rows to none multiplies the
coefficients at the sets without the pair by the first entry of that matrix. -/
lemma map_apply_of_localSet_eq_empty (c : Fin N) {U : Fin 2 → Matrix (Fin 2) (Fin 2) R}
    (hU : U 0 0 1 = 0) (f : Finset (Fin (N * 2 + K)) → R) {S : Finset (Fin (N * 2 + K))}
    (hS : localSet c S = ∅) : map c U f S = U 0 0 0 * f S := by
  have hu : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, Finset.univ} := by decide
  rw [map_apply, hS, hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  conv_rhs => rw [← replaceSet_localSet c S, hS]
  simp [localEntry, localIndex, hU]

end Canon.LinkHomology.KhovanovRozansky.PairMap
