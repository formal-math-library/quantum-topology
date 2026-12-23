import Canon.Lemmas.Soergel.EulerSkein
import Canon.Lemmas.Soergel.TraceWord
import Canon.Lemmas.Soergel.Stabilisation
import Canon.Lemmas.Braid.MarkovWord
import Canon.Lemmas.Braid.ExponentSum

/-!
# The Euler characteristic of the Rouquier complex of a braid word: Markov moves and skein relation

The Euler characteristic of the triply graded homology of the Rouquier complex of a braid word,
normalised by the number of strands and by the exponent sum of the word, is the same for two
words whose braids are Markov equivalent
(`Soergel.eulerCharacteristic_rouquierEH_eq_of_markovEquiv`), and it satisfies the skein relation
`a χ(x σᵢ y) - a⁻¹ χ(x σᵢ⁻¹ y) = (q - q⁻¹) χ(x y)` (`Soergel.eulerCharacteristic_rouquierEH_skein`).
-/

namespace Soergel

open LaurentPolynomial Braid BimoduleComplex

section Ring

variable {k : Type} [CommRing k]

/-- Homotopy equivalent complexes of graded bimodules have the same Euler characteristic. -/
theorem eulerCharacteristic_eq_of_htpyEquiv {n : ℕ} {M N : BimoduleComplex k n}
    (h : HtpyEquiv M N) (w : ℤ) : eulerCharacteristic M w = eulerCharacteristic N w :=
  eulerCharacteristic_congr M N w fun i p b =>
    tripleHomology_equiv_of_homotopyEquivalent h.homotopyEquivalent i p b

/-- **Markov invariance of the Euler characteristic.**  The Euler characteristics of the triply
graded homology of the Rouquier complexes of two braid words, normalised by the numbers of
strands and the exponent sums, are equal if the braids of the words are Markov equivalent. -/
theorem eulerCharacteristic_rouquierEH_eq_of_markovEquiv {n n' : ℕ}
    (w : List (Fin (n - 1) × Bool)) (w' : List (Fin (n' - 1) × Bool))
    (h : MarkovEquiv ⟨n, BraidGroup.mk n (FreeGroup.mk w)⟩
      ⟨n', BraidGroup.mk n' (FreeGroup.mk w')⟩) :
    eulerCharacteristic (rouquierEH k n w)
        (Multiplicative.toAdd (BraidGroup.exponentSum n (BraidGroup.mk n (FreeGroup.mk w)))) =
      eulerCharacteristic (rouquierEH k n' w')
        (Multiplicative.toAdd
          (BraidGroup.exponentSum n' (BraidGroup.mk n' (FreeGroup.mk w')))) := by
  refine rel_of_markovEquiv
    (fun x y => eulerCharacteristic (rouquierEH k x.1 x.2)
        (Multiplicative.toAdd
          (BraidGroup.exponentSum x.1 (BraidGroup.mk x.1 (FreeGroup.mk x.2)))) =
      eulerCharacteristic (rouquierEH k y.1 y.2)
        (Multiplicative.toAdd
          (BraidGroup.exponentSum y.1 (BraidGroup.mk y.1 (FreeGroup.mk y.2)))))
    ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩ ?_ ?_ ?_ w w' h
  · intro n w w' hw
    show eulerCharacteristic (rouquierEH k n w) _ = eulerCharacteristic (rouquierEH k n w') _
    rw [hw]
    exact eulerCharacteristic_eq_of_htpyEquiv (rouquierEH_htpyEquiv_of_mk_eq k n w w' hw) _
  · intro n w₁ w₂
    show eulerCharacteristic (rouquierEH k n (w₁ ++ w₂)) _ =
      eulerCharacteristic (rouquierEH k n (w₂ ++ w₁)) _
    rw [BraidGroup.toAdd_exponentSum_mk, BraidGroup.toAdd_exponentSum_mk, List.countP_append,
      List.countP_append, List.countP_append, List.countP_append, Nat.add_comm (List.countP _ w₁),
      Nat.add_comm (List.countP _ w₁)]
    exact eulerCharacteristic_congr _ _ _ (tripleHomology_rouquierEH_append_comm w₁ w₂)
  · intro n hn w e
    have hmap : ∀ b : Bool, (w.map fun x : Fin (n - 1) × Bool =>
        ((⟨x.1.val, by omega⟩ : Fin (n + 1 - 1)), x.2)).countP (fun x => x.2 = b) =
        w.countP fun x => x.2 = b := fun b => by
      rw [List.countP_map]
      rfl
    show eulerCharacteristic (rouquierEH k (n + 1) _) _ = eulerCharacteristic (rouquierEH k n w) _
    rw [BraidGroup.toAdd_exponentSum_mk, BraidGroup.toAdd_exponentSum_mk, List.countP_cons,
      List.countP_cons, hmap, hmap]
    cases e
    · have he : ((w.countP fun x => x.2 = true) + if (false = true) then 1 else 0 : ℕ) -
          (((w.countP fun x => x.2 = false) + if (false = false) then 1 else 0 : ℕ) : ℤ) =
          ((w.countP fun x => x.2 = true) - (w.countP fun x => x.2 = false) : ℤ) - 1 := by
        simp only [Bool.decide_eq_true, Bool.false_eq_true, ↓reduceIte, add_zero,
          Bool.decide_eq_false, Nat.cast_add, Nat.cast_one]
        ring
      simp only [decide_eq_true_eq] at he ⊢
      rw [he]
      exact eulerCharacteristic_stabilisation_neg _ _ _
        (nonempty_tripleHomology_rouquierEH_stabilisation_neg n hn w)
    · have he : ((w.countP fun x => x.2 = true) + if (true = true) then 1 else 0 : ℕ) -
          (((w.countP fun x => x.2 = false) + if (true = false) then 1 else 0 : ℕ) : ℤ) =
          ((w.countP fun x => x.2 = true) - (w.countP fun x => x.2 = false) : ℤ) + 1 := by
        simp only [Bool.decide_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one,
          Bool.decide_eq_false, Bool.true_eq_false, add_zero]
        ring
      simp only [decide_eq_true_eq] at he ⊢
      rw [he]
      exact eulerCharacteristic_stabilisation_pos _ _ _
        (nonempty_tripleHomology_rouquierEH_stabilisation_pos n hn w)

end Ring

/-- **The skein relation for the Euler characteristic of Rouquier complexes.**  For braid words
`x`, `y` on `n` strands and a generator `σᵢ`, the Euler characteristics `χ` of the triply graded
homology of the Rouquier complexes, normalised by the number of strands and the exponent sums of
the words, satisfy `a χ(x σᵢ y) - a⁻¹ χ(x σᵢ⁻¹ y) = (q - q⁻¹) χ(x y)`. -/
theorem eulerCharacteristic_rouquierEH_skein {K : Type} [Field K] {n : ℕ}
    (x y : List (Fin (n - 1) × Bool)) (i : Fin (n - 1)) :
    HahnSeries.C (T 1) * eulerCharacteristic (rouquierEH K n (x ++ (i, true) :: y))
        (Multiplicative.toAdd (BraidGroup.exponentSum n
          (BraidGroup.mk n (FreeGroup.mk (x ++ (i, true) :: y))))) -
      HahnSeries.C (T (-1)) * eulerCharacteristic (rouquierEH K n (x ++ (i, false) :: y))
        (Multiplicative.toAdd (BraidGroup.exponentSum n
          (BraidGroup.mk n (FreeGroup.mk (x ++ (i, false) :: y))))) =
      (HahnSeries.single 1 (1 : LaurentPolynomial ℤ) - HahnSeries.single (-1) 1) *
        eulerCharacteristic (rouquierEH K n (x ++ y))
          (Multiplicative.toAdd (BraidGroup.exponentSum n
            (BraidGroup.mk n (FreeGroup.mk (x ++ y))))) := by
  have hp : Multiplicative.toAdd (BraidGroup.exponentSum n
      (BraidGroup.mk n (FreeGroup.mk (x ++ (i, true) :: y)))) =
      Multiplicative.toAdd (BraidGroup.exponentSum n
        (BraidGroup.mk n (FreeGroup.mk (x ++ y)))) + 1 := by
    rw [BraidGroup.toAdd_exponentSum_mk, BraidGroup.toAdd_exponentSum_mk]
    simp only [List.countP_append, List.countP_cons]
    simp only [Bool.decide_eq_true, decide_true, ↓reduceIte, Nat.cast_add, Nat.cast_one,
      Bool.decide_eq_false, Bool.true_eq_false, decide_false, Bool.false_eq_true, add_zero]
    ring
  have hm : Multiplicative.toAdd (BraidGroup.exponentSum n
      (BraidGroup.mk n (FreeGroup.mk (x ++ (i, false) :: y)))) =
      Multiplicative.toAdd (BraidGroup.exponentSum n
        (BraidGroup.mk n (FreeGroup.mk (x ++ y)))) - 1 := by
    rw [BraidGroup.toAdd_exponentSum_mk, BraidGroup.toAdd_exponentSum_mk]
    simp only [List.countP_append, List.countP_cons]
    simp only [Bool.decide_eq_true, Bool.false_eq_true, decide_false, ↓reduceIte, add_zero,
      Nat.cast_add, Bool.decide_eq_false, decide_true, Nat.cast_one]
    ring
  rw [hp, hm, eulerCharacteristic_eq_of_htpyEquiv (rouquierEH_htpyEquiv_rouquierModel _),
    eulerCharacteristic_eq_of_htpyEquiv (rouquierEH_htpyEquiv_rouquierModel _),
    eulerCharacteristic_eq_of_htpyEquiv (rouquierEH_htpyEquiv_rouquierModel _)]
  exact eulerCharacteristic_rouquierModel_skein x y i _

end Soergel
