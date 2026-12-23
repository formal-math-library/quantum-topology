/-
The coroot sums of a word, letter by letter.
-/
import Canon.Lemmas.QuantumGroup.SymmetricPair.FormAutomorphism
import Canon.Lemmas.RootSystem.RootSum
import Canon.Lemmas.RootSystem.LongestLength
import Canon.Lemmas.RootSystem.Walls.Maps
import Canon.Lemmas.QuantumGroup.PBW.SuffixInduction

/-!
# The numbers `α_j (2 ρ^∨)` of a word, letter by letter

The sum of the coroots of the roots of a word `i :: u` is `α_i^∨` plus the reflection by `s_i` of
the sum of the coroots of the roots of `u`.

* `QuantumGroup.CartanDatum.corootSum_cons`: the resulting recursion for `corootSum`.
* `QuantumGroup.CartanDatum.wordProd_apply_of_notMem`: the product of a word changes only the
  coefficients at its letters.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} (C : CartanDatum I)

/-- The product of a word changes only the coefficients at the letters of the word. -/
theorem wordProd_apply_of_notMem {u : List I} {i : I} (hi : i ∉ u) (μ : I →₀ ℤ) :
    C.wordProd u μ i = μ i := by
  induction u generalizing μ with
  | nil => rfl
  | cons a u ih =>
    rw [List.mem_cons, not_or] at hi
    rw [wordProd_cons, AddMonoidHom.comp_apply, rootLatticeReflection_apply, Finsupp.sub_apply,
      Finsupp.single_eq_of_ne hi.1, sub_zero, ih hi.2]

variable [Fintype I] [DecidableEq I]

/-- The roots attached to a word are roots. -/
theorem coe_wordRoot_mem_roots : ∀ (u : List I) (r : Fin u.length), ⇑(C.wordRoot u r) ∈ C.roots
  | [], r => r.elim0
  | i :: u, ⟨0, _⟩ => by
    have h : C.wordRoot (i :: u) ⟨0, Nat.succ_pos _⟩ = Finsupp.single i 1 := by
      simp [wordRoot, wordProd]
    rw [h, Finsupp.single_eq_pi_single]
    exact C.single_mem_roots i
  | i :: u, ⟨n + 1, hn⟩ => by
    have h := C.wordRoot_cons_succ i u ⟨n, Nat.lt_of_succ_lt_succ hn⟩
    rw [show (⟨n + 1, hn⟩ : Fin (i :: u).length) =
      (⟨n, Nat.lt_of_succ_lt_succ hn⟩ : Fin u.length).succ from rfl, h,
      coe_rootLatticeReflection]
    exact C.rootReflection_mem_roots i (coe_wordRoot_mem_roots u _)

/-- **The coroot sums of `i :: u`**: `a i j + ∑ ⟨s_i α_j, β^∨⟩` over the roots `β` of `u`. -/
theorem corootSum_cons (i : I) (u : List I) (j : I) :
    C.corootSum (i :: u) j = C.cartan i j + C.corootSum u j - C.cartan i j * C.corootSum u i := by
  have hr : C.rootReflection i (Pi.single j 1) =
      Pi.single j 1 - C.cartan i j • Pi.single i 1 := by
    rw [rootReflection, toWeight_single]
    rfl
  have hstep : ∀ β ∈ C.roots, C.corootPairing (C.rootReflection i β) (C.simpleRoot j) =
      C.corootPairing β (C.simpleRoot j) - C.cartan i j * C.corootPairing β (C.simpleRoot i) := by
    intro β hβ
    rw [← C.toWeight_single j, corootPairing_rootReflection, hr, toWeight_sub, toWeight_smul,
      corootPairing_sub_of_mem_roots hβ, corootPairing_smul_of_mem_roots hβ, toWeight_single,
      toWeight_single]
  have h0 : C.wordRoot (i :: u) ⟨0, Nat.succ_pos _⟩ = Finsupp.single i 1 := by
    simp [wordRoot, wordProd]
  have hsum : C.corootSum (i :: u) j =
      C.corootPairing (⇑(C.wordRoot (i :: u) ⟨0, Nat.succ_pos _⟩)) (C.simpleRoot j) +
        ∑ r : Fin u.length, C.corootPairing (⇑(C.wordRoot (i :: u) r.succ)) (C.simpleRoot j) :=
    Fin.sum_univ_succ _
  rw [hsum, h0, Finsupp.single_eq_pi_single, corootPairing_single_left]
  simp only [wordRoot_cons_succ, coe_rootLatticeReflection, hstep _ (C.coe_wordRoot_mem_roots u _),
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [corootSum, simpleRoot]
  ring

omit [DecidableEq I] in
/-- The coroot sum of the empty word is zero. -/
@[simp]
theorem corootSum_nil (j : I) : C.corootSum [] j = 0 := by
  simp [corootSum]

end CartanDatum

end QuantumGroup
