/-
Products of generators in the idempotented quantum group, as elements of the direct sum of its
weight spaces.
-/
import Canon.QuantumGroup.IdempotentedAlgebra
import Canon.Lemmas.QuantumGroup.IdempotentedCanonical
import Canon.Lemmas.QuantumGroup.IdempotentedFormExists
import Canon.Lemmas.QuantumGroup.LusztigFormLaws

/-!
# Elements of words in the algebra `U̇`

The class `Udot.wordClass` of a word in the letters `E_i`, `F_i` lies in a weight space of the
idempotented quantum group; here it is placed in the algebra `U̇ = ⨁ 1_μ U̇ 1_λ`.

* `QuantumGroup.Udot.wordElement C α h lam mu w hw`: the element `E_w 1_lam` of `U̇`, in the
  summand of right weight `lam` and left weight `mu = lam + wt w`.
* `wordElement_mul_wordElement`, `wordElement_mul_wordElement_of_ne`: the product of two such
  elements is the element of the concatenated word when the middle weights agree, and zero
  otherwise.
* `wordElement_EF_sub_FE`: `E_i F_i 1_lam - F_i E_i 1_lam = [⟨h_i, lam⟩] 1_lam`.
* `wordElement_EF_eq_FE`: `E_i F_j 1_lam = F_j E_i 1_lam` for `i ≠ j`.
* `wordElement_nil_ne_zero`, `wordElement_E_ne_zero`, `wordElement_F_ne_zero`: for a root datum,
  `1_lam ≠ 0`, `E_i 1_lam ≠ 0` and `F_i 1_lam ≠ 0`.
* `rankOne_wordElement_E_ne_zero`, `rankOne_wordElement_F_ne_zero`: in rank one `E 1_lam ≠ 0`
  and `F 1_lam ≠ 0`.
-/

namespace QuantumGroup

namespace Udot

open UdotOver

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] [DecidableEq X]
  (α : I → X) (h : I → X →+ ℤ)

/-- The element `E_w 1_lam` of the algebra `U̇` of a word `w` in the letters `(1, i) = E_i`,
`(-1, i) = F_i`: the class of the word in the summand of right weight `lam` and left weight
`mu = lam + wt w`. -/
noncomputable def wordElement (lam mu : X) (w : List (ℤˣ × I)) (hw : lam + wt α w = mu) :
    Total C α h :=
  DirectSum.of (fun p : X × X => Hom C α h p.1 p.2) (lam, mu) (wordClass C α h lam mu w hw)

/-- The element of a word does not depend on how the word and its left weight are written. -/
theorem wordElement_congr {lam mu mu' : X} {w w' : List (ℤˣ × I)} (hmu : mu = mu')
    (hww' : w = w') (hw : lam + wt α w = mu) (hw' : lam + wt α w' = mu') :
    wordElement C α h lam mu w hw = wordElement C α h lam mu' w' hw' := by
  subst hmu hww'
  rfl

/-- The product of the elements of two words with matching middle weight is the element of the
concatenated word: `(E_s 1_mu) (E_t 1_lam) = E_{s t} 1_lam` for `mu = lam + wt t`. -/
theorem wordElement_mul_wordElement (lam mu nu : X) (s t : List (ℤˣ × I))
    (hs : mu + wt α s = nu) (ht : lam + wt α t = mu) (hst : lam + wt α (s ++ t) = nu) :
    wordElement C α h mu nu s hs * wordElement C α h lam mu t ht =
      wordElement C α h lam nu (s ++ t) hst := by
  refine (HomSum.mul_of_of_same (RatFunc ℚ) (comp C α h) lam mu nu
    (wordClass C α h mu nu s hs) (wordClass C α h lam mu t ht)).trans ?_
  refine congrArg (DirectSum.of (fun p : X × X => Hom C α h p.1 p.2) (lam, nu)) ?_
  apply Subtype.ext
  change word (RatFunc ℚ) s • mkFrom C α h (RatFunc ℚ) indeterminate lam (word (RatFunc ℚ) t) =
    mkFrom C α h (RatFunc ℚ) indeterminate lam (word (RatFunc ℚ) (s ++ t))
  rw [smul_mkFrom, word_append]

/-- The product of the elements of two words whose middle weights differ is zero. -/
theorem wordElement_mul_wordElement_of_ne (lam mu mu' nu : X) (hne : mu' ≠ mu)
    (s t : List (ℤˣ × I)) (hs : mu + wt α s = nu) (ht : lam + wt α t = mu') :
    wordElement C α h mu nu s hs * wordElement C α h lam mu' t ht = 0 :=
  HomSum.mul_of_of_ne (RatFunc ℚ) (comp C α h) lam mu mu' nu hne
    (wordClass C α h mu nu s hs) (wordClass C α h lam mu' t ht)

/-- The element of a word is zero exactly when its class in the weight space is. -/
theorem wordElement_eq_zero_iff (lam mu : X) (w : List (ℤˣ × I)) (hw : lam + wt α w = mu) :
    wordElement C α h lam mu w hw = 0 ↔ wordClass C α h lam mu w hw = 0 :=
  ⟨fun h0 => DirectSum.of_injective (β := fun p : X × X => Hom C α h p.1 p.2) (lam, mu)
      (h0.trans (map_zero _).symm),
    fun h0 => by rw [wordElement, h0, map_zero]⟩

/-- Elements of words with different left weights are equal only if they vanish. -/
theorem wordElement_eq_zero_of_eq (lam mu mu' : X) (hne : mu ≠ mu') (w w' : List (ℤˣ × I))
    (hw : lam + wt α w = mu) (hw' : lam + wt α w' = mu')
    (heq : wordElement C α h lam mu w hw = wordElement C α h lam mu' w' hw') :
    wordElement C α h lam mu w hw = 0 := by
  have h1 := congrArg (fun x : Total C α h => x (lam, mu)) heq
  have hne' : ((lam, mu) : X × X) ≠ (lam, mu') := fun e => hne (Prod.ext_iff.1 e).2
  simp only [wordElement] at h1
  rw [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ hne'] at h1
  exact (wordElement_eq_zero_iff C α h lam mu w hw).2 h1

/-- The commutator relation in the algebra `U̇`:
`E_i F_i 1_lam - F_i E_i 1_lam = [⟨h_i, lam⟩]_i 1_lam`, the quantum integer at `q_i = q ^ d i`. -/
theorem wordElement_EF_sub_FE (i : I) (lam : X)
    (h1 : lam + wt α [((1 : ℤˣ), i), ((-1 : ℤˣ), i)] = lam)
    (h2 : lam + wt α [((-1 : ℤˣ), i), ((1 : ℤˣ), i)] = lam)
    (h0 : lam + wt α ([] : List (ℤˣ × I)) = lam) :
    wordElement C α h lam lam [(1, i), (-1, i)] h1 -
        wordElement C α h lam lam [(-1, i), (1, i)] h2 =
      (qInt (indeterminate ^ C.d i) (h i lam) : RatFunc ℚ) •
        wordElement C α h lam lam [] h0 := by
  rw [wordElement, wordElement, wordElement, ← map_sub, ← DirectSum.of_smul]
  refine congrArg (DirectSum.of (fun p : X × X => Hom C α h p.1 p.2) (lam, lam)) ?_
  apply Subtype.ext
  have key := mkFrom_FE_sub_EF C α h i lam
  change mkFrom C α h (RatFunc ℚ) indeterminate lam (word (RatFunc ℚ) [(1, i), (-1, i)]) -
      mkFrom C α h (RatFunc ℚ) indeterminate lam (word (RatFunc ℚ) [(-1, i), (1, i)]) =
    (qInt (indeterminate ^ C.d i) (h i lam) : RatFunc ℚ) •
      mkFrom C α h (RatFunc ℚ) indeterminate lam (word (RatFunc ℚ) [])
  simp only [word, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [← neg_sub, key, neg_smul, neg_neg]

/-- For a root datum, `⟨h_i, α_j⟩ = a_ij`, the idempotent `1_lam` of the algebra `U̇`, the
element of the empty word, is not zero. -/
theorem wordElement_nil_ne_zero (hα : ∀ i j, h i (α j) = C.cartan i j) (lam : X)
    (h0 : lam + wt α ([] : List (ℤˣ × I)) = lam) : wordElement C α h lam lam [] h0 ≠ 0 := by
  obtain ⟨B, hB⟩ := exists_isLusztigForm C α h hα
  intro hz
  have h1 := hB.one_one lam h0
  rw [(wordElement_eq_zero_iff C α h lam lam [] h0).1 hz, map_zero] at h1
  exact zero_ne_one h1

/-- The relation `E_i F_j 1_lam = F_j E_i 1_lam` for `i ≠ j` in the algebra `U̇`. -/
theorem wordElement_EF_eq_FE {i j : I} (hij : i ≠ j) (lam mu : X)
    (hw : lam + wt α [((1 : ℤˣ), i), ((-1 : ℤˣ), j)] = mu)
    (hw' : lam + wt α [((-1 : ℤˣ), j), ((1 : ℤˣ), i)] = mu) :
    wordElement C α h lam mu [(1, i), (-1, j)] hw =
      wordElement C α h lam mu [(-1, j), (1, i)] hw' := by
  have h1 : lam + wtDiv α [((1 : ℤˣ), i, 1), ((-1 : ℤˣ), j, 1)] = mu := by
    rw [← hw]
    simp [wtDiv, wt]
  have h2 : lam + wtDiv α [((-1 : ℤˣ), j, 1), ((1 : ℤˣ), i, 1)] = mu := by
    rw [← hw']
    simp [wtDiv, wt]
  rw [wordElement, wordElement, ← divWord_pair_eq_wordClass C α h 1 (-1) i j lam mu h1 hw,
    ← divWord_pair_eq_wordClass C α h (-1) 1 j i lam mu h2 hw',
    divWord_EF_eq_FE C α h (RatFunc ℚ) indeterminate hij lam mu h1 h2]

/-- For a root datum, the generator `E_i 1_lam` of the algebra `U̇` is not zero: its square
length for Lusztig's form is `(θ_i, θ_i) = 1 / (1 - q_i²)`. -/
theorem wordElement_E_ne_zero (hα : ∀ i j, h i (α j) = C.cartan i j) (i : I) (lam mu : X)
    (hw : lam + wt α [((1 : ℤˣ), i)] = mu) : wordElement C α h lam mu [(1, i)] hw ≠ 0 := by
  obtain ⟨B, hB⟩ := exists_isLusztigForm C α h hα
  intro hz
  have h1 := hB.restrict_pos lam mu [i] [i] hw hw
  have h2 : wordClass C α h lam mu ([i].map fun i => ((1 : ℤˣ), i)) hw = 0 :=
    (wordElement_eq_zero_iff C α h lam mu [(1, i)] hw).1 hz
  rw [h2, map_zero, LusztigFree.word_cons, LusztigFree.word_nil, mul_one,
    LusztigFree.form_ι_ι, if_pos rfl, ← pow_mul] at h1
  have h3 : (RatFunc.X : RatFunc ℚ) ^ (C.d i * 2) ≠ 1 :=
    LusztigFree.X_pow_ne_one (by have := C.d_pos i; omega)
  exact inv_ne_zero (sub_ne_zero.2 (Ne.symm h3)) h1.symm

/-- For a root datum, the generator `F_i 1_lam` of the algebra `U̇` is not zero. -/
theorem wordElement_F_ne_zero (hα : ∀ i j, h i (α j) = C.cartan i j) (i : I) (lam mu : X)
    (hw : lam + wt α [((-1 : ℤˣ), i)] = mu) : wordElement C α h lam mu [(-1, i)] hw ≠ 0 := by
  obtain ⟨B, hB⟩ := exists_isLusztigForm C α h hα
  intro hz
  have h1 := hB.F_words hα lam mu [i] [i] hw hw
  have h2 : wordClass C α h lam mu ([i].map fun i => ((-1 : ℤˣ), i)) hw = 0 :=
    (wordElement_eq_zero_iff C α h lam mu [(-1, i)] hw).1 hz
  rw [h2, map_zero, LusztigFree.word_cons, LusztigFree.word_nil, mul_one,
    LusztigFree.form_ι_ι, if_pos rfl, ← pow_mul] at h1
  have h3 : (RatFunc.X : RatFunc ℚ) ^ (C.d i * 2) ≠ 1 :=
    LusztigFree.X_pow_ne_one (by have := C.d_pos i; omega)
  exact inv_ne_zero (sub_ne_zero.2 (Ne.symm h3)) h1.symm

omit [DecidableEq X] in
/-- The generator `E_i 1_lam` or `F_i 1_lam` as a divided power with exponent `1` is the class
of the word of one letter. -/
theorem divWord_single_eq_wordClass (e : ℤˣ) (i : I) (lam mu : X)
    (hw : lam + wtDiv α [(e, i, 1)] = mu) (hw' : lam + wt α [(e, i)] = mu) :
    divWord C α h (RatFunc ℚ) indeterminate [(e, i, 1)] lam mu hw =
      wordClass C α h lam mu [(e, i)] hw' := by
  apply Subtype.ext
  change mkFrom C α h (RatFunc ℚ) indeterminate lam
      (divWordFree C (RatFunc ℚ) indeterminate [(e, i, 1)]) =
    mkFrom C α h (RatFunc ℚ) indeterminate lam (word (RatFunc ℚ) [(e, i)])
  simp [divWordFree, word]

/-- In rank one, with weights `ℤ`, simple root `2` and simple coroot the identity, the element
`E 1_lam` of the algebra `U̇` is not zero. -/
theorem rankOne_wordElement_E_ne_zero (C : CartanDatum (Fin 1)) (lam mu : ℤ)
    (hw : lam + wt (fun _ : Fin 1 => (2 : ℤ)) [((1 : ℤˣ), (0 : Fin 1))] = mu) :
    wordElement C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) lam mu [(1, 0)] hw ≠ 0 := by
  intro hz
  have hw' : lam + wtDiv (fun _ : Fin 1 => (2 : ℤ))
      (List.replicate 1 ((1 : ℤˣ), (0 : Fin 1), 1)) = mu := by
    rw [← hw]
    simp [wtDiv, wt]
  refine rankOne_divWord_E_ne_zero indeterminate C 1 lam mu hw' ?_
  exact (divWord_single_eq_wordClass C _ _ 1 0 lam mu hw' hw).trans
    ((wordElement_eq_zero_iff C _ _ lam mu [(1, 0)] hw).1 hz)

/-- In rank one, with weights `ℤ`, simple root `2` and simple coroot the identity, the element
`F 1_lam` of the algebra `U̇` is not zero. -/
theorem rankOne_wordElement_F_ne_zero (C : CartanDatum (Fin 1)) (lam mu : ℤ)
    (hw : lam + wt (fun _ : Fin 1 => (2 : ℤ)) [((-1 : ℤˣ), (0 : Fin 1))] = mu) :
    wordElement C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) lam mu [(-1, 0)] hw ≠ 0 := by
  intro hz
  have hw' : lam + wtDiv (fun _ : Fin 1 => (2 : ℤ))
      (List.replicate 1 ((-1 : ℤˣ), (0 : Fin 1), 1)) = mu := by
    rw [← hw]
    simp [wtDiv, wt]
  refine rankOne_divWord_F_ne_zero indeterminate C 1 lam mu hw' ?_
  exact (divWord_single_eq_wordClass C _ _ (-1) 0 lam mu hw' hw).trans
    ((wordElement_eq_zero_iff C _ _ lam mu [(-1, 0)] hw).1 hz)

end Udot

end QuantumGroup
