import Canon.Lemmas.Soergel.ExtendSoergel
import Canon.Lemmas.Soergel.Symmetrizer.Interface
import Canon.Lemmas.Soergel.Symmetrizer.KeyLemma

/-!
# A symmetrizer has no chain maps to itself of negative degree

The symmetrizer on one more strand is the mapping cone `C` of a chain map
`q (Y ⊗ K[y]) → X ⊗ K[y]`, where `K` is the symmetrizer before, `K[y]` its extension by a
variable, `X` the Rouquier complex of the word `σ_0 σ_1 ⋯ σ_{n-1}` and `Y` that of the word of
inverse letters. This file shows that `C` inherits from `K` the vanishing of the chain maps to
itself of negative homological degree, up to homotopy, provided that `K` and `C` kill the
bimodules of their crossings on the left (`Soergel.nullHom_self_of_isCone`).

The two ends of the cone are braid words acting on `K[y]`. A word acting on the source of chain
maps into `C` moves to the target as the inverse word, which `C` absorbs as a shift; so the
chain maps `C → C` are governed by the chain maps `K[y] → C`, hence by those from `K[y]` to the
two ends. There are none to `Y ⊗ K[y]`, and those to `X ⊗ K[y]` are the chain maps `K → K`, by
the second Markov move in Hochschild degree zero
(`Soergel.nullHom_extend_wordTensor_neg`, `Soergel.nullHom_extend_wordTensor_pos_iff`).
-/

noncomputable section

namespace Soergel

open BimoduleComplex Symmetrizer

namespace Symmetrizer

/-- The letters of the word `σ_a^e ⋯ σ_{a+l-1}^e` have index less than `a + l`. -/
theorem val_lt_of_mem_rising {n a l : ℕ} {e : Bool} {x : Fin (n - 1) × Bool}
    (hx : x ∈ rising n a l e) : x.1.val < a + l := by
  simp only [rising, List.mem_filterMap, List.mem_range] at hx
  obtain ⟨j, hj, hx⟩ := hx
  by_cases h : a + j < n - 1
  · rw [dif_pos h, Option.some.injEq] at hx
    subst hx
    exact Nat.add_lt_add_left hj a
  · rw [dif_neg h] at hx
    exact absurd hx (by simp)

/-- The exponent sum of the word `σ_a^e ⋯ σ_{a+l-1}^e` is `l` for the generators and `-l` for
their inverses. -/
theorem wordExp_rising (n a l : ℕ) (e : Bool) (h : a + l ≤ n - 1) :
    wordExp (rising n a l e) = if e then (l : ℤ) else -(l : ℤ) := by
  induction l with
  | zero => cases e <;> simp [rising_zero, wordExp_nil]
  | succ l ih =>
    rw [rising_succ n a l e (by omega), wordExp_append, ih (by omega), wordExp_cons, wordExp_nil]
    cases e
    · simp
      ring
    · simp

end Symmetrizer

variable {k : Type} [CommRing k]

/-- If `C` kills the bimodules of all crossings on the left, a braid word acting on the source
of chain maps into `C` only shifts the bidegree, by its exponent sum. -/
theorem nullHom_wordTensor_left_iff_of_contractible {n : ℕ} {A C : BimoduleComplex k n}
    (hC : ∀ i : Fin (n - 1), Contractible ((soergel k n i).tensor C))
    (w : List (Fin (n - 1) × Bool)) {a b : ℤ} :
    NullHom (wordTensor w A) C a b ↔ NullHom A C (a - wordExp w) (b + wordExp w) := by
  rw [nullHom_wordTensor_left_iff,
    NullHom.htpyEquiv_right_iff (htpyEquiv_wordTensor_of_contractible fun x _ => hC x.1),
    NullHom.shift_right_iff, wordExp_invRev]
  have h1 : a - - -wordExp w = a - wordExp w := by ring
  have h2 : b - -wordExp w = b + wordExp w := by ring
  rw [h1, h2]

section

variable {m : ℕ} {K : BimoduleComplex k (m + 1)} {C : BimoduleComplex k (m + 2)}

/-- **No negative self-extensions of the cone.** Let `K` be a complex over `m + 1` variables
that kills the bimodules of its crossings on the left and has no chain maps to itself of
negative homological degree, up to homotopy. Let `C` be the mapping cone of a chain map
`q (Y ⊗ K[y]) → X ⊗ K[y]`, for the Rouquier complexes `X` of `σ_0 σ_1 ⋯ σ_m` and `Y` of the
word of inverse letters, and suppose that `C` kills the bimodules of its crossings on the left.
Then `C` has no chain maps to itself of negative homological degree, up to homotopy. -/
theorem nullHom_self_of_isCone
    (hkill : ∀ i : Fin (m + 1 - 1), Contractible ((soergel k (m + 1) i).tensor K))
    (hext : ∀ a b : ℤ, b < 0 → NullHom K K a b)
    (hC : IsCone C
      (((rouquierEH k (m + 2) (rising (m + 2) 0 (m + 1) false)).tensor K.extend).shift 2 0)
      ((rouquierEH k (m + 2) (rising (m + 2) 0 (m + 1) true)).tensor K.extend))
    (hkill' : ∀ i : Fin (m + 2 - 1), Contractible ((soergel k (m + 2) i).tensor C)) :
    ∀ a b : ℤ, b < 0 → NullHom C C a b := by
  have hK : ∀ x : Fin (m + 2 - 1), x.val < m →
      Contractible ((soergel k (m + 2) x).tensor K.extend) := fun x hx =>
    contractible_soergel_tensor_extend (⟨x.val, hx⟩ : Fin (m + 1 - 1)) (hkill _)
  have hL : ∀ e : Bool, ∀ x ∈ rising (m + 2) 0 m e, x.1.val < m := fun e x hx => by
    have h := val_lt_of_mem_rising hx
    omega
  have hR : ∀ x ∈ ([] : List (Fin (m + 2 - 1) × Bool)), x.1.val < m := fun x hx =>
    absurd hx List.not_mem_nil
  have hword : ∀ e : Bool, rising (m + 2) 0 (m + 1) e =
      rising (m + 2) 0 m e ++ [(lastCrossing m, e)] := fun e => by
    rw [rising_succ (m + 2) 0 m e (by omega)]
    exact congrArg (fun x => rising (m + 2) 0 m e ++ [(x, e)]) (Fin.ext (Nat.zero_add m))
  have hexpL : ∀ e : Bool, wordExp (rising (m + 2) 0 m e) = if e then (m : ℤ) else -(m : ℤ) :=
    fun e => wordExp_rising (m + 2) 0 m e (by omega)
  have hexp : ∀ e : Bool,
      wordExp (rising (m + 2) 0 (m + 1) e) = if e then (m : ℤ) + 1 else -((m : ℤ) + 1) :=
    fun e => by
      rw [wordExp_rising (m + 2) 0 (m + 1) e (by omega)]
      push_cast
      rfl
  -- chain maps from `K[y]` to the two ends of the cone
  have hS : ∀ a b : ℤ, NullHom K.extend
      ((rouquierEH k (m + 2) (rising (m + 2) 0 (m + 1) false)).tensor K.extend) a b :=
    fun a b => by
      rw [← NullHom.htpyEquiv_right_iff (htpyEquiv_wordTensor K.extend _), hword]
      exact nullHom_extend_wordTensor_neg hK (hL false) hR a b
  have hT : ∀ a b : ℤ, b < m + 1 → NullHom K.extend
      ((rouquierEH k (m + 2) (rising (m + 2) 0 (m + 1) true)).tensor K.extend) a b :=
    fun a b hb => by
      rw [← NullHom.htpyEquiv_right_iff (htpyEquiv_wordTensor K.extend _), hword,
        nullHom_extend_wordTensor_pos_iff hK (hL true) hR, hexpL, wordExp_nil]
      exact hext _ _ (by simp only [if_true]; omega)
  obtain ⟨φ, e⟩ := hC
  -- chain maps from `K[y]` to the cone
  have hKC : ∀ a b : ℤ, b < m + 1 → NullHom K.extend C a b := fun a b hb =>
    NullHom.of_htpyEquiv_right e.symm (NullHom.twist_right φ
      (NullHom.shift_right_iff.2 (NullHom.shift_right_iff.2 (hS _ _)))
      (hT a b hb))
  intro a b hb
  refine NullHom.of_htpyEquiv_left e.symm (NullHom.twist_left φ ?_ ?_)
  · rw [NullHom.shift_left_iff, NullHom.shift_left_iff,
      ← NullHom.htpyEquiv_left_iff (htpyEquiv_wordTensor K.extend _),
      nullHom_wordTensor_left_iff_of_contractible hkill', hexp]
    exact hKC _ _ (by simp only [Bool.false_eq_true, if_false]; omega)
  · rw [← NullHom.htpyEquiv_left_iff (htpyEquiv_wordTensor K.extend _),
      nullHom_wordTensor_left_iff_of_contractible hkill', hexp]
    exact hKC _ _ (by simp only [if_true]; omega)

end

end Soergel
