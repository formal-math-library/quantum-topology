/-
Transport between the two normalisations of the complexes of the induction of Hogancamp and
Mellit.
-/
import Canon.Lemmas.Soergel.Symmetrizer.HMComplex
import Canon.Lemmas.Soergel.Symmetrizer.GrowthRule

/-!
# The complexes `F(u) ⊗ E(l, N)`: from Elias–Hogancamp to Hogancamp–Mellit

The statements about the symmetrizers are made for the complexes of Rouquier in the normalisation
of Elias and Hogancamp; the moves of the induction of Hogancamp and Mellit are statements about
`Soergel.KFamily.hmComplex`, the same complexes moved by the exponent sum of the word. This file
collects what is needed to pass from the first to the second:

* the exponent sums of the words that occur (`Soergel.Symmetrizer.wordExp_word_append`,
  `Soergel.Symmetrizer.wordExp_word_inv`, `Soergel.Symmetrizer.wordExp_word_eq_sum` and its
  consequences for shifted words and for runs of consecutive letters);
* `Soergel.KFamily.isEvenFree_hmComplex_iff`: the homology of `fam.hmComplex l N u` is even and
  free exactly when the homology of `F(u) ⊗ E(l, N)`, in the normalisation of Elias and
  Hogancamp, is free and concentrated in the homological degrees of the parity of the exponent
  sum of `u`;
* `Soergel.KFamily.sim_hmComplex_of_linearEquiv`: an isomorphism between the homologies in the
  normalisation of Elias and Hogancamp that moves the tridegree by the difference of the exponent
  sums is an isomorphism, without shift, in the normalisation of Hogancamp and Mellit.
-/

namespace Soergel

open BimoduleComplex Symmetrizer

variable {k : Type} [CommRing k]

namespace Symmetrizer

/-- The exponent sum of a concatenation of words with letters indexed by natural numbers. -/
theorem wordExp_word_append (N : ℕ) (u v : List (ℕ × Bool)) :
    wordExp (word N (u ++ v)) = wordExp (word N u) + wordExp (word N v) := by
  rw [word_append, wordExp_append]

/-- The exponent sum of a word all of whose letters are generators on `N` strands is the number
of its positive letters minus the number of its negative letters. -/
theorem wordExp_word_eq_sum {N : ℕ} {u : List (ℕ × Bool)} (hu : ∀ x ∈ u, x.1 + 1 < N) :
    wordExp (word N u) = (u.map fun x => if x.2 then (1 : ℤ) else -1).sum := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    obtain ⟨i, e⟩ := x
    have hi : i < N - 1 := by
      have := hu (i, e) List.mem_cons_self
      simp only at this
      omega
    rw [word_cons_of_lt N i e u hi, wordExp_cons, ih fun y hy => hu y (List.mem_cons_of_mem _ hy),
      List.map_cons, List.sum_cons]

/-- The exponent sum of the inverse word. -/
theorem wordExp_word_inv (N : ℕ) (u : List (ℕ × Bool)) :
    wordExp (word N (inv u)) = -wordExp (word N u) := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    obtain ⟨i, e⟩ := x
    have h : inv ((i, e) :: u) = inv u ++ [(i, !e)] := by
      simp [inv, Garside.invWord]
    rw [h, wordExp_word_append, ih]
    by_cases hi : i < N - 1
    · rw [word_cons_of_lt N i e u hi, word_cons_of_lt N i (!e) [] hi, wordExp_cons, wordExp_cons,
        word_nil, wordExp_nil]
      cases e <;> simp
    · rw [word_cons_of_le N i e u (Nat.not_lt.1 hi), word_cons_of_le N i (!e) [] (Nat.not_lt.1 hi),
        word_nil, wordExp_nil, add_zero]

/-- Reading a word whose letters are generators on `N` strands on one more strand does not change
its exponent sum. -/
theorem wordExp_word_succ {N : ℕ} {u : List (ℕ × Bool)} (hu : ∀ x ∈ u, x.1 + 1 < N) :
    wordExp (word (N + 1) u) = wordExp (word N u) := by
  rw [wordExp_word_eq_sum hu, wordExp_word_eq_sum fun x hx => Nat.lt_succ_of_lt (hu x hx)]

/-- Moving a word by one strand to the right does not change its exponent sum. -/
theorem wordExp_word_shiftWord_one {N : ℕ} {u : List (ℕ × Bool)} (hu : ∀ x ∈ u, x.1 + 1 < N) :
    wordExp (word (N + 1) (Garside.shiftWord 1 u)) = wordExp (word N u) := by
  rw [wordExp_word_eq_sum hu, wordExp_word_eq_sum fun x hx => by
    obtain ⟨y, hy, rfl⟩ := Garside.mem_shiftWord.1 hx
    have := hu y hy
    simp only
    omega]
  simp [Garside.shiftWord, Function.comp_def]

/-- The exponent sum of a run of `l` consecutive letters of sign `e`, all generators on `N`
strands. -/
theorem wordExp_word_risingNat {N a l : ℕ} (e : Bool) (h : a + l + 1 ≤ N) :
    wordExp (word N (risingNat a l e)) = if e then (l : ℤ) else -(l : ℤ) := by
  rw [wordExp_word_eq_sum fun x hx => by
    simp only [risingNat, List.mem_map, List.mem_range] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    simp only
    omega]
  cases e <;> simp [risingNat, Function.comp_def]

/-- The exponent sum of a descending run of `l` consecutive letters of sign `e`, all generators
on `N` strands. -/
theorem wordExp_word_fallingNat {N a l : ℕ} (e : Bool) (h : a + l + 1 ≤ N) :
    wordExp (word N (fallingNat a l e)) = if e then (l : ℤ) else -(l : ℤ) := by
  rw [wordExp_word_eq_sum fun x hx => by
    simp only [fallingNat, risingNat, List.mem_reverse, List.mem_map, List.mem_range] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    simp only
    omega]
  cases e <;> simp [fallingNat, risingNat, Function.comp_def]

end Symmetrizer

/-- Concentration in the homological degrees of a parity depends only on the parity. -/
theorem HHH.IsFreeOfParity.of_even_sub {n : ℕ} {M : BimoduleComplex k n} {p q : ℤ}
    (h : HHH.IsFreeOfParity M p) (hpq : Even (q - p)) : HHH.IsFreeOfParity M q := by
  intro a j b
  obtain ⟨h1, h2, h3⟩ := h a j b
  refine ⟨h1, h2, fun hb => h3 ?_⟩
  have : b + p = b + q - (q - p) := by ring
  rw [this]
  exact hb.sub_even hpq

namespace KFamily

variable (fam : KFamily k)

/-- The ranks of the homology of `F(u) ⊗ E(l, N)` in the two normalisations. -/
theorem finrank_HHH_hmComplex (l N : ℕ) (u : List (ℕ × Bool)) (i j b : ℤ) :
    Module.finrank k (HHH (fam.hmComplex l N u) i j b) =
      Module.finrank k (HHH ((rouquierEH k N (word N u)).tensor (fam.block l N))
        (i - wordExp (word N u)) j (b + wordExp (word N u))) := by
  obtain ⟨e⟩ := fam.nonempty_linearEquiv_HHH_hmComplex l N u i j b
  exact e.finrank_eq

/-- The homology of `F(u) ⊗ E(l, N)` in the normalisation of Hogancamp and Mellit is even and
free exactly when the homology in the normalisation of Elias and Hogancamp is free and
concentrated in the homological degrees of the parity of the exponent sum of the word. -/
theorem isEvenFree_hmComplex_iff (l N : ℕ) (u : List (ℕ × Bool)) :
    HHH.IsEvenFree (fam.hmComplex l N u) ↔
      HHH.IsFreeOfParity ((rouquierEH k N (word N u)).tensor (fam.block l N))
        (wordExp (word N u)) := by
  constructor
  · intro h a j b
    obtain ⟨e⟩ := fam.nonempty_linearEquiv_HHH_hmComplex l N u (a + wordExp (word N u)) j
      (b - wordExp (word N u))
    rw [add_sub_cancel_right, sub_add_cancel] at e
    obtain ⟨h1, h2, h3⟩ := h (a + wordExp (word N u)) j (b - wordExp (word N u))
    refine ⟨Module.Free.of_equiv e, Module.Finite.equiv e, fun hb => ?_⟩
    have : Subsingleton (HHH (fam.hmComplex l N u) (a + wordExp (word N u)) j
        (b - wordExp (word N u))) := h3 (by
      rcases hb with ⟨c, hc⟩
      exact ⟨c - wordExp (word N u), by linarith⟩)
    exact e.symm.toEquiv.subsingleton
  · intro h a j b
    obtain ⟨e⟩ := fam.nonempty_linearEquiv_HHH_hmComplex l N u a j b
    obtain ⟨h1, h2, h3⟩ := h (a - wordExp (word N u)) j (b + wordExp (word N u))
    refine ⟨Module.Free.of_equiv e.symm, Module.Finite.equiv e.symm, fun hb => ?_⟩
    have : Subsingleton (HHH ((rouquierEH k N (word N u)).tensor (fam.block l N))
        (a - wordExp (word N u)) j (b + wordExp (word N u))) := h3 (by
      rcases hb with ⟨c, hc⟩
      exact ⟨c + wordExp (word N u), by linarith⟩)
    exact e.toEquiv.subsingleton

/-- An isomorphism between the homologies of `F(u) ⊗ E(l, N)` and `F(u') ⊗ E(l', N')` in the
normalisation of Elias and Hogancamp that moves the tridegree `(a, j, b)` to
`(a + c, j, b - c)`, where `c` is the difference of the exponent sums of `u` and `u'`, gives the
same homology in the normalisation of Hogancamp and Mellit. -/
theorem sim_hmComplex_of_linearEquiv {l N l' N' : ℕ} {u u' : List (ℕ × Bool)} {c : ℤ}
    (hc : wordExp (word N u) = wordExp (word N' u') + c)
    (e : ∀ a j b : ℤ, Nonempty (HHH ((rouquierEH k N (word N u)).tensor (fam.block l N)) a j b
      ≃ₗ[k] HHH ((rouquierEH k N' (word N' u')).tensor (fam.block l' N')) (a + c) j (b - c))) :
    HHH.Sim (fam.hmComplex l N u) (fam.hmComplex l' N' u') := by
  intro a j b
  obtain ⟨e₁⟩ := fam.nonempty_linearEquiv_HHH_hmComplex l N u a j b
  obtain ⟨e₂⟩ := e (a - wordExp (word N u)) j (b + wordExp (word N u))
  obtain ⟨e₃⟩ := fam.nonempty_linearEquiv_HHH_hmComplex l' N' u' a j b
  rw [show a - wordExp (word N u) + c = a - wordExp (word N' u') by rw [hc]; ring,
    show b + wordExp (word N u) - c = b + wordExp (word N' u') by rw [hc]; ring] at e₂
  exact ⟨e₁.trans (e₂.trans e₃.symm)⟩

end KFamily

end Soergel
