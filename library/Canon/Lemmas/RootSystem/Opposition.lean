/-
The opposition involution of a longest word.
-/
import Canon.Lemmas.RootSystem.LongestWordWeights
import Canon.Lemmas.RootSystem.WordRootOrder

/-!
# The opposition involution of a longest word

A longest reduced word `w` of a Cartan datum sends every simple root `α_i` to the opposite
`-α_(σ i)` of a simple root; the map `σ` of the index set is the opposition involution.  It
conjugates the reflection `s_i` to `s_(σ i)`, so that for every position `r` of `w` the letters
after `r` with `σ` applied, followed by the letters before `r`, form a reduced word `x` of
length one less, which sends the simple root of the letter at `r` to the simple root of its
image under `σ`.

## Main results

* `CartanDatum.wordProd_append_singleton_eq_cons_of_neg`: a word that sends `α_i` to `-α_l`
  conjugates `s_i` to `s_l`.
* `CartanDatum.IsLongestWord.exists_opposition`: the map `σ` exists.
* `CartanDatum.wordProd_map_drop_append_take`: moving a final segment of `w` to the front, with
  `σ` applied to its letters, does not change the product.
* `CartanDatum.IsLongestWord.map`: the word `w` with `σ` applied to its letters is a longest
  word.
* `CartanDatum.IsLongestWord.isReducedWord_map_drop_append_take`: the word `x` of a position.
* `CartanDatum.IsLongestWord.opposition_involutive`, `CartanDatum.IsLongestWord.wordProd_reverse_map`,
  `CartanDatum.IsLongestWord.reverse_map_reverse_map`: `σ` is an involution, the word `w` read
  backwards with `σ` applied has the same map `σ`, and doing this twice gives `w` back.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} (C : CartanDatum I)

/-- If a word sends the simple root `α_i` to the opposite `-α_l` of a simple root, then it
conjugates the reflection `s_i` to the reflection `s_l`. -/
theorem wordProd_append_singleton_eq_cons_of_neg (x : List I) (i l : I)
    (h : C.wordProd x (Finsupp.single i 1) = -Finsupp.single l 1) :
    C.wordProd (x ++ [i]) = C.wordProd (l :: x) := by
  have hd : (C.d i : ℤ) = C.d l := by
    have h1 := C.latticeForm_wordProd x (Finsupp.single i 1) (Finsupp.single i 1)
    rw [h, map_neg, map_neg, AddMonoidHom.neg_apply, neg_neg, latticeForm_single_single,
      latticeForm_single_single, C.cartan_diag, C.cartan_diag] at h1
    linarith
  have hdpos : (0 : ℤ) < C.d l := by exact_mod_cast C.d_pos l
  refine AddMonoidHom.ext fun μ => ?_
  rw [wordProd_append_singleton, wordProd_cons, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
    rootLatticeReflection_apply, rootLatticeReflection_apply, map_sub]
  have h2 : C.wordProd x (Finsupp.single i (C.simpleCoroot i μ)) =
      -Finsupp.single l (C.simpleCoroot i μ) := by
    rw [← Finsupp.smul_single_one i, map_zsmul, h, smul_neg, Finsupp.smul_single_one]
  have h3 : C.simpleCoroot l (C.wordProd x μ) = -C.simpleCoroot i μ := by
    have h4 := C.latticeForm_wordProd x (Finsupp.single i 1) μ
    rw [h, map_neg, AddMonoidHom.neg_apply, latticeForm_single_left, latticeForm_single_left,
      one_mul, one_mul, hd] at h4
    have h5 : (C.d l : ℤ) * C.simpleCoroot l (C.wordProd x μ) =
        (C.d l : ℤ) * -C.simpleCoroot i μ := by linarith
    exact mul_left_cancel₀ hdpos.ne' h5
  rw [h2, h3, Finsupp.single_neg]

/-- **The opposition involution.**  A longest reduced word sends every simple root `α_i` to the
opposite `-α_(σ i)` of a simple root, for a map `σ` of the index set. -/
theorem IsLongestWord.exists_opposition {w : List I} (hw : C.IsLongestWord w) :
    ∃ σ : I → I, ∀ i, C.wordProd w (Finsupp.single i 1) = -Finsupp.single (σ i) 1 :=
  Classical.axiom_of_choice fun i => IsLongestWord.exists_wordProd_single_eq C hw i

variable {C}

/-- The product of a word can be cancelled on the right: it is surjective. -/
theorem wordProd_comp_right_cancel {x : List I} {f g : (I →₀ ℤ) →+ (I →₀ ℤ)}
    (h : f.comp (C.wordProd x) = g.comp (C.wordProd x)) : f = g := by
  refine AddMonoidHom.ext fun μ => ?_
  have h1 := DFunLike.congr_fun h (C.wordProd x.reverse μ)
  rwa [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, C.wordProd_apply_reverse] at h1

/-- A word with the product and the length of a reduced word is reduced. -/
theorem IsReducedWord.of_wordProd_eq {u v : List I} (hu : C.IsReducedWord u)
    (h : C.wordProd v = C.wordProd u) (hlen : v.length = u.length) : C.IsReducedWord v :=
  fun w' hw' => hlen ▸ hu w' (hw'.trans h)

section opposition

variable {w : List I} {σ : I → I}
  (hσ : ∀ i, C.wordProd w (Finsupp.single i 1) = -Finsupp.single (σ i) 1)

include hσ

/-- A word `w` that sends every simple root `α_i` to the opposite of a simple root `α_(σ i)`
conjugates the product of a word `u` to the product of the word `u` with `σ` applied to its
letters. -/
theorem wordProd_map_comp (u : List I) :
    (C.wordProd (u.map σ)).comp (C.wordProd w) = (C.wordProd w).comp (C.wordProd u) := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    have h1 := C.wordProd_append_singleton_eq_cons_of_neg w i (σ i) (hσ i)
    rw [wordProd_append_singleton, wordProd_cons] at h1
    rw [List.map_cons, wordProd_cons, wordProd_cons, AddMonoidHom.comp_assoc, ih,
      ← AddMonoidHom.comp_assoc, ← h1, AddMonoidHom.comp_assoc]

/-- Moving a final segment of `w` to the front, with `σ` applied to its letters, does not change
the product. -/
theorem wordProd_map_drop_append_take (n : ℕ) :
    C.wordProd ((w.drop n).map σ ++ w.take n) = C.wordProd w := by
  have h1 : C.wordProd w = (C.wordProd (w.take n)).comp (C.wordProd (w.drop n)) := by
    rw [← wordProd_append, List.take_append_drop]
  refine wordProd_comp_right_cancel (C := C) (x := w.drop n) ?_
  rw [wordProd_append, AddMonoidHom.comp_assoc, ← h1, wordProd_map_comp hσ, h1,
    AddMonoidHom.comp_assoc]

/-- The word `w` with `σ` applied to its letters has the same product as `w`. -/
theorem wordProd_map : C.wordProd (w.map σ) = C.wordProd w := by
  have h := wordProd_map_drop_append_take hσ 0
  rwa [List.drop_zero, List.take_zero, List.append_nil] at h

/-- If a longest word `w` sends every simple root `α_i` to `-α_(σ i)`, the word `w` with `σ`
applied to its letters is a longest word. -/
theorem IsLongestWord.map (hw : C.IsLongestWord w) : C.IsLongestWord (w.map σ) :=
  ⟨hw.1.of_wordProd_eq (wordProd_map hσ) (List.length_map _),
    fun w' hw' => by rw [List.length_map]; exact hw.2 w' hw'⟩

/-- Let a longest word `w` send every simple root `α_i` to `-α_(σ i)`, and let `r` be a position
of `w`.  The letters after `r` with `σ` applied, followed by the letters before `r`, form a word
`x` that sends the simple root of the letter at `r` to the simple root of its image under `σ`,
and `x` followed by the letter at `r` is reduced. -/
theorem IsLongestWord.isReducedWord_map_drop_append_take (hw : C.IsLongestWord w)
    (r : Fin w.length) :
    C.IsReducedWord (((w.drop (r + 1)).map σ ++ w.take r) ++ [w.get r]) ∧
      C.wordProd ((w.drop (r + 1)).map σ ++ w.take r) (Finsupp.single (w.get r) 1) =
        Finsupp.single (σ (w.get r)) 1 := by
  have hdrop : w.drop r = w.get r :: w.drop (r + 1) := by
    rw [List.get_eq_getElem, List.drop_eq_getElem_cons r.isLt]
  have hy := wordProd_map_drop_append_take hσ (r : ℕ)
  rw [hdrop, List.map_cons, List.cons_append] at hy
  have hred : C.IsReducedWord (σ (w.get r) :: ((w.drop (r + 1)).map σ ++ w.take r)) := by
    refine hw.1.of_wordProd_eq hy ?_
    have h1 : (w.drop (r + 1)).length + (w.take r).length + 1 = w.length := by
      rw [List.length_drop, List.length_take]
      have := r.isLt
      omega
    rw [List.length_cons, List.length_append, List.length_map]
    exact h1
  have hx : C.wordProd ((w.drop (r + 1)).map σ ++ w.take r) (Finsupp.single (w.get r) 1) =
      Finsupp.single (σ (w.get r)) 1 := by
    have h1 : C.wordProd ((w.drop (r + 1)).map σ ++ w.take r) =
        (C.rootLatticeReflection (σ (w.get r))).comp (C.wordProd w) := by
      rw [← hy, wordProd_cons, ← AddMonoidHom.comp_assoc, rootLatticeReflection_comp_self,
        AddMonoidHom.id_comp]
    rw [h1, AddMonoidHom.comp_apply, hσ, map_neg, rootLatticeReflection_single_self,
      Finsupp.single_neg, neg_neg]
  have hnn : 0 ≤ C.wordProd ((w.drop (r + 1)).map σ ++ w.take r) (Finsupp.single (w.get r) 1) := by
    rw [hx]
    exact Finsupp.single_nonneg.mpr zero_le_one
  exact ⟨IsReducedWord.append_singleton C
    (IsReducedWord.of_append_right C (u := [σ (w.get r)]) hred) _ hnn, hx⟩

/-- The map `σ` of a longest word is an involution. -/
theorem IsLongestWord.opposition_involutive (hw : C.IsLongestWord w) : Function.Involutive σ := by
  intro i
  have h1 : C.wordProd w (C.wordProd w (Finsupp.single i 1)) = Finsupp.single i 1 := by
    have h2 := C.wordProd_reverse_apply w (Finsupp.single i 1)
    rwa [← IsLongestWord.wordProd_eq C hw (IsLongestWord.reverse C hw)] at h2
  rw [hσ, map_neg, hσ, neg_neg] at h1
  exact Finsupp.single_left_injective one_ne_zero h1

/-- The word `w` read backwards with `σ` applied to its letters is a longest word with the same
map `σ`. -/
theorem IsLongestWord.wordProd_reverse_map (hw : C.IsLongestWord w) (i : I) :
    C.wordProd (w.map σ).reverse (Finsupp.single i 1) = -Finsupp.single (σ i) 1 := by
  rw [IsLongestWord.wordProd_eq C (IsLongestWord.reverse C (IsLongestWord.map hσ hw)) hw, hσ]

/-- Reading backwards and applying `σ`, twice, gives the word back. -/
theorem IsLongestWord.reverse_map_reverse_map (hw : C.IsLongestWord w) :
    ((w.map σ).reverse.map σ).reverse = w := by
  rw [List.map_reverse, List.reverse_reverse, List.map_map,
    (IsLongestWord.opposition_involutive hσ hw).comp_self, List.map_id]

end opposition

end CartanDatum

end QuantumGroup
