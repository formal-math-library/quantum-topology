import Canon.Lemmas.WFoam.CappedStrand
import Canon.Lemmas.WFoam.ArrowKnotEquiv
import Canon.Lemmas.WKnot.ArrowDivision

/-!
# The weight of arrow diagrams on the capped strand

The weight system of arrow diagrams on a long line sends the single arrow to the variable `X 0`
and the wheel with `k + 2` spokes to the variable `X (k + 1)`. The weight of a word whose last
letter is an arrow head is a multiple of `X 0` (`WKnot.exists_wordWeight_concat_head`), so the
weight with `X 0` set to zero vanishes on the diagrams on one strand that have an arrow head at
the top, and it defines a linear map on the space of arrow diagrams on orientable foam skeleta
(`WFoamB.ArrowSpace.cappedWeight`): the class of a diagram on the capped strand is sent to the
weight of its word with `X 0` set to zero, and the class of every other diagram to zero.

The wheels on the capped strand are sent to the variables `X 1, X 2, …`
(`WFoamB.ArrowSpace.cappedWeight_wheel`): there are no relations between the wheels on the
capped strand, as in Lemma 4.5 of Bar-Natan and Dancso, *Finite type invariants of w-knotted
objects II*.
-/

namespace WKnot

open Finset

/-- The weight of a word whose last letter is an arrow head is a multiple of the variable
`X 0`: no other arrow has this head between its ends, so the arrow is a fixed point of every
permutation that contributes to the weight. -/
theorem exists_wordWeight_concat_head {u : List (ℕ ⊕ ℕ)} {a : ℕ}
    (hv : Valid (u ++ [Sum.inr a])) :
    ∃ p : MvPolynomial ℕ ℚ, wordWeight (u ++ [Sum.inr a]) = p * MvPolynomial.X 0 := by
  have hnd := hv.nodup
  have hau : Sum.inr a ∉ u := fun h =>
    (List.nodup_append.1 hnd).2.2 _ h _ List.mem_cons_self rfl
  have ha : a ∈ (tails (u ++ [Sum.inr a])).toFinset :=
    List.mem_toFinset.2 (mem_tails.2 (hv.inr_mem_iff.1 (List.mem_append_right _
      List.mem_cons_self)))
  have hidx : (u ++ [Sum.inr a]).idxOf (Sum.inr a) = u.length := by
    rw [List.idxOf_append_of_notMem hau, List.idxOf_cons_self, add_zero]
  have hlt : ∀ x : ℕ ⊕ ℕ, x ∈ u ++ [Sum.inr a] → x ≠ Sum.inr a →
      ¬u.length < (u ++ [Sum.inr a]).idxOf x := by
    intro x hx hxa
    have hxu : x ∈ u := by
      rcases List.mem_append.1 hx with h | h
      · exact h
      · exact absurd (List.mem_singleton.1 h) hxa
    rw [List.idxOf_append_of_mem hxu]
    exact not_lt.2 (List.idxOf_lt_length_of_mem hxu).le
  have hzero : ∀ i ∈ (tails (u ++ [Sum.inr a])).toFinset.erase a, ∀ j ∈ ({a} : Finset ℕ),
      ((spanEntry (u ++ [Sum.inr a]) i j : ℤ) : MvPolynomial ℕ ℚ) = 0 := by
    intro i hi j hj
    rw [mem_singleton] at hj
    subst hj
    obtain ⟨hia, hit⟩ := mem_erase.1 hi
    have hl : Sum.inl i ∈ u ++ [Sum.inr j] := mem_tails.1 (List.mem_toFinset.1 hit)
    have hr : Sum.inr i ∈ u ++ [Sum.inr j] := hv.inr_mem_iff.2 hl
    unfold spanEntry
    rw [if_neg hia, hidx, if_neg (hlt _ hl (by simp)),
      if_neg (hlt _ hr fun h => hia (Sum.inr.inj h))]
    simp
  refine ⟨cycleSum (fun n => MvPolynomial.X (n - 1))
    (fun i j => ((spanEntry (u ++ [Sum.inr a]) i j : ℤ) : MvPolynomial ℕ ℚ))
    ((tails (u ++ [Sum.inr a])).toFinset.erase a), ?_⟩
  have hU : (tails (u ++ [Sum.inr a])).toFinset =
      (tails (u ++ [Sum.inr a])).toFinset.erase a ∪ {a} := by
    rw [union_comm, ← insert_eq, insert_erase ha]
  unfold wordWeight
  rw [hU, cycleSum_union _ (disjoint_singleton_right.2 (notMem_erase a _)) hzero,
    cycleSum_singleton, ← hU]
  simp [spanEntry]

end WKnot

namespace WFoamB

open Diagram

namespace ArrowSpace

open CappedStrand

open WKnot.ArrowSpace (killArrow killArrow_X_zero killArrow_X_succ)

/-- The weight of arrow diagrams on one strand with the weight of the single arrow set to
zero, as a homomorphism of algebras. -/
noncomputable def capWeight : ArrowAlgebra ℚ 1 →ₐ[ℚ] MvPolynomial ℕ ℚ :=
  killArrow.comp (WKnot.ArrowSpace.weightSystem.comp ArrowAlgebra.toKnot)

/-- The value of the weight on the class of a diagram on one strand. -/
theorem capWeight_of (D : StrandDiagram 1) :
    capWeight (ArrowAlgebra.of ℚ D) = killArrow (WKnot.wordWeight (D.1 0)) := by
  unfold capWeight
  rw [AlgHom.comp_apply, AlgHom.comp_apply, ArrowAlgebra.toKnot_of,
    WKnot.ArrowSpace.weightSystem_of, WKnot.wordWeight_word_ofWord (StrandDiagram.valid_word D)]

/-- The weight vanishes on the class of a diagram on one strand whose top end is an arrow
head. -/
theorem capWeight_of_head (D : StrandDiagram 1)
    (h : ∃ (u : List (ℕ ⊕ ℕ)) (a : ℕ), D.1 0 = u ++ [Sum.inr a]) :
    capWeight.toLinearMap (ArrowAlgebra.of ℚ D) = 0 := by
  obtain ⟨u, a, e⟩ := h
  have hv := StrandDiagram.valid_word D
  rw [e] at hv
  obtain ⟨p, hp⟩ := WKnot.exists_wordWeight_concat_head hv
  rw [AlgHom.toLinearMap_apply, capWeight_of, e, hp, map_mul, killArrow_X_zero, mul_zero]

/-- The **weight of arrow diagrams on the capped strand**, a linear map on the space of arrow
diagrams on orientable foam skeleta: the class of a valid diagram on the capped strand is sent
to the weight of its word with the variable `X 0` set to zero, and the class of every other
diagram to zero. -/
noncomputable def cappedWeight : Raw ℚ true →ₗ[ℚ] MvPolynomial ℕ ℚ :=
  capMap ℚ capWeight.toLinearMap capWeight_of_head

/-- The weight of the class of a diagram on one strand placed on the capped strand. -/
theorem cappedWeight_of_cappedWord (D : StrandDiagram 1) :
    cappedWeight (of ℚ true (cappedWord (D.1 0))) = killArrow (WKnot.wordWeight (D.1 0)) := by
  unfold cappedWeight
  rw [capMap_of_cappedWord, AlgHom.toLinearMap_apply, capWeight_of]

/-- A word in the arrows `0, …, n - 1`, given with its arrows in `Fin n`, in which every arrow
has a tail and a head, is the word of a diagram on one strand. -/
theorem isValid_map_val {n : ℕ} {w : List (Fin n ⊕ Fin n)} (hv : WKnot.Valid w)
    (ht : ∀ i : Fin n, i ∈ WKnot.tails w) :
    ArrowWord.IsValid (fun _ : Fin 1 => w.map (Sum.map Fin.val Fin.val)) := by
  have h1 : (WKnot.tails w).Perm (List.finRange n) :=
    (List.perm_ext_iff_of_nodup hv.1 (List.nodup_finRange n)).2 fun i =>
      ⟨fun _ => List.mem_finRange i, fun _ => ht i⟩
  have h2 : ((WKnot.tails w).map Fin.val).Perm (List.range n) := by
    rw [← List.map_coe_finRange_eq_range]
    exact h1.map _
  have h3 : ((WKnot.heads w).map Fin.val).Perm (List.range n) := (hv.2.map _).trans h2
  have hp : (w.map (Sum.map Fin.val Fin.val)).Perm
      ((List.range n).flatMap fun a => [(Sum.inl a : ℕ ⊕ ℕ), Sum.inr a]) := by
    refine (ArrowWord.perm_tails_append_heads _).trans ?_
    refine List.Perm.trans ?_ (ArrowWord.perm_tails_append_heads _).symm
    rw [ArrowWord.tails_allEnds, ArrowWord.heads_allEnds, WKnot.tails_map, WKnot.heads_map]
    exact (h2.map _).append (h3.map _)
  have he : ArrowWord.ends (fun _ : Fin 1 => w.map (Sum.map Fin.val Fin.val)) =
      w.map (Sum.map Fin.val Fin.val) := ArrowWord.ends_fin_one _
  exact (ArrowWord.isValid_of_perm (he.symm ▸ hp)).2

/-- **There are no relations between the wheels on the capped strand**: the weight of the
wheel with `k + 2` spokes on the capped strand, the alternating sum of the classes of the
diagrams of its `2 ^ (k + 2)` words, is the variable `X (k + 1)`. -/
theorem cappedWeight_wheel (k : ℕ) :
    cappedWeight (∑ s : Finset (Fin (k + 2)), ((-1) ^ s.card : ℚ) •
      of ℚ true (cappedWord ((WKnot.wheelWord (k + 2) s).map (Sum.map Fin.val Fin.val)))) =
        MvPolynomial.X (k + 1) := by
  have hval : ∀ s : Finset (Fin (k + 2)), ArrowWord.IsValid
      (fun _ : Fin 1 => (WKnot.wheelWord (k + 2) s).map (Sum.map Fin.val Fin.val)) := by
    intro s
    refine isValid_map_val (WKnot.valid_wheelWord _ s) fun i => ?_
    rw [WKnot.tails_wheelWord, List.mem_map]
    exact ⟨(finRotate (k + 2)).symm i, List.mem_finRange _, (finRotate (k + 2)).apply_symm_apply i⟩
  have hterm : ∀ s : Finset (Fin (k + 2)),
      cappedWeight (of ℚ true (cappedWord ((WKnot.wheelWord (k + 2) s).map
        (Sum.map Fin.val Fin.val)))) =
          killArrow (WKnot.wordWeight (WKnot.wheelWord (k + 2) s)) := by
    intro s
    have h := cappedWeight_of_cappedWord ⟨_, hval s⟩
    rw [h, WKnot.wordWeight_map _ (WKnot.valid_wheelWord _ s)
      (Fin.val_injective.injOn)]
  rw [map_sum]
  simp_rw [map_smul, hterm]
  rw [← killArrow_X_succ k, ← WKnot.sum_wordWeight_wheelWord k, map_sum]
  simp_rw [map_smul]

end ArrowSpace

end WFoamB
