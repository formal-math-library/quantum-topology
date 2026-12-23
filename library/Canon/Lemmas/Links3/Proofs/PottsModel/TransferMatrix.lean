import Canon.Lemmas.Graph.Transfer.Operator
import Canon.Published3.PottsModel.TransferMatrix

/-!
# Two forms of the transfer matrix on partitions

The words of letters over a row of sites (`Graph.Transfer`) are the sequences of steps of the
transfer matrix of the Potts model (`Published3.PottsModel`), with the same operators.  The value of
a word leaves out the weight `c` of one component of the graph.
-/

namespace Published3.Links.PottsModel

open Published3.PottsModel Graph.Transfer

variable {σ ι K : Type*} [CommSemiring K]

/-- The join operators agree. -/
theorem joinOp_eq (d : K) (i j : σ) : joinOp d i j = joinOperator d i j := by
  classical
  refine Finsupp.lhom_ext fun P x => ?_
  rw [joinOp_single, joinOperator, Finsupp.linearCombination_single]
  split_ifs with h
  · have : merge P i j = P := by
      ext a b
      refine ⟨?_, .inl⟩
      rintro (h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact h1
      · exact P.trans h1 (P.trans h h2)
      · exact P.trans h1 (P.trans (P.symm h) h2)
    rw [this, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_comm]
  · have : merge P i j = P ⊔ Relation.EqvGen.setoid fun x y => x = i ∧ y = j := by
      refine le_antisymm ?_ (sup_le (fun _ _ h => .inl h) (Setoid.eqvGen_le fun x y ⟨hx, hy⟩ =>
        .inr (.inl ⟨hx ▸ P.refl _, hy ▸ P.refl _⟩)))
      have h1 : P ≤ P ⊔ Relation.EqvGen.setoid fun x y => x = i ∧ y = j := le_sup_left
      have h2 : (P ⊔ Relation.EqvGen.setoid fun x y => x = i ∧ y = j) i j :=
        (le_sup_right : _ ≤ P ⊔ Relation.EqvGen.setoid fun x y => x = i ∧ y = j)
          (.rel _ _ ⟨rfl, rfl⟩)
      rintro a b (h | ⟨h, h'⟩ | ⟨h, h'⟩)
      · exact h1 h
      · exact Setoid.trans' _ (h1 h) (Setoid.trans' _ h2 (h1 h'))
      · exact Setoid.trans' _ (h1 h) (Setoid.trans' _ (Setoid.symm' _ h2) (h1 h'))
    rw [this, one_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- The detach operators agree. -/
theorem detachOp_eq (c : K) (i : σ) : detachOp c i = detachOperator c i := by
  classical
  refine Finsupp.lhom_ext fun P x => ?_
  rw [detachOp_single, detachOperator, Finsupp.linearCombination_single]
  have hi : IsAlone P i ↔ ∀ x, P i x → x = i :=
    forall_congr' fun a => ⟨fun h h' => h (P.symm h'), fun h h' => h (P.symm h')⟩
  by_cases h : IsAlone P i
  · rw [if_pos h, if_pos (hi.1 h)]
    have : detach P i = P := by
      ext a b
      refine ⟨?_, fun hab => ?_⟩
      · rintro (rfl | ⟨-, -, h1⟩)
        exacts [P.refl _, h1]
      · by_cases ha : a = i
        · exact .inl (ha.trans (h b (ha ▸ P.symm hab)).symm)
        · by_cases hb : b = i
          · exact .inl ((h a (hb ▸ hab)).trans hb.symm)
          · exact .inr ⟨ha, hb, hab⟩
    rw [this, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_comm]
  · rw [if_neg h, if_neg fun h' => h (hi.2 h')]
    have : detach P i = P ⊓ Setoid.ker (· = i) := by
      ext a b
      refine ⟨?_, ?_⟩
      · rintro (rfl | ⟨ha, hb, h1⟩)
        exacts [⟨P.refl _, rfl⟩, ⟨h1, by simp [Setoid.ker_def, ha, hb]⟩]
      · rintro ⟨h1, h2⟩
        simp only [Setoid.ker_def, eq_iff_iff] at h2
        by_cases ha : a = i
        · exact .inl (ha.trans (h2.1 ha).symm)
        · exact .inr ⟨ha, fun hb => ha (h2.2 hb), h1⟩
    rw [this, one_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- The step of a letter: the label of an edge has the weight of its presence first. -/
def step (wt : ι → K × K) : Letter σ ι → Step σ K
  | .edge i j x => .edge i j (wt x).2 (wt x).1
  | .lift i x => .verticalEdge i (wt x).2 (wt x).1
  | .cut i => .vertex i

omit [CommSemiring K] in
/-- Every step is the step of exactly one letter with a pair of weights as its label. -/
theorem bijective_step : Function.Bijective (step id : Letter σ (K × K) → Step σ K) :=
  Function.bijective_iff_has_inverse.2 ⟨fun
    | .edge i j a p => .edge i j (p, a)
    | .verticalEdge i a p => .lift i (p, a)
    | .vertex i => .cut i, by rintro (_ | _ | _) <;> rfl, by rintro (_ | _ | _) <;> rfl⟩

/-- The operators of letters and steps agree. -/
theorem letterOp_eq (c d : K) (wt : ι → K × K) (a : Letter σ ι) :
    letterOp c d wt a = (step wt a).operator c d := by
  cases a <;> simp only [letterOp, step, Step.operator, joinOp_eq, detachOp_eq] <;> rfl

/-- The operator of a word is the transfer matrix of its steps. -/
theorem wordOp_eq (c d : K) (wt : ι → K × K) (w : List (Letter σ ι)) :
    wordOp c d wt w = transferMatrix c d (w.map (step wt)) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [wordOp, ih, letterOp_eq, transferMatrix, transferMatrix, List.map_cons, List.map_cons,
      List.reverse_cons, List.prod_append, List.prod_singleton]
    rfl

open scoped Classical in
/-- The value of a word on a partition, times `c`, from the transfer matrix of its steps. -/
private theorem mul_wordValue [Fintype σ] [Nonempty σ] (c d : K) (wt : ι → K × K)
    (w : List (Letter σ ι)) (P : Setoid σ) :
    c * wordValue c d wt w P =
      Finsupp.linearCombination K (fun r : Setoid σ => c ^ Fintype.card (Quotient r))
        (transferMatrix c d (w.map (step wt)) (.single P 1)) := by
  rw [wordValue_eq_endValue_wordOp, ← wordOp_eq, ← smul_eq_mul, ← LinearMap.smul_apply]
  refine LinearMap.congr_fun (Finsupp.lhom_ext fun Q x => ?_) _
  have : Nonempty (Quotient Q) := ‹Nonempty σ›.map (Quotient.mk Q)
  have h : Fintype.card (Quotient Q) ≠ 0 := Fintype.card_ne_zero
  rw [LinearMap.smul_apply, endValue_single, Finsupp.linearCombination_single, smul_eq_mul,
    smul_eq_mul, Nat.card_eq_fintype_card, mul_left_comm, mul_pow_sub_one h]

/-- On a row of sites without edges the partition function is `c` times the value of the word, which
leaves out the weight of one component. -/
theorem partitionFunction_eq [Fintype σ] [Nonempty σ] (c d : K) (wt : ι → K × K)
    (w : List (Letter σ ι)) :
    partitionFunction c d (w.map (step wt)) = c * wordValue c d wt w ⊥ :=
  (mul_wordValue c d wt w ⊥).symm

/-- Every partition of the sites is made by edges that are always present. -/
private theorem exists_edges [Finite σ] (c d : K) (P : Setoid σ) :
    ∃ l : List (σ × σ), transferMatrix c d (l.map fun x => .edge x.1 x.2 0 1) (.single ⊥ 1) =
      .single P 1 := by
  classical
  have : Finite (Setoid σ) := .of_injective (fun r : Setoid σ => r.r) fun r s h => by
    ext a b
    exact iff_of_eq (congrFun (congrFun h a) b)
  let S : Set (Setoid σ) := {Q | Q ≤ P ∧ ∃ l : List (σ × σ),
    transferMatrix c d (l.map fun x => .edge x.1 x.2 0 1) (.single ⊥ 1) = .single Q 1}
  obtain ⟨Q, ⟨hQ, l, hl⟩, hmax⟩ := S.toFinite.exists_maximal ⟨⊥, bot_le, [], rfl⟩
  suffices P ≤ Q from ⟨l, by rw [hl, le_antisymm hQ this]⟩
  intro i j hij
  by_contra h
  have hle : merge Q i j ≤ P := by
    rintro a b (h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hQ h1
    · exact P.trans (hQ h1) (P.trans hij (hQ h2))
    · exact P.trans (hQ h1) (P.trans (P.symm hij) (hQ h2))
  refine h (hmax ⟨hle, l ++ [(i, j)], ?_⟩ (fun _ _ h1 => .inl h1)
    (.inr (.inl ⟨Q.refl i, Q.refl j⟩)))
  rw [transferMatrix] at hl
  rw [transferMatrix, List.map_append, List.map_append, List.reverse_append, List.prod_append,
    Module.End.mul_apply, hl]
  simp [Step.operator, ← joinOp_eq, joinOp_single, h]

/-- On any partition of the sites the value of the word, times `c`, is the partition function of the
graph in which edges that are always present join the sites of each block at the start. -/
theorem exists_partitionFunction_eq [Fintype σ] [Nonempty σ] (c d : K) (P : Setoid σ) :
    ∃ l : List (σ × σ), ∀ (wt : ι → K × K) (w : List (Letter σ ι)),
      partitionFunction c d ((l.map fun x => .edge x.1 x.2 0 1) ++ w.map (step wt)) =
        c * wordValue c d wt w P := by
  obtain ⟨l, hl⟩ := exists_edges c d P
  refine ⟨l, fun wt w => ?_⟩
  rw [mul_wordValue, partitionFunction, ← hl, transferMatrix, List.map_append, List.reverse_append,
    List.prod_append]
  rfl

end Published3.Links.PottsModel
