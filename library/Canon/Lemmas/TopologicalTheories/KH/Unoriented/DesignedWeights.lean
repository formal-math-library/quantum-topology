/-
The weights of the designed grid of a braid word for the unoriented skein cone over F2.
-/
import Canon.Lemmas.Dowlin.MergeBlocks
import Canon.Lemmas.Dowlin.MergePotential
import Canon.Lemmas.TopologicalTheories.KH.Unoriented.Family
import Canon.Lemmas.TopologicalTheories.KH.Unoriented.Potential

/-!
# The weights of the designed grid over the field with two elements

The `O`s of the designed grid carry their variables, the `X`s outside the blocks linear forms `f`,
and every block a linear form `a`, such that the potential vanishes and, up to the relations of
the grid, `f` is the variable of the `O` in the row and `a` the sum of the two rows of the block
(`FarTopology.KH.IsSkewWeights`, `FarTopology.KH.exists_isSkewWeights`).  At the oriented
smoothing every `X` then has a weight congruent to the variable of its column
(`FarTopology.KH.markForm_add_X_mem`).

## Main declarations

* `FarTopology.KH.xWeight`: the weights of a diagram with given forms at the `X`s.
* `FarTopology.KH.IsSkewWeights`, `FarTopology.KH.markForm`, `FarTopology.KH.skewGrid`.

## Main results

* `FarTopology.KH.exists_isSkewWeights`, `FarTopology.KH.potential_markForm`.
* `FarTopology.KH.skewWeightAt_skewGrid`: the family at the oriented choices.
-/

open Finset Function Grid Grid.BraidGrid Dowlin
open MvPolynomial (X)

noncomputable section

namespace FarTopology.KH

section Diagram

variable {n : ℕ} {A : Type} [CommRing A] (D : Diagram n) (U F : Fin n → A)

/-- The weights of a diagram: `U i` at the `O` and `F i` at the `X` of the column `i`. -/
def xWeight (p : Fin n × Fin n) : A :=
  if p.2 = D.O p.1 then U p.1 else if p.2 = D.X p.1 then F p.1 else 1

/-- The weight of an `O`. -/
theorem xWeight_O (i : Fin n) : xWeight D U F (i, D.O i) = U i := if_pos rfl

/-- The weight of an `X`. -/
theorem xWeight_X (i : Fin n) : xWeight D U F (i, D.X i) = F i := by
  rw [xWeight, if_neg (D.O_ne_X i).symm, if_pos rfl]

/-- The weight of a cell without a mark. -/
theorem xWeight_of_ne {p : Fin n × Fin n} (hO : p.2 ≠ D.O p.1) (hX : p.2 ≠ D.X p.1) :
    xWeight D U F p = 1 := by
  rw [xWeight, if_neg hO, if_neg hX]

/-- The product of the weights in the row of an `O`. -/
theorem prod_xWeight_row (a : Fin n) :
    ∏ x, xWeight D U F (x, D.O a) = U a * F (D.X.symm (D.O a)) := by
  have hX : D.X (D.X.symm (D.O a)) = D.O a := Equiv.apply_symm_apply _ _
  have hne : a ≠ D.X.symm (D.O a) := fun e => D.O_ne_X a (D.X.symm_apply_eq.1 e.symm)
  rw [Fintype.prod_eq_mul a (D.X.symm (D.O a)) hne fun x hx => xWeight_of_ne D U F
    (fun e : D.O a = D.O x => hx.1 (D.O.injective e).symm)
    fun e : D.O a = D.X x => hx.2 (by rw [e, Equiv.symm_apply_apply]), xWeight_O]
  conv_lhs => rw [← hX, Equiv.symm_apply_apply, xWeight_X]

/-- The product of the weights in a column. -/
theorem prod_xWeight_col (c : Fin n) : ∏ y, xWeight D U F (c, y) = U c * F c := by
  rw [Fintype.prod_eq_mul (D.O c) (D.X c) (D.O_ne_X c)
    fun r hr => xWeight_of_ne D U F hr.1 hr.2, xWeight_O, xWeight_X]

/-- The potential of these weights. -/
theorem potential_xWeight :
    potential (xWeight D U F) = ∑ c, F c * (U (D.O.symm (D.X c)) - U c) := by
  have hrow : ∑ i, ∏ x, xWeight D U F (x, i) = ∑ c, F c * U (D.O.symm (D.X c)) := by
    rw [← Equiv.sum_comp D.X fun i => ∏ x, xWeight D U F (x, i)]
    refine sum_congr rfl fun c _ => ?_
    have h := prod_xWeight_row D U F (D.O.symm (D.X c))
    rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply] at h
    rw [h, mul_comm]
  simp only [potential, sum_sub_distrib, mul_sub]
  rw [hrow]
  exact congrArg _ (sum_congr rfl fun c _ => by rw [prod_xWeight_col, mul_comm])

end Diagram

variable {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The variables of the designed grid over the field with two elements. -/
abbrev DesignedRing : Type := MvPolynomial (Fin (size w)) (ZMod 2)

/-- The column after which a column follows: the one of the `O` in the row of its `X`. -/
def prevColumn (c : Fin (size w)) : Fin (size w) :=
  (diagram w (oriented w)).O.symm ((diagram w (oriented w)).X c)

/-- A column outside all blocks. -/
abbrev IsOutside (c : Fin (size w)) : Prop := ∀ t, c ∉ pointCols (blockPoint w t)

/-- In a block a column follows a step. -/
theorem prevColumn_exit (t : Fin w.length) (e : Bool) :
    prevColumn w (colIdx w (.exit t e)) = colIdx w (.step t (side w t (!(sgn w t ^^ e)))) := by
  rw [prevColumn, diagram_X, show rowX w (oriented w) (.exit t e) = .block t (!(sgn w t ^^ e)) by
    simp [rowX, oriented], symm_O_block]

/-- The columns: those outside the blocks and two at every block. -/
theorem bijective_columns : Bijective (Sum.elim (Subtype.val : {c // IsOutside w c} → _)
    (Sum.elim (colW w) (colE w))) := by
  have hne : ∀ (c : {c // IsOutside w c}) t e, c.1 ≠ colIdx w (.exit t e) := fun c t e h =>
    c.2 t (h ▸ (mem_pointCols_blockPoint w).2 ⟨e, rfl⟩)
  refine ⟨?_, fun c => ?_⟩
  · rintro (c | t | t) (c' | t' | t') h <;>
      simp only [Sum.elim_inl, Sum.elim_inr, colW, colE] at h
    · rw [Subtype.ext h]
    · exact absurd h (hne c t' false)
    · exact absurd h (hne c t' true)
    · exact absurd h.symm (hne c' t false)
    · rw [(Col.exit.inj ((colIdx w).injective h)).1]
    · simpa using (colIdx w).injective h
    · exact absurd h.symm (hne c' t true)
    · simpa using (colIdx w).injective h
    · rw [(Col.exit.inj ((colIdx w).injective h)).1]
  · by_cases hc : IsOutside w c
    · exact ⟨.inl ⟨c, hc⟩, rfl⟩
    · rw [IsOutside, not_forall] at hc
      obtain ⟨t, ht⟩ := hc
      obtain ⟨e, rfl⟩ := (mem_pointCols_blockPoint w).1 (not_not.1 ht)
      cases e
      exacts [⟨.inr (.inl t), rfl⟩, ⟨.inr (.inr t), rfl⟩]

/-- The columns before those outside the blocks, and the two steps at every block. -/
theorem bijective_prevColumns :
    Bijective (Sum.elim (fun c : {c // IsOutside w c} => prevColumn w c.1)
      (Sum.elim (fun t => colIdx w (.step t (hi w t))) fun t => colIdx w (.step t (lo w t)))) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, Fintype.card_congr (Equiv.ofBijective _ (bijective_columns w))⟩
  have hne : ∀ (c : {c // IsOutside w c}) t u,
      prevColumn w c.1 ≠ colIdx w (.step t (side w t u)) := fun c t u h => by
    rw [← symm_O_block w (oriented w), prevColumn] at h
    exact c.2 t (mem_pointCols_of_diagram_X w (oriented w) t
      ((mem_pointRows_blockPoint w).2 ⟨u, (diagram w (oriented w)).O.symm.injective h⟩))
  rintro (c | t | t) (c' | t' | t') h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
  · exact congrArg _ (Subtype.ext ((diagram w (oriented w)).X.injective
      ((diagram w (oriented w)).O.symm.injective h)))
  · exact absurd h (hne c t' true)
  · exact absurd h (hne c t' false)
  · exact absurd h.symm (hne c' t true)
  · rw [(Col.step.inj ((colIdx w).injective h)).1]
  · obtain ⟨rfl, h'⟩ := Col.step.inj ((colIdx w).injective h)
    exact absurd h'.symm (lo_ne_hi w t)
  · exact absurd h.symm (hne c' t false)
  · obtain ⟨rfl, h'⟩ := Col.step.inj ((colIdx w).injective h)
    exact absurd h' (lo_ne_hi w t)
  · rw [(Col.step.inj ((colIdx w).injective h)).1]

/-- The sum of the variables in the four lines of a block. -/
def blockSum (t : Fin w.length) : DesignedRing w :=
  X (colIdx w (.step t (hi w t))) + X (colIdx w (.step t (lo w t))) + X (colW w t) + X (colE w t)

/-- The relations: following columns outside the blocks and the sums at the blocks. -/
def skewRelation : {c // IsOutside w c} ⊕ Fin w.length → DesignedRing w :=
  relation (fun c => prevColumn w c.1) Subtype.val (fun t => colIdx w (.step t (hi w t)))
    (fun t => colIdx w (.step t (lo w t))) (colW w) (colE w)

/-- The linear combinations of the relations. -/
def skewRelations : Submodule (ZMod 2) (DesignedRing w) :=
  Submodule.span (ZMod 2) (Set.range (skewRelation w))

/-- **The weights of the skein cone on the designed grid**: forms at the `X`s outside the blocks
and at the blocks that make the potential zero. -/
structure IsSkewWeights (f : Fin (size w) → DesignedRing w) (a : Fin w.length → DesignedRing w) :
    Prop where
  /-- An `X` outside the blocks has the variable of its row, up to the relations. -/
  f_mem : ∀ c, IsOutside w c → f c + X (prevColumn w c) ∈ skewRelations w
  /-- A block has the sum of its two rows, up to the relations. -/
  a_mem : ∀ t, a t + X (colIdx w (.step t (hi w t))) + X (colIdx w (.step t (lo w t))) ∈
    skewRelations w
  /-- The potential is zero. -/
  potential_eq : ∑ c : {c // IsOutside w c}, f c.1 * (X (prevColumn w c.1) + X c.1) +
      ∑ t, (a t * blockSum w t + (X (colIdx w (.step t (hi w t))) *
        X (colIdx w (.step t (lo w t))) + X (colW w t) * X (colE w t))) = 0

/-- **Such weights exist.** -/
theorem exists_isSkewWeights : ∃ f a, IsSkewWeights w f a := by
  obtain ⟨f, a, hf, ha, hsum⟩ := exists_weights_potential_eq_zero
    (fun c : {c // IsOutside w c} => prevColumn w c.1) Subtype.val
    (fun t => colIdx w (.step t (hi w t))) (fun t => colIdx w (.step t (lo w t))) (colW w)
    (colE w) (bijective_prevColumns w) (bijective_columns w)
  refine ⟨fun c => if h : IsOutside w c then f ⟨c, h⟩ else 0, a, fun c hc => ?_, ha, ?_⟩
  · rw [dif_pos hc]
    exact hf ⟨c, hc⟩
  · simpa only [Subtype.prop, dif_pos, blockSum] using hsum

/-- The weight at the `X` of a column with every block oriented. -/
def markForm (f : Fin (size w) → DesignedRing w) (a : Fin w.length → DesignedRing w)
    (c : Fin (size w)) : DesignedRing w :=
  match (colIdx w).symm c with
  | .exit t e => a t +
      if sgn w t ^^ e then X (colIdx w (.exit t !e)) else X (colIdx w (.step t (lo w t)))
  | _ => f c

variable {w} {f : Fin (size w) → DesignedRing w} {a : Fin w.length → DesignedRing w}

/-- The weight at an `X` in a block. -/
theorem markForm_exit (t : Fin w.length) (e : Bool) :
    markForm w f a (colIdx w (.exit t e)) = a t +
      if sgn w t ^^ e then X (colIdx w (.exit t !e)) else X (colIdx w (.step t (lo w t))) := by
  rw [markForm, OrderIso.symm_apply_apply]

/-- The weight at an `X` outside the blocks. -/
theorem markForm_of_isOutside {c : Fin (size w)} (hc : IsOutside w c) :
    markForm w f a c = f c := by
  obtain ⟨c, rfl⟩ := (colIdx w).surjective c
  rcases c with k | ⟨t, k⟩ | ⟨t, e⟩ | k
  case exit => exact absurd ((mem_pointCols_blockPoint w).2 ⟨e, rfl⟩) (hc t)
  all_goals rw [markForm, OrderIso.symm_apply_apply]

variable (h : IsSkewWeights w f a)

/-- The relations are linear forms. -/
theorem skewRelations_le :
    skewRelations w ≤ MvPolynomial.homogeneousSubmodule (Fin (size w)) (ZMod 2) 1 := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨c | t, rfl⟩
  · exact (MvPolynomial.isHomogeneous_X _ _).add (MvPolynomial.isHomogeneous_X _ _)
  · exact (((MvPolynomial.isHomogeneous_X _ _).add (MvPolynomial.isHomogeneous_X _ _)).add
      (MvPolynomial.isHomogeneous_X _ _)).add (MvPolynomial.isHomogeneous_X _ _)

include h

/-- The forms of the blocks are linear. -/
theorem IsSkewWeights.isHomogeneous_a (t : Fin w.length) : (a t).IsHomogeneous 1 := by
  have := ((skewRelations_le (h.a_mem t)).add
    (MvPolynomial.isHomogeneous_X _ (colIdx w (.step t (lo w t))))).add
    (MvPolynomial.isHomogeneous_X _ (colIdx w (.step t (hi w t))))
  rwa [add_assoc (a t + _), CharTwo.add_self_eq_zero, add_zero, add_assoc (a t),
    CharTwo.add_self_eq_zero, add_zero] at this

/-- The weights at the `X`s are linear. -/
theorem IsSkewWeights.isHomogeneous_markForm (c : Fin (size w)) :
    (markForm w f a c).IsHomogeneous 1 := by
  by_cases hc : IsOutside w c
  · have := (skewRelations_le (h.f_mem c hc)).add
      (MvPolynomial.isHomogeneous_X _ (prevColumn w c))
    rwa [add_assoc, CharTwo.add_self_eq_zero, add_zero,
      ← markForm_of_isOutside (f := f) (a := a) hc] at this
  · rw [IsOutside, not_forall] at hc
    obtain ⟨t, ht⟩ := hc
    obtain ⟨e, rfl⟩ := (mem_pointCols_blockPoint w).1 (not_not.1 ht)
    rw [markForm_exit]
    refine (h.isHomogeneous_a t).add ?_
    split_ifs <;> exact MvPolynomial.isHomogeneous_X _ _

/-- **The weight of an `X` is the variable of its column** modulo the relations and the relation
of the column. -/
theorem markForm_add_X_mem {I : Ideal (DesignedRing w)}
    (hI : ∀ i, skewRelation w i ∈ I) {c : Fin (size w)}
    (hc : X (prevColumn w c) + X c ∈ I) : markForm w f a c + X c ∈ I := by
  have hle : ∀ x ∈ skewRelations w, x ∈ I := fun x hx =>
    (Submodule.span_le (p := I.restrictScalars (ZMod 2))).2
      (Set.range_subset_iff.2 hI) hx
  by_cases ho : IsOutside w c
  · have := add_mem (hle _ (h.f_mem c ho)) hc
    rwa [markForm_of_isOutside ho, add_assoc (f c), CharTwo.add_cancel_left] at *
  · rw [IsOutside, not_forall] at ho
    obtain ⟨t, ht⟩ := ho
    obtain ⟨e, rfl⟩ := (mem_pointCols_blockPoint w).1 (not_not.1 ht)
    have ha := hle _ (h.a_mem t)
    have hT : blockSum w t ∈ I := hI (.inr t)
    rw [prevColumn_exit] at hc
    rw [markForm_exit]
    cases hb : (sgn w t ^^ e) <;>
      simp only [hb, Bool.not_false, Bool.not_true, side, if_true, if_false,
        Bool.false_eq_true] at hc ⊢
    · convert add_mem ha hc using 1
      linear_combination (-1 : DesignedRing w) *
        CharTwo.add_self_eq_zero (X (colIdx w (.step t (hi w t))) : DesignedRing w)
    · have hcol : X (colIdx w (.exit t !e)) + X (colIdx w (.exit t e)) =
          (X (colW w t) + X (colE w t) : DesignedRing w) := by
        cases e <;> simp [colW, colE, add_comm]
      convert add_mem ha hT using 1
      rw [blockSum]
      linear_combination hcol -
        CharTwo.add_self_eq_zero (X (colIdx w (.step t (hi w t))) : DesignedRing w) -
        CharTwo.add_self_eq_zero (X (colIdx w (.step t (lo w t))) : DesignedRing w)

/-- At the value one of all variables every weight of an `X` is one. -/
theorem eval_markForm (c : Fin (size w)) :
    MvPolynomial.eval (fun _ => (1 : ZMod 2)) (markForm w f a c) = 1 := by
  have h2 : (1 : ZMod 2) + 1 = 0 := CharTwo.add_self_eq_zero 1
  have := markForm_add_X_mem h (I := RingHom.ker (MvPolynomial.eval fun _ => (1 : ZMod 2)))
    (c := c) (by rintro (c | t) <;> simp [RingHom.mem_ker, skewRelation, relation, h2])
    (by simp [RingHom.mem_ker, h2])
  rwa [RingHom.mem_ker, map_add, MvPolynomial.eval_X, CharTwo.add_eq_zero] at this

/-- The weight of a cell of the diagram is not zero. -/
theorem xWeight_markForm_ne_zero (p : Fin (size w) × Fin (size w)) :
    xWeight (diagram w (oriented w)) X (markForm w f a) p ≠ 0 := fun hp => by
  have := congrArg (MvPolynomial.eval fun _ => (1 : ZMod 2)) hp
  simp only [xWeight, apply_ite (MvPolynomial.eval fun _ => (1 : ZMod 2)), MvPolynomial.eval_X,
    eval_markForm h, map_one, map_zero, ite_self, one_ne_zero] at this

omit h in
/-- The four lines of an oriented block in the potential. -/
theorem sum_markForm_block (t : Fin w.length) :
    markForm w f a (colW w t) * (X (prevColumn w (colW w t)) + X (colW w t)) +
        markForm w f a (colE w t) * (X (prevColumn w (colE w t)) + X (colE w t)) =
      a t * blockSum w t + (X (colIdx w (.step t (hi w t))) * X (colIdx w (.step t (lo w t))) +
        X (colW w t) * X (colE w t)) := by
  rw [colW, colE, markForm_exit, markForm_exit, prevColumn_exit, prevColumn_exit, blockSum]
  cases sgn w t <;>
    simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true, side, if_true,
      if_false, Bool.false_eq_true, colW, colE]
  · linear_combination CharTwo.add_self_eq_zero
      (X (colIdx w (.exit t false)) * X (colIdx w (.step t (lo w t))) : DesignedRing w)
  · linear_combination CharTwo.add_self_eq_zero
      (X (colIdx w (.exit t true)) * X (colIdx w (.step t (lo w t))) : DesignedRing w)

/-- **The potential with every block oriented is zero.** -/
theorem potential_markForm :
    potential (xWeight (diagram w (oriented w)) X (markForm w f a)) = 0 := by
  rw [potential_xWeight]
  simp only [CharTwo.sub_eq_add]
  rw [← (bijective_columns w).sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type,
    ← sum_add_distrib]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [← h.potential_eq]
  refine congrArg₂ (· + ·) (sum_congr rfl fun c _ => ?_) (sum_congr rfl fun t _ => ?_)
  · rw [markForm_of_isOutside c.2]
    rfl
  · exact sum_markForm_block t

section Grid

omit h
variable (w) (f : Fin (size w) → DesignedRing w) (hm : 0 < m)

/-- The weights outside the blocks, one on the cells of the blocks. -/
def skewOutside (p : Fin (size w) × Fin (size w)) : DesignedRing w :=
  if ∃ t, p.1 ∈ pointCols (blockPoint w t) ∧ p.2 ∈ pointRows (blockPoint w t) then 1
  else xWeight (diagram w (oriented w)) X f p

/-- **The designed grid with the weights of the skein cone, as a grid with blocks.** -/
def skewGrid : BlockGrid (DesignedRing w) (size w) w.length where
  point := blockPoint w
  weight := skewOutside w f
  two_le := by unfold size; omega
  rows_disjoint _ _ h := disjoint_pointRows_blockPoint w h
  cols_disjoint _ _ h := disjoint_pointCols_blockPoint w h
  weight_block t := by
    funext p
    unfold offBlock
    split_ifs with hp
    · refine (if_pos ⟨t, ?_⟩).symm
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> simp [pointCols, pointRows]
    · rfl

/-- The one weight in a row of a block outside it is the variable of its `O`. -/
theorem prod_row_skewOutside (t : Fin w.length) (u : Bool) :
    ∏ x, skewOutside w f (x, rowIdx w (.block t u)) = X (colIdx w (.step t (side w t u))) := by
  have hu : rowIdx w (.block t u) ∈ pointRows (blockPoint w t) :=
    (mem_pointRows_blockPoint w).2 ⟨u, rfl⟩
  have hO := (Equiv.symm_apply_eq _).1 (symm_O_block w (oriented w) t u)
  rw [Fintype.prod_eq_single (colIdx w (.step t (side w t u)))]
  · rw [skewOutside, if_neg, hO]
    · exact xWeight_O _ _ _ _
    · rintro ⟨t', ht', -⟩
      obtain ⟨e, he⟩ := (mem_pointCols_blockPoint w).1 ht'
      simpa using (colIdx w).injective he
  · intro x hx
    by_cases hc : x ∈ pointCols (blockPoint w t)
    · exact if_pos ⟨t, hc, hu⟩
    rw [skewOutside, if_neg]
    · exact xWeight_of_ne _ _ _
        (fun e => hx ((diagram w (oriented w)).O.injective (hO ▸ e)).symm)
        fun e : rowIdx w (.block t u) = _ => hc (mem_pointCols_of_diagram_X w _ t (e ▸ hu))
    · rintro ⟨t', h₁, h₂⟩
      exact disjoint_left.1 (disjoint_pointRows_blockPoint w fun e : t' = t => hc (e ▸ h₁)) h₂ hu

/-- The one weight in a column of a block outside it is the variable of the column. -/
theorem prod_col_skewOutside (t : Fin w.length) (e : Bool) :
    ∏ i, skewOutside w f (colIdx w (.exit t e), i) = X (colIdx w (.exit t e)) := by
  have he : colIdx w (.exit t e) ∈ pointCols (blockPoint w t) :=
    (mem_pointCols_blockPoint w).2 ⟨e, rfl⟩
  rw [Fintype.prod_eq_single ((diagram w (oriented w)).O (colIdx w (.exit t e)))]
  · rw [skewOutside, if_neg]
    · exact xWeight_O _ _ _ _
    · rintro ⟨t', h₁, h₂⟩
      rcases eq_or_ne t' t with rfl | hne
      · exact diagram_O_exit_notMem w _ t' e h₂
      · exact disjoint_left.1 (disjoint_pointCols_blockPoint w hne) h₁ he
  · intro i hi
    by_cases hr : i ∈ pointRows (blockPoint w t)
    · exact if_pos ⟨t, he, hr⟩
    rw [skewOutside, if_neg]
    · exact xWeight_of_ne _ _ _ hi fun e' : i = _ =>
        hr (e' ▸ diagram_X_exit_mem w (oriented w) t e)
    · rintro ⟨t', h₁, h₂⟩
      exact disjoint_left.1 (disjoint_pointCols_blockPoint w fun e' : t' = t => hr (e' ▸ h₂)) h₁ he

/-- The upper row of a block: the variable of the `O` of the upper strand. -/
theorem upperRow_skewGrid (t : Fin w.length) :
    (skewGrid w f hm).upperRow t = X (colIdx w (.step t (hi w t))) :=
  prod_row_skewOutside w f t true

/-- The lower row of a block: the variable of the `O` of the lower strand. -/
theorem lowerRow_skewGrid (t : Fin w.length) :
    (skewGrid w f hm).lowerRow t = X (colIdx w (.step t (lo w t))) := by
  rw [BlockGrid.lowerRow]
  show ∏ x, skewOutside w f (x, predCircle (rowN w t)) = _
  rw [predCircle_rowN]
  exact prod_row_skewOutside w f t false

/-- The left column of a block: its own variable. -/
theorem leftCol_skewGrid (t : Fin w.length) :
    (skewGrid w f hm).leftCol t = X (colW w t) := by
  rw [BlockGrid.leftCol]
  show ∏ y, skewOutside w f (predCircle (colE w t), y) = _
  rw [predCircle_colE]
  exact prod_col_skewOutside w f t false

/-- The right column of a block: its own variable. -/
theorem rightCol_skewGrid (t : Fin w.length) :
    (skewGrid w f hm).rightCol t = X (colE w t) :=
  prod_col_skewOutside w f t true

/-- The scalars of the blocks in the skein cone. -/
def blockScalar (a : Fin w.length → DesignedRing w) (t : Fin w.length) : DesignedRing w :=
  a t + X (colIdx w (.step t (lo w t)))

/-- **The family at the oriented choices has the weights `FarTopology.KH.markForm`.** -/
theorem skewWeightAt_skewGrid (a : Fin w.length → DesignedRing w) :
    skewWeightAt (skewGrid w f hm) (RingHom.id _) (blockScalar w a) (fun t => !sgn w t)
        (fun t => skewSlope (skewGrid w f hm) t (sgn w t)) =
      xWeight (diagram w (oriented w)) X (markForm w f a) := by
  funext p
  obtain ⟨x, i⟩ := p
  simp only [skewWeightAt, cornersWeight, Pi.mul_apply, Function.comp_apply, RingHom.id_apply,
    Finset.prod_apply]
  show skewOutside w f (x, i) * _ = _
  by_cases h : ∃ t, x ∈ pointCols (blockPoint w t) ∧ i ∈ pointRows (blockPoint w t)
  · obtain ⟨t, hx, hi⟩ := h
    rw [skewOutside, if_pos ⟨t, hx, hi⟩, one_mul, Fintype.prod_eq_single t fun t' hne => ?_]
    · obtain ⟨e, rfl⟩ := (mem_pointCols_blockPoint w).1 hx
      obtain ⟨u, rfl⟩ := (mem_pointRows_blockPoint w).1 hi
      show cornerWeight (colE w t, rowN w t) _ _ = _
      have hO : rowIdx w (.block t u) ≠ (diagram w (oriented w)).O (colIdx w (.exit t e)) :=
        fun h => diagram_O_exit_notMem w _ t e (h ▸ hi)
      simp only [xWeight, if_neg hO, diagram_X, rowX, oriented, markForm_exit, cornerWeight,
        predCircle_colE, predCircle_rowN]
      simp only [colE, colW, rowN, rowS, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq,
        Col.exit.injEq, Row.block.injEq, true_and, skewValues, skewSlope, blockScalar,
        lowerRow_skewGrid, leftCol_skewGrid, rightCol_skewGrid]
      cases sgn w t <;> cases e <;> cases u <;>
        simp [add_assoc, CharTwo.add_cancel_left]
    · have hd : x ∉ pointCols (blockPoint w t') := fun h' =>
        disjoint_left.1 (disjoint_pointCols_blockPoint w hne) h' hx
      simp only [pointCols, mem_insert, mem_singleton, not_or] at hd
      show cornerWeight (blockPoint w t') _ _ = _
      simp [cornerWeight, Prod.ext_iff, hd.1, hd.2]
  · rw [skewOutside, if_neg h, Finset.prod_eq_one fun t _ => ?_, mul_one]
    · unfold xWeight
      split_ifs with h₁ h₂
      · rfl
      · refine (markForm_of_isOutside fun t hxt => h ⟨t, hxt, ?_⟩).symm
        obtain ⟨e, he⟩ := (mem_pointCols_blockPoint w).1 hxt
        subst he
        simp only at h₂
        rw [h₂]
        exact diagram_X_exit_mem w _ t e
      · rfl
    · have hd : x ∈ pointCols (blockPoint w t) → i ∉ pointRows (blockPoint w t) :=
        fun hx hi => h ⟨t, hx, hi⟩
      simp only [pointCols, pointRows, mem_insert, mem_singleton, not_or] at hd
      show cornerWeight (blockPoint w t) _ _ = _
      refine cornerWeight_eq_one _ ?_
      simp only [pointCols, pointRows, mem_insert, mem_singleton]
      tauto

end Grid

end FarTopology.KH

end
