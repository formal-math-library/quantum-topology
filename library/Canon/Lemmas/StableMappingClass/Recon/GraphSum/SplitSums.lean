/-
Splits of types with one or two more points.
-/
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.Transport

/-!
# Sums over the splits of types with more points

A split of the type `(g', n + 2)` has the two new points on one side, and is then a split of
`(g' + 1, n)` with one handle less there, or has them on both sides.  A split of `(g, n + 1)` has
the new point on one of the two sides.  This rewrites sums of symmetric push-forwards over splits.

## Main results

* `GluingPushFacts.sum_splitPush_addTwo`: two more points.
* `GluingPushFacts.sum_splitPush_addOne`: one more point.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {g g' n g₁ n₁ g₂ n₂ : ℕ}

/-- The legs of the split of a labelling. -/
theorem Split.mem_legs_ofLabel (hg : g₁ + g₂ = g) (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n)
    (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 1)) (i : Fin n) :
    i ∈ (Split.ofLabel hg e h₁ h₂).legs ↔ (e.symm i).isLeft := by
  obtain ⟨k | k, rfl⟩ := e.surjective i <;> simp [Split.ofLabel]

/-- The labels of a split by its legs. -/
theorem isLeft_splitLabel_symm (s : Split g n) (i : Fin n) :
    ((splitLabel s).symm i).isLeft = true ↔ i ∈ s.legs := by
  conv_rhs => rw [← Split.ofLabel_splitLabel s s.stable_fst s.stable_snd]
  exact (Split.mem_legs_ofLabel s.genus_eq (splitLabel s) s.stable_fst s.stable_snd i).symm

/-- The labels of a split with further points by its legs. -/
theorem LegSplit.isLeft_label_symm {i j : ℕ} (t : LegSplit g n i j) (k : Fin n) :
    (t.label.symm k).isLeft = true ↔ k ∈ t.legs := by
  obtain ⟨l | l, rfl⟩ := t.label.surjective k
  · simp only [Equiv.symm_apply_apply, Sum.isLeft_inl, true_iff]
    exact Finset.orderEmbOfFin_mem t.legs rfl l
  · simp only [Equiv.symm_apply_apply, Sum.isLeft_inr, Bool.false_eq_true, false_iff]
    simpa [LegSplit.label] using Finset.mem_compl.1 (Finset.orderEmbOfFin_mem t.legsᶜ rfl l)

section Labels

variable (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n)

/-- The labels of the old points of the first side. -/
theorem addPairLeft_castAdd (k : Fin n₁) :
    addPairLeft e (.inl (Fin.castAdd 2 k)) = Fin.castAdd 2 (e (.inl k)) := by
  simp [addPairLeft]

/-- The labels of the pair on the first side. -/
theorem addPairLeft_natAdd (k : Fin 2) :
    addPairLeft e (.inl (Fin.natAdd n₁ k)) = Fin.natAdd n k := by
  simp [addPairLeft]

/-- The labels of the second side. -/
theorem addPairLeft_inr (k : Fin n₂) :
    addPairLeft e (.inr k) = Fin.castAdd 2 (e (.inr k)) := by
  simp [addPairLeft]

/-- The labels of the first side. -/
theorem addPairRight_inl (k : Fin n₁) :
    addPairRight e (.inl k) = Fin.castAdd 2 (e (.inl k)) := by
  simp [addPairRight]

/-- The labels of the old points of the second side. -/
theorem addPairRight_castAdd (k : Fin n₂) :
    addPairRight e (.inr (Fin.castAdd 2 k)) = Fin.castAdd 2 (e (.inr k)) := by
  simp [addPairRight]

/-- The labels of the pair on the second side. -/
theorem addPairRight_natAdd (k : Fin 2) :
    addPairRight e (.inr (Fin.natAdd n₂ k)) = Fin.natAdd n k := by
  simp [addPairRight]

/-- The old labels of a divided pair, first side. -/
theorem splitPair_inl_castAdd (k : Fin n₁) :
    splitPair e (.inl (Fin.castAdd 1 k)) = Fin.castAdd 2 (e (.inl k)) := by
  simp [splitPair]

/-- The first point of a divided pair. -/
theorem splitPair_inl_natAdd (k : Fin 1) :
    splitPair e (.inl (Fin.natAdd n₁ k)) = Fin.natAdd n 0 := by
  obtain rfl : k = 0 := Subsingleton.elim _ _
  simp [splitPair]
  rfl

/-- The old labels of a divided pair, second side. -/
theorem splitPair_inr_castAdd (k : Fin n₂) :
    splitPair e (.inr (Fin.castAdd 1 k)) = Fin.castAdd 2 (e (.inr k)) := by
  simp [splitPair]

/-- The second point of a divided pair. -/
theorem splitPair_inr_natAdd (k : Fin 1) :
    splitPair e (.inr (Fin.natAdd n₂ k)) = Fin.natAdd n 1 := by
  obtain rfl : k = 0 := Subsingleton.elim _ _
  simp [splitPair]
  rfl

/-- The labels of the first side with a point added on the second. -/
theorem addPoint_inl (k : Fin n₁) : addPoint e (.inl k) = Fin.castAdd 1 (e (.inl k)) := by
  simp [addPoint]

/-- The old labels of the second side. -/
theorem addPoint_inr_castAdd (k : Fin n₂) :
    addPoint e (.inr (Fin.castAdd 1 k)) = Fin.castAdd 1 (e (.inr k)) := by
  simp [addPoint]

/-- The added point. -/
theorem addPoint_inr_natAdd (k : Fin 1) :
    addPoint e (.inr (Fin.natAdd n₂ k)) = Fin.natAdd n k := by
  simp [addPoint]

/-- Where the labels lie after adding a pair on the first side. -/
theorem isLeft_addPairLeft_symm (i : Fin (n + 2)) :
    ((addPairLeft e).symm i).isLeft =
      Fin.addCases (motive := fun _ => Bool) (fun j => (e.symm j).isLeft) (fun _ => true) i := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · obtain ⟨k | k, rfl⟩ := e.surjective j
    · rw [← addPairLeft_castAdd e k, Equiv.symm_apply_apply, addPairLeft_castAdd, Fin.addCases_left,
        Equiv.symm_apply_apply]
      rfl
    · rw [← addPairLeft_inr e k, Equiv.symm_apply_apply, addPairLeft_inr, Fin.addCases_left,
        Equiv.symm_apply_apply]
      rfl
  · rw [← addPairLeft_natAdd e j, Equiv.symm_apply_apply, addPairLeft_natAdd, Fin.addCases_right]
    rfl

/-- Where the labels lie after adding a pair on the second side. -/
theorem isLeft_addPairRight_symm (i : Fin (n + 2)) :
    ((addPairRight e).symm i).isLeft =
      Fin.addCases (motive := fun _ => Bool) (fun j => (e.symm j).isLeft) (fun _ => false) i := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · obtain ⟨k | k, rfl⟩ := e.surjective j
    · rw [← addPairRight_inl e k, Equiv.symm_apply_apply, addPairRight_inl, Fin.addCases_left,
        Equiv.symm_apply_apply]
      rfl
    · rw [← addPairRight_castAdd e k, Equiv.symm_apply_apply, addPairRight_castAdd,
        Fin.addCases_left, Equiv.symm_apply_apply]
      rfl
  · rw [← addPairRight_natAdd e j, Equiv.symm_apply_apply, addPairRight_natAdd,
      Fin.addCases_right]
    rfl

/-- Where the labels lie after dividing a pair. -/
theorem isLeft_splitPair_symm (i : Fin (n + 2)) :
    ((splitPair e).symm i).isLeft =
      Fin.addCases (motive := fun _ => Bool) (fun j => (e.symm j).isLeft)
        (fun k => decide (k = 0)) i := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · obtain ⟨k | k, rfl⟩ := e.surjective j
    · rw [← splitPair_inl_castAdd e k, Equiv.symm_apply_apply, splitPair_inl_castAdd,
        Fin.addCases_left, Equiv.symm_apply_apply]
      rfl
    · rw [← splitPair_inr_castAdd e k, Equiv.symm_apply_apply, splitPair_inr_castAdd,
        Fin.addCases_left, Equiv.symm_apply_apply]
      rfl
  · fin_cases j
    · rw [show ((fun i => i) ⟨0, by omega⟩ : Fin 2) = 0 from rfl, ← splitPair_inl_natAdd e 0,
        Equiv.symm_apply_apply, splitPair_inl_natAdd, Fin.addCases_right]
      rfl
    · rw [show ((fun i => i) ⟨1, by omega⟩ : Fin 2) = 1 from rfl, ← splitPair_inr_natAdd e 0,
        Equiv.symm_apply_apply, splitPair_inr_natAdd, Fin.addCases_right]
      rfl

/-- Where the labels lie after adding a point on the second side. -/
theorem isLeft_addPoint_symm (i : Fin (n + 1)) :
    ((addPoint e).symm i).isLeft =
      Fin.addCases (motive := fun _ => Bool) (fun j => (e.symm j).isLeft) (fun _ => false) i := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · obtain ⟨k | k, rfl⟩ := e.surjective j
    · rw [← addPoint_inl e k, Equiv.symm_apply_apply, addPoint_inl, Fin.addCases_left,
        Equiv.symm_apply_apply]
      rfl
    · rw [← addPoint_inr_castAdd e k, Equiv.symm_apply_apply, addPoint_inr_castAdd,
        Fin.addCases_left, Equiv.symm_apply_apply]
      rfl
  · rw [← addPoint_inr_natAdd e j, Equiv.symm_apply_apply, addPoint_inr_natAdd,
      Fin.addCases_right]
    rfl

/-- Exchanging the sides exchanges where the labels lie. -/
theorem isLeft_sumComm_trans_symm (i : Fin n) :
    (((Equiv.sumComm _ _).trans e).symm i).isLeft = !(e.symm i).isLeft := by
  obtain ⟨k | k, rfl⟩ := e.surjective i <;> simp

end Labels

/-- The number of old labels on a side. -/
theorem card_eq_card_castAdd_add {m : ℕ} (S : Finset (Fin (n + m))) :
    S.card = (univ.filter fun j => Fin.castAdd m j ∈ S).card +
      (univ.filter fun k => Fin.natAdd n k ∈ S).card := by
  rw [Finset.card_filter, Finset.card_filter, ← Fin.sum_univ_add (fun i => if i ∈ S then 1 else 0)]
  simp

/-- Splits are given by their first genus and their legs. -/
theorem Split.ext' {s t : Split g n} (hg : s.genusFst = t.genusFst)
    (hl : ∀ i, i ∈ s.legs ↔ i ∈ t.legs) : s = t := by
  have := s.genus_eq
  have := t.genus_eq
  exact Split.ext hg (by omega) (Finset.ext hl)

section AddTwo

/-- The ways a split of the type `(g', n + 2)` arises: a handle less on the side of the two new
points, or the new points divided between the sides in either order. -/
def addTwoSplit (h : g' + 1 = g) :
    ((Σ s : Split g n, {z : Fin s.genusFst // (z : ℕ) + 1 = s.genusFst}) ⊕
      Σ s : Split g n, {z : Fin s.genusSnd // (z : ℕ) + 1 = s.genusSnd}) ⊕
        (LegSplit g' n 1 1 ⊕ LegSplit g' n 1 1) → Split g' (n + 2)
  | .inl (.inl x) => Split.ofLabel
      (show (x.2.1 : ℕ) + x.1.genusSnd = g' by have := x.2.2; have := x.1.genus_eq; omega)
      (addPairLeft (splitLabel x.1)) (by have := x.1.stable_fst; have := x.2.2; omega)
      x.1.stable_snd
  | .inl (.inr x) => Split.ofLabel
      (show x.1.genusFst + (x.2.1 : ℕ) = g' by have := x.2.2; have := x.1.genus_eq; omega)
      (addPairRight (splitLabel x.1)) x.1.stable_fst
      (by have := x.1.stable_snd; have := x.2.2; omega)
  | .inr (.inl t) => Split.ofLabel t.genus_eq (splitPair t.label) t.stable_fst t.stable_snd
  | .inr (.inr t) => Split.ofLabel (show t.genusSnd + t.genusFst = g' by rw [add_comm, t.genus_eq])
      ((Equiv.sumComm _ _).trans (splitPair t.label)) t.stable_snd t.stable_fst

/-- Each split of the type `(g', n + 2)` arises once. -/
theorem bijective_addTwoSplit (h : g' + 1 = g) :
    Function.Bijective (addTwoSplit (g := g) (g' := g') (n := n) h) := by
  have memA : ∀ (x : Σ s : Split g n, {z : Fin s.genusFst // (z : ℕ) + 1 = s.genusFst}) i,
      i ∈ (addTwoSplit h (.inl (.inl x))).legs ↔
      Fin.addCases (motive := fun _ => Bool) (fun j => ((splitLabel x.1).symm j).isLeft)
        (fun _ => true) i = true := fun x i => by
    rw [addTwoSplit, Split.mem_legs_ofLabel, isLeft_addPairLeft_symm]
  have memB : ∀ (x : Σ s : Split g n, {z : Fin s.genusSnd // (z : ℕ) + 1 = s.genusSnd}) i,
      i ∈ (addTwoSplit h (.inl (.inr x))).legs ↔
      Fin.addCases (motive := fun _ => Bool) (fun j => ((splitLabel x.1).symm j).isLeft)
        (fun _ => false) i = true := fun x i => by
    rw [addTwoSplit, Split.mem_legs_ofLabel, isLeft_addPairRight_symm]
  have memT : ∀ (x : LegSplit g' n 1 1) i, i ∈ (addTwoSplit h (.inr (.inl x))).legs ↔
      Fin.addCases (motive := fun _ => Bool) (fun j => (x.label.symm j).isLeft)
        (fun k => decide (k = 0)) i = true := fun x i => by
    rw [addTwoSplit, Split.mem_legs_ofLabel, isLeft_splitPair_symm]
  have memT' : ∀ (x : LegSplit g' n 1 1) i, i ∈ (addTwoSplit h (.inr (.inr x))).legs ↔
      Fin.addCases (motive := fun _ => Bool) (fun j => (x.label.symm j).isLeft)
        (fun k => decide (k = 0)) i = false := fun x i => by
    rw [addTwoSplit, Split.mem_legs_ofLabel, isLeft_sumComm_trans_symm, isLeft_splitPair_symm]
    simp
  have hinj : Function.Injective (addTwoSplit (g := g) (g' := g') (n := n) h) := by
    intro x y hxy
    have hl := fun i => Finset.ext_iff.1 (congrArg Split.legs hxy) i
    have hgf := congrArg Split.genusFst hxy
    have hgs := congrArg Split.genusSnd hxy
    have h0 := hl (Fin.natAdd n (0 : Fin 2))
    have h1 := hl (Fin.natAdd n (1 : Fin 2))
    have hold := fun j : Fin n => hl (Fin.castAdd 2 j)
    rcases x with (x | x) | (x | x) <;> rcases y with (y | y) | (y | y) <;>
      simp only [memA, memB, memT, memT', Fin.addCases_left,
        Fin.addCases_right, isLeft_splitLabel_symm, LegSplit.isLeft_label_symm,
        Bool.false_eq_true, decide_eq_true_eq, decide_eq_false_iff_not, Fin.one_eq_zero_iff,
        iff_true, iff_false, not_true, not_false_iff, OfNat.ofNat_ne_one] at h0 h1 hold
    all_goals first
      | (obtain ⟨s, z⟩ := x
         obtain ⟨t, w⟩ := y
         have hz := z.2
         have hw := w.2
         obtain rfl : s = t := Split.ext' (by
           simp only [addTwoSplit, Split.ofLabel] at hgf hgs
           have := s.genus_eq
           have := t.genus_eq
           omega) hold
         obtain rfl : z = w := Subtype.ext (Fin.ext (by omega))
         rfl)
      | (simp only [addTwoSplit, Split.ofLabel] at hgf hgs
         refine congrArg (fun u => Sum.inr (Sum.inl u)) ?_
         exact LegSplit.ext (by omega) (by omega) (Finset.ext hold))
      | (simp only [addTwoSplit, Split.ofLabel] at hgf hgs
         refine congrArg (fun u => Sum.inr (Sum.inr u)) ?_
         refine LegSplit.ext (by omega) (by omega) (Finset.ext fun j => ?_)
         have := hold j
         by_cases hx : j ∈ x.legs <;> by_cases hy : j ∈ y.legs <;> simp_all [← Bool.not_eq_true,
           LegSplit.isLeft_label_symm])
  have hsurj : Function.Surjective (addTwoSplit (g := g) (g' := g') (n := n) h) := fun s' => by
    let S : Finset (Fin n) := univ.filter fun j => Fin.castAdd 2 j ∈ s'.legs
    have hS : ∀ j, j ∈ S ↔ Fin.castAdd 2 j ∈ s'.legs := fun j => by simp [S]
    have hcard := card_eq_card_castAdd_add s'.legs
    have hcompl : S.card + Sᶜ.card = n := by
      rw [Finset.card_add_card_compl, Fintype.card_fin]
    have hcompl' := s'.card_add_card_compl
    have hg1 := s'.stable_fst
    have hg2 := s'.stable_snd
    have hge := s'.genus_eq
    by_cases h0 : Fin.natAdd n (0 : Fin 2) ∈ s'.legs <;>
      by_cases h1 : Fin.natAdd n (1 : Fin 2) ∈ s'.legs
    all_goals
      have hc : (univ.filter fun k : Fin 2 => Fin.natAdd n k ∈ s'.legs).card =
          (if Fin.natAdd n (0 : Fin 2) ∈ s'.legs then 1 else 0) +
            if Fin.natAdd n (1 : Fin 2) ∈ s'.legs then 1 else 0 := by
        rw [Finset.card_filter, Fin.sum_univ_two]
      simp only [h0, h1, if_true, if_false] at hc
      rw [hc] at hcard
      change _ = S.card + _ at hcard
    · let s : Split g n := ⟨s'.genusFst + 1, s'.genusSnd, S, by omega, by omega, by omega⟩
      refine ⟨.inl (.inl ⟨s, ⟨⟨s'.genusFst, Nat.lt_succ_self _⟩, rfl⟩⟩), ?_⟩
      refine Split.ext' rfl fun i => ?_
      rw [memA]
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.addCases_left, isLeft_splitLabel_symm]; exact hS j
      · rw [Fin.addCases_right]; fin_cases j <;> simpa
    · let t : LegSplit g' n 1 1 := ⟨s'.genusFst, s'.genusSnd, S, hge, by omega, by omega⟩
      refine ⟨.inr (.inl t), ?_⟩
      refine Split.ext' rfl fun i => ?_
      rw [memT]
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.addCases_left, LegSplit.isLeft_label_symm]; exact hS j
      · rw [Fin.addCases_right]; fin_cases j <;> simpa
    · let t : LegSplit g' n 1 1 :=
        ⟨s'.genusSnd, s'.genusFst, Sᶜ, by omega, by omega, by rw [compl_compl]; omega⟩
      refine ⟨.inr (.inr t), ?_⟩
      refine Split.ext' rfl fun i => ?_
      rw [memT']
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.addCases_left, ← Bool.not_eq_true, LegSplit.isLeft_label_symm, Finset.mem_compl,
          not_not]
        exact hS j
      · rw [Fin.addCases_right]; fin_cases j <;> simpa
    · let s : Split g n := ⟨s'.genusFst, s'.genusSnd + 1, S, by omega, by omega, by omega⟩
      refine ⟨.inl (.inr ⟨s, ⟨⟨s'.genusSnd, Nat.lt_succ_self _⟩, rfl⟩⟩), ?_⟩
      refine Split.ext' rfl fun i => ?_
      rw [memB]
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.addCases_left, isLeft_splitLabel_symm]; exact hS j
      · rw [Fin.addCases_right]; fin_cases j <;> simpa
  exact ⟨hinj, hsurj⟩

end AddTwo

namespace GluingPushFacts

variable (C : GluingPushFacts M) (H : IntersectionFacts M)

include C H

/-- **The splits with two more points.** -/
theorem sum_splitPush_addTwo
    {Y : ∀ g₁ n₁ g₂ n₂, g₁ + g₂ = g' → (Fin n₁ ⊕ Fin n₂ ≃ Fin (n + 2)) →
      ComplexCohomology (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1))}
    (hY : IsPairFamily M Y) (h : g' + 1 = g) :
    ∑ s : Split g' (n + 2), splitPush M s
        (Y s.genusFst s.legs.card s.genusSnd s.legsᶜ.card s.genus_eq (splitLabel s)) =
      ∑ s : Split g n,
        ((∑ z : {z : Fin s.genusFst // (z : ℕ) + 1 = s.genusFst},
          labelPush M (show (z.1 : ℕ) + s.genusSnd = g' by
              have := z.2; have := s.genus_eq; omega) (addPairLeft (splitLabel s))
            (Y z.1 (s.legs.card + 2) s.genusSnd s.legsᶜ.card
              (by have := z.2; have := s.genus_eq; omega) (addPairLeft (splitLabel s)))) +
        ∑ z : {z : Fin s.genusSnd // (z : ℕ) + 1 = s.genusSnd},
          labelPush M (show s.genusFst + (z.1 : ℕ) = g' by
              have := z.2; have := s.genus_eq; omega) (addPairRight (splitLabel s))
            (Y s.genusFst s.legs.card z.1 (s.legsᶜ.card + 2)
              (by have := z.2; have := s.genus_eq; omega) (addPairRight (splitLabel s)))) +
      (2 : ℂ) • ∑ t : LegSplit g' n 1 1, labelPush M t.genus_eq (splitPair t.label)
        (Y t.genusFst (t.legs.card + 1) t.genusSnd (t.legsᶜ.card + 1) t.genus_eq
          (splitPair t.label)) := by
  classical
  let val : Split g' (n + 2) → ComplexCohomology (M.space g' (n + 2)) := fun s => splitPush M s
    (Y s.genusFst s.legs.card s.genusSnd s.legsᶜ.card s.genus_eq (splitLabel s))
  refine (Fintype.sum_bijective _ (bijective_addTwoSplit h) (fun x => val (addTwoSplit h x)) val
    fun _ => rfl).symm.trans ?_
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Finset.sum_add_distrib,
    two_smul]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) (congrArg₂ (· + ·) ?_ ?_)
  · rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun z _ => ?_
    exact (C.labelPush_eq_splitPush H hY _ _ (by have := s.stable_fst; have := z.2; omega)
      s.stable_snd).symm
  · rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun z _ => ?_
    exact (C.labelPush_eq_splitPush H hY _ _ s.stable_fst
      (by have := s.stable_snd; have := z.2; omega)).symm
  · refine Finset.sum_congr rfl fun t _ => ?_
    exact (C.labelPush_eq_splitPush H hY _ _ t.stable_fst t.stable_snd).symm
  · refine Finset.sum_congr rfl fun t _ => ?_
    refine (C.labelPush_eq_splitPush H hY _ _ t.stable_snd t.stable_fst).symm.trans ?_
    rw [hY.swap _ _ _ _ t.genus_eq _ (splitPair t.label) t.stable_fst t.stable_snd]
    exact C.labelPush_swap H _ _ _ t.stable_fst t.stable_snd _

/-- **The splits with one more point.** -/
theorem sum_splitPush_addOne
    {Y : ∀ g₁ n₁ g₂ n₂, g₁ + g₂ = g → (Fin n₁ ⊕ Fin n₂ ≃ Fin (n + 1)) →
      ComplexCohomology (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1))}
    (hY : IsPairFamily M Y) :
    ∑ s : Split g (n + 1), splitPush M s
        (Y s.genusFst s.legs.card s.genusSnd s.legsᶜ.card s.genus_eq (splitLabel s)) =
      (2 : ℂ) • ∑ t : LegSplit g n 0 1, labelPush M t.genus_eq (addPoint t.label)
        (Y t.genusFst t.legs.card t.genusSnd (t.legsᶜ.card + 1) t.genus_eq
          (addPoint t.label)) := by
  classical
  let val : Split g (n + 1) → ComplexCohomology (M.space g (n + 1)) := fun s => splitPush M s
    (Y s.genusFst s.legs.card s.genusSnd s.legsᶜ.card s.genus_eq (splitLabel s))
  let φT : LegSplit g n 0 1 → Split g (n + 1) := fun t =>
    Split.ofLabel t.genus_eq (addPoint t.label) t.stable_fst t.stable_snd
  let φT' : LegSplit g n 0 1 → Split g (n + 1) := fun t =>
    Split.ofLabel (show t.genusSnd + t.genusFst = g by rw [add_comm, t.genus_eq])
      ((Equiv.sumComm _ _).trans (addPoint t.label)) t.stable_snd t.stable_fst
  let Φ : LegSplit g n 0 1 ⊕ LegSplit g n 0 1 → Split g (n + 1) := Sum.elim φT φT'
  have memT : ∀ x i, i ∈ (φT x).legs ↔
      Fin.addCases (motive := fun _ => Bool) (fun j => (x.label.symm j).isLeft)
        (fun _ => false) i = true := fun x i => by
    rw [Split.mem_legs_ofLabel, isLeft_addPoint_symm]
  have memT' : ∀ x i, i ∈ (φT' x).legs ↔
      Fin.addCases (motive := fun _ => Bool) (fun j => (x.label.symm j).isLeft)
        (fun _ => false) i = false := fun x i => by
    rw [Split.mem_legs_ofLabel, isLeft_sumComm_trans_symm, isLeft_addPoint_symm]
    simp
  have hinj : Function.Injective Φ := by
    intro x y hxy
    have hl := fun i => Finset.ext_iff.1 (congrArg Split.legs hxy) i
    have hgf := congrArg Split.genusFst hxy
    have hgs := congrArg Split.genusSnd hxy
    have h0 := hl (Fin.natAdd n (0 : Fin 1))
    have hold := fun j : Fin n => hl (Fin.castAdd 1 j)
    rcases x with x | x <;> rcases y with y | y <;>
      simp only [Φ, Sum.elim_inl, Sum.elim_inr, memT, memT', Fin.addCases_left,
        Fin.addCases_right, ← Bool.not_eq_true, LegSplit.isLeft_label_symm, not_iff_not,
        Bool.false_eq_true, iff_true, true_iff, iff_self] at h0 hold
    all_goals
      simp only [Φ, φT, φT', Sum.elim_inr, Sum.elim_inl, Split.ofLabel] at hgf hgs
      exact congrArg _ (LegSplit.ext (by omega) (by omega) (Finset.ext hold))
  have hsurj : Function.Surjective Φ := fun s' => by
    let S : Finset (Fin n) := univ.filter fun j => Fin.castAdd 1 j ∈ s'.legs
    have hS : ∀ j, j ∈ S ↔ Fin.castAdd 1 j ∈ s'.legs := fun j => by simp [S]
    have hcard := card_eq_card_castAdd_add s'.legs
    have hcompl : S.card + Sᶜ.card = n := by
      rw [Finset.card_add_card_compl, Fintype.card_fin]
    have hcompl' := s'.card_add_card_compl
    have hg1 := s'.stable_fst
    have hg2 := s'.stable_snd
    have hge := s'.genus_eq
    by_cases h0 : Fin.natAdd n (0 : Fin 1) ∈ s'.legs
    all_goals
      have hc : (univ.filter fun k : Fin 1 => Fin.natAdd n k ∈ s'.legs).card =
          if Fin.natAdd n (0 : Fin 1) ∈ s'.legs then 1 else 0 := by
        rw [Finset.card_filter, Fin.sum_univ_one]
      simp only [h0, if_true, if_false] at hc
      rw [hc] at hcard
      change _ = S.card + _ at hcard
    · let t : LegSplit g n 0 1 :=
        ⟨s'.genusSnd, s'.genusFst, Sᶜ, by omega, by omega, by rw [compl_compl]; omega⟩
      refine ⟨.inr t, ?_⟩
      refine Split.ext' rfl fun i => ?_
      rw [show Φ _ = φT' _ from rfl, memT']
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.addCases_left, ← Bool.not_eq_true, LegSplit.isLeft_label_symm, Finset.mem_compl,
          not_not]
        exact hS j
      · rw [Fin.addCases_right]; fin_cases j; simpa
    · let t : LegSplit g n 0 1 := ⟨s'.genusFst, s'.genusSnd, S, hge, by omega, by omega⟩
      refine ⟨.inl t, ?_⟩
      refine Split.ext' rfl fun i => ?_
      rw [show Φ _ = φT _ from rfl, memT]
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.addCases_left, LegSplit.isLeft_label_symm]; exact hS j
      · rw [Fin.addCases_right]; fin_cases j; simpa
  refine (Fintype.sum_bijective Φ ⟨hinj, hsurj⟩ (fun x => val (Φ x)) val fun _ => rfl).symm.trans
    ?_
  rw [Fintype.sum_sum_type, two_smul]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun t _ => ?_
    exact (C.labelPush_eq_splitPush H hY _ _ t.stable_fst t.stable_snd).symm
  · refine Finset.sum_congr rfl fun t _ => ?_
    refine (C.labelPush_eq_splitPush H hY _ _ t.stable_snd t.stable_fst).symm.trans ?_
    rw [hY.swap _ _ _ _ t.genus_eq _ (addPoint t.label) t.stable_fst t.stable_snd]
    exact C.labelPush_swap H _ _ _ t.stable_fst t.stable_snd _

end GluingPushFacts

end StableMappingClass.Recon
