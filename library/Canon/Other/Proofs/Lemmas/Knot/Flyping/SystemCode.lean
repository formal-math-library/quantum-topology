import Canon.Other.Proofs.Lemmas.Knot.Flyping.SystemMap

/-!
# The code of a system

By rigidity the rows of the arcs with ends and a row and of the bands are those of all
crossings. So the marks on these pieces are oriented and give a code, and two pieces with one row
are the jumps of a function of the sides.

## Main definitions and results

* `Canon.Flyping.ArcSystem.IsCodeFrame`, `Canon.Flyping.ArcSystem.exists_isCodeFrame`
* `Canon.Flyping.ArcSystem.exists_isJump_of_halfRow_eq`
* `Canon.Flyping.ArcSystem.card_halfRow_eq`
-/

open Function Finset

namespace Canon.Flyping

theorem ArcChain.card_apply_eq_four_mul {H : Type} {K : Type*} (c : ArcChain H)
    {f : H → K} (hf : Surjective f) (hsep : ∀ x y, c.SameArc x y ↔ f x = f y) (P : K → Prop) :
    Nat.card {x // P (f x)} = 4 * Nat.card {k // P k} := by
  let r : K → H := surjInv hf
  have hr : ∀ k, f (r k) = k := surjInv_eq hf
  let g : (Bool × Bool) × {k // P k} → H := fun z =>
    if z.1.1 then (if z.1.2 then c.turn (c.across (r z.2)) else c.across (r z.2))
    else if z.1.2 then c.turn (r z.2) else r z.2
  have hg : ∀ z, f (g z) = z.2.1 := by
    rintro ⟨⟨i, b⟩, k⟩
    refine ((hsep (r k) _).1 ?_).symm.trans (hr _)
    cases i <;> cases b <;> simp [g, ArcChain.SameArc]
  rw [show 4 = Nat.card (Bool × Bool) by simp, ← Nat.card_prod]
  refine (Nat.card_congr (Equiv.ofBijective (fun z => ⟨g z, (hg z).symm ▸ z.2.2⟩) ⟨?_, ?_⟩)).symm
  · rintro ⟨⟨i, b⟩, k⟩ ⟨⟨i', b'⟩, k'⟩ h
    have h' : g ((i, b), k) = g ((i', b'), k') := congrArg Subtype.val h
    obtain rfl : k = k' := Subtype.ext (by simpa [hg] using congrArg f h')
    have h₁ := c.turn_ne (r k)
    have h₂ := c.across_ne (r k)
    have h₃ := c.across_ne_turn (r k)
    have h₄ := c.turn_ne (c.across (r k))
    have h₅ : c.turn (c.across (r k)) ≠ r k := fun he =>
      h₃ (by rw [← c.turn_turn (c.across (r k)), he])
    have h₆ : c.turn (c.across (r k)) ≠ c.turn (r k) := fun he => h₂ (c.turn.injective he)
    cases i <;> cases b <;> cases i' <;> cases b' <;>
      simp only [g, Bool.false_eq_true, if_false, if_true] at h' <;>
      first | rfl | grind
  · rintro ⟨x, hx⟩
    rcases (hsep (r (f x)) x).2 (hr _) with h | h | h | h
    · exact ⟨((false, false), ⟨f x, hx⟩), Subtype.ext h.symm⟩
    · exact ⟨((false, true), ⟨f x, hx⟩), Subtype.ext h.symm⟩
    · exact ⟨((true, false), ⟨f x, hx⟩), Subtype.ext h.symm⟩
    · exact ⟨((true, true), ⟨f x, hx⟩), Subtype.ext h.symm⟩

variable {C : Type} {F : Frame C}

theorem Frame.crossingRow_ne_zero (hF : F.IsReduced) (c : C) : F.crossingRow c ≠ 0 := fun h => by
  have := congrFun h (c, false)
  rw [Frame.crossingRow, if_pos rfl,
    if_neg fun he => (hF (c, true)).1 (show Relation.EqvGen _ (c, true) (c, false) from
        Quotient.exact he)] at this
  simp at this

namespace ArcSystem

open scoped Classical

variable (S : ArcSystem F)

/-- The arc of a half, or its crossing. -/
def halfArc : S.Half → S.Arc ⊕ C :=
  Sum.map (fun x => S.arcOf (.inl x.1)) fun z => z.1.1

/-- The row of an arc or of a crossing. -/
noncomputable def pieceRow : S.Arc ⊕ C → C × Bool → ZMod 2 :=
  Sum.elim S.row F.crossingRow

/-- The row of the piece of a half. -/
noncomputable def halfRow : S.Half → C × Bool → ZMod 2 :=
  halfLabel (fun p => S.row (S.arcOf p)) F.crossingRow

theorem halfRow_eq (h : S.Half) : S.halfRow h = S.pieceRow (S.halfArc h) := by
  rcases h with h | h <;> rfl

/-- A side goes on to some side of every item of its arc. -/
theorem exists_sameSide {a c : S.FaceItem} (h : S.arcOf a = S.arcOf c) (i : Bool) :
    ∃ j, S.SameSide (a, i) (c, j) := by
  refine (iff_of_eq (S.eq_of_arcOf_eq (fun c => ∃ j, S.SameSide (a, i) (c, j))
    (fun c => propext ⟨?_, ?_⟩) (fun v => propext ⟨?_, ?_⟩) h)).1 ⟨i, Relation.EqvGen.refl _⟩
  · rintro ⟨j, hj⟩
    refine ⟨!j, hj.trans _ _ _ (Relation.EqvGen.rel _ _ (.inl ?_))⟩
    simp [sideMate, S.faceMate_mate]
  · rintro ⟨j, hj⟩
    exact ⟨!j, hj.trans _ _ _ (Relation.EqvGen.rel _ _ (.inl rfl))⟩
  · rintro ⟨j, hj⟩
    refine ⟨j, hj.trans _ _ _ (Relation.EqvGen.rel _ _ (.inr ?_))⟩
    simp [sideFlip, flipItem, Marks.eventFlip_eventFlip]
  · rintro ⟨j, hj⟩
    exact ⟨j, hj.trans _ _ _ (Relation.EqvGen.rel _ _ (.inr rfl))⟩

variable [Fintype C]

theorem isLabel_halfArc : S.chain.IsLabel fun x => S.halfArc x.1 := by
  rintro ⟨x | k, hx⟩
  · exact ⟨rfl, congrArg Sum.inl (S.otherSide_spec x).2.1.arcOf_eq.symm⟩
  · exact ⟨rfl, rfl⟩

/-- The four halves of an arc or of a crossing lie on one arc of the chain. -/
theorem sameArc_iff (x y : {h // S.IsSystemHalf h = true}) :
    S.chain.SameArc x y ↔ S.halfArc x.1 = S.halfArc y.1 := by
  refine ⟨fun h => (ArcChain.SameArc.apply_eq S.chain h S.isLabel_halfArc).symm, fun h => ?_⟩
  simp only [ArcChain.SameArc, Subtype.ext_iff, chain_turn_val, chain_across_val]
  obtain ⟨⟨p, b⟩ | ⟨k, b⟩, hx⟩ := x <;> obtain ⟨⟨q, d⟩ | ⟨l, d⟩, hy⟩ := y <;>
    simp only [halfArc, Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
  · obtain ⟨j, hj⟩ := S.exists_sameSide h b
    rcases (S.otherSide_spec (p, b)).2.2 (q, j) hj with h' | h'
    · cases h'
      cases d <;> cases b <;> simp [halfTurn]
    · have h₁ : S.halfAcross (.inl (p, b)) = .inl (q, j) := congrArg Sum.inl h'.symm
      simp only [h₁]
      cases j <;> cases d <;> simp [halfTurn]
  · obtain ⟨c, i⟩ := k
    obtain ⟨c', i'⟩ := l
    obtain rfl : c = c' := h
    cases b <;> cases d <;> cases i <;> cases i' <;> simp [halfTurn, halfAcross]

/-- The parities round a black face of marks on whole pieces add up to the rows of the pieces. -/
theorem faceParity_eq (T : Finset (S.Arc ⊕ C)) (k : C × Bool) :
    S.faceParity (fun p => decide (Sum.inl (S.arcOf p) ∈ T)) (fun c => decide (Sum.inr c ∈ T))
      (F.blackFace k) = ∑ a ∈ T, S.pieceRow a k := by
  conv_rhs => rw [← Finset.toLeft_disjSum_toRight (u := T), Finset.sum_disjSum]
  simp only [faceParity, pieceRow, Sum.elim_inl, Sum.elim_inr, decide_eq_true_eq,
    ← Finset.mem_toLeft, ← Finset.mem_toRight]
  congr 1
  · have hrow : ∀ a, S.row a k = ∑ p : S.FaceItem,
        if S.arcOf p = a ∧ F.blackFace (S.blackCorner p) = F.blackFace k then 1 else 0 :=
          fun a => by
      simp only [ArcSystem.row, Nat.card_eq_fintype_card, Fintype.card_subtype, sum_boole,
        Quotient.eq]
      congr 2
    simp only [hrow]
    rw [sum_comm, sum_filter]
    simp only [ite_and, Finset.sum_ite_eq]
    exact sum_congr rfl fun p _ => by split_ifs <;> rfl
  · rw [sum_filter, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Frame.crossingRow]
    rw [← sum_subset (s₁ := T.toRight) (subset_univ _) fun c _ hc => by simp [hc]]
    refine sum_congr rfl fun c hc => ?_
    simp only [hc, if_true]
    rw [add_comm]

variable {S}

/-- **Rigidity as a matching.** The pieces of the code of a system correspond to the crossings,
row by row. -/
theorem exists_rowEquiv {P : Type*} [Fintype P] (V : S.PiecePotential P) (hF : F.IsReduced) :
    ∃ e : {a : S.Arc // S.HasEnd a ∧ S.row a ≠ 0} ⊕ {c // S.band c = true} ≃ C,
      ∀ x, F.crossingRow (e x) = Sum.elim (fun a => S.row a.1) (fun c => F.crossingRow c.1) x := by
  let f : {a : S.Arc // S.HasEnd a ∧ S.row a ≠ 0} ⊕ {c // S.band c = true} → C × Bool → ZMod 2 :=
    Sum.elim (fun a => S.row a.1) fun c => F.crossingRow c.1
  have hcard : ∀ r, Nat.card {x // f x = r} = Nat.card {c // F.crossingRow c = r} := fun r => by
    rw [Nat.card_congr Equiv.subtypeSum, Nat.card_sum]
    simp only [f, Sum.elim_inl, Sum.elim_inr]
    rw [Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
        (fun a : S.Arc => S.HasEnd a ∧ S.row a ≠ 0) fun a => S.row a = r),
      Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
        (fun c : C => S.band c = true) fun c => F.crossingRow c = r)]
    by_cases hr : r = 0
    · subst hr
      simp [F.crossingRow_ne_zero hF]
      exact Fintype.card_eq_zero_iff.2 ⟨fun x => x.2.1.2 x.2.2⟩
    · rw [← V.card_row_eq hF r hr]
      congr 1
      refine Nat.card_congr (Equiv.subtypeEquivRight fun a => ⟨fun h => ⟨h.1.1, h.2⟩, ?_⟩)
      rintro ⟨h, rfl⟩
      exact ⟨⟨h, hr⟩, rfl⟩
  let E := fun r => (Finite.card_eq.1 (hcard r)).some
  exact ⟨Equiv.ofFiberEquiv E, fun x => Equiv.ofFiberEquiv_map E x⟩

/-- The marks of the code of a system have even sums round the black faces. -/
theorem faceParity_systemArc {P : Type*} [Fintype P] (V : S.PiecePotential P) (hF : F.IsReduced)
    (r : F.BlackFace) : S.faceParity S.systemArc (fun c => !S.band c) r = 0 := by
  induction r using Quotient.inductionOn with
  | _ k =>
    let T : Finset (S.Arc ⊕ C) :=
      ({a | S.HasEnd a ∧ S.row a ≠ 0} : Finset S.Arc).disjSum ({c | S.band c = false} : Finset C)
    have h₁ : S.systemArc = fun p => decide (Sum.inl (S.arcOf p) ∈ T) := funext fun p => by
      simp [systemArc, T]
    have h₂ : (fun c => !S.band c) = fun c => decide ((Sum.inr c : S.Arc ⊕ C) ∈ T) :=
      funext fun c => by cases h : S.band c <;> simp [T, h]
    rw [h₁, h₂]
    refine (S.faceParity_eq T k).trans ?_
    simp only [T, sum_disjSum, pieceRow, Sum.elim_inl, Sum.elim_inr]
    obtain ⟨e, he⟩ := exists_rowEquiv V hF
    have h := Equiv.sum_comp e fun c => F.crossingRow c k
    simp only [he, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at h
    rw [← sum_filter_add_sum_filter_not univ (fun c => S.band c = false) fun c => F.crossingRow c k,
      ← sum_subtype ({a | S.HasEnd a ∧ S.row a ≠ 0} : Finset S.Arc) (fun a => by simp)
        fun a => S.row a k,
      ← sum_subtype ({c | ¬S.band c = false} : Finset C) (fun c => by simp)
        fun c => F.crossingRow c k] at h
    rw [add_right_cancel h]
    exact CharTwo.add_self_eq_zero _

variable (S)

/-- **The code of a system**: a frame of the chain of its arcs with ends and a row and of its
bands. -/
def IsCodeFrame {A : Type} (G : Frame A) : Prop :=
  ∃ e, (S.chain.restrict _ (isLabel_halfLabel S.isArcLabel_systemArc S.band)).IsFrame G e

variable {S}

/-- A system with potentials has a code. -/
theorem exists_isCodeFrame (hF : F.IsSpherical) (hFr : F.IsReduced) (hS : S.IsNonCrossing)
    {P : Type*} [Fintype P] (V : S.PiecePotential P) :
    ∃ (A : Type) (_ : Fintype A) (G : Frame A), S.IsCodeFrame G := by
  obtain ⟨η, hη⟩ := S.exists_isOrientation hF hS S.isArcLabel_systemArc (ub := S.band)
    (fun _ h => h) (faceParity_systemArc V hFr)
  obtain ⟨A, _, R, e, hR⟩ := ArcChain.exists_isRibbon
    (isLabel_halfLabel S.isArcLabel_systemArc S.band) hη
  obtain ⟨e', he', -⟩ := hR.exists_isFrame (isLabel_halfLabel S.isArcLabel_systemArc S.band)
  exact ⟨_, Fintype.ofFinite _, R.frame, e', he'⟩

/-- **Two pieces with one row are the jumps of a function of the sides.** -/
theorem exists_isJump_of_halfRow_eq (hF : F.IsSpherical) (hS : S.IsNonCrossing)
    (x y : {h // S.IsSystemHalf h = true}) (h : S.halfRow x.1 = S.halfRow y.1) :
    ∃ g δ, S.chain.IsJump δ g ∧ ∀ z, δ z = true ↔ Xor (S.chain.SameArc x z)
      (S.chain.SameArc y z) := by
  rw [halfRow_eq, halfRow_eq] at h
  have hband : ∀ (z : {h // S.IsSystemHalf h = true}) c, S.halfArc z.1 = .inr c →
      S.band c = true := by
    rintro ⟨_ | z, hz⟩ c hc
    · cases hc
    · cases hc
      exact hz
  let a := S.halfArc x.1
  let b := S.halfArc y.1
  let T : Finset (S.Arc ⊕ C) := if a = b then ∅ else {a, b}
  have hT : ∀ z, z ∈ T ↔ Xor (a = z) (b = z) := fun z => by
    by_cases hab : a = b
    · simp [T, hab]
    · simp only [T, hab, if_false, Finset.mem_insert, Finset.mem_singleton, Xor]
      grind
  have hu : S.IsArcLabel fun p => decide (Sum.inl (S.arcOf p) ∈ T) :=
    ⟨fun p => by simp only [arcOf_faceMate], fun v => by simp only [arcOf_eventFlip]⟩
  obtain ⟨g, hg⟩ := S.exists_isJump hF hS hu (ub := fun c => decide ((Sum.inr c : S.Arc ⊕ C) ∈ T))
    (fun c hc => by
      rcases (hT _).1 (of_decide_eq_true hc) with ⟨hc, -⟩ | ⟨hc, -⟩
      · exact hband x c hc
      · exact hband y c hc)
    (fun r => by
      induction r using Quotient.inductionOn with
      | _ k =>
        refine (S.faceParity_eq T k).trans ?_
        by_cases hab : a = b
        · simp [T, hab]
        · simp only [T, hab, if_false, sum_pair hab, a, b, h]
          exact CharTwo.add_self_eq_zero _)
  refine ⟨g, _, hg, fun z => ?_⟩
  rw [sameArc_iff, sameArc_iff, ← hT]
  rcases z with ⟨w | w, hw⟩ <;> simp [halfLabel, halfArc]

/-- **The halves of the code of a system by row**: four for each crossing. -/
theorem card_halfRow_eq {P : Type*} [Fintype P] (V : S.PiecePotential P) (hF : F.IsReduced)
    (r : C × Bool → ZMod 2) :
    Nat.card {x : S.Marked S.systemArc S.band // S.halfRow x.1.1 = r} =
      4 * Nat.card {c // F.crossingRow c = r} := by
  obtain ⟨e, he⟩ := exists_rowEquiv V hF
  let f : S.Marked S.systemArc S.band → C := fun x => match x with
    | ⟨⟨.inl (p, _), _⟩, h⟩ => e (.inl ⟨S.arcOf (.inl p), of_decide_eq_true h⟩)
    | ⟨⟨.inr z, _⟩, h⟩ => e (.inr ⟨z.1.1, h⟩)
  have hrow : ∀ x, F.crossingRow (f x) = S.halfRow x.1.1 := by
    rintro ⟨⟨⟨p, b⟩ | z, h₁⟩, h₂⟩ <;> simp [f, he, halfRow, halfLabel]
  have hsep : ∀ x y, f x = f y ↔ S.halfArc x.1.1 = S.halfArc y.1.1 := by
    rintro ⟨⟨⟨p, b⟩ | z, h₁⟩, h₂⟩ ⟨⟨⟨q, d⟩ | w, h₃⟩, h₄⟩ <;> simp [f, halfArc]
    exact Subtype.ext_iff
  have hf : Surjective f := fun c => by
    obtain ⟨⟨a, ⟨p, rfl⟩, ha⟩ | ⟨c', hc'⟩, rfl⟩ := e.surjective c
    · exact ⟨⟨⟨.inl (p, false), rfl⟩, decide_eq_true ⟨⟨p, rfl⟩, ha⟩⟩, rfl⟩
    · exact ⟨⟨⟨.inr ((c', false), false), hc'⟩, hc'⟩, rfl⟩
  simp only [← hrow]
  refine (S.chain.restrict _
    (isLabel_halfLabel S.isArcLabel_systemArc S.band)).card_apply_eq_four_mul
    hf (fun x y => ?_) (fun c => F.crossingRow c = r)
  rw [hsep, ← sameArc_iff]
  simp [ArcChain.SameArc, Subtype.ext_iff, ArcChain.restrict_turn_val, ArcChain.restrict_across_val]

end ArcSystem

end Canon.Flyping
