import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Gluing
import Canon.Other.Proofs.Lemmas.LinkHomology.OrbitTransfer
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.Stacking

/-!
# Stacked seams and regions are those of a surface

A stacked seam has at most two ends, as many entries as exits, and every atom lies on one stacked
region.
-/

namespace Canon.ClarkMorrisonWalker

open BarNatan Sum Relation

variable {S T U : DisorientedSmoothing}

namespace DisorientedSurface

variable (f : DisorientedSurface S T) (g : DisorientedSurface T U)

/-- The mark at the other end of a seam of either surface. -/
def stackMate : StackMark S T U → StackMark S T U :=
  Sum.map f.mate g.mate

/-- The other copy of a middle mark; outer marks are fixed. -/
def otherCopy : StackMark S T U → StackMark S T U
  | inl (inl m) => inl (inl m)
  | inl (inr m) => inr (inl m)
  | inr (inl m) => inl (inr m)
  | inr (inr m) => inr (inr m)

/-- Whether a seam enters at a mark of either surface. -/
def stackEntry : StackMark S T U → Bool :=
  Sum.elim (isEntry S T) (isEntry T U)

theorem otherCopy_otherCopy : Function.Involutive (otherCopy (S := S) (T := T) (U := U)) := by
  rintro ((m | m) | (m | m)) <;> rfl

theorem stackMate_stackMate : Function.Involutive (stackMate f g) := by
  rintro (m | m) <;> simp [stackMate, mate_mate]

theorem stackMate_ne (x : StackMark S T U) : stackMate f g x ≠ x := by
  rcases x with m | m <;> simp [stackMate, mate_ne]

theorem stackEntry_stackMate (x : StackMark S T U) :
    stackEntry (stackMate f g x) = !stackEntry x := by
  rcases x with m | m <;> simp [stackEntry, stackMate, isEntry_mate]

theorem stackedSeamAt_stackMate (x : StackMark S T U) :
    stackedSeamAt f g (stackMate f g x) = stackedSeamAt f g x := by
  rcases x with m | m <;> simp [stackedSeamAt, stackMate, seamOf_mate]

theorem stackedSeamAt_otherCopy (x : StackMark S T U) :
    stackedSeamAt f g (otherCopy x) = stackedSeamAt f g x := by
  rcases x with (m | m) | (m | m)
  · rfl
  · exact (Quot.sound ⟨m, rfl, rfl⟩).symm
  · exact Quot.sound ⟨m, rfl, rfl⟩
  · rfl

/-- The old seam through a mark of either surface. -/
def oldSeam : StackMark S T U → f.Seam ⊕ g.Seam :=
  Sum.map f.seamOf g.seamOf

theorem mk_oldSeam (x : StackMark S T U) :
    Quot.mk _ (oldSeam f g x) = stackedSeamAt f g x := by
  rcases x with m | m <;> rfl

/-- The permutations that move along a stacked seam. -/
noncomputable def seamMoves : List (Equiv.Perm (StackMark S T U)) :=
  [(stackMate_stackMate f g).toPerm, otherCopy_otherCopy.toPerm]

/-- Two marks lie on one seam of the stack iff they are joined by old seams and middle marks. -/
theorem stackedSeamAt_eq_iff {x y : StackMark S T U} :
    stackedSeamAt f g x = stackedSeamAt f g y ↔
      EqvGen (fun a b => stackMate f g a = b ∨ otherCopy a = b) x y := by
  classical
  have hstep : Step (seamMoves f g) = fun a b => stackMate f g a = b ∨ otherCopy a = b := by
    funext a b; simp [Step, seamMoves]
  rw [← mk_oldSeam, ← mk_oldSeam, Quot.eq, ← hstep]
  refine eqvGen_label_iff (A := oldSeam f g) ?_ ?_ ?_
  · rintro a b ⟨m, rfl, rfl⟩
    exact ⟨inl (inr m), inr (inl m), rfl, rfl,
      .rel _ _ ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl⟩⟩
  · intro σ hσ v
    simp only [seamMoves, List.mem_cons, List.not_mem_nil, or_false] at hσ
    rcases hσ with rfl | rfl
    · rcases v with m | m <;> simp [oldSeam, stackMate, seamOf_mate, EqvGen.refl]
    · rcases v with (m | m) | (m | m)
      · exact .refl _
      · exact .rel _ _ ⟨m, rfl, rfl⟩
      · exact .symm _ _ (.rel _ _ ⟨m, rfl, rfl⟩)
      · exact .refl _
  · intro v w h
    rcases v with m | m <;> rcases w with m' | m' <;> simp [oldSeam] at h
    all_goals
      rcases (seamOf_eq_iff _).1 h.symm with rfl | rfl
      · exact .refl _
      · exact .rel _ _ ⟨_, List.mem_cons_self, rfl⟩

theorem card_stackedEnds_le (z : f.StackedSeam g) :
    (Finset.univ.filter fun m => stackedSeamOf f g m = z).card ≤ 2 := by
  classical
  by_contra hlt
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.1 (not_le.1 hlt)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc
  have hinj : Function.Injective (outerMark (S := S) (T := T) (U := U)) :=
    Sum.inl_injective.sumMap Sum.inr_injective
  have hfix : ∀ m, otherCopy (outerMark (T := T) m) = outerMark (S := S) (U := U) m := by
    rintro (m | m) <;> rfl
  obtain ⟨y, -, huniq⟩ := Gluing.existsUnique_end_of_right (stackMate_stackMate f g)
    otherCopy_otherCopy (fun x h => absurd h (stackMate_ne f g x)) (hfix a)
  have key : ∀ d, stackedSeamOf f g d = z → d ≠ a → outerMark d = y := fun d hd hne =>
    huniq _ ⟨fun h => hne (hinj h), .inr (hfix d),
      (stackedSeamAt_eq_iff f g).1 (ha.trans hd.symm)⟩
  exact hbc (hinj ((key b hb (Ne.symm hab)).trans (key c hc (Ne.symm hac)).symm))

theorem card_stackedEntries_eq (z : f.StackedSeam g) :
    (Finset.univ.filter fun m => stackedSeamOf f g m = z ∧ isEntry S U m = true).card =
      (Finset.univ.filter fun m => stackedSeamOf f g m = z ∧ isEntry S U m = false).card := by
  classical
  -- all marks on the seam pair off by mates, the middle ones also by their two copies
  let K : Bool → Finset (StackMark S T U) := fun e =>
    Finset.univ.filter fun x => stackedSeamAt f g x = z ∧ stackEntry x = e
  let M : Bool → Finset (StackMark S T U) := fun e => (K e).filter fun x => otherCopy x ≠ x
  have hK : (K true).card = (K false).card := by
    refine Finset.card_nbij' (stackMate f g) (stackMate f g) ?_ ?_
      (fun x _ => stackMate_stackMate f g x) fun x _ => stackMate_stackMate f g x
    all_goals
      intro x hx
      simp only [K, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
      simp [stackedSeamAt_stackMate, stackEntry_stackMate, hx]
  have hflip : ∀ x : StackMark S T U, otherCopy x ≠ x →
      stackEntry (otherCopy x) = !stackEntry x := by
    rintro ((m | m) | (m | m)) h <;> simp [stackEntry, isEntry, otherCopy] at h ⊢
  have hM : (M true).card = (M false).card := by
    refine Finset.card_nbij' otherCopy otherCopy ?_ ?_
      (fun x _ => otherCopy_otherCopy x) fun x _ => otherCopy_otherCopy x
    all_goals
      intro x hx
      simp only [M, K, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq] at hx ⊢
      simp only [stackedSeamAt_otherCopy, hflip x hx.2, hx.1.1, hx.1.2, otherCopy_otherCopy x,
        true_and]
      exact ⟨rfl, Ne.symm hx.2⟩
  have hO : ∀ e, ((K e).filter fun x => ¬ otherCopy x ≠ x) =
      (Finset.univ.filter fun m => stackedSeamOf f g m = z ∧ isEntry S U m = e).image
        outerMark := by
    intro e
    ext x
    simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, not_not, Finset.mem_image]
    constructor
    · rintro ⟨⟨hz, he⟩, hfix⟩
      rcases x with (m | m) | (m | m) <;> simp [otherCopy] at hfix
      · exact ⟨inl m, ⟨hz, he⟩, rfl⟩
      · exact ⟨inr m, ⟨hz, he⟩, rfl⟩
    · rintro ⟨m, ⟨hz, he⟩, rfl⟩
      rcases m with m | m <;> exact ⟨⟨hz, he⟩, rfl⟩
  have h₁ := Finset.card_filter_add_card_filter_not (s := K true) fun x => otherCopy x ≠ x
  have h₂ := Finset.card_filter_add_card_filter_not (s := K false) fun x => otherCopy x ≠ x
  rw [hO, Finset.card_image_of_injective _
    (show Function.Injective (outerMark (S := S) (T := T) (U := U)) from
      Sum.inl_injective.sumMap Sum.inr_injective)] at h₁ h₂
  simp only [M] at hM
  omega

theorem countP_stackedRegions (a : SurfaceAtom S U (f.StackedSeam g)) :
    (stackedRegions f g).countP (fun p => a ∈ p.boundary) = 1 := by
  classical
  rw [stackedRegions, Multiset.countP_map, ← Multiset.countP_eq_card_filter]
  simp only [ComponentData.mem_comap_boundary]
  refine countP_amalgamate ?_
  have hl : ∀ b, ∃ p ∈ stackPieces f g, lowerAtom f g b ∈ p.boundary := fun b => by
    obtain ⟨p, hp, hb⟩ := Multiset.countP_pos.1 (by rw [f.countP_eq_one b]; exact Nat.one_pos)
    exact ⟨_, Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ hp)),
      Finset.mem_image_of_mem _ hb⟩
  have hu : ∀ b, ∃ p ∈ stackPieces f g, upperAtom f g b ∈ p.boundary := fun b => by
    obtain ⟨p, hp, hb⟩ := Multiset.countP_pos.1 (by rw [g.countP_eq_one b]; exact Nat.one_pos)
    exact ⟨_, Multiset.mem_add.2 (.inr (Multiset.mem_map_of_mem _ hp)),
      Finset.mem_image_of_mem _ hb⟩
  rcases a with c | c | ⟨z, b⟩
  · exact hl (inl c)
  · exact hu (inr (inl c))
  · induction z using Quot.ind with | mk z => ?_
    rcases z with z | z
    · exact hl (inr (inr (z, b)))
    · exact hu (inr (inr (z, b)))

end DisorientedSurface

end Canon.ClarkMorrisonWalker
