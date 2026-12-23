import Canon.Other.Proofs.Lemmas.Knot.Flyping.UnionOrder

/-!
# The kept arcs and the pushed system side by side do not cross

The union is the doubled state with the copies on the curve of the leaf and the points not kept
deleted and the copies of joined sides connected. So by contraction its chords do not cross.

## Main results

* `Canon.Flyping.Leaf.CopySide.isNonCrossing_union`
-/

namespace Canon.Flyping

open Function Relation

namespace Leaf.CopySide

open scoped Classical

variable {C : Type} {F : Frame C} {S : State F} {L : Leaf S} {keep : S.FaceItem → Bool}
  (K : L.CopySide keep) [Finite C]
include K

/-- The joins move copies to copies. -/
noncomputable def join2 (y : S.FaceItem × Bool) : S.FaceItem × Bool :=
  if y.2 = K.side y.1 then (L.partner y.1, K.side (L.partner y.1)) else y

omit [Finite C] in
theorem join2_join2 (y : S.FaceItem × Bool) : K.join2 (K.join2 y) = y := by
  by_cases h : y.2 = K.side y.1
  · simp [join2, h, L.partner_partner]
    exact Prod.ext rfl h.symm
  · simp [join2, h]

/-- The joins of the doubled state as a permutation. -/
noncomputable def joinPerm2 : Equiv.Perm (S.FaceItem × Bool) :=
  Involutive.toPerm K.join2 K.join2_join2

omit [Finite C] in
theorem joinPerm2_apply (y : S.FaceItem × Bool) : K.joinPerm2 y = K.join2 y := rfl

/-- The deleted points of the doubled state: copies on the curve and points not kept. -/
def deleted : Set (S.FaceItem × Bool) :=
  {y | if y.2 = K.side y.1 then L.Curve (.inl y.1) else keep y.1 = false}

/-- The chords of the union are those of the doubled state through the joins. -/
theorem isFirstReturn_unionMate :
    IsFirstReturn (Equiv.trans (S.faceMate.prodCongr (Equiv.swap false true)) K.joinPerm2)
      K.doubleItem
      K.union.faceMate := by
  refine ⟨K.doubleItem_injective, fun x => ?_⟩
  have hx' : K.partEquiv (K.union.faceMate x) = K.partMate (K.partEquiv x) := by
    show K.partEquiv (K.partEquiv.symm (K.partMate (K.partEquiv x))) = _
    simp
  have step : ∀ p,
      (Equiv.trans (S.faceMate.prodCongr (Equiv.swap false true)) K.joinPerm2) (p, K.side p) =
      (L.partner (S.faceMate p), K.side (L.partner (S.faceMate p))) := fun p => by
    simp [joinPerm2_apply, join2, K.side_faceMate, swap_bool_apply]
  rcases hx : K.partEquiv x with p | y
  · refine ⟨1, one_pos, ?_, fun j hj hj' => by omega⟩
    simp only [iterate_one, doubleItem, hx', hx, Sum.elim_inl]
    have hp : S.faceMate p.1 ≠ p.1 := S.faceMate_ne p.1
    simp [joinPerm2_apply, join2, K.side_faceMate, swap_bool_apply, partMate,
      Equiv.Perm.subtypePerm_apply]
  · obtain ⟨k, hk, hk', hj⟩ := L.isFirstReturn_pushedMate.exists_iterate y
    have key : ∀ i, (Equiv.trans (S.faceMate.prodCongr (Equiv.swap false true)) K.joinPerm2)^[i]
        (L.origin y, K.side (L.origin y)) =
        ((S.faceMate.trans L.joinPerm)^[i] (L.origin y),
          K.side ((S.faceMate.trans L.joinPerm)^[i] (L.origin y))) := fun i => by
      induction i with
      | zero => rfl
      | succ i ih => rw [iterate_succ_apply', ih, iterate_succ_apply', step]; rfl
    refine ⟨k, hk, ?_, fun j hj0 hjk ⟨z, hz⟩ => ?_⟩
    · simp only [doubleItem, hx', hx, Sum.elim_inr, key, hk']
      simp [partMate]
    · simp only [doubleItem, hx, Sum.elim_inr, key] at hz
      rcases hz' : K.partEquiv z with p | w <;> rw [hz'] at hz <;>
        simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at hz
      · rw [← hz.1] at hz
        simp at hz
      · exact hj j hj0 hjk ⟨w, hz.1⟩

/-- Between joined copies all is deleted. -/
theorem reaches_join2 {a b : S.FaceItem} (h : L.IsJoin a b) :
    Reaches turn2 (before2 '' K.deletedᶜ) (turn2 (before2 (a, K.side a)))
      (before2 (b, K.side b)) := by
  obtain ⟨k, j, j', rfl, rfl, hs, hn, hσ, hσ'⟩ := h
  rw [before2_event, before2_event]
  have := j'.isLt
  have hjj : (j : ℕ) < j' := (L.nextEnd_spec hn).2.1
  have := Bool.toNat_le (K.side (.inr ⟨k, j⟩))
  have := Bool.toNat_le (K.side (.inr ⟨k, j'⟩))
  rw [turn2_cornerPath (by omega)]
  refine Reaches.path (cornerPath k) (by omega) fun x hx hx' => ⟨turn2_cornerPath (by omega), ?_⟩
  rintro ⟨⟨p, c⟩, hp, he⟩
  rcases p with ⟨e, p⟩ | ⟨k', l⟩
  · have := congrArg (fun g => g.1.1) he
    cases this
  rw [before2_event] at he
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
  obtain ⟨rfl, h3⟩ := Marks.Gap.corner.inj (congrArg Subtype.val h1)
  have h4 := congrArg Fin.val (eq_of_heq h3)
  have := l.isLt
  simp only [cornerPath, decide_eq_decide] at h2
  have hxl : x = 2 * (l : ℕ) + c.toNat := by cases c <;> simp at * <;> omega
  refine hp ?_
  simp only [deleted, Set.mem_ofPred_eq]
  have hcopy : ∀ {a : Fin (S.numEvents k'.1)}, K.side (.inr ⟨k', a⟩) ≠ c → l = a →
      keep (.inr ⟨k', a⟩) = true → L.IsRunEnd k'.1 a → L.survivor k'.1 a = k'.2 →
      c = !decide (L.IsRunStart k'.1 a) := fun {a} hc _ hk he hσ => by
    rw [← K.side_runEnd k' a hk he hσ]
    cases c <;> cases h : K.side (.inr ⟨k', a⟩) <;> simp_all
  rcases eq_or_ne l j with rfl | hlj
  · -- the old point of the lower end
    split_ifs with hc
    · subst hc
      omega
    · refine Bool.eq_false_iff.2 fun hk => ?_
      have := hcopy (Ne.symm hc) rfl hk hs.1 hσ
      rw [decide_eq_true hs] at this
      subst this
      simp at hxl
      omega
  rcases eq_or_ne l j' with rfl | hlj'
  · split_ifs with hc
    · subst hc
      omega
    · refine Bool.eq_false_iff.2 fun hk => ?_
      have := hcopy (Ne.symm hc) rfl hk (L.nextEnd_spec hn).1 hσ'
      rw [decide_eq_false fun h => L.not_isRunStart_and_isRunStop _ _
        ⟨h, L.isRunStop_nextEnd hs hn⟩] at this
      subst this
      simp at hxl
      omega
  have hlo : j < l := by
    refine Fin.lt_def.2 ?_
    have : (l : ℕ) ≠ j := fun e => hlj (Fin.ext e)
    cases c <;> simp at hxl <;> omega
  have hhi : l < j' := by
    refine Fin.lt_def.2 ?_
    have : (l : ℕ) ≠ j' := fun e => hlj' (Fin.ext e)
    cases c <;> simp at hxl <;> omega
  split_ifs with hc
  · exact L.curve_between hs hn hlo hhi
  · exact Bool.eq_false_iff.2 fun hk => K.not_both k' l hk
      ⟨L.curve_between hs hn hlo hhi, L.curve_between (k := Frame.flip k') hs hn hlo hhi⟩

/-- **The union is planar:** its chords in white faces do not cross. -/
theorem isNonCrossing_union (hS : S.toArcSystem.IsNonCrossing) : K.union.IsNonCrossing := by
  rw [ArcSystem.isNonCrossing_iff_faceTurn] at hS ⊢
  refine le_antisymm (two_mul_classCount_mul_le _ K.union.faceMate_mate K.union.faceMate_ne) ?_
  have hσ := isFirstReturn_doublePerm S.toArcSystem.isFirstReturn_faceTurn
  refine two_mul_classCount_contract (f := K.doubleItem) (J := K.joinPerm2) (D := K.deleted)
    (m := S.faceMate.prodCongr (Equiv.swap false true)) 
    (fun ⟨p, b⟩ => by simp [S.faceMate_mate, swap_bool_apply])
    (fun ⟨p, b⟩ h => S.faceMate_ne p (congrArg Prod.fst h)) K.join2_join2 (fun ⟨p, b⟩ hp => ?_)
    (fun ⟨p, b⟩ hp => ?_) (fun y hy => ?_) (fun y => ?_)
    (hσ.of_comp K.isFirstReturn_faceTurn_double) K.isFirstReturn_unionMate
    (tight_doublePerm S.faceMate_mate hS.ge)
  · simp only [deleted, Set.mem_ofPred_eq, Equiv.prodCongr_apply, Prod.map,
      swap_bool_apply] at hp ⊢
    by_cases hb : b = K.side p
    · rw [if_pos hb] at hp
      rw [if_pos (by simp [K.side_faceMate, hb])]
      exact (L.curve_faceMate p).2 hp
    · rw [if_neg hb] at hp
      rw [if_neg (by simpa [K.side_faceMate, swap_bool_apply] using hb), K.isArcLabel.1, hp]
  · simp only [deleted, Set.mem_ofPred_eq] at hp
    show K.join2 (p, b) = (p, b)
    by_cases hb : b = K.side p
    · rw [if_pos hb] at hp
      have : L.partner p = p := L.partner_of_not fun ⟨q, hq⟩ => by
        rcases hq with hq | hq
        exacts [(L.not_curve_of_isJoin hq).1 hp, (L.not_curve_of_isJoin hq).2 hp]
      simp [join2, hb, this]
    · simp [join2, hb]
  · -- between joined copies all is deleted
    obtain ⟨p, b⟩ := y
    have hb : b = K.side p := by
      by_contra hb
      exact hy (show K.join2 (p, b) = (p, b) by simp [join2, hb])
    subst hb
    have hJ : K.joinPerm2 (p, K.side p) = (L.partner p, K.side (L.partner p)) := by
      simp [joinPerm2_apply, join2]
    have hp' : ∃ q, L.Joined p q := not_not.1 fun h =>
      hy (hJ.trans (by rw [L.partner_of_not h]))
    obtain ⟨a, c, hac, hreach⟩ : ∃ a c, ((a = p ∧ c = L.partner p) ∨ (a = L.partner p ∧ c = p)) ∧
        Reaches turn2 (before2 '' K.deletedᶜ) (turn2 (before2 (a, K.side a)))
          (before2 (c, K.side c)) := by
      rcases L.joined_partner hp' with h | h
      exacts [⟨_, _, .inl ⟨rfl, rfl⟩, K.reaches_join2 h⟩,
        ⟨_, _, .inr ⟨rfl, rfl⟩, K.reaches_join2 h⟩]
    obtain ⟨l, hl, hli⟩ := hreach.iterate hσ
    refine ⟨_, _, l, ?_, hl, fun i hi => not_not.1 fun h => hli i hi ⟨_, h, rfl⟩⟩
    rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [.inl ⟨rfl, hJ.symm⟩, .inr ⟨hJ.symm, rfl⟩]
  · obtain ⟨p, b⟩ := y
    show _ ↔ ¬ (if b = K.side p then L.Curve (.inl p) else keep p = false) ∧
      K.join2 (p, b) = (p, b)
    constructor
    · rintro ⟨x, hx⟩
      unfold doubleItem at hx
      rcases hx' : K.partEquiv x with q | z <;> rw [hx'] at hx <;>
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hx
      · simp [join2, q.2]
      · obtain ⟨h1, h2⟩ := L.origin_spec z
        simp [join2, h1, h2]
    · rintro ⟨h1, h2⟩
      by_cases hb : b = K.side p
      · subst hb
        rw [if_pos rfl] at h1
        simp [join2] at h2
        obtain ⟨z, rfl⟩ := L.exists_origin h1 h2.1
        exact ⟨K.partEquiv.symm (.inr z), by simp [doubleItem]⟩
      · rw [if_neg hb, Bool.not_eq_false] at h1
        refine ⟨K.partEquiv.symm (.inl ⟨p, h1⟩), ?_⟩
        simp [doubleItem]
        revert hb
        cases b <;> cases K.side p <;> simp

end Leaf.CopySide

end Canon.Flyping
