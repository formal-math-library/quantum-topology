/-
The cells of a truncated patterned complex.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.CutSides
import Canon.Lemmas.NormalSurfaces.Knottedness.DiscLinks
import Canon.Lemmas.NormalSurfaces.Knottedness.Truncate
import Canon.Lemmas.StateCircles.ThreeTransitions

/-!
# Cells after truncation

Truncating the edge of a cell puts a four-sided region in its place: two more corners, three more
edges and one more region, in the same cell. So balls stay balls, and no edge gets one region on
both sides.

## Main results

* `PatternedComplex.IsSpherical.truncate`, `PatternedComplex.IsBridgeless.truncate`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable {C : PatternedComplex}

/-- Classes with one number of members. -/
theorem card_eq_mul_card_quotient {X : Type*} [Finite X] (s : Setoid X) {k : ℕ}
    (h : ∀ a, Nat.card {x // s a x} = k) : Nat.card X = k * Nat.card (Quotient s) := by
  have := Fintype.ofFinite (Quotient s)
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk s)).symm, Nat.card_sigma,
    Finset.sum_const_nat fun q _ => ?_, Finset.card_univ, ← Nat.card_eq_fintype_card, mul_comm]
  induction q using Quotient.ind with
  | _ a =>
    rw [← h a]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x =>
      ⟨fun e => Setoid.symm' _ (Quotient.exact e),
        fun e => Quotient.sound (Setoid.symm' _ e)⟩)

/-- A corner has three darts. -/
theorem size_eq_three_mul_corners :
    C.size = 3 * Nat.card (Quotient (Perm.SameCycle.setoid C.rot)) := by
  classical
  refine (Nat.card_fin _).symm.trans (card_eq_mul_card_quotient _ fun a => ?_)
  have h₂ : C.rot (C.rot a) ≠ a := fun e => C.rot_ne a <| by
    have := congrArg C.rot e
    rwa [C.rot_rot_rot, eq_comm] at this
  rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype {a, C.rot a, C.rot (C.rot a)}
    fun x => by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact sameCycle_rot_iff.symm,
    Finset.card_insert_of_notMem (by simp [(C.rot_ne a).symm, h₂.symm]),
    Finset.card_pair (C.rot_ne _).symm]

/-- An edge of a cell has two darts. -/
theorem size_eq_two_mul_edges : C.size = 2 * numCircles C.flip C.flip := by
  classical
  refine (Nat.card_fin _).symm.trans (card_eq_mul_card_quotient _ fun a => ?_)
  have hiff : ∀ x, circleSetoid C.flip C.flip a x ↔ x = a ∨ x = C.flip a := fun x => by
    refine ⟨fun h => ?_, ?_⟩
    · induction h with
      | rel p q hpq => rcases hpq with rfl | rfl <;> exact Or.inr rfl
      | refl => exact Or.inl rfl
      | symm p q _ ih =>
        rcases ih with rfl | rfl
        exacts [Or.inl rfl, Or.inr (C.flip_flip _).symm]
      | trans p q r _ _ ih ih' =>
        rcases ih with rfl | rfl <;> rcases ih' with rfl | rfl <;> simp [C.flip_flip]
    · rintro (rfl | rfl)
      exacts [Setoid.refl' _ _, circleSetoid_left _ _ _]
  rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype {a, C.flip a}
    fun x => by simpa using (hiff x).symm, Finset.card_pair (C.flip_ne a).symm]

variable {E : Fin C.size → Bool} (hE : C.IsTruncatable E)

/-- The least dart of a truncated edge. -/
def truncEdge (e : {d // E d = true}) : {d // E d = true ∧ d < C.flip d} :=
  if h : e.1 < C.flip e.1 then ⟨e.1, e.2, h⟩
  else ⟨C.flip e.1, (hE.flip _).trans e.2, by
    rw [C.flip_flip]; exact lt_of_le_of_ne (not_lt.1 h) (C.flip_ne _)⟩

/-- The old region or truncated edge of the region of a dart after truncation. -/
def truncRegion : C.TruncDart E →
    Quotient (Perm.SameCycle.setoid C.next) ⊕ {d // E d = true ∧ d < C.flip d}
  | .old d => .inl ⟦d⟧
  | .side e => .inr (truncEdge hE e)
  | .across e => .inr (truncEdge hE e)
  | .back e => .inl ⟦C.rot (C.rot e.1)⟧

/-- Along a rim the region stays. -/
theorem truncRegion_truncNext (u : C.TruncDart E) :
    truncRegion hE (truncNext hE u) = truncRegion hE u := by
  rcases u with d | e | e | e
  · have h1 : (⟦C.next d⟧ : Quotient (Perm.SameCycle.setoid C.next)) = ⟦d⟧ :=
      Quotient.sound (Perm.SameCycle.symm ⟨1, by simp [next]⟩)
    by_cases h : E (C.rot (C.next d)) = true
    · simp only [truncNext, dif_pos h, truncRegion, C.rot_rot_rot]
      rw [h1]
    · simp only [truncNext, dif_neg h, truncRegion]
      rw [h1]
  · rfl
  · simp only [truncNext, truncRegion, truncEdge]
    refine congrArg Sum.inr ?_
    have hne := C.flip_ne e.1
    by_cases h : e.1 < C.flip e.1
    · rw [dif_pos h, dif_neg (by simpa [C.flip_flip] using h.le)]
      exact Subtype.ext (C.flip_flip _)
    · rw [dif_neg h, dif_pos]
      simpa [C.flip_flip] using lt_of_le_of_ne (not_lt.1 h) hne
  · rfl

/-- The next dart after truncation is in the region. -/
theorem sameRegion_truncNext (u : C.TruncDart E) :
    (truncate hE).SameRegion (truncEquiv E u) (truncEquiv E (truncNext hE u)) :=
  ⟨1, truncate_next hE u⟩

/-- Old darts of one region stay in one. -/
theorem sameRegion_old {d d' : Fin C.size} (h : C.SameRegion d d') :
    (truncate hE).SameRegion (truncEquiv E (.old d)) (truncEquiv E (.old d')) := by
  have step : ∀ x, (truncate hE).SameRegion (truncEquiv E (.old x))
      (truncEquiv E (.old (C.next x))) := fun x => by
    have h₁ := sameRegion_truncNext hE (.old x)
    by_cases h : E (C.rot (C.next x)) = true
    · simp only [truncNext, dif_pos h] at h₁
      refine h₁.trans ?_
      have h₂ := sameRegion_truncNext hE (.back ⟨_, h⟩)
      simp only [truncNext, C.rot_rot_rot] at h₂
      exact h₂
    · simp only [truncNext, dif_neg h] at h₁
      exact h₁
  obtain ⟨k, rfl⟩ := h.exists_iterate
  clear h
  induction k with
  | zero => exact Perm.SameCycle.refl _ _
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (step _)

/-- The regions after truncation are those of `truncRegion`. -/
theorem sameRegion_truncate_iff {u w : C.TruncDart E} :
    (truncate hE).SameRegion (truncEquiv E u) (truncEquiv E w) ↔
      truncRegion hE u = truncRegion hE w := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.exists_iterate
    have hinv : ∀ x : Fin (truncate hE).size,
        truncRegion hE ((truncEquiv E).symm ((truncate hE).next x)) =
          truncRegion hE ((truncEquiv E).symm x) := fun x => by
      obtain ⟨z, rfl⟩ := (truncEquiv E).surjective x
      simp only [truncate_next, symm_apply_apply, truncRegion_truncNext]
    have step : ∀ (k : ℕ) (x : Fin (truncate hE).size),
        truncRegion hE ((truncEquiv E).symm ((truncate hE).next^[k] x)) =
          truncRegion hE ((truncEquiv E).symm x) := fun k => by
      induction k with
      | zero => exact fun _ => rfl
      | succ k ih => exact fun x => (ih _).trans (hinv x)
    have := step k (truncEquiv E u)
    rw [hk] at this
    simpa using this.symm
  · have hstep := sameRegion_truncNext hE
    let rep : Quotient (Perm.SameCycle.setoid C.next) ⊕ {d // E d = true ∧ d < C.flip d} →
        Fin (truncate hE).size :=
      Sum.elim (fun q => truncEquiv E (.old q.out)) fun e => truncEquiv E (.side ⟨e.1, e.2.1⟩)
    suffices key : ∀ z, (truncate hE).SameRegion (truncEquiv E z) (rep (truncRegion hE z)) from
      fun h => (key u).trans (h ▸ (key w).symm)
    have hold : ∀ d, (truncate hE).SameRegion (truncEquiv E (.old d))
        (rep (truncRegion hE (.old d))) := fun d =>
      sameRegion_old hE (Quotient.mk_out (s := Perm.SameCycle.setoid C.next) d).symm
    have hside : ∀ e, (truncate hE).SameRegion (truncEquiv E (.side e))
        (rep (truncRegion hE (.side e))) := fun e => by
      simp only [truncRegion, rep, truncEdge]
      by_cases h : e.1 < C.flip e.1
      · rw [dif_pos h]
        exact Perm.SameCycle.refl _ _
      · rw [dif_neg h]
        exact (hstep (.side e)).trans (hstep (.across e))
    rintro (d | e | e | e)
    · exact hold d
    · exact hside e
    · exact (hstep (.side e)).symm.trans (hside e)
    · refine (hstep (.back e)).trans ?_
      exact hold _

/-- **Truncation leaves no edge with one region on both sides.** -/
theorem IsBridgeless.truncate (h : C.IsBridgeless) :
    (PatternedComplex.truncate hE).IsBridgeless := by
  intro d
  obtain ⟨u, rfl⟩ := (truncEquiv E).surjective d
  rw [truncate_flip, sameRegion_truncate_iff]
  rcases u with d | e | e | e
  · by_cases hd : E d = true
    · simp [truncFlip, hd, truncRegion]
    · simp only [truncFlip, dif_neg hd, truncRegion, Sum.inl.injEq]
      exact fun e => h d (Quotient.exact e)
  all_goals simp [truncFlip, truncRegion]

/-- The regions after truncation: the old ones and one for each truncated edge. -/
theorem card_regions_truncate :
    Nat.card (Quotient (Perm.SameCycle.setoid (truncate hE).next)) =
      Nat.card (Quotient (Perm.SameCycle.setoid C.next)) +
        Nat.card {d // E d = true ∧ d < C.flip d} := by
  rw [← Nat.card_sum]
  refine Nat.card_congr (Equiv.ofBijective (Quotient.lift
    (fun x => truncRegion hE ((truncEquiv E).symm x)) fun a b hab => ?_) ⟨fun p q hpq => ?_,
      fun y => ?_⟩)
  · obtain ⟨u, rfl⟩ := (truncEquiv E).surjective a
    obtain ⟨w, rfl⟩ := (truncEquiv E).surjective b
    simpa using (sameRegion_truncate_iff hE).1 hab
  · induction p, q using Quotient.inductionOn₂ with
    | _ a b =>
      obtain ⟨u, rfl⟩ := (truncEquiv E).surjective a
      obtain ⟨w, rfl⟩ := (truncEquiv E).surjective b
      change truncRegion hE ((truncEquiv E).symm (truncEquiv E u)) =
        truncRegion hE ((truncEquiv E).symm (truncEquiv E w)) at hpq
      simp only [symm_apply_apply] at hpq
      exact Quotient.sound ((sameRegion_truncate_iff hE).2 hpq)
  · rcases y with q | e
    · induction q using Quotient.ind with
      | _ d =>
        refine ⟨⟦truncEquiv E (.old d)⟧, ?_⟩
        show truncRegion hE ((truncEquiv E).symm (truncEquiv E (.old d))) = _
        rw [symm_apply_apply]
        rfl
    · refine ⟨⟦truncEquiv E (.side ⟨e.1, e.2.1⟩)⟧, ?_⟩
      show truncRegion hE ((truncEquiv E).symm (truncEquiv E (.side ⟨e.1, e.2.1⟩))) = _
      rw [symm_apply_apply]
      exact congrArg Sum.inr (dif_pos e.2.2)

/-- The truncated darts are two for each truncated edge. -/
theorem card_truncated (hE : C.IsTruncatable E) :
    (truncList E).length = 2 * Nat.card {d // E d = true ∧ d < C.flip d} := by
  classical
  have h := Nat.card_congr (truncatedEquiv E)
  rw [Nat.card_fin] at h
  rw [h, Nat.card_congr (Equiv.sumCompl fun e : {d // E d = true} => e.1 < C.flip e.1).symm,
    Nat.card_sum, two_mul]
  congr 1
  · exact Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun d => E d = true)
      fun d => d < C.flip d)
  · refine (Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun d => E d = true)
      fun d => ¬ d < C.flip d)).trans
      (Nat.card_congr (Equiv.subtypeEquiv C.flip fun d => ?_))
    have hne := C.flip_ne d
    rw [hE.flip, C.flip_flip, not_lt]
    exact and_congr_right fun _ =>
      ⟨fun h => lt_of_le_of_ne h hne, fun h => h.le⟩

/-- A dart after truncation is in the cell of its origin. -/
theorem cellSetoid_truncOrigin (u : C.TruncDart E) :
    (truncate hE).cellSetoid (truncEquiv E u) (truncEquiv E (.old (truncOrigin u))) := by
  have hflip : ∀ w, (truncate hE).cellSetoid (truncEquiv E w) (truncEquiv E (truncFlip w)) :=
    fun w => by
      rw [← truncate_flip hE w]
      exact circleSetoid_right _ _ _
  have hs : ∀ e, (truncate hE).cellSetoid (truncEquiv E (.side e)) (truncEquiv E (.old e.1)) :=
    fun e => hflip _
  have ha : ∀ e, (truncate hE).cellSetoid (truncEquiv E (.side e)) (truncEquiv E (.across e)) :=
    fun e => cellSetoid_of_sameRegion ((sameRegion_truncate_iff hE
      (u := .side e) (w := .across e)).2 rfl)
  rcases u with d | e | e | e
  · exact Setoid.refl' _ _
  · exact hs e
  · exact Setoid.trans' _ (Setoid.symm' _ (ha e)) (hs e)
  · exact Setoid.trans' _ (hflip (.back e)) (Setoid.trans' _ (Setoid.symm' _ (ha e)) (hs e))

/-- The old darts at a tail stay in one cell. -/
theorem cellSetoid_old_rot (d : Fin C.size) :
    (truncate hE).cellSetoid (truncEquiv E (.old d)) (truncEquiv E (.old (C.rot d))) := by
  have h1 := circleSetoid_left (truncate hE).rot (truncate hE).flip (truncEquiv E (.old d))
  rw [truncate_rot] at h1
  by_cases hd : E d = true
  · refine Setoid.trans' _ (Setoid.symm' _ (cellSetoid_truncOrigin hE (.back ⟨d, hd⟩))) ?_
    have h2 := circleSetoid_left (truncate hE).rot (truncate hE).flip
      (truncEquiv E (.old (C.rot d)))
    rw [truncate_rot, truncNext_truncFlip_old hE (hE.rot_false hd),
      dif_pos (show E (C.rot (C.rot (C.rot d))) = true by rw [C.rot_rot_rot]; exact hd)] at h2
    simp only [C.rot_rot_rot] at h2
    exact Setoid.symm' _ h2
  · rw [truncNext_truncFlip_old hE hd] at h1
    by_cases h₂ : E (C.rot (C.rot d)) = true
    · rw [dif_pos h₂] at h1
      have h3 : (truncate hE).cellSetoid (truncEquiv E (.old (C.rot d)))
          (truncEquiv E (.old (C.rot (C.rot d)))) := by
        have h := circleSetoid_left (truncate hE).rot (truncate hE).flip
          (truncEquiv E (.old (C.rot d)))
        by_cases h₁ : E (C.rot d) = true
        · exact absurd h₂ (hE.rot_false h₁)
        · rw [truncate_rot, truncNext_truncFlip_old hE h₁,
            dif_neg (show ¬ E (C.rot (C.rot (C.rot d))) = true by rwa [C.rot_rot_rot])] at h
          exact h
      exact Setoid.trans' _ (Setoid.trans' _ h1 (cellSetoid_truncOrigin hE (.back ⟨_, h₂⟩)))
        (Setoid.symm' _ h3)
    · rwa [dif_neg h₂] at h1

/-- Old darts of one cell stay in one. -/
theorem cellSetoid_old {a b : Fin C.size} (h : C.cellSetoid a b) :
    (truncate hE).cellSetoid (truncEquiv E (.old a)) (truncEquiv E (.old b)) := by
  refine circleSetoid_le (r := (truncate hE).cellSetoid.comap fun d => truncEquiv E (.old d))
    (cellSetoid_old_rot hE) (fun x => ?_) h
  show (truncate hE).cellSetoid (truncEquiv E (.old x)) (truncEquiv E (.old (C.flip x)))
  have hflip := circleSetoid_right (truncate hE).rot (truncate hE).flip (truncEquiv E (.old x))
  rw [truncate_flip] at hflip
  by_cases hx : E x = true
  · exact Setoid.trans' _ (Setoid.symm' _ (cellSetoid_truncOrigin hE (.across ⟨x, hx⟩)))
      (Setoid.trans' _ (cellSetoid_of_sameRegion (sameRegion_truncNext hE (.across ⟨x, hx⟩)))
        (cellSetoid_truncOrigin hE (.side ⟨C.flip x, (hE.flip x).trans hx⟩)))
  · simp only [truncFlip, dif_neg hx] at hflip
    exact hflip

/-- Darts of one cell after truncation have origins in one cell. -/
theorem cellSetoid_origins {u w : C.TruncDart E}
    (h : (truncate hE).cellSetoid (truncEquiv E u) (truncEquiv E w)) :
    C.cellSetoid (truncOrigin u) (truncOrigin w) := by
  let g : Fin (truncate hE).size → Fin C.size := fun x => truncOrigin ((truncEquiv E).symm x)
  have hn : ∀ u, C.cellSetoid (truncOrigin u) (truncOrigin (truncNext hE u)) := by
    have hn' : ∀ d, C.cellSetoid d (C.next d) := fun d =>
      Setoid.trans' _ (circleSetoid_right C.rot C.flip d) (circleSetoid_left C.rot C.flip _)
    rintro (d | e | e | e)
    · by_cases h : E (C.rot (C.next d)) = true
      · simp only [truncNext, dif_pos h, truncOrigin]
        exact Setoid.trans' _ (hn' d) (circleSetoid_left C.rot C.flip _)
      · simp only [truncNext, dif_neg h, truncOrigin]
        exact hn' d
    · exact Setoid.refl' _ _
    · exact circleSetoid_right C.rot C.flip _
    · exact Setoid.trans' _ (circleSetoid_left C.rot C.flip _) (circleSetoid_left C.rot C.flip _)
  have hf : ∀ u, C.cellSetoid (truncOrigin u) (truncOrigin (truncFlip (E := E) u)) := by
    rintro (d | e | e | e)
    · by_cases h : E d = true
      · simp only [truncFlip, dif_pos h, truncOrigin]
        exact Setoid.refl' _ _
      · simp only [truncFlip, dif_neg h, truncOrigin]
        exact circleSetoid_right C.rot C.flip d
    all_goals exact Setoid.refl' _ _
  suffices C.cellSetoid (g (truncEquiv E u)) (g (truncEquiv E w)) by simpa [g] using this
  refine circleSetoid_le (r := C.cellSetoid.comap g) (fun x => ?_) (fun x => ?_) h <;>
    obtain ⟨v, rfl⟩ := (truncEquiv E).surjective x
  · rw [truncate_rot]
    show C.cellSetoid (truncOrigin ((truncEquiv E).symm (truncEquiv E v)))
      (truncOrigin ((truncEquiv E).symm (truncEquiv E (truncNext hE (truncFlip v)))))
    rw [symm_apply_apply, symm_apply_apply]
    exact Setoid.trans' _ (hf v) (hn _)
  · rw [truncate_flip]
    show C.cellSetoid (truncOrigin ((truncEquiv E).symm (truncEquiv E v)))
      (truncOrigin ((truncEquiv E).symm (truncEquiv E (truncFlip v))))
    rw [symm_apply_apply, symm_apply_apply]
    exact hf v

/-- Every old dart keeps its cell. -/
theorem numCircles_truncate :
    numCircles (truncate hE).rot (truncate hE).flip = numCircles C.rot C.flip := by
  let g : Fin (truncate hE).size → Fin C.size := fun x => truncOrigin ((truncEquiv E).symm x)
  let s := circleSetoid (truncate hE).rot (truncate hE).flip
  have hg : ∀ x y, s x y → C.cellSetoid (g x) (g y) := fun x y h => by
    obtain ⟨u, rfl⟩ := (truncEquiv E).surjective x
    obtain ⟨w, rfl⟩ := (truncEquiv E).surjective y
    simpa [g] using cellSetoid_origins hE h
  refine Nat.card_congr (Equiv.ofBijective (Quotient.map' g hg) ⟨fun p q hpq => ?_, fun q => ?_⟩)
  · induction p, q using Quotient.inductionOn₂ with
    | _ a b =>
      obtain ⟨u, rfl⟩ := (truncEquiv E).surjective a
      obtain ⟨w, rfl⟩ := (truncEquiv E).surjective b
      have := cellSetoid_old hE (Quotient.exact (s := C.cellSetoid) hpq)
      simp only [g, symm_apply_apply] at this
      exact Quotient.sound (Setoid.trans' _ (cellSetoid_truncOrigin hE u) (Setoid.trans' _ this
        (Setoid.symm' _ (cellSetoid_truncOrigin hE w))))
  · induction q using Quotient.ind with
    | _ d =>
      refine ⟨Quotient.mk'' (truncEquiv E (.old d)), ?_⟩
      show (Quotient.mk C.cellSetoid
        (truncOrigin ((truncEquiv E).symm (truncEquiv E (.old d))))) = _
      rw [symm_apply_apply]
      rfl

/-- **Truncation keeps the cells balls.** -/
theorem IsSpherical.truncate (h : C.IsSpherical) : (PatternedComplex.truncate hE).IsSpherical := by
  have h₁ := size_eq_three_mul_corners (C := C)
  have h₂ := size_eq_two_mul_edges (C := C)
  have h₃ := size_eq_three_mul_corners (C := PatternedComplex.truncate hE)
  have h₄ := size_eq_two_mul_edges (C := PatternedComplex.truncate hE)
  have h₅ := card_truncated hE
  have h₆ : (PatternedComplex.truncate hE).size = C.size + (truncList E).length * 3 := rfl
  unfold IsSpherical at h ⊢
  rw [card_regions_truncate hE, numCircles_truncate hE]
  omega

end NormalSurfaces.Knottedness.PatternedComplex
