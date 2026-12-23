/-
A straight disc of a truncated stage is a disc of the stage.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.LinkedClasses
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.TruncateChains
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.TruncatePattern

/-!
# Straight discs before the truncation

Each point on a long side of a new lake is cut off from an old chain of points: the points of
the surface and its sides grow by as many, and the polygons stay. So the surface before the
truncation has the same Euler characteristic, and it is connected and crosses the marks as often.

## Main definitions

* `PatternedComplex.Pattern.IsStraight.untruncPoint`: the old point of a point.

## Main results

* `PatternedComplex.IsOpenedStage.isDisc_untruncate`,
  `PatternedComplex.Pattern.IsStraight.crossings_untruncate`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles

variable {C : PatternedComplex} {E : Fin C.size → Bool}

/-- A sum over the darts after truncation, old and new ones apart. -/
theorem sum_truncDart (f : Fin (truncSize E) → ℕ) :
    ∑ x, f x = ∑ d, f (truncEquiv E (.old d)) + ∑ e : {d // E d = true},
      (f (truncEquiv E (.side e)) + f (truncEquiv E (.across e)) +
        f (truncEquiv E (.back e))) := by
  rw [← ((truncSumEquiv E).symm.trans (truncEquiv E)).sum_comp, Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three]
  rfl

namespace Pattern

/-- The points that the gluing fixes are those off the glued regions. -/
theorem card_gluePoint_fixed (P : C.Pattern) :
    Nat.card {p // P.gluePoint p = p} = ∑ d with C.kind d ≠ .glued, P.count d := by
  classical
  have hiff : ∀ p : Point P.count, P.gluePoint p = p ↔ C.kind p.1 ≠ .glued := fun p =>
    ⟨fun hp hk => (C.glue_ne_iff p.1).2 hk (by rw [← fst_gluePoint, hp]),
      fun hk => P.gluePoint_eq_self hk⟩
  rw [Nat.card_congr ((Equiv.subtypeEquivRight hiff).trans
      (Equiv.subtypeSigmaEquiv (fun d => Fin (P.count d)) fun d => C.kind d ≠ .glued)),
    Nat.card_sigma,
    Finset.sum_subtype (F := inferInstance) (p := fun d => C.kind d ≠ .glued) _ (by simp)]
  simp

variable {hE : C.IsTruncatable E} {P : (C.truncateSeamed hE).Pattern}

namespace IsStraight

variable (hs : P.IsStraight hE)
include hs

/-- The old point that a point is or faces across a long side. -/
noncomputable def untruncPoint (y : Point P.count) : Point hs.untruncate.count :=
  (hs.exists_truncPoint y).choose

/-- An old point is its own old point. -/
theorem untruncPoint_truncPoint (p : Point hs.untruncate.count) :
    hs.untruncPoint (P.truncPoint p) = p := by
  rcases (hs.exists_truncPoint (P.truncPoint p)).choose_spec with h | ⟨hE', h⟩
  · exact (P.truncPoint_injective h).symm
  · exact absurd h (truncPoint_ne_flipPoint hE')

/-- A point on a long side has the old point that it faces. -/
theorem untruncPoint_flipPoint {p : Point hs.untruncate.count} (hp : E p.1 = true) :
    hs.untruncPoint (P.flipPoint (P.truncPoint p)) = p := by
  rcases (hs.exists_truncPoint (P.flipPoint (P.truncPoint p))).choose_spec with h | ⟨-, h⟩
  · exact absurd h.symm (truncPoint_ne_flipPoint hp)
  · exact (P.truncPoint_injective (P.flipPoint.injective h)).symm

/-- A point and its old point are on one circle of the flip and any other permutation. -/
theorem circleSetoid_untruncPoint (g : Perm (Point P.count)) (y : Point P.count) :
    circleSetoid g P.flipPoint y (P.truncPoint (hs.untruncPoint y)) := by
  obtain ⟨p, rfl | ⟨hp, rfl⟩⟩ := hs.exists_truncPoint y
  · rw [untruncPoint_truncPoint]
  · rw [hs.untruncPoint_flipPoint hp]
    exact Setoid.symm' _ (circleSetoid_right _ _ _)

/-- Arcs become arcs or the flip. -/
theorem untruncPoint_arc (y : Point P.count) :
    hs.untruncPoint (P.arc y) = hs.untruncate.arc (hs.untruncPoint y) ∨
      hs.untruncPoint (P.arc y) = hs.untruncate.flipPoint (hs.untruncPoint y) := by
  obtain ⟨p, rfl | ⟨hp, rfl⟩⟩ := hs.exists_truncPoint y
  · exact Or.inl (by rw [← hs.truncPoint_arc, untruncPoint_truncPoint, untruncPoint_truncPoint])
  · refine Or.inr ?_
    rw [hs.arc_flipPoint_truncPoint hp,
      hs.untruncPoint_flipPoint (by rw [fst_flipPoint]; exact (hE.flip _).trans hp),
      hs.untruncPoint_flipPoint hp]

/-- Flips become flips or stand. -/
theorem untruncPoint_flip (y : Point P.count) :
    hs.untruncPoint (P.flipPoint y) = hs.untruncate.flipPoint (hs.untruncPoint y) ∨
      hs.untruncPoint (P.flipPoint y) = hs.untruncPoint y := by
  obtain ⟨p, rfl | ⟨hp, rfl⟩⟩ := hs.exists_truncPoint y
  · by_cases hp : E p.1 = true
    · exact Or.inr (by rw [hs.untruncPoint_flipPoint hp, untruncPoint_truncPoint])
    · exact Or.inl (by
        rw [← hs.truncPoint_flipPoint hp, untruncPoint_truncPoint, untruncPoint_truncPoint])
  · exact Or.inr (by
      rw [flipPoint_flipPoint, untruncPoint_truncPoint, hs.untruncPoint_flipPoint hp])

omit hs in
/-- A point on a long side is fixed by the gluing. -/
theorem gluePoint_flipPoint_truncPoint {p : Point P.untruncCount} (hp : E p.1 = true) :
    P.gluePoint (P.flipPoint (P.truncPoint p)) = P.flipPoint (P.truncPoint p) := by
  refine P.gluePoint_eq_self ?_
  rw [fst_flipPoint_truncPoint hp, show (C.truncateSeamed hE).kind (truncEquiv E (.side ⟨_, hp⟩)) =
    truncKind (.side ⟨_, hp⟩) from truncate_kind hE _]
  simp [truncKind]

/-- Glued points become glued points or stand. -/
theorem untruncPoint_glue (y : Point P.count) :
    hs.untruncPoint (P.gluePoint y) = hs.untruncate.gluePoint (hs.untruncPoint y) ∨
      hs.untruncPoint (P.gluePoint y) = hs.untruncPoint y := by
  obtain ⟨p, rfl | ⟨hp, rfl⟩⟩ := hs.exists_truncPoint y
  · exact Or.inl (by
      rw [← hs.truncPoint_gluePoint, untruncPoint_truncPoint, untruncPoint_truncPoint])
  · exact Or.inr (by rw [gluePoint_flipPoint_truncPoint hp])

/-- **The surface before the truncation is connected** when the surface is. -/
theorem isConnected_untruncate (h : P.IsConnected) : hs.untruncate.IsConnected := by
  intro a b
  have step : ∀ {x z}, (z = x ∨ z = hs.untruncate.arc x ∨ z = hs.untruncate.flipPoint x ∨
      z = hs.untruncate.gluePoint x) → Relation.EqvGen (fun x y => y = hs.untruncate.arc x ∨
      y = hs.untruncate.flipPoint x ∨ y = hs.untruncate.gluePoint x) x z := fun {x z} h => by
    rcases h with rfl | h
    · exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.rel _ _ h
  have := (Setoid.eqvGen_le (s := (Relation.EqvGen.setoid fun x y : Point hs.untruncate.count =>
      y = hs.untruncate.arc x ∨ y = hs.untruncate.flipPoint x ∨
        y = hs.untruncate.gluePoint x).comap hs.untruncPoint) (fun x z hxz => by
    show Relation.EqvGen _ (hs.untruncPoint x) (hs.untruncPoint z)
    rcases hxz with rfl | rfl | rfl
    · rcases hs.untruncPoint_arc x with e | e <;> rw [e] <;> exact step (by simp)
    · rcases hs.untruncPoint_flip x with e | e <;> rw [e] <;> exact step (by simp)
    · rcases hs.untruncPoint_glue x with e | e <;> rw [e] <;> exact step (by simp))
    (h (P.truncPoint a) (P.truncPoint b)) :)
  change Relation.EqvGen _ (hs.untruncPoint (P.truncPoint a))
    (hs.untruncPoint (P.truncPoint b)) at this
  rwa [untruncPoint_truncPoint, untruncPoint_truncPoint] at this

/-- **The polygons stay.** -/
theorem numCircles_arc_flipPoint_untruncate :
    numCircles P.arc P.flipPoint =
      numCircles hs.untruncate.arc hs.untruncate.flipPoint := by
  set R := hs.untruncate
  have hfwd : circleSetoid P.arc P.flipPoint ≤
      (circleSetoid R.arc R.flipPoint).comap hs.untruncPoint := by
    refine circleSetoid_le (fun y => ?_) fun y => ?_
    · show circleSetoid R.arc R.flipPoint _ (hs.untruncPoint (P.arc y))
      rcases hs.untruncPoint_arc y with e | e <;> rw [e]
      exacts [circleSetoid_left _ _ _, circleSetoid_right _ _ _]
    · show circleSetoid R.arc R.flipPoint _ (hs.untruncPoint (P.flipPoint y))
      rcases hs.untruncPoint_flip y with e | e <;> rw [e]
      exact circleSetoid_right _ _ _
  have hback : circleSetoid R.arc R.flipPoint ≤
      (circleSetoid P.arc P.flipPoint).comap P.truncPoint := by
    refine circleSetoid_le (fun p => ?_) fun p => ?_
    · show circleSetoid P.arc P.flipPoint _ (P.truncPoint (R.arc p))
      rw [hs.truncPoint_arc]
      exact circleSetoid_left _ _ _
    · show circleSetoid P.arc P.flipPoint _ (P.truncPoint (R.flipPoint p))
      by_cases hp : E p.1 = true
      · refine Setoid.trans' _ (circleSetoid_right _ _ _) (Setoid.trans' _
          (circleSetoid_left _ _ _) ?_)
        rw [hs.arc_flipPoint_truncPoint hp]
        exact Setoid.symm' _ (circleSetoid_right _ _ _)
      · rw [hs.truncPoint_flipPoint hp]
        exact circleSetoid_right _ _ _
  refine Nat.card_eq_of_bijective (Quotient.map hs.untruncPoint fun y z h => hfwd h) ⟨?_, ?_⟩
  · intro u v
    induction u using Quotient.inductionOn with | _ y => ?_
    induction v using Quotient.inductionOn with | _ z => ?_
    exact fun e => Quotient.sound (Setoid.trans' _ (hs.circleSetoid_untruncPoint _ y)
      (Setoid.trans' _ (hback (Quotient.exact e :))
        (Setoid.symm' _ (hs.circleSetoid_untruncPoint _ z))))
  · intro u
    induction u using Quotient.inductionOn with | _ p => ?_
    exact ⟨⟦P.truncPoint p⟧, congrArg (Quotient.mk _) (hs.untruncPoint_truncPoint p)⟩

/-- The points of all darts are those of the old ones and those of the long sides. -/
theorem sum_count_eq :
    ∑ x, P.count x = ∑ d, hs.untruncate.count d + ∑ e, P.count (truncEquiv E (.side e)) := by
  refine (sum_truncDart P.count).trans (congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun e _ => ?_))
  rw [hs.count_across, hs.count_back, add_zero, add_zero]

/-- The points off the glued regions are those of the old darts there and of the long sides. -/
theorem sum_count_free_eq :
    ∑ x with (C.truncateSeamed hE).kind x ≠ .glued, P.count x =
      ∑ d with C.kind d ≠ .glued, hs.untruncate.count d +
        ∑ e, P.count (truncEquiv E (.side e)) := by
  have hk : ∀ u, (C.truncateSeamed hE).kind (truncEquiv E u) = truncKind u :=
    fun u => truncate_kind hE u
  simp only [Finset.sum_filter]
  refine (sum_truncDart _).trans (congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun d _ => ?_) (Finset.sum_congr rfl fun e _ => ?_))
  · simp only [hk, truncKind]
    rfl
  · simp only [hk, truncKind, hs.count_across, hs.count_back]
    simp

/-- **The surface crosses the marks as often.** -/
theorem crossings_untruncate : hs.untruncate.crossings = P.crossings := by
  have hk : ∀ u, (C.truncateSeamed hE).kind (truncEquiv E u) = truncKind u :=
    fun u => truncate_kind hE u
  have hm : ∀ u, (C.truncateSeamed hE).mark (truncEquiv E u) = truncSeamMark u :=
    fun u => truncateSeamed_mark hE u
  simp only [crossings, Finset.sum_filter]
  refine congrArg (· / 2) (Eq.trans ?_ (sum_truncDart _).symm)
  rw [Finset.sum_eq_zero (s := (Finset.univ : Finset {d // E d = true})) fun e _ => ?_, add_zero]
  · refine Finset.sum_congr rfl fun d _ => ?_
    simp only [hk, hm, truncKind, truncSeamMark]
    rfl
  · simp [hk, hm, truncKind, truncSeamMark, hs.count_across, hs.count_back]

end IsStraight

end Pattern

namespace IsOpenedStage

variable (hC : C.IsOpenedStage) {hE : C.IsTruncatable C.openBridge}
  {P : (C.truncateSeamed hE).Pattern} (hs : P.IsStraight hE)
include hC hs

/-- The chain of an old point of an opened bridge ends at a lake. -/
theorem exists_end_of_openBridge {p : Point hs.untruncate.count}
    (hp : C.openBridge p.1 = true) :
    ∃ q, circleSetoid hs.untruncate.flipPoint hs.untruncate.gluePoint p q ∧
      C.kind q.1 = .lake := by
  obtain ⟨x, hx, hk⟩ := hC.exists_lake_of_openBridge hE hp
  obtain ⟨q, hq, hpq⟩ := hs.untruncate.exists_point_of_edge hx p rfl
  exact ⟨q, hpq, hq ▸ hk⟩

/-- **The chains without ends stay.** -/
theorem card_endless_untruncate :
    Nat.card (Quotient ((circleSetoid P.flipPoint P.gluePoint).comap (Subtype.val :
      {y // ¬ ∃ z, circleSetoid P.flipPoint P.gluePoint y z ∧ P.gluePoint z = z} → _))) =
    Nat.card (Quotient ((circleSetoid hs.untruncate.flipPoint hs.untruncate.gluePoint).comap
      (Subtype.val : {p // ¬ ∃ q, circleSetoid hs.untruncate.flipPoint hs.untruncate.gluePoint p q ∧
        hs.untruncate.gluePoint q = q} → _))) := by
  classical
  set R := hs.untruncate
  let endP : Point P.count → Prop := fun y =>
    ∃ z, circleSetoid P.flipPoint P.gluePoint y z ∧ P.gluePoint z = z
  let endR : Point R.count → Prop := fun p =>
    ∃ q, circleSetoid R.flipPoint R.gluePoint p q ∧ R.gluePoint q = q
  let sP := circleSetoid P.flipPoint P.gluePoint
  have hside : ∀ p : Point R.count, C.openBridge p.1 = true → endP (P.truncPoint p) := fun p hp =>
    ⟨_, circleSetoid_left _ _ _, Pattern.IsStraight.gluePoint_flipPoint_truncPoint hp⟩
  let F : Point R.count → Option (Quotient sP) := fun p =>
    if endP (P.truncPoint p) then none else some ⟦P.truncPoint p⟧
  have hF : circleSetoid R.flipPoint R.gluePoint ≤ Setoid.ker F := by
    have same : ∀ p q, sP (P.truncPoint p) (P.truncPoint q) → F p = F q := fun p q h => by
      have hiff : endP (P.truncPoint p) ↔ endP (P.truncPoint q) :=
        ⟨fun ⟨z, hz, hz'⟩ => ⟨z, Setoid.trans' _ (Setoid.symm' _ h) hz, hz'⟩,
          fun ⟨z, hz, hz'⟩ => ⟨z, Setoid.trans' _ h hz, hz'⟩⟩
      by_cases hp : endP (P.truncPoint p)
      · simp only [F, if_pos hp, if_pos (hiff.1 hp)]
      · simp only [F, if_neg hp, if_neg fun hq => hp (hiff.2 hq)]
        exact congrArg some (Quotient.sound h)
    refine circleSetoid_le (fun p => ?_) fun p => ?_
    · show F p = F (R.flipPoint p)
      by_cases hp : C.openBridge p.1 = true
      · have hp' : C.openBridge (R.flipPoint p).1 = true := by
          rw [Pattern.fst_flipPoint]; exact (hE.flip _).trans hp
        simp only [F, if_pos (hside p hp), if_pos (hside _ hp')]
      · refine same _ _ ?_
        rw [hs.truncPoint_flipPoint hp]
        exact circleSetoid_left _ _ _
    · show F p = F (R.gluePoint p)
      refine same _ _ ?_
      rw [hs.truncPoint_gluePoint]
      exact circleSetoid_right _ _ _
  have hπ : sP ≤ (circleSetoid R.flipPoint R.gluePoint).comap hs.untruncPoint := by
    refine circleSetoid_le (fun y => ?_) fun y => ?_
    · show circleSetoid R.flipPoint R.gluePoint _ (hs.untruncPoint (P.flipPoint y))
      rcases hs.untruncPoint_flip y with e | e <;> rw [e]
      exact circleSetoid_left _ _ _
    · show circleSetoid R.flipPoint R.gluePoint _ (hs.untruncPoint (P.gluePoint y))
      rcases hs.untruncPoint_glue y with e | e <;> rw [e]
      exact circleSetoid_right _ _ _
  have hglue : ∀ q : Point R.count, P.gluePoint (P.truncPoint q) = P.truncPoint q ↔
      R.gluePoint q = q := fun q => by
    rw [← hs.truncPoint_gluePoint, P.truncPoint_injective.eq_iff]
  -- a chain without end before the truncation stays one, and no other one is without end
  have h₁ : ∀ p, ¬ endR p → ¬ endP (P.truncPoint p) := by
    rintro p hp ⟨z, hz, hz'⟩
    have h := hπ hz
    change circleSetoid R.flipPoint R.gluePoint (hs.untruncPoint (P.truncPoint p))
      (hs.untruncPoint z) at h
    rw [hs.untruncPoint_truncPoint] at h
    obtain ⟨q, rfl | ⟨hq, rfl⟩⟩ := hs.exists_truncPoint z
    · rw [hs.untruncPoint_truncPoint] at h
      exact hp ⟨q, h, (hglue q).1 hz'⟩
    · rw [hs.untruncPoint_flipPoint hq] at h
      obtain ⟨x, hx, hk⟩ := hC.exists_end_of_openBridge hs hq
      exact hp ⟨x, Setoid.trans' _ h hx, R.gluePoint_eq_self (by rw [hk]; decide)⟩
  have h₂ : ∀ p, ¬ endP (P.truncPoint p) → ¬ endR p := by
    rintro p hp ⟨q, hq, hq'⟩
    have h : F p = F q := hF hq
    have hq'' : endP (P.truncPoint q) := ⟨_, Setoid.refl' _ _, (hglue q).2 hq'⟩
    simp only [F, if_pos hq'', if_neg hp] at h
    exact Option.some_ne_none _ h
  let e : {p // ¬ endR p} → {y // ¬ endP y} := fun p => ⟨P.truncPoint p.1, h₁ p.1 p.2⟩
  have hb : Bijective e := by
    refine ⟨fun p q h => Subtype.ext (P.truncPoint_injective (congrArg Subtype.val h)), fun y => ?_⟩
    obtain ⟨y, hy⟩ := y
    obtain ⟨p, rfl | ⟨hp, rfl⟩⟩ := hs.exists_truncPoint y
    · exact ⟨⟨p, h₂ p hy⟩, rfl⟩
    · exact absurd ⟨_, Setoid.refl' _ _, Pattern.IsStraight.gluePoint_flipPoint_truncPoint hp⟩ hy
  refine (Nat.card_congr (Quotient.congr (Equiv.ofBijective e hb) fun p q => ⟨fun h => ?_,
    fun h => ?_⟩)).symm
  · have h' : F p.1 = F q.1 := hF h
    simp only [F, if_neg (h₁ _ p.2), if_neg (h₁ _ q.2), Option.some.injEq] at h'
    exact (Quotient.exact h' :)
  · have := hπ h
    change circleSetoid R.flipPoint R.gluePoint (hs.untruncPoint (P.truncPoint p.1))
      (hs.untruncPoint (P.truncPoint q.1)) at this
    rwa [hs.untruncPoint_truncPoint, hs.untruncPoint_truncPoint] at this

/-- **The Euler characteristic stays.** -/
theorem eulerChar_untruncate : hs.untruncate.eulerChar = P.eulerChar := by
  have h₁ := two_mul_numCircles_of_ends P.flipPoint_flipPoint P.flipPoint_ne P.gluePoint_gluePoint
  have h₂ := two_mul_numCircles_of_ends hs.untruncate.flipPoint_flipPoint
    hs.untruncate.flipPoint_ne hs.untruncate.gluePoint_gluePoint
  rw [hC.card_endless_untruncate hs] at h₁
  rw [P.card_gluePoint_fixed, hs.sum_count_free_eq] at h₁
  rw [hs.untruncate.card_gluePoint_fixed] at h₂
  have h₃ := P.four_mul_numCircles_arc_gluePoint
  rw [hs.sum_count_eq, hs.sum_count_free_eq] at h₃
  have h₄ := hs.untruncate.four_mul_numCircles_arc_gluePoint
  unfold Pattern.eulerChar
  rw [hs.numCircles_arc_flipPoint_untruncate]
  omega

/-- **A straight disc is a disc before the truncation.** -/
theorem isDisc_untruncate (hP : P.IsDisc) : hs.untruncate.IsDisc := by
  refine ⟨hs.isConnected_untruncate hP.1, (hC.eulerChar_untruncate hs).trans hP.2.1, ?_⟩
  obtain ⟨y, hy⟩ := hP.2.2
  obtain ⟨p, rfl | ⟨hp, rfl⟩⟩ := hs.exists_truncPoint y
  · exact ⟨p, (truncate_kind hE (.old p.1)).symm.trans hy⟩
  · obtain ⟨q, -, hk⟩ := hC.exists_end_of_openBridge hs hp
    exact ⟨q, hk⟩

end IsOpenedStage

end NormalSurfaces.Knottedness.PatternedComplex
