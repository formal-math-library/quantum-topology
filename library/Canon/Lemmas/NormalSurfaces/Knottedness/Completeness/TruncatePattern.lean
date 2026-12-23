/-
A straight pattern of a truncated complex as one of the complex before.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.LinkedClasses
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.TruncateStraight
import Canon.Lemmas.NormalSurfaces.Knottedness.TruncateCells

/-!
# Straight patterns before the truncation

In a new lake a straight pattern joins the points of one long side to those of the other in the
reversed order, as the flip of the complex before the truncation does. So the points on the old
darts with their arcs make a pattern of that complex.

## Main definitions

* `PatternedComplex.Pattern.truncPoint`, `truncPlace`: old points and places after truncation.
* `PatternedComplex.Pattern.IsStraight.untruncate`: the pattern before the truncation.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function

variable {C : PatternedComplex} {E : Fin C.size → Bool}

namespace Pattern

variable {hE : C.IsTruncatable E} (P : (C.truncateSeamed hE).Pattern)

/-- The numbers of points on the old darts. -/
def untruncCount (d : Fin C.size) : ℕ :=
  P.count (truncEquiv E (.old d))

/-- A point of an old dart after truncation. -/
def truncPoint (p : Point P.untruncCount) : Point P.count :=
  ⟨truncEquiv E (.old p.1), p.2⟩

/-- A place of an old dart after truncation. -/
def truncPlace (z : Place P.untruncCount) : Place P.count :=
  ⟨truncEquiv E (.old z.1), z.2⟩

/-- Different old points stay different. -/
theorem truncPoint_injective : Injective P.truncPoint := fun _ _ e =>
  Point.ext_val (TruncDart.old.inj ((truncEquiv E).injective (congrArg Sigma.fst e)))
    (congrArg (fun x : Point P.count => x.2.1) e)

/-- Different old places stay different. -/
theorem truncPlace_injective : Injective P.truncPlace := fun _ _ e =>
  Place.ext_val (TruncDart.old.inj ((truncEquiv E).injective (congrArg Sigma.fst e)))
    (congrArg (fun x : Place P.count => x.2.1) e)

/-- The place of an old point is old. -/
theorem place_truncPoint (p : Point P.untruncCount) :
    (P.truncPoint p).place = P.truncPlace p.place :=
  rfl

/-- The cyclic order of old places is kept. -/
theorem between_truncPlace_iff (hback : ∀ e, P.count (truncEquiv E (.back e)) = 0)
    (x y w : Place P.untruncCount) :
    Between (P.truncPlace x) (P.truncPlace y) (P.truncPlace w) ↔ Between x y w := by
  refine between_map_iff P.truncPlace_injective (fun z => ?_) x y w
  by_cases hz : z.2.1 < P.untruncCount z.1
  · refine Or.inl ?_
    rw [succPlace, dif_pos (show (P.truncPlace z).2.1 < P.count (P.truncPlace z).1 from hz),
      succPlace, dif_pos hz]
    rfl
  have hz' : succPlace P.untruncCount z = ⟨C.next z.1, 0⟩ := dif_neg hz
  rw [succPlace, dif_neg (show ¬ (P.truncPlace z).2.1 < P.count (P.truncPlace z).1 from hz), hz']
  have hn : (C.truncateSeamed hE).next (P.truncPlace z).1 =
      truncEquiv E (truncNext hE (.old z.1)) := truncate_next hE (.old z.1)
  by_cases h : E (C.rot (C.next z.1)) = true
  · simp only [truncNext, dif_pos h] at hn
    refine Or.inr ⟨fun ⟨u, hu⟩ => ?_, ?_⟩
    · have := (congrArg Sigma.fst hu).trans hn
      exact absurd ((truncEquiv E).injective this) (by simp)
    · rw [succPlace, dif_neg (Nat.not_lt.2 (le_of_eq_of_le
        (show P.count ((C.truncateSeamed hE).next (P.truncPlace z).1) = 0 by rw [hn, hback])
          (Nat.zero_le _)))]
      refine Place.ext_val ?_ rfl
      show (C.truncateSeamed hE).next ((C.truncateSeamed hE).next (P.truncPlace z).1) = _
      rw [hn, show (C.truncateSeamed hE).next (truncEquiv E (.back ⟨_, h⟩)) =
        truncEquiv E (truncNext hE (.back ⟨_, h⟩)) from truncate_next hE _]
      simp only [truncNext, C.rot_rot_rot]
      rfl
  · simp only [truncNext, dif_neg h] at hn
    exact Or.inl (Place.ext_val hn rfl)

variable {P}

namespace IsStraight

/-- In a new lake the arcs run from one long side to the other backwards. -/
theorem arc_side_eq (hs : P.IsStraight hE) (e : {d // E d = true}) :
    P.count (truncEquiv E (.side e)) =
        P.count (truncEquiv E (.side ⟨C.flip e.1, (hE.flip e.1).trans e.2⟩)) ∧
      ∀ p : Point P.count, p.1 = truncEquiv E (.side e) →
        (P.arc p).2.1 = P.count (truncEquiv E (.side e)) - 1 - p.2.1 := by
  classical
  set d₀ : Fin (C.truncateSeamed hE).size := truncEquiv E (.side e)
  set d₁ : Fin (C.truncateSeamed hE).size :=
    truncEquiv E (.side ⟨C.flip e.1, (hE.flip e.1).trans e.2⟩)
  set n := P.count d₀
  have h₁ : ∀ p : Point P.count, p.1 = d₀ → (P.arc p).1 = d₁ := fun p hp => hs.arc_side e p hp
  have h₀ : ∀ p : Point P.count, p.1 = d₁ → (P.arc p).1 = d₀ := fun p hp => by
    have := hs.arc_side ⟨C.flip e.1, (hE.flip e.1).trans e.2⟩ p hp
    simpa only [C.flip_flip] using this
  have hlt : ∀ p : Point P.count, p.1 = d₀ → (P.arc p).2.1 < P.count d₁ := fun p hp =>
    (P.arc p).2.2.trans_eq (congrArg P.count (h₁ p hp))
  let f : Fin n → Fin (P.count d₁) := fun k => ⟨(P.arc ⟨d₀, k⟩).2.1, hlt ⟨d₀, k⟩ rfl⟩
  have hf : Bijective f := by
    refine ⟨fun a b e => ?_, fun b => ?_⟩
    · have : P.arc ⟨d₀, a⟩ = P.arc ⟨d₀, b⟩ :=
        Point.ext_val ((h₁ _ rfl).trans (h₁ _ rfl).symm) (congrArg Fin.val e)
      exact Fin.ext (congrArg (fun x : Point P.count => x.2.1) (P.arc.injective this))
    · have ha : (P.arc ⟨d₁, b⟩).2.1 < n :=
        (P.arc ⟨d₁, b⟩).2.2.trans_eq (congrArg P.count (h₀ _ rfl))
      refine ⟨⟨_, ha⟩, Fin.ext ?_⟩
      show (P.arc ⟨d₀, ⟨_, ha⟩⟩).2.1 = b.1
      rw [show (⟨d₀, ⟨_, ha⟩⟩ : Point P.count) = P.arc ⟨d₁, b⟩ from
        Point.ext_val (h₀ _ rfl).symm rfl, P.arc_arc]
  have hnm : n = P.count d₁ := by
    simpa using Fintype.card_congr (Equiv.ofBijective f hf)
  have hanti : ∀ a b : Fin n, a < b → f b < f a := by
    intro a b hab
    let p : Point P.count := ⟨d₀, a⟩
    let q : Point P.count := ⟨d₀, b⟩
    have hp : (C.truncateSeamed hE).SameRegion d₀ p.1 := Perm.SameCycle.refl _ _
    have hq : (C.truncateSeamed hE).SameRegion d₀ q.1 := Perm.SameCycle.refl _ _
    have hreg : ∀ x : Point P.count, x.1 = d₀ → (C.truncateSeamed hE).SameRegion d₀ (P.arc x).1 :=
      fun x hx => hx ▸ P.sameRegion_arc x
    have hne : dartDist d₀ d₁ ≠ 0 := fun h0 => by
      have h2 := (dartDist_spec (h₁ p rfl ▸ hreg p rfl)).2
      rw [h0] at h2
      exact C.flip_ne e.1 (congrArg Subtype.val
        (TruncDart.side.inj ((truncEquiv E).injective h2))).symm
    have hpos : ∀ x y : Point P.count, x.1 = d₀ → y.1 = d₁ → rimPos d₀ x < rimPos d₀ y :=
      fun x y hx hy => rimPos_lt_rimPos_of_dartDist_lt (hx ▸ Perm.SameCycle.refl _ _) (by
        rw [hx, hy, dartDist_self]; exact Nat.pos_of_ne_zero hne)
    have hpq : rimPos d₀ p < rimPos d₀ q := by
      simp only [rimPos, p, q]
      have : a.1 < b.1 := hab
      omega
    have hqa := hpos q _ rfl (h₁ p rfl)
    have hB := P.between_arc p q ((between_place_iff hp (hreg p rfl) hq).2 (Or.inl ⟨hpq, hqa⟩))
    rcases (between_place_iff hp (hreg p rfl) (hreg q rfl)).1 hB with ⟨-, h⟩ | ⟨h, -⟩
    · simp only [rimPos, h₁ p rfl, h₁ q rfl] at h
      show (P.arc q).2.1 < (P.arc p).2.1
      omega
    · exact absurd h (not_lt.2 (hpq.trans hqa).le)
  have hupper : ∀ k (hk : k < n), (f ⟨k, hk⟩).1 + k < n := by
    intro k
    induction k with
    | zero => intro hk; exact (f ⟨0, hk⟩).2.trans_eq hnm.symm
    | succ k ih =>
      intro hk
      have := ih (by omega)
      have : (f ⟨k + 1, hk⟩).1 < (f ⟨k, by omega⟩).1 :=
        hanti _ _ (show k < k + 1 from k.lt_succ_self)
      omega
  have hlower : ∀ j k (hk : k < n), n - 1 - k = j → j ≤ (f ⟨k, hk⟩).1 := by
    intro j
    induction j with
    | zero => intros; omega
    | succ j ih =>
      intro k hk hj
      have := ih (k + 1) (by omega) (by omega)
      have : (f ⟨k + 1, by omega⟩).1 < (f ⟨k, hk⟩).1 :=
        hanti _ _ (show k < k + 1 from k.lt_succ_self)
      omega
  refine ⟨hnm, fun p hp => ?_⟩
  obtain ⟨x, i⟩ := p
  obtain rfl : x = d₀ := hp
  have h2 := hupper i.1 i.2
  have h3 := hlower _ i.1 i.2 rfl
  change (f ⟨i.1, i.2⟩).1 = n - 1 - i.1
  omega

variable (hs : P.IsStraight hE)
include hs

/-- Old edges have one number of points on both darts. -/
theorem untruncCount_flip (d : Fin C.size) :
    P.untruncCount (C.flip d) = P.untruncCount d := by
  by_cases h : E d = true
  · rw [untruncCount, untruncCount, ← Pattern.count_side ⟨C.flip d, (hE.flip d).trans h⟩,
      ← Pattern.count_side ⟨d, h⟩]
    exact (hs.arc_side_eq ⟨d, h⟩).1.symm
  · refine (congrArg P.count ?_).trans (P.count_flip (truncEquiv E (.old d)))
    refine Eq.trans ?_ (truncate_flip hE (.old d)).symm
    simp only [truncFlip, dif_neg h]
    rfl

omit hs in
/-- Glued old edges have one number of points. -/
theorem untruncCount_glue (d : Fin C.size) : P.untruncCount (C.glue d) = P.untruncCount d :=
  (congrArg P.count (truncate_glue hE (.old d)).symm).trans
    (P.count_glue (truncEquiv E (.old d)))

/-- The arcs at old points end at old points. -/
theorem exists_arc_truncPoint (p : Point P.untruncCount) :
    ∃ q, P.truncPoint q = P.arc (P.truncPoint p) := by
  obtain ⟨u, hu⟩ := (truncEquiv E).surjective (P.arc (P.truncPoint p)).1
  have hreg : (truncate hE).SameRegion (truncEquiv E (.old p.1)) (truncEquiv E u) :=
    hu ▸ P.sameRegion_arc (P.truncPoint p)
  have h := (sameRegion_truncate_iff hE).1 hreg
  have hpos := (P.arc (P.truncPoint p)).2.2
  rcases u with d | e | e | e
  · exact ⟨⟨d, ⟨(P.arc (P.truncPoint p)).2.1, hpos.trans_eq (congrArg P.count hu).symm⟩⟩,
      Point.ext_val hu rfl⟩
  · simp [truncRegion] at h
  · simp [truncRegion] at h
  · exact absurd (hpos.trans_eq ((congrArg P.count hu.symm).trans (hs.count_back e)))
      (Nat.not_lt_zero _)

/-- The arcs of the pattern before the truncation. -/
noncomputable def untruncArc : Perm (Point P.untruncCount) :=
  Involutive.toPerm (fun p => (hs.exists_arc_truncPoint p).choose) fun p =>
    P.truncPoint_injective <| by
      rw [(hs.exists_arc_truncPoint _).choose_spec, (hs.exists_arc_truncPoint p).choose_spec,
        P.arc_arc]

/-- The arcs are those at the old points. -/
theorem truncPoint_untruncArc (p : Point P.untruncCount) :
    P.truncPoint (hs.untruncArc p) = P.arc (P.truncPoint p) :=
  (hs.exists_arc_truncPoint p).choose_spec

omit hs in
/-- An old point seen from the glued region is old. -/
theorem truncPoint_reversePoint_glue {hc : ∀ d, P.untruncCount (C.glue d) = P.untruncCount d}
    (p : Point P.untruncCount) :
    P.gluePoint (P.truncPoint p) =
      P.truncPoint (reversePoint C.glue C.glue_glue hc p) := by
  have e : (C.truncateSeamed hE).glue (P.truncPoint p).1 = truncEquiv E (.old (C.glue p.1)) :=
    truncate_glue hE (.old p.1)
  by_cases h : C.glue p.1 = p.1
  · rw [reversePoint_apply_of_eq h]
    refine reversePoint_apply_of_eq (f := (C.truncateSeamed hE).glue) ?_
    rw [e, h]
    rfl
  · rw [reversePoint_apply_of_ne h]
    refine (reversePoint_apply_of_ne (f := (C.truncateSeamed hE).glue) fun e' => h ?_).trans
      (Point.ext_val e rfl)
    exact TruncDart.old.inj ((truncEquiv E).injective (e.symm.trans e'))

/-- **The pattern before the truncation**: the old points with their arcs. -/
noncomputable abbrev untruncate : C.Pattern where
  count := P.untruncCount
  count_flip := hs.untruncCount_flip
  count_glue := untruncCount_glue
  count_eq_zero_of_cap d hd :=
    P.count_eq_zero_of_cap _ ((truncate_kind hE (.old d)).trans hd)
  arc := hs.untruncArc
  arc_arc p := P.truncPoint_injective (by
    rw [hs.truncPoint_untruncArc, hs.truncPoint_untruncArc, P.arc_arc])
  arc_ne p e := P.arc_ne (P.truncPoint p) (by rw [← hs.truncPoint_untruncArc, e])
  sameRegion_arc p := by
    have h := P.sameRegion_arc (P.truncPoint p)
    rw [← hs.truncPoint_untruncArc] at h
    exact Quotient.exact (Sum.inl.inj ((sameRegion_truncate_iff hE).1 h))
  between_arc p q h := by
    have := P.between_arc (P.truncPoint p) (P.truncPoint q)
    simp only [← hs.truncPoint_untruncArc, place_truncPoint,
      P.between_truncPlace_iff fun e => hs.count_back e] at this
    exact this h
  arc_glue p := P.truncPoint_injective (by
    rw [hs.truncPoint_untruncArc, ← truncPoint_reversePoint_glue,
      ← truncPoint_reversePoint_glue, hs.truncPoint_untruncArc]
    exact P.arc_gluePoint _)

/-- The arcs of the pattern before the truncation are those at the old points. -/
theorem truncPoint_arc (p : Point hs.untruncate.count) :
    P.truncPoint (hs.untruncate.arc p) = P.arc (P.truncPoint p) :=
  hs.truncPoint_untruncArc p

/-- Old points seen from glued regions. -/
theorem truncPoint_gluePoint (p : Point hs.untruncate.count) :
    P.truncPoint (hs.untruncate.gluePoint p) = P.gluePoint (P.truncPoint p) :=
  (truncPoint_reversePoint_glue p).symm

/-- Old points seen across edges that stay. -/
theorem truncPoint_flipPoint {p : Point hs.untruncate.count} (h : ¬ E p.1 = true) :
    P.truncPoint (hs.untruncate.flipPoint p) = P.flipPoint (P.truncPoint p) := by
  refine Point.ext_val ?_ ?_
  · rw [fst_flipPoint]
    show truncEquiv E (.old (hs.untruncate.flipPoint p).1) = _
    rw [fst_flipPoint, show (C.truncateSeamed hE).flip (P.truncPoint p).1 =
      truncEquiv E (truncFlip (.old p.1)) from truncate_flip hE _]
    simp only [truncFlip, dif_neg h]
  · rw [val_flipPoint]
    exact val_flipPoint hs.untruncate p

omit hs in
/-- An old point of a truncated edge seen from the new lake is on the long side. -/
theorem fst_flipPoint_truncPoint {p : Point P.untruncCount} (h : E p.1 = true) :
    (P.flipPoint (P.truncPoint p)).1 = truncEquiv E (.side ⟨p.1, h⟩) := by
  rw [fst_flipPoint]
  refine (truncate_flip hE (.old p.1)).trans ?_
  simp only [truncFlip, dif_pos h]
  rfl

/-- **Through a new lake an arc leads to the point across the old edge.** -/
theorem arc_flipPoint_truncPoint {p : Point hs.untruncate.count} (h : E p.1 = true) :
    P.arc (P.flipPoint (P.truncPoint p)) =
      P.flipPoint (P.truncPoint (hs.untruncate.flipPoint p)) := by
  obtain ⟨hcount, hval⟩ := hs.arc_side_eq ⟨p.1, h⟩
  have h1 := fst_flipPoint_truncPoint (P := P) h
  have h' : E (hs.untruncate.flipPoint p).1 = true := by
    rw [fst_flipPoint]; exact (hE.flip _).trans h
  refine Point.ext_val ?_ ?_
  · rw [fst_flipPoint_truncPoint (P := P) h', hs.arc_side ⟨p.1, h⟩ _ h1]
    exact congrArg _ (congrArg TruncDart.side (Subtype.ext (fst_flipPoint _ p).symm))
  · rw [hval _ h1, val_flipPoint, val_flipPoint, Pattern.count_side ⟨p.1, h⟩]
    have := val_flipPoint hs.untruncate p
    have hc : hs.untruncate.count (hs.untruncate.flipPoint p).1 = hs.untruncate.count p.1 := by
      rw [fst_flipPoint, hs.untruncate.count_flip]
    change (P.count (truncEquiv E (.old p.1))) - 1 - ((P.count (truncEquiv E (.old p.1))) - 1 -
      p.2.1) = hs.untruncate.count (hs.untruncate.flipPoint p).1 - 1 -
        (hs.untruncate.flipPoint p).2.1
    have hlt : p.2.1 < P.count (truncEquiv E (.old p.1)) := p.2.2
    change _ = P.count (truncEquiv E (.old p.1)) at hc
    have : hs.untruncate.count p.1 = P.count (truncEquiv E (.old p.1)) := rfl
    omega

/-- Every point is old or seen from a long side. -/
theorem exists_truncPoint (y : Point P.count) : ∃ p : Point P.untruncCount,
    y = P.truncPoint p ∨ E p.1 = true ∧ y = P.flipPoint (P.truncPoint p) := by
  obtain ⟨u, hu⟩ := (truncEquiv E).surjective y.1
  have hpos := y.2.2
  rcases u with d | e | e | e
  · exact ⟨⟨d, ⟨y.2.1, hpos.trans_eq (congrArg P.count hu).symm⟩⟩,
      Or.inl (Point.ext_val hu.symm rfl)⟩
  · have hn : y.2.1 < P.untruncCount e.1 := by
      rw [untruncCount, ← Pattern.count_side e, hu]
      exact hpos
    refine ⟨⟨e.1, ⟨P.untruncCount e.1 - 1 - y.2.1, by omega⟩⟩, Or.inr ⟨e.2, ?_⟩⟩
    refine Point.ext_val ?_ ?_
    · rw [fst_flipPoint_truncPoint (P := P) (p := ⟨e.1, _⟩) e.2]
      exact hu.symm
    · rw [val_flipPoint]
      show y.2.1 = P.untruncCount e.1 - 1 - (P.untruncCount e.1 - 1 - y.2.1)
      omega
  · exact absurd (hpos.trans_eq ((congrArg P.count hu.symm).trans (hs.count_across e)))
      (Nat.not_lt_zero _)
  · exact absurd (hpos.trans_eq ((congrArg P.count hu.symm).trans (hs.count_back e)))
      (Nat.not_lt_zero _)

omit hs in
/-- No old point is on a long side. -/
theorem truncPoint_ne_flipPoint {p q : Point P.untruncCount} (h : E q.1 = true) :
    P.truncPoint p ≠ P.flipPoint (P.truncPoint q) := fun e => by
  have := (truncEquiv E).injective ((congrArg Sigma.fst e).trans (fst_flipPoint_truncPoint h))
  simp at this

end IsStraight

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
