/-
The pieces of two paths side by side, prepared for a replacement.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.PieceSector
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Replace

/-!
# Two pieces side by side

To put a copy of the piece of one path in the place of that of a path beside it, every copied point
is put next to its original on the side that alternates along the chords, so that the copy of a
point of the first path lands next to its partner.  Where a partner is copied itself, it must be
copied to the same side.

## Main definitions

* `LowDimensionalTopology.Matching.Sheet.chordPts`, `piecePts`, `innerPts`: the points of a piece.
* `LowDimensionalTopology.Matching.Sheet.PiecePair`: the data, with `target`, `source` and `dir`.

## Main results

* `LowDimensionalTopology.Matching.Sheet.PiecePair.adjacent`, `dir_target`: the copies land beside.
-/

namespace LowDimensionalTopology.Matching.Sheet

open Equiv StateCircles FlagSurface NormalSurfaces.Knottedness

variable {n : ℕ} {R : Rim n} (S : Sheet R)

open Classical in
/-- The points whose chord at a level has a side in a set of flags. -/
noncomputable def chordPts (K : Set (R.Flag S.pts)) (k : ZMod n) : Finset (Fin n × ℤ) :=
  S.pts.filter fun x => ∃ hx : x ∈ S.pts, ∃ b, S.flagAt x hx k b ∈ K

open Classical in
/-- The interior points at the flags of a set. -/
noncomputable def piecePts (K : Set (R.Flag S.pts)) : Finset (Fin n × ℤ) :=
  S.pts.filter fun x => ∃ k, x ∈ S.chordPts K k

/-- The points of a piece off its path. -/
noncomputable def innerPts {m : ℕ} (P : S.Path m) (K : Set (R.Flag S.pts)) :
    Finset (Fin n × ℤ) :=
  S.piecePts K \ Finset.univ.image P.pt

variable {S}

/-- The membership in the points of a level. -/
theorem mem_chordPts {K : Set (R.Flag S.pts)} {k : ZMod n} {x : Fin n × ℤ} :
    x ∈ S.chordPts K k ↔ ∃ hx : x ∈ S.pts, ∃ b, S.flagAt x hx k b ∈ K := by
  classical
  rw [chordPts, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

/-- The membership in the points of a piece. -/
theorem mem_piecePts {K : Set (R.Flag S.pts)} {x : Fin n × ℤ} :
    x ∈ S.piecePts K ↔ ∃ k, x ∈ S.chordPts K k := by
  classical
  rw [piecePts, Finset.mem_filter]
  refine ⟨fun h => h.2, fun ⟨k, hk⟩ => ⟨(mem_chordPts.1 hk).1, k, hk⟩⟩

/-- The membership in the inner points. -/
theorem mem_innerPts {m : ℕ} {P : S.Path m} {K : Set (R.Flag S.pts)} {x : Fin n × ℤ} :
    x ∈ S.innerPts P K ↔ x ∈ S.piecePts K ∧ ∀ i, P.pt i ≠ x := by
  simp [innerPts]

variable [NeZero n]

/-- A chord of a piece ends at points of the piece. -/
theorem exists_mate_chordPts {K : Set (R.Flag S.pts)}
    (hK : IsPiece S.changeEnd (R.changeSide S.pts) (R.changePolygon S.pts)
      S.isBorderedSurface.invol₂ K) {k : ZMod n} {x : Fin n × ℤ} (hx : x ∈ S.chordPts K k) :
    ∃ y ∈ S.chordPts K k, S.mate k (.inl x) = .inl y := by
  obtain ⟨hx', b, hb⟩ := mem_chordPts.1 hx
  have he := (hK.mem₀ _).2 hb
  obtain ⟨y, hy⟩ := exists_inl_of_mem hK he
  have hy' : S.mate k (.inl x) = .inl y := hy
  have hym : y ∈ S.pts := (R.inl_mem_levelPts S.pts k).1
    (hy' ▸ S.mate_mem k _ ((R.inl_mem_levelPts S.pts k).2 hx'))
  refine ⟨y, mem_chordPts.2 ⟨hym, b, ?_⟩, hy'⟩
  rwa [show S.flagAt y hym k b = S.changeEnd (S.flagAt x hx' k b) from
    Subtype.ext (by simp [flagAt, changeEnd_val, hy'])]

/-- A piece is all around its inner points. -/
theorem flagAt_mem_of_mem_innerPts {m : ℕ} {P : S.Path m} {K : Set (R.Flag S.pts)}
    (h₁ : ∀ x, R.changeSide S.pts x ∈ K ↔ x ∈ K)
    (hsub : ∀ x, ¬ (x ∈ K ↔ R.changePolygon S.pts x ∈ K) → x ∈ P.flags)
    {x : Fin n × ℤ} (hx : x ∈ S.innerPts P K) (hx' : x ∈ S.pts) (k : ZMod n) (b : Bool) :
    S.flagAt x hx' k b ∈ K := by
  obtain ⟨hp, hne⟩ := mem_innerPts.1 hx
  obtain ⟨l, hl⟩ := mem_piecePts.1 hp
  obtain ⟨_, c, hc⟩ := mem_chordPts.1 hl
  exact (mem_iff_of_notMem_range P h₁ hsub hx' hne l k c b).1 hc

/-- Two paths side by side with their pieces, for putting a copy of the first piece in the place of
the second. -/
structure PiecePair (S : Sheet R) (m : ℕ) where
  /-- The path that is copied. -/
  P : S.Path m
  /-- The path that takes the copy. -/
  Q : S.Path m
  /-- The copied piece. -/
  A : Set (R.Flag S.pts)
  /-- The piece that is left out. -/
  B : Set (R.Flag S.pts)
  /-- The sign of the points. -/
  sign : Fin n × ℤ → Bool
  /-- The sign changes along the chords. -/
  sign_mate : ∀ k, ∀ x ∈ S.pts, ∀ y, S.mate k (.inl x) = .inl y → sign y = !sign x
  /-- The first is a piece. -/
  pieceA : IsPiece S.changeEnd (R.changeSide S.pts) (R.changePolygon S.pts)
    S.isBorderedSurface.invol₂ A
  /-- The second is a piece. -/
  pieceB : IsPiece S.changeEnd (R.changeSide S.pts) (R.changePolygon S.pts)
    S.isBorderedSurface.invol₂ B
  /-- The first piece is cut off by the first path. -/
  frontierA : ∀ x, ¬ (x ∈ A ↔ R.changePolygon S.pts x ∈ A) ↔ x ∈ P.flags
  /-- The second piece is cut off by the second path. -/
  frontierB : ∀ x, ¬ (x ∈ B ↔ R.changePolygon S.pts x ∈ B) ↔ x ∈ Q.flags
  /-- The paths are side by side. -/
  beside : P.IsBeside Q
  /-- A partner that is copied has the same sign. -/
  meet : ∀ i, Q.pt i ∈ S.piecePts A → sign (Q.pt i) = sign (P.pt i)

namespace PiecePair

variable {m : ℕ} (D : S.PiecePair m)

/-- The partner of a point of the first path. -/
noncomputable def target : Fin n × ℤ → Fin n × ℤ := Function.extend D.P.pt D.Q.pt id

/-- The point of the first path with a given partner. -/
noncomputable def source : Fin n × ℤ → Fin n × ℤ := Function.extend D.Q.pt D.P.pt id

open Classical in
/-- The side of a copy, alternating along the chords and towards the partner on the path. -/
noncomputable def dir (x : Fin n × ℤ) : ℤ :=
  if D.sign x = (decide (S.IsSucc (D.P.pt 0) (D.Q.pt 0)) == D.sign (D.P.pt 0)) then 1 else -1

omit [NeZero n] in
/-- The partner. -/
@[simp]
theorem target_pt (i : Fin (m + 2)) : D.target (D.P.pt i) = D.Q.pt i :=
  D.P.pt_injective.extend_apply _ _ _

omit [NeZero n] in
/-- The point with the partner. -/
@[simp]
theorem source_pt (i : Fin (m + 2)) : D.source (D.Q.pt i) = D.P.pt i :=
  D.Q.pt_injective.extend_apply _ _ _

omit [NeZero n] in
/-- A side is one step up or down. -/
theorem dir_eq (x : Fin n × ℤ) : D.dir x = 1 ∨ D.dir x = -1 := by
  unfold dir
  split <;> simp

omit [NeZero n] in
/-- The ends of a chord are put on opposite sides. -/
theorem dir_mate (k : ZMod n) {x : Fin n × ℤ} (hx : x ∈ S.pts) {y : Fin n × ℤ}
    (h : S.mate k (.inl x) = .inl y) : D.dir y = -D.dir x := by
  classical
  simp only [dir, D.sign_mate k x hx y h]
  cases D.sign x <;>
    cases (decide (S.IsSucc (D.P.pt 0) (D.Q.pt 0)) == D.sign (D.P.pt 0)) <;> simp

omit [NeZero n] in
/-- The copy of a point of the path is put towards the partner. -/
theorem dir_pt (i : Fin (m + 2)) : D.dir (D.P.pt i) = 1 ↔ S.IsSucc (D.P.pt i) (D.Q.pt i) := by
  classical
  refine Fin.induction (motive := fun i => D.dir (D.P.pt i) = 1 ↔
    S.IsSucc (D.P.pt i) (D.Q.pt i)) ?_ (fun i ih => ?_) i
  · by_cases h : S.IsSucc (D.P.pt 0) (D.Q.pt 0) <;> cases hs : D.sign (D.P.pt 0) <;>
      simp [dir, h, hs]
  · rw [← Fin.coeSucc_eq_succ, D.beside.alternate, ← ih,
      D.dir_mate _ (D.P.pt_mem _) (D.P.mate_pt _)]
    rcases D.dir_eq (D.P.pt i.castSucc) with e | e <;> simp [e]

omit [NeZero n] in
/-- **The partner is the neighbour on the side of the copy.** -/
theorem adjacent (i : Fin (m + 2)) :
    (D.Q.pt i).1 = (D.P.pt i).1 ∧
      0 < D.dir (D.P.pt i) * ((D.Q.pt i).2 - (D.P.pt i).2) ∧
      ∀ l, ((D.P.pt i).1, l) ∈ S.pts → ¬ (0 < D.dir (D.P.pt i) * (l - (D.P.pt i).2) ∧
        0 < D.dir (D.P.pt i) * ((D.Q.pt i).2 - l)) := by
  have hiff := D.dir_pt i
  rcases D.dir_eq (D.P.pt i) with e | e <;> rw [e] at hiff ⊢ <;> simp only [one_mul, neg_mul]
  · have h := hiff.1 rfl
    refine ⟨h.2.1, by have := h.2.2.1; omega, fun l hl hb => ?_⟩
    rcases h.2.2.2 _ hl rfl with a | a <;> dsimp only at a <;> omega
  · have h := (D.beside.adjacent i).resolve_left fun h => by simpa using hiff.2 h
    refine ⟨h.2.1.symm, by have := h.2.2.1; omega, fun l hl hb => ?_⟩
    rcases h.2.2.2 _ hl h.2.1 with a | a <;> dsimp only at a <;> omega

omit [NeZero n] in
/-- A partner that is copied is put to the same side. -/
theorem dir_target {i : Fin (m + 2)} (h : D.Q.pt i ∈ S.piecePts D.A) :
    D.dir (D.Q.pt i) = D.dir (D.P.pt i) := by
  simp only [dir, D.meet i h]

/-- The sectors of the two pieces are the same everywhere or opposite everywhere. -/
theorem sector_iff (i : Fin (m + 2)) (k : ZMod n) (b : Bool) :
    ((S.flagAt (D.P.pt i) (D.P.pt_mem i) k b ∈ D.A ↔
        S.flagAt (D.Q.pt i) (D.Q.pt_mem i) k b ∈ D.B) ↔
      (S.flagAt (D.P.pt 0) (D.P.pt_mem 0) (D.P.level 0) true ∈ D.A ↔
        S.flagAt (D.Q.pt 0) (D.Q.pt_mem 0) (D.Q.level 0) true ∈ D.B)) :=
  D.beside.sector_iff D.pieceA D.pieceB D.frontierA D.frontierB i k b

end PiecePair

end LowDimensionalTopology.Matching.Sheet
