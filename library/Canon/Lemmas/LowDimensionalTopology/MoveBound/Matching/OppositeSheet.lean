/-
The surface that puts a copy of one piece beside another with opposite sectors.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.PairShift

/-!
# A copy with opposite sectors

For paths side by side with opposite sectors a copy of the first piece, points of the path
included, is put beside the original, and the second piece is left out up to its path.  At the
levels that the copy of a point of the path does not have it is joined by a short chord to its
partner, which has lost exactly those chords.  The flags are those of the copy, those of the rest,
and two copies of the flags at the first path outside its piece: one on the copy and one on the
partners.

## Main definitions

* `LowDimensionalTopology.Matching.Sheet.PiecePair.oppositeReplacement`, `oppositeSurface`: the surface.
* `LowDimensionalTopology.Matching.Sheet.PiecePair.outFlags`, `outEnd`, `outSide`: the flags in between,
  folded.
* `LowDimensionalTopology.Matching.Sheet.PiecePair.oppositeFlags`: the flags of the surface, told apart.

## Main results

* `LowDimensionalTopology.Matching.Sheet.PiecePair.changeEnd_copy`, `changeEnd_turn`, `changeEnd_rest`,
  `changeSide_oppositeFlag`: the changes on the flags.
-/

namespace LowDimensionalTopology.Matching.Sheet.PiecePair

open Equiv StateCircles FlagSurface NormalSurfaces.Knottedness
open scoped Classical

variable {n : ℕ} [NeZero n] {R : Rim n} {S : Sheet R} {m : ℕ} (D : S.PiecePair m)

/-- Opposite sectors are opposite everywhere. -/
theorem mem_iff_of_not_sameSector (h : ¬ D.SameSector) (i : Fin (m + 2)) (k : ZMod n) (b : Bool) :
    S.flagAt (D.P.pt i) (D.P.pt_mem i) k b ∈ D.A ↔
      S.flagAt (D.Q.pt i) (D.Q.pt_mem i) k b ∉ D.B := by
  have := D.sector_iff i k b
  simp only [SameSector] at h
  tauto

omit [NeZero n] in
/-- The points of a piece are points of the surface. -/
theorem piecePts_subset (K : Set (R.Flag S.pts)) : S.piecePts K ⊆ S.pts := fun _ hx =>
  let ⟨_, hk⟩ := mem_piecePts.1 hx
  (mem_chordPts.1 hk).1

/-- The points of the first path are points of its piece. -/
theorem pt_mem_piecePts (i : Fin (m + 2)) : D.P.pt i ∈ S.piecePts D.A := by
  obtain ⟨-, ⟨k, t, ht⟩, -⟩ :=
    (D.P.isFrontier_iff D.pieceA.mem₁ D.frontierA).2 ⟨i, rfl⟩
  exact mem_piecePts.2 ⟨k, mem_chordPts.2 ⟨ht.mem_pts, t, (memAt_iff_flagAt _).1 ht⟩⟩

/-- A point of the piece with a flag outside is on the path. -/
theorem exists_pt_eq {x : Fin n × ℤ} (hx : x ∈ S.piecePts D.A) (hx' : x ∈ S.pts) {k : ZMod n}
    {b : Bool} (h : S.flagAt x hx' k b ∉ D.A) : ∃ i, D.P.pt i = x := by
  by_contra e
  push Not at e
  exact h (flagAt_mem_of_mem_innerPts D.pieceA.mem₁ (fun y => (D.frontierA y).1)
    (mem_innerPts.2 ⟨hx, e⟩) hx' k b)

omit [NeZero n] in
/-- A point of the piece left out that stays is on its path. -/
theorem exists_pt_eq_of_mem_chordPts {x : Fin n × ℤ} {k : ZMod n}
    (hx : x ∈ S.chordPts D.B k) (h : x ∉ S.innerPts D.Q D.B) : ∃ i, D.Q.pt i = x := by
  by_contra e
  push Not at e
  exact h (mem_innerPts.2 ⟨mem_piecePts.2 ⟨k, hx⟩, e⟩)

/-- The data of the replacement for opposite sectors. -/
noncomputable def oppositeReplacement (h : ¬ D.SameSector) : S.Replacement where
  copied k := S.chordPts D.A k
  removed k := S.pts.filter fun x => ∀ b, S.MemAt D.B k x b
  fresh := S.piecePts D.A
  gone := S.innerPts D.Q D.B
  turns k := S.piecePts D.A \ S.chordPts D.A k
  target := D.target
  source := D.source
  dir := D.dir
  fresh_subset := piecePts_subset _
  gone_subset _ hx := piecePts_subset _ (mem_innerPts.1 hx).1
  copied_subset _ _ hx := (mem_chordPts.1 hx).1
  mate_copied _ _ hx := exists_mate_chordPts D.pieceA hx
  mate_removed k x hx := by
    obtain ⟨-, hx⟩ := Finset.mem_filter.1 hx
    obtain ⟨y, hy, hxy⟩ := (hx true).mate D.pieceB
    exact ⟨y, Finset.mem_filter.2 ⟨((hxy true).2 (hx true)).mem_pts, fun t => (hxy t).2 (hx t)⟩, hy⟩
  gone_removed k x hx := by
    have hp : x ∈ S.pts := piecePts_subset _ (mem_innerPts.1 hx).1
    exact Finset.mem_filter.2 ⟨hp, fun b => (memAt_iff_flagAt hp).2
      (flagAt_mem_of_mem_innerPts D.pieceB.mem₁ (fun y => (D.frontierB y).1) hx hp k b)⟩
  removed_subset _ := Finset.filter_subset _ _
  turns_subset _ := Finset.sdiff_subset
  fresh_copied k x hx := by simp [hx]
  target_mem k x hx := by
    rcases hx with hx | ⟨hx, hf⟩
    · obtain ⟨hp, hc⟩ := Finset.mem_sdiff.1 hx
      have hxS := piecePts_subset _ hp
      obtain ⟨i, rfl⟩ := D.exists_pt_eq hp hxS (k := k) (b := true) fun e =>
        hc (mem_chordPts.2 ⟨hxS, true, e⟩)
      rw [D.target_pt, D.source_pt]
      refine ⟨Finset.mem_filter.2 ⟨D.Q.pt_mem i, fun b => ?_⟩,
        fun e => (mem_innerPts.1 e).2 i rfl, rfl⟩
      rw [memAt_iff_flagAt (D.Q.pt_mem i)]
      by_contra e
      exact hc (mem_chordPts.2
        ⟨D.P.pt_mem i, b, (D.mem_iff_of_not_sameSector h i k b).2 e⟩)
    · exact absurd (mem_piecePts.2 ⟨k, hx⟩) hf
  source_mem k q hq hg := by
    obtain ⟨hp, hq⟩ := Finset.mem_filter.1 hq
    obtain ⟨i, rfl⟩ := D.exists_pt_eq_of_mem_chordPts
      (mem_chordPts.2 ⟨hp, true, (memAt_iff_flagAt hp).1 (hq true)⟩) hg
    rw [D.source_pt, D.target_pt]
    refine ⟨Or.inl (Finset.mem_sdiff.2 ⟨D.pt_mem_piecePts i, fun e => ?_⟩), rfl⟩
    obtain ⟨_, b, hb⟩ := mem_chordPts.1 e
    exact (D.mem_iff_of_not_sameSector h i k b).1 hb ((memAt_iff_flagAt _).1 (hq b))
  dir_eq _ x _ := D.dir_eq x
  dir_mate k x hx _ hy := D.dir_mate k (mem_chordPts.1 hx).1 hy
  adjacent k x hx := by
    rcases hx with hx | ⟨hx, hf⟩
    · obtain ⟨hp, hc⟩ := Finset.mem_sdiff.1 hx
      have hxS := piecePts_subset _ hp
      obtain ⟨i, rfl⟩ := D.exists_pt_eq hp hxS (k := k) (b := true) fun e =>
        hc (mem_chordPts.2 ⟨hxS, true, e⟩)
      rw [D.target_pt]
      exact D.adjacent i
    · exact absurd (mem_piecePts.2 ⟨k, hx⟩) hf
  dir_target k k' x hx ht := by
    rcases hx with hx | ⟨hx, hf⟩
    · obtain ⟨hp, hc⟩ := Finset.mem_sdiff.1 hx
      have hxS := piecePts_subset _ hp
      obtain ⟨i, rfl⟩ := D.exists_pt_eq hp hxS (k := k) (b := true) fun e =>
        hc (mem_chordPts.2 ⟨hxS, true, e⟩)
      rw [D.target_pt] at ht ⊢
      refine D.dir_target ?_
      rcases Finset.mem_union.1 ht with ht | ht
      · exact mem_piecePts.2 ⟨k', ht⟩
      · exact (Finset.mem_sdiff.1 ht).1
    · exact absurd (mem_piecePts.2 ⟨k, hx⟩) hf

variable (h : ¬ D.SameSector)

/-- The surface with the copy beside. -/
noncomputable def oppositeSurface : Sheet R :=
  (D.oppositeReplacement h).result

/-- The flags at the first path outside its piece. -/
def outFlags : Set (R.Flag S.pts) :=
  {z | z ∉ D.A ∧ ∃ i, z.1.2.1 = .inl (D.P.pt i)}

omit [NeZero n] in
/-- A flag outside whose other polygon is inside runs along the path. -/
theorem exists_level_eq {z : R.Flag S.pts} (hz : z ∉ D.A)
    (hA : R.changePolygon S.pts z ∈ D.A) :
    ∃ i, z.1.1 = D.P.level i ∧
      (z.1.2.1 = .inl (D.P.pt i) ∨ z.1.2.1 = .inl (D.P.pt (i + 1))) :=
  (D.frontierA z).1 fun e => hz (e.2 hA)

omit [NeZero n] in
/-- The chord outside along the path has its other end there. -/
theorem changeEnd_mem_outFlags {z : R.Flag S.pts} (hz : z ∈ D.outFlags)
    (hA : R.changePolygon S.pts z ∈ D.A) : S.changeEnd z ∈ D.outFlags := by
  refine ⟨fun e => hz.1 ((D.pieceA.mem₀ z).1 e), ?_⟩
  obtain ⟨i, hk, hp⟩ := D.exists_level_eq hz.1 hA
  rcases hp with hp | hp
  · exact ⟨i + 1, by rw [changeEnd_val, hk, hp, D.P.mate_pt]⟩
  · exact ⟨i, by rw [changeEnd_val, hk, hp, D.P.mate_succ]⟩

omit [NeZero n] in
/-- The other side of a flag outside at the path. -/
theorem changeSide_mem_outFlags {z : R.Flag S.pts} :
    R.changeSide S.pts z ∈ D.outFlags ↔ z ∈ D.outFlags := by
  refine and_congr (not_congr (D.pieceA.mem₁ z)) (exists_congr fun i => ?_)
  obtain ⟨⟨k, p, b⟩, hp⟩ := z
  cases b <;> rcases p with p | p <;> simp [Rim.changeSide_val, Rim.stepFlag]

/-- The folded change of the end: along the path, and back at a short chord. -/
noncomputable def outEnd : Perm D.outFlags :=
  Function.Involutive.toPerm
    (fun z => if hA : R.changePolygon S.pts z.1 ∈ D.A then
      ⟨S.changeEnd z.1, D.changeEnd_mem_outFlags z.2 hA⟩ else z) fun z => by
    by_cases hA : R.changePolygon S.pts z.1 ∈ D.A
    · have hA' : R.changePolygon S.pts (S.changeEnd z.1) ∈ D.A := by
        rw [← S.isBorderedSurface.comm, D.pieceA.mem₀]; exact hA
      simp only [dif_pos hA, dif_pos hA']
      exact Subtype.ext (S.isBorderedSurface.invol₀ z.1)
    · simp [hA]

/-- The change of the side outside at the path. -/
noncomputable def outSide : Perm D.outFlags :=
  (R.changeSide S.pts).subtypePerm fun _ => D.changeSide_mem_outFlags

/-- The place of the copy of a flag. -/
noncomputable def copyPlace (φ : R.Flag S.pts) : ZMod n × Point n × Bool :=
  (φ.1.1, shift φ.1.2.1 (Sum.elim D.dir 0 φ.1.2.1), φ.1.2.2)

/-- The place of the partner of a flag at the path. -/
noncomputable def twinPlace (φ : R.Flag S.pts) : ZMod n × Point n × Bool :=
  (φ.1.1, shift (φ.1.2.1.map D.target id) 0, φ.1.2.2)

/-- The point of a flag to be copied. -/
theorem exists_piecePts {φ : R.Flag S.pts} (hφ : φ ∈ D.A ∨ φ ∈ D.outFlags) :
    ∃ x ∈ S.piecePts D.A, φ.1.2.1 = .inl x := by
  rcases hφ with hφ | ⟨-, i, hi⟩
  · obtain ⟨⟨k, p, b⟩, hp⟩ := φ
    obtain ⟨x, rfl⟩ : ∃ x, p = .inl x := exists_inl_of_mem D.pieceA hφ
    exact ⟨x, mem_piecePts.2
      ⟨k, mem_chordPts.2 ⟨(R.inl_mem_levelPts S.pts k).1 hp.1, b, hφ⟩⟩, rfl⟩
  · exact ⟨_, D.pt_mem_piecePts i, hi⟩

/-- Copies are flags of the surface. -/
theorem copyPlace_mem {φ : R.Flag S.pts} (hφ : φ ∈ D.A ∨ φ ∈ D.outFlags) :
    (D.copyPlace φ).2.1 ∈ R.levelPts (D.oppositeSurface h).pts (D.copyPlace φ).1 ∧
      R.Meets (D.copyPlace φ).2.1 (D.copyPlace φ).2.2 := by
  obtain ⟨x, hx, e⟩ := D.exists_piecePts hφ
  simp only [copyPlace, e, Sum.elim_inl]
  exact ⟨Replacement.mem_levelPts_newPts.2 (Or.inr ⟨x, hx, rfl⟩), R.meets_inl _ _⟩

/-- Flags off the piece left out stay. -/
theorem keptPlace_mem {φ : R.Flag S.pts} (hφ : φ ∉ D.B) :
    shift φ.1.2.1 0 ∈ R.levelPts (D.oppositeSurface h).pts φ.1.1 ∧
      R.Meets (shift φ.1.2.1 0) φ.1.2.2 := by
  refine ⟨Replacement.mem_levelPts_newPts.2 (Or.inl ⟨_, φ.2.1, fun y hy e => ?_, rfl⟩),
    (PieceShift.meets_shift _ 0 _).2 φ.2.2⟩
  obtain ⟨⟨k, p, b⟩, hp⟩ := φ
  obtain rfl : p = .inl y := e
  exact hφ (flagAt_mem_of_mem_innerPts D.pieceB.mem₁ (fun y => (D.frontierB y).1) hy
    ((R.inl_mem_levelPts S.pts k).1 hp.1) k b)

/-- Partners are flags of the surface. -/
theorem twinPlace_mem {φ : R.Flag S.pts} (hφ : φ ∈ D.outFlags) :
    (D.twinPlace φ).2.1 ∈ R.levelPts (D.oppositeSurface h).pts (D.twinPlace φ).1 ∧
      R.Meets (D.twinPlace φ).2.1 (D.twinPlace φ).2.2 := by
  obtain ⟨-, i, hi⟩ := hφ
  simp only [twinPlace, hi, Sum.map_inl, D.target_pt]
  exact ⟨Replacement.mem_levelPts_newPts.2 (Or.inl ⟨_, (R.inl_mem_levelPts S.pts _).2
    (D.Q.pt_mem i), fun y hy e => (mem_innerPts.1 hy).2 i (Sum.inl_injective e), rfl⟩),
    R.meets_inl _ _⟩

/-- The flag of a part. -/
noncomputable def oppositeFlag :
    (D.A ⊕ D.outFlags) ⊕ ((D.Bᶜ : Set (R.Flag S.pts)) ⊕ D.outFlags) →
      R.Flag (D.oppositeSurface h).pts
  | .inl (.inl φ) => ⟨D.copyPlace φ.1, D.copyPlace_mem h (.inl φ.2)⟩
  | .inl (.inr φ) => ⟨D.copyPlace φ.1, D.copyPlace_mem h (.inr φ.2)⟩
  | .inr (.inl φ) => ⟨(φ.1.1.1, shift φ.1.1.2.1 0, φ.1.1.2.2), D.keptPlace_mem h φ.2⟩
  | .inr (.inr φ) => ⟨D.twinPlace φ.1, D.twinPlace_mem h φ.2⟩

include h in
/-- The partner of a flag outside is in the piece left out. -/
theorem mem_B_of_outFlags {z ψ : R.Flag S.pts} (hz : z ∈ D.outFlags)
    (e : ψ.1 = (z.1.1, z.1.2.1.map D.target id, z.1.2.2)) : ψ ∈ D.B := by
  obtain ⟨hzA, i, hi⟩ := hz
  have hψ : ψ = S.flagAt (D.Q.pt i) (D.Q.pt_mem i) z.1.1 z.1.2.2 :=
    Subtype.ext (by rw [e, hi]; simp [flagAt])
  have hz' : z = S.flagAt (D.P.pt i) (D.P.pt_mem i) z.1.1 z.1.2.2 :=
    Subtype.ext (Prod.ext rfl (Prod.ext hi rfl))
  rw [hψ]
  by_contra hB
  exact hzA (hz' ▸ (D.mem_iff_of_not_sameSector h i _ _).2 hB)

/-- Equal copies have equal originals. -/
theorem copyPlace_inj {φ ψ : R.Flag S.pts} (hφ : φ ∈ D.A ∨ φ ∈ D.outFlags)
    (hψ : ψ ∈ D.A ∨ ψ ∈ D.outFlags) (e : D.copyPlace φ = D.copyPlace ψ) : φ = ψ := by
  obtain ⟨x, -, hx⟩ := D.exists_piecePts hφ
  obtain ⟨y, -, hy⟩ := D.exists_piecePts hψ
  simp only [copyPlace, hx, hy, Sum.elim_inl, Prod.mk.injEq] at e
  obtain ⟨hk, hp, hb⟩ := e
  have := congrArg unshift hp
  rw [unshift_shift _ (by rcases D.dir_eq x with a | a <;> omega)
      (by rcases D.dir_eq x with a | a <;> omega),
    unshift_shift _ (by rcases D.dir_eq y with a | a <;> omega)
      (by rcases D.dir_eq y with a | a <;> omega)] at this
  exact Subtype.ext (Prod.ext hk (Prod.ext (hx.trans (this.trans hy.symm)) hb))

/-- Copies differ from points that stay. -/
theorem copyPlace_ne {φ : R.Flag S.pts} (hφ : φ ∈ D.A ∨ φ ∈ D.outFlags) (k : ZMod n) (p : Point n)
    (b : Bool) : D.copyPlace φ ≠ (k, shift p 0, b) := by
  obtain ⟨x, -, hx⟩ := D.exists_piecePts hφ
  simp only [copyPlace, hx, Sum.elim_inl, ne_eq, Prod.mk.injEq]
  rintro ⟨-, e, -⟩
  rcases D.dir_eq x with a | a <;>
    exact Replacement.shift_ne (by omega) (by omega) (by omega) e

/-- The flags of the surface are those of the parts. -/
theorem oppositeFlag_bijective : Function.Bijective (D.oppositeFlag h) := by
  have unsh : ∀ {p q : Point n}, shift p 0 = shift q 0 → p = q := fun {p q} e => by
    have := congrArg unshift e
    rwa [unshift_shift _ (by omega) (by omega), unshift_shift _ (by omega) (by omega)] at this
  refine ⟨?_, ?_⟩
  · rintro ((φ | φ) | (φ | φ)) ((ψ | ψ) | (ψ | ψ)) e <;> replace e := congrArg Subtype.val e <;>
      simp only [oppositeFlag] at e
    · exact congrArg (Sum.inl ∘ Sum.inl) (Subtype.ext (D.copyPlace_inj (.inl φ.2) (.inl ψ.2) e))
    · exact absurd (D.copyPlace_inj (.inl φ.2) (.inr ψ.2) e ▸ φ.2) ψ.2.1
    · exact absurd e (D.copyPlace_ne (.inl φ.2) _ _ _)
    · exact absurd e (D.copyPlace_ne (.inl φ.2) _ _ _)
    · exact absurd (D.copyPlace_inj (.inr φ.2) (.inl ψ.2) e ▸ ψ.2) φ.2.1
    · exact congrArg (Sum.inl ∘ Sum.inr) (Subtype.ext (D.copyPlace_inj (.inr φ.2) (.inr ψ.2) e))
    · exact absurd e (D.copyPlace_ne (.inr φ.2) _ _ _)
    · exact absurd e (D.copyPlace_ne (.inr φ.2) _ _ _)
    · exact absurd e.symm (D.copyPlace_ne (.inl ψ.2) _ _ _)
    · exact absurd e.symm (D.copyPlace_ne (.inr ψ.2) _ _ _)
    · simp only [Prod.mk.injEq] at e
      exact congrArg (Sum.inr ∘ Sum.inl)
        (Subtype.ext (Subtype.ext (Prod.ext e.1 (Prod.ext (unsh e.2.1) e.2.2))))
    · simp only [twinPlace, Prod.mk.injEq] at e
      exact absurd (D.mem_B_of_outFlags h ψ.2 (Prod.ext e.1 (Prod.ext (unsh e.2.1) e.2.2))) φ.2
    · exact absurd e.symm (D.copyPlace_ne (.inl ψ.2) _ _ _)
    · exact absurd e.symm (D.copyPlace_ne (.inr ψ.2) _ _ _)
    · simp only [twinPlace, Prod.mk.injEq] at e
      exact absurd (D.mem_B_of_outFlags h φ.2
        (Prod.ext e.1.symm (Prod.ext (unsh e.2.1).symm e.2.2.symm))) ψ.2
    · simp only [twinPlace, Prod.mk.injEq] at e
      refine congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext (Subtype.ext (Prod.ext e.1
        (Prod.ext ?_ e.2.2))))
      obtain ⟨-, i, hi⟩ := φ.2
      obtain ⟨-, j, hj⟩ := ψ.2
      have := unsh e.2.1
      simp only [hi, hj, Sum.map_inl, D.target_pt] at this
      rw [hi, hj, D.Q.pt_injective (Sum.inl_injective this)]
  · rintro ⟨⟨k, P, t⟩, hP, hm⟩
    rcases Replacement.mem_levelPts_newPts.1 hP with ⟨p, hp, hg, rfl⟩ | ⟨x, hx, rfl⟩
    · set φ : R.Flag S.pts := ⟨(k, p, t), hp, (PieceShift.meets_shift p 0 t).1 hm⟩
      by_cases hφ : φ ∈ D.B
      · obtain ⟨q, rfl⟩ : ∃ q, p = .inl q := exists_inl_of_mem D.pieceB hφ
        obtain ⟨i, rfl⟩ := D.exists_pt_eq_of_mem_chordPts (k := k)
          (mem_chordPts.2 ⟨(R.inl_mem_levelPts S.pts k).1 hp, t, hφ⟩) fun e => hg q e rfl
        refine ⟨.inr (.inr ⟨S.flagAt _ (D.P.pt_mem i) k t, fun e =>
          (D.mem_iff_of_not_sameSector h i k t).1 e hφ, i, rfl⟩), Subtype.ext ?_⟩
        simp [oppositeFlag, twinPlace, flagAt]
      · exact ⟨.inr (.inl ⟨φ, hφ⟩), rfl⟩
    · have hxS : x ∈ S.pts := piecePts_subset _ hx
      by_cases hA : S.flagAt x hxS k t ∈ D.A
      · exact ⟨.inl (.inl ⟨_, hA⟩), Subtype.ext rfl⟩
      · obtain ⟨i, rfl⟩ := D.exists_pt_eq hx hxS hA
        exact ⟨.inl (.inr ⟨_, hA, i, rfl⟩), Subtype.ext rfl⟩

/-- The flags of the surface, told apart. -/
noncomputable def oppositeFlags :
    (D.A ⊕ D.outFlags) ⊕ ((D.Bᶜ : Set (R.Flag S.pts)) ⊕ D.outFlags) ≃
      R.Flag (D.oppositeSurface h).pts :=
  Equiv.ofBijective _ (D.oppositeFlag_bijective h)

/-- A copied chord. -/
theorem newMate_copy {φ : R.Flag S.pts} {x : Fin n × ℤ}
    (e : φ.1.2.1 = .inl x) (hc : x ∈ S.chordPts D.A φ.1.1) :
    (D.oppositeSurface h).mate φ.1.1 (D.copyPlace φ).2.1 = (D.copyPlace (S.changeEnd φ)).2.1 := by
  obtain ⟨y, hy, hxy⟩ := exists_mate_chordPts D.pieceA hc
  have hfresh : ∀ z ∈ S.chordPts D.A φ.1.1,
      (D.oppositeReplacement h).image z = shift (.inl z) (D.dir z) := fun z hz =>
    if_pos (mem_piecePts.2 ⟨_, hz⟩)
  have := (Replacement.IsChord.copied (D := D.oppositeReplacement h) x y hc hy hxy).newMate_eq
  rw [hfresh x hc, hfresh y hy] at this
  simpa [copyPlace, e, changeEnd_val, hxy, oppositeSurface, Replacement.result] using this

/-- **The chord at a copy** is the copy of the chord. -/
theorem changeEnd_copy (φ : D.A) :
    (D.oppositeSurface h).changeEnd (D.oppositeFlags h (.inl (.inl φ))) =
      D.oppositeFlags h (.inl (.inl ⟨S.changeEnd φ.1, (D.pieceA.mem₀ _).2 φ.2⟩)) := by
  obtain ⟨x, -, e⟩ := D.exists_piecePts (.inl φ.2)
  have hc : x ∈ S.chordPts D.A φ.1.1.1 := by
    obtain ⟨⟨⟨k, p, b⟩, hp⟩, hφ⟩ := φ
    obtain rfl : p = .inl x := e
    exact mem_chordPts.2 ⟨(R.inl_mem_levelPts S.pts k).1 hp.1, b, hφ⟩
  refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ rfl))
  exact D.newMate_copy h e hc

omit [NeZero n] in
/-- The partners of the ends of a chord along the path are joined. -/
theorem mate_target {z : R.Flag S.pts} (hz : z ∈ D.outFlags)
    (hA : R.changePolygon S.pts z ∈ D.A) :
    S.mate z.1.1 (z.1.2.1.map D.target id) =
      (S.changeEnd z).1.2.1.map D.target id := by
  obtain ⟨i, hk, hp⟩ := D.exists_level_eq hz.1 hA
  have h₁ := D.Q.mate_pt i
  have h₂ := D.Q.mate_succ i
  rw [D.beside.level_eq] at h₁ h₂
  rcases hp with hp | hp
  · rw [changeEnd_val, hk, hp, D.P.mate_pt]
    simp [h₁]
  · rw [changeEnd_val, hk, hp, D.P.mate_succ]
    simp [h₂]

/-- **The chords along the path** on both sides. -/
theorem changeEnd_out {z : D.outFlags} (hA : R.changePolygon S.pts z.1 ∈ D.A) :
    (D.oppositeSurface h).changeEnd (D.oppositeFlags h (.inl (.inr z))) =
        D.oppositeFlags h (.inl (.inr (D.outEnd z))) ∧
      (D.oppositeSurface h).changeEnd (D.oppositeFlags h (.inr (.inr z))) =
        D.oppositeFlags h (.inr (.inr (D.outEnd z))) := by
  have he : (D.outEnd z).1 = S.changeEnd z.1 := congrArg Subtype.val (dif_pos hA)
  obtain ⟨x, -, e⟩ := D.exists_piecePts (.inr z.2)
  have hc : x ∈ S.chordPts D.A z.1.1.1 := by
    obtain ⟨⟨⟨k, p, b⟩, hp⟩, hz⟩ := z
    obtain rfl : p = .inl x := e
    have hx := (R.inl_mem_levelPts S.pts k).1 hp.1
    exact mem_chordPts.2 ⟨hx, !b, by rwa [← changePolygon_flagAt hx k b]⟩
  refine ⟨Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_)), Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))⟩
    <;> simp only [oppositeFlags, Equiv.ofBijective_apply, oppositeFlag, changeEnd_val, copyPlace,
      twinPlace, he]
  · exact D.newMate_copy h e hc
  · -- the chord along the second path stays
    obtain ⟨⟨⟨k, p, b⟩, hp⟩, hz, i, hi⟩ := z
    obtain rfl : p = .inl (D.P.pt i) := hi
    have hB : ¬ S.MemAt D.B k (D.Q.pt i) (!b) := fun hB =>
      (D.mem_iff_of_not_sameSector h i k (!b)).1
        (by rwa [← changePolygon_flagAt (D.P.pt_mem i) k b])
        ((memAt_iff_flagAt (D.Q.pt_mem i)).1 hB)
    have := (Replacement.IsChord.kept (D := D.oppositeReplacement h) (k := k) (.inl (D.Q.pt i))
      ((R.inl_mem_levelPts S.pts k).2 (D.Q.pt_mem i)) fun q hq e => by
        obtain rfl : D.Q.pt i = q := Sum.inl_injective e
        exact hB ((Finset.mem_filter.1 hq).2 (!b))).newMate_eq
    have hm := D.mate_target ⟨hz, i, rfl⟩ hA
    simp only [Sum.map_inl, D.target_pt] at hm ⊢
    rw [hm] at this
    simpa [changeEnd_val, oppositeSurface, Replacement.result] using this

/-- **A short chord** joins the two copies of a flag. -/
theorem changeEnd_turn {z : D.outFlags} (hA : R.changePolygon S.pts z.1 ∉ D.A) :
    (D.oppositeSurface h).changeEnd (D.oppositeFlags h (.inl (.inr z))) =
        D.oppositeFlags h (.inr (.inr z)) ∧
      (D.oppositeSurface h).changeEnd (D.oppositeFlags h (.inr (.inr z))) =
        D.oppositeFlags h (.inl (.inr z)) := by
  obtain ⟨⟨⟨k, p, b⟩, hp⟩, hz, i, hi⟩ := z
  obtain rfl : p = .inl (D.P.pt i) := hi
  have ht : D.P.pt i ∈ (D.oppositeReplacement h).turns k := by
    refine Finset.mem_sdiff.2 ⟨D.pt_mem_piecePts i, fun hc => ?_⟩
    obtain ⟨_, c, hc⟩ := mem_chordPts.1 hc
    by_cases hcb : c = b
    · exact hz (hcb ▸ hc)
    · obtain rfl : c = !b := by cases b <;> cases c <;> simp_all
      exact hA (by rwa [← changePolygon_flagAt (D.P.pt_mem i) k b] at hc)
  have h₁ := (Replacement.IsChord.turn (D := D.oppositeReplacement h) _ ht).newMate_eq
  have h₂ := (Replacement.IsChord.turn' (D := D.oppositeReplacement h) _ ht).newMate_eq
  exact ⟨Subtype.ext (Prod.ext rfl (Prod.ext h₁ rfl)), Subtype.ext (Prod.ext rfl (Prod.ext h₂ rfl))⟩

/-- **The chord at a flag that stays.** -/
theorem changeEnd_rest (φ : (D.Bᶜ : Set (R.Flag S.pts))) :
    (D.oppositeSurface h).changeEnd (D.oppositeFlags h (.inr (.inl φ))) =
      D.oppositeFlags h
        (.inr (.inl ⟨S.changeEnd φ.1, fun e => φ.2 ((D.pieceB.mem₀ _).1 e)⟩)) := by
  refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ rfl))
  exact (Replacement.IsChord.kept (D := D.oppositeReplacement h) φ.1.1.2.1 φ.1.2.1 fun q hq e =>
    φ.2 ((memAt_iff (φ := φ.1) (Prod.ext rfl (Prod.ext e rfl))).1
      ((Finset.mem_filter.1 hq).2 φ.1.1.2.2))).newMate_eq

/-- The change of the side on the parts. -/
noncomputable def sideParts :
    (D.A ⊕ D.outFlags) ⊕ ((D.Bᶜ : Set (R.Flag S.pts)) ⊕ D.outFlags) →
      (D.A ⊕ D.outFlags) ⊕ ((D.Bᶜ : Set (R.Flag S.pts)) ⊕ D.outFlags) :=
  Sum.map (Sum.map (fun φ => ⟨R.changeSide S.pts φ.1, (D.pieceA.mem₁ _).2 φ.2⟩) D.outSide)
    (Sum.map (fun φ => ⟨R.changeSide S.pts φ.1, fun e => φ.2 ((D.pieceB.mem₁ _).1 e)⟩) D.outSide)

/-- **The change of the side** keeps the parts. -/
theorem changeSide_oppositeFlag (u) :
    R.changeSide (D.oppositeSurface h).pts (D.oppositeFlags h u) =
      D.oppositeFlags h (D.sideParts u) := by
  refine Subtype.ext ?_
  rcases u with (⟨⟨⟨k, p, b⟩, hp⟩, hφ⟩ | ⟨⟨⟨k, p, b⟩, hp⟩, hφ⟩) |
    (⟨⟨⟨k, p, b⟩, hp⟩, hφ⟩ | ⟨⟨⟨k, p, b⟩, hp⟩, hφ⟩) <;> rcases p with p | p <;> cases b <;>
    simp [oppositeFlags, oppositeFlag, sideParts, outSide, copyPlace, twinPlace, shift,
      Rim.changeSide_val, Rim.stepFlag]

end LowDimensionalTopology.Matching.Sheet.PiecePair
