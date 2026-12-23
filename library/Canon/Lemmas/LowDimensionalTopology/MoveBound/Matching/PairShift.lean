/-
Exchanging the pieces of two paths side by side with the same sectors.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.GlueSaddles
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.PiecePair
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Tight

/-!
# Exchanging the pieces of parallel paths

When the discs of two paths side by side have the same sectors, a copy of the first disc can be put
in the place of the second. On a tight surface the first disc is then no lighter than the second,
and, when it is as light, it has no fewer flags away from bigons.

## Main definitions

* `LowDimensionalTopology.Matching.Sheet.PiecePair.toPieceShift`: the exchange of the two pieces.

## Main results

* `LowDimensionalTopology.Matching.Sheet.PiecePair.exists_exchange`: the surface after the exchange.
* `LowDimensionalTopology.Matching.Sheet.PiecePair.card_innerPts_le`: what tightness says.
-/

namespace LowDimensionalTopology.Matching.Sheet

open Equiv StateCircles FlagSurface NormalSurfaces.Knottedness

variable {n : ℕ} {R : Rim n} {S : Sheet R} {m : ℕ}

/-- The membership at a point is that of the flag there. -/
theorem memAt_iff_flagAt {K : Set (R.Flag S.pts)} {k : ZMod n} {x : Fin n × ℤ} {t : Bool}
    (hx : x ∈ S.pts) : S.MemAt K k x t ↔ S.flagAt x hx k t ∈ K :=
  memAt_iff rfl

/-- The other polygon at an interior point. -/
theorem changePolygon_flagAt {x : Fin n × ℤ} (hx : x ∈ S.pts) (k : ZMod n) (t : Bool) :
    R.changePolygon S.pts (S.flagAt x hx k t) = S.flagAt x hx k (!t) :=
  Subtype.ext (changePolygon_inl rfl)

/-- The frontier points of the piece of a path are the points of the path. -/
theorem Path.isFrontier_iff [NeZero n] (P : S.Path m) {K : Set (R.Flag S.pts)}
    (h₁ : ∀ x, R.changeSide S.pts x ∈ K ↔ x ∈ K)
    (hK : ∀ x, ¬ (x ∈ K ↔ R.changePolygon S.pts x ∈ K) ↔ x ∈ P.flags) {x : Fin n × ℤ} :
    S.IsFrontier K x ↔ ∃ i, P.pt i = x := by
  refine ⟨fun ⟨hx, ⟨k, t, h⟩, k', t', h'⟩ => ?_, ?_⟩
  · by_contra e
    push Not at e
    exact h' ((memAt_iff_flagAt hx).2 ((mem_iff_of_notMem_range P h₁ (fun y => (hK y).1) hx e
      k k' t t').1 ((memAt_iff_flagAt hx).1 h)))
  · rintro ⟨i, rfl⟩
    have h := (hK (S.flagAt _ (P.pt_mem i) (P.level i) true)).2 ⟨i, rfl, Or.inl rfl⟩
    rw [changePolygon_flagAt, ← memAt_iff_flagAt, ← memAt_iff_flagAt] at h
    refine ⟨P.pt_mem i, ?_⟩
    by_cases e : S.MemAt K (P.level i) (P.pt i) true
    · exact ⟨⟨_, _, e⟩, P.level i, !true, fun e' => h (iff_of_true e e')⟩
    · exact ⟨⟨P.level i, !true, Classical.not_not.1 fun e' => h (iff_of_false e e')⟩, _, _, e⟩

/-- The inner points of the piece of a path are those off the path. -/
theorem Path.isInnerPoint_iff [NeZero n] (P : S.Path m) {K : Set (R.Flag S.pts)}
    (h₁ : ∀ x, R.changeSide S.pts x ∈ K ↔ x ∈ K)
    (hK : ∀ x, ¬ (x ∈ K ↔ R.changePolygon S.pts x ∈ K) ↔ x ∈ P.flags) {x : Fin n × ℤ} :
    S.IsInnerPoint K x ↔ x ∈ S.innerPts P K := by
  refine ⟨fun h => mem_innerPts.2 ⟨mem_piecePts.2 ⟨0, mem_chordPts.2
    ⟨h.1, true, (memAt_iff_flagAt h.1).1 (h.2 0 true)⟩⟩,
      fun i e => h.not_isFrontier ((P.isFrontier_iff h₁ hK).2 ⟨i, e⟩)⟩, fun h => ?_⟩
  obtain ⟨_, hk⟩ := mem_piecePts.1 (mem_innerPts.1 h).1
  have hx := (mem_chordPts.1 hk).1
  exact ⟨hx, fun k t => (memAt_iff_flagAt hx).2
    (flagAt_mem_of_mem_innerPts h₁ (fun y => (hK y).1) h hx k t)⟩

namespace PiecePair

variable [NeZero n] (D : S.PiecePair m)

/-- The two pieces have the same sector at the start. -/
def SameSector : Prop :=
  S.flagAt (D.P.pt 0) (D.P.pt_mem 0) (D.P.level 0) true ∈ D.A ↔
    S.flagAt (D.Q.pt 0) (D.Q.pt_mem 0) (D.Q.level 0) true ∈ D.B

/-- **The exchange of the two pieces.** -/
noncomputable def toPieceShift (h : D.SameSector) : S.PieceShift where
  A := D.A
  B := D.B
  pieceA := D.pieceA
  pieceB := D.pieceB
  target := D.target
  source := D.source
  dir := D.dir
  target_mem x hx := by
    obtain ⟨i, rfl⟩ := (D.P.isFrontier_iff D.pieceA.mem₁ D.frontierA).1 hx
    exact ⟨(D.Q.isFrontier_iff D.pieceB.mem₁ D.frontierB).2 ⟨i, (D.target_pt i).symm⟩,
      by rw [D.target_pt, D.source_pt]⟩
  source_mem x hx := by
    obtain ⟨i, rfl⟩ := (D.Q.isFrontier_iff D.pieceB.mem₁ D.frontierB).1 hx
    exact ⟨(D.P.isFrontier_iff D.pieceA.mem₁ D.frontierA).2 ⟨i, (D.source_pt i).symm⟩,
      by rw [D.source_pt, D.target_pt]⟩
  sector x hx k t := by
    obtain ⟨i, rfl⟩ := (D.P.isFrontier_iff D.pieceA.mem₁ D.frontierA).1 hx
    rw [D.target_pt, memAt_iff_flagAt (D.P.pt_mem i), memAt_iff_flagAt (D.Q.pt_mem i)]
    exact (D.sector_iff i k t).2 h
  mate_target x hx k hk y hy := by
    rw [memAt_iff_flagAt hx.1, memAt_iff_flagAt hx.1] at hk
    have hf := (D.frontierA (S.flagAt x hx.1 k true)).1 (by rwa [changePolygon_flagAt])
    obtain ⟨i, hi, hp⟩ := hf
    obtain rfl : k = D.P.level i := hi
    have hQ := D.Q.mate_pt i
    have hQ' := D.Q.mate_succ i
    rw [D.beside.level_eq] at hQ hQ'
    rcases hp with hp | hp <;> obtain rfl := Sum.inl_injective hp
    · obtain rfl := Sum.inl_injective ((D.P.mate_pt i).symm.trans hy)
      rw [D.target_pt, D.target_pt, hQ]
    · obtain rfl := Sum.inl_injective ((D.P.mate_succ i).symm.trans hy)
      rw [D.target_pt, D.target_pt, hQ']
  dir_eq _ _ x _ := D.dir_eq x
  dir_mate k _ _ hx _ hy := D.dir_mate k hx.mem_pts hy
  adjacent x hx := by
    obtain ⟨i, rfl⟩ := (D.P.isFrontier_iff D.pieceA.mem₁ D.frontierA).1 hx
    rw [D.target_pt]
    exact D.adjacent i
  dir_target x hx k t ht := by
    obtain ⟨i, rfl⟩ := (D.P.isFrontier_iff D.pieceA.mem₁ D.frontierA).1 hx
    rw [D.target_pt] at ht ⊢
    exact D.dir_target (mem_piecePts.2 ⟨k, mem_chordPts.2
      ⟨ht.mem_pts, t, (memAt_iff_flagAt _).1 ht⟩⟩)

/-- **The surface after the exchange**: a disc when both pieces are discs. -/
theorem exists_exchange (h : D.SameSector) (hS : S.IsSpherical) (hc : S.IsConnected)
    (hAc : FlagSurface.IsConnected (S.changeEnd.subtypePerm D.pieceA.mem₀)
      ((R.changeSide S.pts).subtypePerm D.pieceA.mem₁)
      ((cutPerm _ S.isBorderedSurface.invol₂ D.A).subtypePerm (cutPerm_mem_iff _)))
    (hA₁ : eulerChar (S.changeEnd.subtypePerm D.pieceA.mem₀)
      ((R.changeSide S.pts).subtypePerm D.pieceA.mem₁)
      ((cutPerm _ S.isBorderedSurface.invol₂ D.A).subtypePerm (cutPerm_mem_iff _)) = 1)
    (hB₁ : eulerChar (S.changeEnd.subtypePerm D.pieceB.mem₀)
      ((R.changeSide S.pts).subtypePerm D.pieceB.mem₁)
      ((cutPerm _ S.isBorderedSurface.invol₂ D.B).subtypePerm (cutPerm_mem_iff _)) = 1) :
    ∃ S' : Sheet R, S'.IsSpherical ∧ S'.IsConnected ∧
      S'.weight + (S.innerPts D.Q D.B).card = S.weight + (S.innerPts D.P D.A).card ∧
      Nat.card S'.Saddle + Nat.card {x : D.B // ¬ S.InBigon x.1} =
        Nat.card S.Saddle + Nat.card {x : D.A // ¬ S.InBigon x.1} := by
  have hmeet : ∃ φ ∈ D.A, R.changePolygon S.pts φ ∉ D.A := by
    obtain ⟨hp, ⟨k, t, ht⟩, -⟩ :=
      (D.P.isFrontier_iff D.pieceA.mem₁ D.frontierA).2 ⟨0, rfl⟩
    have hf := (D.frontierA (S.flagAt _ (D.P.pt_mem 0) (D.P.level 0) true)).2
      ⟨0, rfl, Or.inl rfl⟩
    by_cases e : S.flagAt _ (D.P.pt_mem 0) (D.P.level 0) true ∈ D.A
    · exact ⟨_, e, fun e' => hf (iff_of_true e e')⟩
    · refine ⟨_, Classical.not_not.1 fun e' => hf (iff_of_false e e'), ?_⟩
      rwa [S.isBorderedSurface.invol₂]
  have key : ∀ (P : S.Path m) (K : Set (R.Flag S.pts))
      (h₁ : ∀ x, R.changeSide S.pts x ∈ K ↔ x ∈ K)
      (hK : ∀ x, ¬ (x ∈ K ↔ R.changePolygon S.pts x ∈ K) ↔ x ∈ P.flags),
      {x | S.IsInnerPoint K x}.ncard = (S.innerPts P K).card := fun P K h₁ hK => by
    rw [← Set.ncard_coe_finset]
    exact congrArg Set.ncard (Set.ext fun x => P.isInnerPoint_iff h₁ hK)
  refine ⟨(D.toPieceShift h).surface,
    (D.toPieceShift h).isSpherical_surface hS hc hAc hmeet hA₁ hB₁,
    (D.toPieceShift h).isConnected_surface hc hAc hmeet, ?_,
    (D.toPieceShift h).card_saddle_surface⟩
  rw [← key D.P D.A D.pieceA.mem₁ D.frontierA, ← key D.Q D.B D.pieceB.mem₁ D.frontierB]
  exact (D.toPieceShift h).weight_surface

/-- **On a tight surface the copied disc is no lighter, and if as light has no fewer flags away
from bigons.** -/
theorem card_innerPts_le (h : D.SameSector) (hS : S.IsTight)
    (hAc : FlagSurface.IsConnected (S.changeEnd.subtypePerm D.pieceA.mem₀)
      ((R.changeSide S.pts).subtypePerm D.pieceA.mem₁)
      ((cutPerm _ S.isBorderedSurface.invol₂ D.A).subtypePerm (cutPerm_mem_iff _)))
    (hA₁ : eulerChar (S.changeEnd.subtypePerm D.pieceA.mem₀)
      ((R.changeSide S.pts).subtypePerm D.pieceA.mem₁)
      ((cutPerm _ S.isBorderedSurface.invol₂ D.A).subtypePerm (cutPerm_mem_iff _)) = 1)
    (hB₁ : eulerChar (S.changeEnd.subtypePerm D.pieceB.mem₀)
      ((R.changeSide S.pts).subtypePerm D.pieceB.mem₁)
      ((cutPerm _ S.isBorderedSurface.invol₂ D.B).subtypePerm (cutPerm_mem_iff _)) = 1) :
    (S.innerPts D.Q D.B).card ≤ (S.innerPts D.P D.A).card ∧
      ((S.innerPts D.P D.A).card = (S.innerPts D.Q D.B).card →
        Nat.card {x : D.B // ¬ S.InBigon x.1} ≤ Nat.card {x : D.A // ¬ S.InBigon x.1}) := by
  obtain ⟨S', hS', -, hw, hn⟩ :=
    D.exists_exchange h hS.isMinimal.1 hS.isConnected hAc hA₁ hB₁
  have := hS.isMinimal.2 S' hS'
  refine ⟨by omega, fun e => ?_⟩
  have := hS.saddle_le S' hS' (by omega)
  omega

end PiecePair

end LowDimensionalTopology.Matching.Sheet
