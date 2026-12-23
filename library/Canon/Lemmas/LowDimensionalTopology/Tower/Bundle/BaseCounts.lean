/-
The size of the patched base.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.ModelLabels
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.SpotCounts

/-!
# The size of the patched base

A disc of the patched base has three triangles for a corner, and the corners are as many as the
marked lifts up to a factor.  These are linear in the special flags, the defect and the
components; all other numbers of the patchwork are polynomial in the flags.

## Main results

* `LowDimensionalTopology.Tower.Bundle.FlagSurface.SplitForests.card_patch_le`: **the bounds.**
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower.Bundle

namespace FlagSurface.SplitForests

variable {Φ : Type} {B : FlagSurface Φ} (S : B.SplitForests)

open Classical in
/-- **The patched base has few triangles, and its maps have polynomially many pieces.** -/
theorem card_patch_le [Fintype Φ] [Fintype B.CellPoint]
    [Fintype B.Point] [DecidableEq B.Point] [DecidableEq B.Spot]
    [Fintype (Bool × B.Component)] [DecidableEq (Bool × B.Component)]
    {n : ℕ} {L : ProductLabels B n} {Ml : List (List ℕ)}
    (hS : ((S.T ∪ S.F)ᶜ.ncard : ℤ) ≤ B.eulerDefect + 2 * Nat.card B.Component)
    {l : Bool × B.Component → List B.Point} {P : Set B.Spot}
    (hpw : IsPatchwork Prod.fst S.treeTriangles l P)
    (hP : ∀ g ∈ P, g ∈ S.cutSpots ∨ g ∈ heads l ∨
      ∃ p, L.IsSpecialCell Ml p ∧ B.spotCells g = {p}) :
    3 * (patchTriangles Prod.fst l P).card + 1 ≤ 10000 * ({φ | ∃ k, L.IsSpecial Ml k φ}.ncard +
        B.eulerDefect.toNat + Nat.card B.Component + 1) ∧
      ∀ Lt : Bool × B.Component → ℕ,
        (∀ t, Lt t ≤ ((S.treeTriangles t).ncard + 1) * ((l t).length + 1) *
          (3 * (corners Prod.fst l P t).length + 1)) →
        (∑ t, ((S.treeTriangles t).ncard + (ringTriangles (corners Prod.fst l P t)).card)) *
          (∑ t, Lt t) ≤ (Fintype.card Φ + 2) ^ 40 := by
  have hg := hpw.glued
  constructor
  · -- few triangles
    set A := {φ | ∃ k, L.IsSpecial Ml k φ}.ncard
    have hl : ∀ t, ∀ w ∈ l t, w ∈ vertsOf (S.treeTriangles t) := fun t w hw => by
      obtain ⟨z, ⟨e, he, rfl⟩, hwz⟩ := exists_cyclicSide hw
      obtain ⟨σ, hσ, hsub⟩ := hpw.edge t {e.1, e.2} ⟨e, he, rfl⟩
      exact ⟨σ, hσ, hsub (by simpa using hwz)⟩
    have hcells : {p | L.IsSpecialCell Ml p}.ncard ≤ 3 * A := by
      calc {p | L.IsSpecialCell Ml p}.ncard
          ≤ ((fun q : Φ × Fin 3 => (⟨q.2, B.cellOf q.2 q.1⟩ : B.CellPoint)) ''
              ({φ | ∃ k, L.IsSpecial Ml k φ} ×ˢ univ)).ncard := by
            refine ncard_le_ncard (fun p hp => ?_) (toFinite _)
            obtain ⟨k, c⟩ := p
            obtain ⟨φ, hc, hφ⟩ := hp
            obtain rfl : B.cellOf k φ = c := hc
            exact ⟨(φ, k), ⟨⟨k, hφ⟩, mem_univ _⟩, rfl⟩
        _ ≤ _ := (ncard_image_le (toFinite _)).trans (by
            rw [ncard_prod, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin, mul_comm])
    have hmarked := S.sum_markedLifts_le (L.IsSpecialCell Ml) l hg.nodup hl hP
    have hcard : (patchTriangles Prod.fst l P).card ≤
        ∑ t, 9 * ((l t).filter fun w => decide (w.1 ∈ P)).length := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun t _ => ?_)
      refine Finset.card_image_le.trans ((card_ringTriangles_le _).trans ?_)
      rw [show (9 : ℕ) = 3 * 3 from rfl, mul_assoc]
      refine Nat.mul_le_mul_left 3 ?_
      convert hg.length_corners_le t
    rw [← Finset.mul_sum] at hcard
    omega
  intro Lt hLt
  -- polynomially many pieces
  obtain ⟨htree, hpoint, hidx⟩ := S.card_le_flags
  set N := Fintype.card Φ
  set p := N + 2
  have hlen : ∀ t, (l t).length ≤ p ^ 4 := fun t =>
    ((hg.nodup t).length_le_card).trans (hpoint.trans (Nat.pow_le_pow_left (by omega) 4))
  have hcor : ∀ t, (corners Prod.fst l P t).length ≤ p ^ 4 := fun t =>
    (List.length_filter_le _ _).trans (hlen t)
  have hp4 : 1 ≤ p ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hple : p ≤ p ^ 4 := Nat.le_self_pow (by norm_num) p
  have h1 : ∑ t, ((S.treeTriangles t).ncard + (ringTriangles (corners Prod.fst l P t)).card) ≤
      14 * p ^ 5 := by
    refine (Finset.sum_le_card_nsmul _ _ (7 * p ^ 4) fun t _ => ?_).trans ?_
    · have := htree t
      have := (card_ringTriangles_le (corners Prod.fst l P t)).trans
        (Nat.mul_le_mul_left 3 (hcor t))
      omega
    · rw [smul_eq_mul, Finset.card_univ]
      calc _ ≤ 2 * p * (7 * p ^ 4) := Nat.mul_le_mul_right _ (hidx.trans (by omega))
        _ = _ := by ring
  have h2 : ∑ t, Lt t ≤ 80 * p ^ 10 := by
    refine (Finset.sum_le_card_nsmul _ _ (40 * p ^ 9) fun t _ => (hLt t).trans ?_).trans ?_
    · calc _ ≤ 5 * p * (2 * p ^ 4) * (4 * p ^ 4) := by
            gcongr
            · have := htree t; omega
            · have := hlen t; omega
            · have := hcor t; omega
        _ = _ := by ring
    · rw [smul_eq_mul, Finset.card_univ]
      calc _ ≤ 2 * p * (40 * p ^ 9) := Nat.mul_le_mul_right _ (hidx.trans (by omega))
        _ = _ := by ring
  calc _ ≤ 14 * p ^ 5 * (80 * p ^ 10) := Nat.mul_le_mul h1 h2
    _ ≤ 2 ^ 25 * p ^ 15 := by rw [mul_mul_mul_comm, ← pow_add]; gcongr; norm_num
    _ ≤ p ^ 25 * p ^ 15 := by gcongr; omega
    _ = _ := (pow_add _ _ _).symm

end FlagSurface.SplitForests

end LowDimensionalTopology.Tower.Bundle
