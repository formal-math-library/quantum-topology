/-
The grid side of exchanging two levels along a chord.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Commute
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.GridRim
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridMoves.GeneralisedExchange

/-!
# Exchanging levels on grid diagrams

The rows of a grid diagram at two successive levels whose arcs lie on the two sides of a chord are
not interleaved, so they may commute.  The rim with the levels exchanged is one of the diagram with
the rows exchanged.

## Main results

* `LowDimensionalTopology.Matching.Rim.IsRimOf.swapLevels`: the rim after exchanging two rows.
* `LowDimensionalTopology.Matching.Sheet.Split.exists_commute_grid`: the exchange with the commutation.
-/

namespace LowDimensionalTopology.Matching

open Equiv Grid Grid.Diagram GridMoves

variable {n : ℕ}

namespace Rim

variable {R : Rim n}

/-- Exchanging two successive rows goes with exchanging their levels. -/
theorem IsRimOf.swapLevels {G : Diagram n} (h : R.IsRimOf G) {k : ZMod n} (hA : R.Apart k)
    {r r' : Fin n} (hr : ((r.val : ℕ) : ZMod n) = k) (hr' : ((r'.val : ℕ) : ZMod n) = k + 1) :
    (R.swapLevels k hA).IsRimOf (relabelRows G (swap r r')) := by
  have key : ∀ (z : ℤ) (x : Fin n), (z : ZMod n) = ((x.val : ℕ) : ZMod n) →
      (shiftLevel k z : ZMod n) = (((swap r r' x).val : ℕ) : ZMod n) := fun z x e => by
    rw [shiftLevel_cast, e, ← hr', ← hr]
    exact natCast_val_injective.swap_apply r r' x
  exact ⟨hi_lt_swapLevels hA h.hi_lt, fun s => (h.rows s).imp
    (fun a => ⟨key _ _ a.1, key _ _ a.2⟩) fun a => ⟨key _ _ a.1, key _ _ a.2⟩⟩

/-- A chord between two gaps separates the vertices of one block from the others. -/
theorem side_eq_true_iff_inBlock (u v : Fin n × ℤ) (s : Fin n) :
    R.side (.inl u) (.inl v) (.inr (s, 0)) = true ↔
      InBlock (min (u.1 : ℕ) v.1 + 1) (max (u.1 : ℕ) v.1 + 1) s := by
  simp only [side, key, Prod.Lex.toLex_lt_toLex, InBlock, bne_iff_ne, ne_eq, decide_eq_decide]
  omega

end Rim

variable {R : Rim n}

/-- The columns of the decorations of a row lie on the side of the arc at its level. -/
theorem Rim.IsRimOf.side_row {G : Diagram n} (h : R.IsRimOf G) {u v : Fin n × ℤ} {β : Bool}
    {k : ZMod n} {r : Fin n} (hr : ((r.val : ℕ) : ZMod n) = k)
    (hside : ∀ s, ((R.lo s : ZMod n) = k ∨ (R.hi s : ZMod n) = k) →
      R.side (.inl u) (.inl v) (.inr (s, 0)) = β) :
    R.side (.inl u) (.inl v) (.inr (G.O.symm r, 0)) = β ∧
      R.side (.inl u) (.inl v) (.inr (G.X.symm r, 0)) = β := by
  constructor
  · exact hside _ ((h.eq_lo_or_eq_hi _ (r := r) (Or.inl (by simp))).imp
      (fun e => e.symm.trans hr) fun e => e.symm.trans hr)
  · exact hside _ ((h.eq_lo_or_eq_hi _ (r := r) (Or.inr (by simp))).imp
      (fun e => e.symm.trans hr) fun e => e.symm.trans hr)

/-- **The levels are exchanged along with a commutation**, in a diagram whose rows are counted
from any row. -/
theorem Sheet.Split.exists_commute_grid [NeZero n] {S : Sheet R} {k : ZMod n} {u v : Fin n × ℤ}
    {α : Bool} (h : S.Split k u v α) (hS : S.IsSpherical) {H : Diagram n} {K : Fin n}
    (hR : R.IsRimOf (relabelRows H (finCycle K))) {i i' : Fin n} (hi : i'.val = i.val + 1)
    (hk : ((i.val : ℕ) : ZMod n) + ((K.val : ℕ) : ZMod n) = k) :
    ∃ (S' : Sheet (R.swapLevels k h.apart)) (H' : Diagram n), S'.pts = S.pts ∧ S'.IsSpherical ∧
      (R.swapLevels k h.apart).IsRimOf (relabelRows H' (finCycle K)) ∧ H.IsCommutation H' ∧
      S'.mate k (.inl u) = .inl v ∧ S'.mate (k + 1) (.inl u) = .inl v ∧
      ∀ j, j ≠ k → j ≠ k + 1 → S'.mate j = S.mate j := by
  obtain ⟨S', hpts, hsph, hm, hm', hlev⟩ := h.exists_commute hS
  have cast : ∀ a : Fin n, (((finCycle K a).val : ℕ) : ZMod n) =
      ((a.val : ℕ) : ZMod n) + ((K.val : ℕ) : ZMod n) := fun a => by
    rw [finCycle_apply, Fin.val_add, ZMod.natCast_mod, Nat.cast_add]
  have hk' : (((finCycle K i).val : ℕ) : ZMod n) = k := (cast i).trans hk
  have hk₁ : (((finCycle K i').val : ℕ) : ZMod n) = k + 1 := by
    rw [cast, hi, Nat.cast_succ, add_right_comm, hk]
  refine ⟨S', relabelRows H (swap i i'), hpts, hsph, ?_, ?_, hm, hm', hlev⟩
  · have e : relabelRows (relabelRows H (swap i i')) (finCycle K) =
        relabelRows (relabelRows H (finCycle K)) (swap (finCycle K i) (finCycle K i')) := by
      ext1 <;> simp only [relabelRows, ← mul_assoc, mul_swap_eq_swap_mul]
    exact e ▸ hR.swapLevels h.apart hk' hk₁
  refine Or.inr ⟨i, i', by simp [Fin.lt_def, hi], hi.le, ?_, rfl, rfl⟩
  have rows := hR.side_row hk' h.side_first
  have rows' := hR.side_row hk₁ h.side_second
  simp only [relabelRows, ← Perm.inv_def, mul_inv_rev, Perm.coe_mul, Function.comp_apply,
    Perm.coe_inv] at rows rows'
  rw [Equiv.symm_apply_apply (finCycle K)] at rows rows'
  have hne : ∀ r, H.O.symm r ≠ H.X.symm r := fun r e =>
    H.O_ne_X (H.O.symm r) (by rw [apply_symm_apply, e, apply_symm_apply])
  have out : ∀ {s}, R.side (.inl u) (.inl v) (.inr (s, 0)) = false →
      ¬ InBlock (min (u.1 : ℕ) v.1 + 1) (max (u.1 : ℕ) v.1 + 1) s := fun e g => by
    rw [(R.side_eq_true_iff_inBlock u v _).2 g] at e
    simp at e
  cases α
  · exact (onOneArc_of_block ((R.side_eq_true_iff_inBlock u v _).1 rows'.1)
      ((R.side_eq_true_iff_inBlock u v _).1 rows'.2) (out rows.1) (out rows.2) (hne _) (hne _)).2
  · exact (onOneArc_of_block ((R.side_eq_true_iff_inBlock u v _).1 rows.1)
      ((R.side_eq_true_iff_inBlock u v _).1 rows.2) (out rows'.1) (out rows'.2) (hne _) (hne _)).1

end LowDimensionalTopology.Matching
