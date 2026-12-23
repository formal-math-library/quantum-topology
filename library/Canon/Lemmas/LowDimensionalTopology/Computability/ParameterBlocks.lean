/-
Independent blocks of parameters of linear systems, put side by side.
-/
import Canon.Lemmas.LowDimensionalTopology.Computability.AffineMatrices

/-!
# Blocks of parameters

Systems with their own parameters are put side by side: the block `v` reads the parameters beyond
the widths of the blocks before it.  Any choice of parameters for the blocks comes from one
vector, as long as no form of a block is longer than its width.

## Main definitions

* `LowDimensionalTopology.AffineGluing.offset`, `LowDimensionalTopology.AffineGluing.blockRows`.

## Main results

* `LowDimensionalTopology.AffineGluing.exists_joined_parameters`.
* `LowDimensionalTopology.AffineGluing.solves_blockRows_iff`.
-/

open Computability Computability.IntegerSystem Finset

namespace LowDimensionalTopology.AffineGluing

/-- A block: its number of parameters and its equations. -/
abbrev Block : Type := ℕ × List (List ℤ × ℤ)

/-- The number of parameters before the block `v`. -/
def offset (bs : List Block) (v : ℕ) : ℕ :=
  ((bs.take v).map Prod.fst).sum

/-- The equations of all blocks, each on its own parameters. -/
def blockRows (bs : List Block) : List (List ℤ × ℤ) :=
  (List.range bs.length).flatMap fun v => (bs.getD v (0, [])).2.map (shift (offset bs v))

/-- The first parameters, padded with zeros. -/
def padded (w : ℕ) (x : List ℤ) : List ℤ :=
  (List.range w).map fun j => x.getD j 0

/-- Padding does not change the value of a form that is short enough. -/
theorem eval_padded {w : ℕ} {a : List ℤ} (h : a.length ≤ w) (x : List ℤ) :
    eval a (padded w x) = eval a x := by
  refine sum_congr rfl fun j hj => ?_
  rw [List.getD_eq_getElem (padded w x) 0 (by simpa [padded] using (mem_range.1 hj).trans_le h)]
  simp [padded]

/-- **Parameters of the blocks come from one vector.** -/
theorem exists_joined_parameters (bs : List Block) (xs : ℕ → List ℤ) :
    ∃ x : List ℤ, ∀ v < bs.length, ∀ a : List ℤ, a.length ≤ (bs.getD v (0, [])).1 →
      eval a (x.drop (offset bs v)) = eval a (xs v) := by
  induction bs generalizing xs with
  | nil => exact ⟨[], fun v hv => absurd hv (Nat.not_lt_zero v)⟩
  | cons b bs ih =>
    obtain ⟨y, hy⟩ := ih fun v => xs (v + 1)
    refine ⟨padded b.1 (xs 0) ++ y, fun v hv a ha => ?_⟩
    obtain _ | v := v
    · rw [List.getD_cons_zero] at ha
      rw [show offset (b :: bs) 0 = 0 from rfl, List.drop_zero,
        eval_append (by simpa [padded] using ha), eval_padded ha]
    · rw [List.getD_cons_succ] at ha
      rw [show offset (b :: bs) (v + 1) = b.1 + offset bs v by simp [offset],
        ← List.drop_drop, List.drop_left' (by simp [padded])]
      exact hy v (by simpa using hv) a ha

/-- **The equations of all blocks hold exactly when each block holds on its own parameters.** -/
theorem solves_blockRows_iff (bs : List Block) (x : List ℤ) :
    (∀ e ∈ blockRows bs, eval e.1 x = e.2) ↔
      ∀ v < bs.length, ∀ e ∈ (bs.getD v (0, [])).2, eval e.1 (x.drop (offset bs v)) = e.2 := by
  simp only [blockRows, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · intro h v hv e he
    have := h _ ⟨v, hv, e, he, rfl⟩
    rwa [eval_shift] at this
  · rintro h _ ⟨v, hv, e, he, rfl⟩
    rw [eval_shift]
    exact h v hv e he

section Computability

open Primrec

/-- The offset of a block is primitive recursive. -/
theorem primrec_offset : Primrec₂ offset := by
  have h : Primrec fun p : List Block × ℕ => (p.1.take p.2).map Prod.fst :=
    list_map (list_take.comp Primrec.snd Primrec.fst) (fst.comp Primrec.snd).to₂
  have h' : Primrec fun p : List Block × ℕ => offset p.1 p.2 :=
    (list_foldr h (Primrec.const 0) (nat_add.comp (fst.comp snd) (snd.comp snd)).to₂).of_eq
      fun p => by simp [offset, List.sum_eq_foldr]
  exact h'.to₂

/-- The equations of all blocks are primitive recursive. -/
theorem primrec_blockRows : Primrec blockRows := by
  refine list_flatMap (list_range.comp list_length) ?_
  exact (list_map (snd.comp ((list_getD ((0, []) : Block)).comp fst snd))
    (primrec_shift.comp (primrec_offset.comp (fst.comp fst) (snd.comp fst)) Primrec.snd).to₂).to₂

end Computability

end LowDimensionalTopology.AffineGluing
