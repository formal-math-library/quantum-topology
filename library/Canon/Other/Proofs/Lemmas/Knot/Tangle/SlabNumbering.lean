import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabBand
import Mathlib.Data.Fintype.Sort
import Mathlib.Order.Preorder.Finite
import Mathlib.Topology.Order.IntermediateValue

/-!
# The numbering of the ends of a slab band

The ends are numbered on each face in the order of their first coordinates; such a numbering
exists, is unique, and stays the same along a family in which these coordinates stay distinct on
each face.
-/

noncomputable section

open scoped ContDiff
open Set Function

namespace Canon

variable {n m : ℕ} {ι : Type*}

/-- `e` numbers the ends on the two faces, given by `top`, in the order of `X`. -/
structure IsEndNumbering (top : ι → Bool) (X : ι → ℝ) (e : ι ≃ Fin n ⊕ Fin m) : Prop where
  isRight_eq : ∀ p, (e p).isRight = top p
  bottom_strictMono : StrictMono fun j => X (e.symm (.inl j))
  top_strictMono : StrictMono fun j => X (e.symm (.inr j))

/-- Ends with distinct coordinates on each face are numbered in their order. -/
theorem exists_isEndNumbering [Fintype ι] {top : ι → Bool} {X : ι → ℝ}
    (hX : ∀ p q, top p = top q → X p = X q → p = q) :
    ∃ (n m : ℕ) (e : ι ≃ Fin n ⊕ Fin m), IsEndNumbering top X e := by
  classical
  let B : Type _ := {p // top p = false}
  let T : Type _ := {p // ¬ top p = false}
  let _ : LinearOrder B := LinearOrder.lift' (fun p : B => X p.1) fun p q h =>
    Subtype.ext (hX p.1 q.1 (p.2.trans q.2.symm) h)
  let _ : LinearOrder T := LinearOrder.lift' (fun p : T => X p.1) fun p q h =>
    Subtype.ext (hX p.1 q.1 (by rw [eq_true_of_ne_false p.2, eq_true_of_ne_false q.2]) h)
  let f := monoEquivOfFin B rfl
  let g := monoEquivOfFin T rfl
  refine ⟨_, _, (Equiv.sumCompl _).symm.trans (Equiv.sumCongr f.toEquiv.symm g.toEquiv.symm),
    fun p => ?_, fun j k h => ?_, fun j k h => ?_⟩
  · by_cases hp : top p = false
    · simp [Equiv.sumCompl_symm_apply_of_pos (p := fun p => top p = false) hp, hp]
    · simp [Equiv.sumCompl_symm_apply_of_neg (p := fun p => top p = false) hp,
        eq_true_of_ne_false hp]
  · exact f.lt_iff_lt.2 h
  · exact g.lt_iff_lt.2 h

/-- Numberings that agree on the faces have as many ends on each: one has no more than the other. -/
lemma endCount_le_of_isRight_eq {n' m' : ℕ} {top : ι → Bool} {e₁ : ι ≃ Fin n ⊕ Fin m}
    {e₂ : ι ≃ Fin n' ⊕ Fin m'} (h₁ : ∀ p, (e₁ p).isRight = top p)
    (h₂ : ∀ p, (e₂ p).isRight = top p) : n ≤ n' ∧ m ≤ m' := by
  have hl : ∀ j, ∃ k, e₂ (e₁.symm (.inl j)) = .inl k := fun j => by
    have := h₂ (e₁.symm (.inl j))
    rw [← h₁, e₁.apply_symm_apply] at this
    exact Sum.isLeft_iff.1 (Sum.not_isRight.1 (by rw [this]; simp))
  have hr : ∀ j, ∃ k, e₂ (e₁.symm (.inr j)) = .inr k := fun j => by
    have := h₂ (e₁.symm (.inr j))
    rw [← h₁, e₁.apply_symm_apply] at this
    exact Sum.isRight_iff.1 (by simpa using this)
  choose f hf using hl
  choose g hg using hr
  constructor
  · simpa using Fintype.card_le_of_injective f fun x y h => Sum.inl_injective
      (e₁.symm.injective (e₂.injective ((hf x).trans ((congrArg _ h).trans (hf y).symm))))
  · simpa using Fintype.card_le_of_injective g fun x y h => Sum.inr_injective
      (e₁.symm.injective (e₂.injective ((hg x).trans ((congrArg _ h).trans (hg y).symm))))

variable {top top' : ι → Bool} {X X' : ι → ℝ} {e : ι ≃ Fin n ⊕ Fin m}

/-- The numbering is unique. -/
theorem IsEndNumbering.unique {e' : ι ≃ Fin n ⊕ Fin m} (h : IsEndNumbering top X e)
    (h' : IsEndNumbering top X e') : e = e' := by
  have hl : ∀ j, ∃ k, e' (e.symm (.inl j)) = .inl k := fun j => by
    have := h'.isRight_eq (e.symm (.inl j))
    rw [← h.isRight_eq, e.apply_symm_apply] at this
    exact Sum.isLeft_iff.1 (Sum.not_isRight.1 (by rw [this]; simp))
  have hr : ∀ j, ∃ k, e' (e.symm (.inr j)) = .inr k := fun j => by
    have := h'.isRight_eq (e.symm (.inr j))
    rw [← h.isRight_eq, e.apply_symm_apply] at this
    exact Sum.isRight_iff.1 (by simpa using this)
  choose f hf using hl
  choose g hg using hr
  have hfm : StrictMono f := fun j k hjk => h'.bottom_strictMono.lt_iff_lt.1 (by
    simp only [← hf, Equiv.symm_apply_apply]
    exact h.bottom_strictMono hjk)
  have hgm : StrictMono g := fun j k hjk => h'.top_strictMono.lt_iff_lt.1 (by
    simp only [← hg, Equiv.symm_apply_apply]
    exact h.top_strictMono hjk)
  refine Equiv.ext fun p => ?_
  obtain ⟨x, rfl⟩ := e.symm.surjective p
  rcases x with j | j
  · rw [e.apply_symm_apply, hf, hfm.eq_id]
    rfl
  · rw [e.apply_symm_apply, hg, hgm.eq_id]
    rfl

/-- A continuous family of coordinates, distinct on each face, has one numbering. -/
theorem IsEndNumbering.of_continuous {Y : ℝ → ι → ℝ} (hY : ∀ p, Continuous fun u => Y u p)
    (hne : ∀ u p q, top p = top q → Y u p = Y u q → p = q) {u₀ : ℝ}
    (h : IsEndNumbering top (Y u₀) e) (u : ℝ) : IsEndNumbering top (Y u) e := by
  have key : ∀ p q, top p = top q → Y u₀ p < Y u₀ q → Y u p < Y u q := by
    intro p q hpq hlt
    by_contra hle
    have hc : ContinuousOn (fun v => Y v q - Y v p) univ := ((hY q).sub (hY p)).continuousOn
    obtain ⟨v, -, hv⟩ := isPreconnected_univ.intermediate_value (mem_univ u) (mem_univ u₀) hc
      (show (0 : ℝ) ∈ Icc (Y u q - Y u p) (Y u₀ q - Y u₀ p) from
        ⟨by linarith [not_lt.1 hle], by linarith⟩)
    exact (ne_of_lt hlt) (congrArg (Y u₀) (hne v p q hpq (by linarith)))
  refine ⟨h.isRight_eq, fun j k hjk => key _ _ ?_ (h.bottom_strictMono hjk),
    fun j k hjk => key _ _ ?_ (h.top_strictMono hjk)⟩ <;>
    rw [← h.isRight_eq, ← h.isRight_eq] <;> simp

/-- Whether a boundary height is that of the upper face. -/
lemma tangleBoundaryPoint_two (x : Fin n ⊕ Fin m) :
    tangleBoundaryPoint x 2 = if x.isRight then (1 : ℝ) else 0 := by
  cases x <;> simp [tangleBoundaryPoint]

end Canon
