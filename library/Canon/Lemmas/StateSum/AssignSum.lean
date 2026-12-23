/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Sums over assignments of values to some points

State sums on spaces whose cells are only known as points, such as glued systems of tetrahedra,
sum over the ways to give the points of a finite set values in prescribed finite sets.

## Main definitions

* `StateSum.assignSum`: the sum over the assignments that agree with a given one off the set.

## Main results

* `StateSum.assignSum_union`: two disjoint sets in turn.
* `StateSum.assignSum_image`: points named by indices give a sum over a finite product.
-/

noncomputable section

open scoped Classical

namespace StateSum

variable {W J M : Type*} [AddCommMonoid M] (col : W → Finset J)

/-- The sum of `F` over the assignments that take at every point `x` of `E` a value in `col x` and
agree with `b` elsewhere. -/
def assignSum (E : Finset W) (b : W → J) (F : (W → J) → M) : M :=
  ∑ f ∈ E.pi col, F fun x => if h : x ∈ E then f x h else b x

variable {col}

/-- Only the values on such assignments matter. -/
theorem assignSum_congr {E : Finset W} {b : W → J} {F F' : (W → J) → M}
    (h : ∀ χ, (∀ x ∈ E, χ x ∈ col x) → (∀ x ∉ E, χ x = b x) → F χ = F' χ) :
    assignSum col E b F = assignSum col E b F' :=
  Finset.sum_congr rfl fun f hf => h _
    (fun x hx => by rw [dif_pos hx]; exact Finset.mem_pi.1 hf x hx) fun x hx => dif_neg hx

/-- Only the values of the starting assignment off the set matter. -/
theorem assignSum_congr_base {E : Finset W} {b b' : W → J} {F : (W → J) → M}
    (h : ∀ x ∉ E, b x = b' x) : assignSum col E b F = assignSum col E b' F := by
  refine Finset.sum_congr rfl fun f _ => congrArg F (funext fun x => ?_)
  split_ifs with hx
  exacts [rfl, h x hx]

/-- **Disjoint sets in turn.** -/
theorem assignSum_union {A B : Finset W} (hAB : Disjoint A B) (b : W → J) (F : (W → J) → M) :
    assignSum col (A ∪ B) b F = assignSum col A b fun χ => assignSum col B χ F := by
  unfold assignSum
  rw [← Finset.sum_product' (A.pi col) (B.pi col)]
  refine (Finset.sum_bij'
    (fun p _ x hx => if h : x ∈ A then p.1 x h else p.2 x ((Finset.mem_union.1 hx).resolve_left h))
    (fun f _ => (fun x hx => f x (Finset.mem_union_left B hx),
      fun x hx => f x (Finset.mem_union_right A hx)))
    (fun p hp => ?_) (fun f hf => ?_) (fun p hp => ?_) (fun f hf => ?_) fun p hp => ?_).symm
  · rw [Finset.mem_product, Finset.mem_pi, Finset.mem_pi] at hp
    refine Finset.mem_pi.2 fun x hx => ?_
    split_ifs with h
    exacts [hp.1 x h, hp.2 x _]
  · rw [Finset.mem_pi] at hf
    exact Finset.mem_product.2 ⟨Finset.mem_pi.2 fun x hx => hf x _,
      Finset.mem_pi.2 fun x hx => hf x _⟩
  · refine Prod.ext (funext fun x => funext fun hx => dif_pos hx) (funext fun x => funext fun hx => ?_)
    exact dif_neg (Finset.disjoint_right.1 hAB hx)
  · funext x hx
    split_ifs <;> rfl
  · refine congrArg F (funext fun x => ?_)
    by_cases hA : x ∈ A
    · simp [hA, Finset.disjoint_left.1 hAB hA]
    · by_cases hB : x ∈ B <;> simp [hA, hB]

/-- Only the value sets on the set matter. -/
theorem assignSum_congr_col {col' : W → Finset J} {E : Finset W} (h : ∀ x ∈ E, col x = col' x)
    (b : W → J) (F : (W → J) → M) : assignSum col E b F = assignSum col' E b F :=
  Finset.sum_bij' (fun f _ => f) (fun f _ => f)
    (fun f hf => Finset.mem_pi.2 fun x hx => h x hx ▸ Finset.mem_pi.1 hf x hx)
    (fun f hf => Finset.mem_pi.2 fun x hx => (h x hx).symm ▸ Finset.mem_pi.1 hf x hx)
    (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

/-- Two sums commute. -/
theorem assignSum_comm {V I : Type*} {col' : V → Finset I} (E : Finset W) (b : W → J)
    (E' : Finset V) (b' : V → I) (F : (W → J) → (V → I) → M) :
    (assignSum col E b fun χ => assignSum col' E' b' (F χ)) =
      assignSum col' E' b' fun s => assignSum col E b fun χ => F χ s :=
  Finset.sum_comm

/-- A factor passes through the sum. -/
theorem mul_assignSum {R : Type*} [NonUnitalNonAssocSemiring R] {E : Finset W} {b : W → J}
    (c : R) (F : (W → J) → R) :
    c * assignSum col E b F = assignSum col E b fun χ => c * F χ :=
  Finset.mul_sum _ _ _

/-- **Points named by indices.**  When `e` names the points of the set by the indices in `S`, the
sum is one over the families that take the values of the points on `S` and `ℓ` elsewhere. -/
theorem assignSum_image {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Finset W} {S : Finset ι}
    {e : ι → W} (he : Set.InjOn e S) (hE : S.image e = E) (col' : ι → Finset J)
    (hcol : ∀ i ∈ S, col (e i) = col' i) (ℓ : ι → J) {b : W → J} {F : (W → J) → M}
    {H : (ι → J) → M} (hFH : ∀ χ, (∀ x ∈ E, χ x ∈ col x) → (∀ x ∉ E, χ x = b x) →
      F χ = H fun i => if i ∈ S then χ (e i) else ℓ i) :
    assignSum col E b F =
      ∑ l ∈ Fintype.piFinset (fun i => if i ∈ S then col' i else {ℓ i}), H l := by
  subst hE
  have hex : ∀ x ∈ S.image e, ∃ i ∈ S, e i = x := fun x hx => Finset.mem_image.1 hx
  choose idx hidx hidx' using hex
  refine Finset.sum_bij'
    (fun f _ i => if h : i ∈ S then f (e i) (Finset.mem_image_of_mem e h) else ℓ i)
    (fun l _ x hx => l (idx x hx)) (fun f hf => ?_) (fun l hl => ?_) (fun f hf => ?_)
    (fun l hl => ?_) fun f hf => ?_
  · rw [Finset.mem_pi] at hf
    refine Fintype.mem_piFinset.2 fun i => ?_
    by_cases hi : i ∈ S
    · rw [dif_pos hi, if_pos hi, ← hcol i hi]
      exact hf _ _
    · rw [dif_neg hi, if_neg hi]
      exact Finset.mem_singleton_self _
  · rw [Fintype.mem_piFinset] at hl
    refine Finset.mem_pi.2 fun x hx => ?_
    have := hl (idx x hx)
    rwa [if_pos (hidx x hx), ← hcol _ (hidx x hx), hidx' x hx] at this
  · funext x hx
    have hcongr : ∀ (y : W) (hy : y ∈ S.image e), y = x → f y hy = f x hx := by
      rintro y hy rfl
      rfl
    exact (dif_pos (hidx x hx)).trans (hcongr _ _ (hidx' x hx))
  · funext i
    by_cases hi : i ∈ S
    · rw [dif_pos hi]
      exact congrArg l (he (hidx _ _) hi (hidx' _ _))
    · rw [dif_neg hi]
      have := Fintype.mem_piFinset.1 hl i
      rw [if_neg hi, Finset.mem_singleton] at this
      exact this.symm
  · rw [hFH _ (fun x hx => by rw [dif_pos hx]; exact Finset.mem_pi.1 hf x hx)
      fun x hx => dif_neg hx]
    refine congrArg H (funext fun i => ?_)
    by_cases hi : i ∈ S
    · rw [if_pos hi, dif_pos hi, dif_pos (Finset.mem_image_of_mem e hi)]
    · rw [if_neg hi, dif_neg hi]

end StateSum

end
