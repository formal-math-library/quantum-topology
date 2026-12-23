/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Closure.Interface
import Canon.Lemmas.Skein.Closure.PlusNormalClosure

/-!
# The edge numbers of a closure

Let `P` be a closure pattern of a labelling `side₀` of the sides of a family of ideal triangles.
The edge numbers of a closure (`Surface.ClosurePattern.IsClosed`) are `num b` on the boundary
side `b`, the numbers of the strands on the spines, `1` on the final sides and `0` on the folds.

Edge numbers `k` on the labels of the closure which are bounded on the sides of the triangles of
the fans by the numbers of strands `Surface.ClosurePattern.earNum`, which satisfy in every
triangle of a fan the inequality `k (side 2) ≤ k (side 0) + k (side 1)`, and which are `num b`
on every boundary side `b`, are those of a closure: in the ear `(b, j)` the `num b - j` points
of the side `2` are shared between the spine, with at most `num b - j - 1` points, and the
final side, with at most one.

## Main statements

* `Surface.ClosurePattern.isClosed_of_le`: edge numbers under the numbers of the fans, with
  the triangle inequalities in the fans and the right numbers on the boundary sides, are those
  of a closure.
* `Surface.ClosurePattern.isClosed_of_isPlusNormal`: the same for the edge numbers of a plus
  normal tangle of the closure, for which the triangle inequalities hold.
* `Surface.ClosurePattern.IsClosed.eq_of_old`: the edge numbers of a closure are determined by
  their values on the old labels.
-/

universe u t

open scoped Manifold ContDiff
open Set Skein

noncomputable section

namespace Surface

open IdealRealization

namespace ClosurePattern

variable {F : Type u} {E : Type t} {side₀ : F → Fin 3 → E} (P : ClosurePattern side₀)

/-- In an ear, edge numbers under the numbers of strands of the fans are at most the number of
strands on the spine and at most `1` on the final side, and the triangle inequality bounds the
number on the base by their sum. -/
theorem ear_le_of_le {k : P.Label → ℕ}
    (hle : ∀ y i, k (P.side (Sum.inr y) i) ≤ P.earNum y i)
    (htri : ∀ y : P.Ear,
      k (P.side (Sum.inr y) 2) ≤ k (P.side (Sum.inr y) 0) + k (P.side (Sum.inr y) 1))
    (x : P.End) :
    k (Label.spine x) ≤ P.num x.1 - x.2 - 1 ∧ k (Label.final (P.pair x)) ≤ 1 ∧
      k (P.earSide x.1 x.2.castSucc 2) ≤ k (Label.spine x) + k (Label.final (P.pair x)) := by
  have h0 := hle (P.earOf x) 0
  have h1 := hle (P.earOf x) 1
  have h2 := htri (P.earOf x)
  rw [earNum_earOf] at h0 h1
  simp only [side_inr, earSide_earOf_zero, earSide_earOf_one, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h0 h1 h2
  exact ⟨h0, h1, h2⟩

/-- Edge numbers under the numbers of strands of the fans, with the triangle inequality in
every ear and the number `num b` on every boundary side `b`, are the numbers of strands on the
spine and on the final side of every ear. -/
theorem spine_final_eq_of_le {k : P.Label → ℕ}
    (hle : ∀ y i, k (P.side (Sum.inr y) i) ≤ P.earNum y i)
    (htri : ∀ y : P.Ear,
      k (P.side (Sum.inr y) 2) ≤ k (P.side (Sum.inr y) 0) + k (P.side (Sum.inr y) 1))
    (hb : ∀ b : BoundarySide side₀, k (Label.old (side₀ b.1.1 b.1.2)) = P.num b)
    (b : BoundarySide side₀) (j : ℕ) (hj : j < P.num b) :
    k (Label.spine ⟨b, ⟨j, hj⟩⟩) = P.num b - j - 1 ∧
      k (Label.final (P.pair ⟨b, ⟨j, hj⟩⟩)) = 1 := by
  induction j with
  | zero =>
    obtain ⟨h0, h1, h2⟩ := P.ear_le_of_le hle htri ⟨b, ⟨0, hj⟩⟩
    have h3 : P.earSide b (⟨0, hj⟩ : Fin (P.num b)).castSucc 2 =
        Label.old (side₀ b.1.1 b.1.2) := by
      simp [earSide]
    simp only [h3, hb] at h2
    simp only at h0
    omega
  | succ j ih =>
    have hj' : j < P.num b := by omega
    obtain ⟨h0, h1, h2⟩ := P.ear_le_of_le hle htri ⟨b, ⟨j + 1, hj⟩⟩
    have h3 : P.earSide b (⟨j + 1, hj⟩ : Fin (P.num b)).castSucc 2 =
        Label.spine ⟨b, ⟨j, hj'⟩⟩ := by
      simp [earSide]
    simp only [h3, (ih hj').1] at h2
    simp only at h0
    omega

/-- **Closure type from the degree bound.**  Edge numbers `k` on the labels of the closure
which are at most the numbers of strands `earNum` on the sides of the triangles of the fans,
which satisfy the triangle inequality `k (side 2) ≤ k (side 0) + k (side 1)` in every triangle
of a fan, and which are `num b` on every boundary side `b`, are the edge numbers of a
closure. -/
theorem isClosed_of_le {k : P.Label → ℕ}
    (hle : ∀ y i, k (P.side (Sum.inr y) i) ≤ P.earNum y i)
    (htri : ∀ y : P.Ear,
      k (P.side (Sum.inr y) 2) ≤ k (P.side (Sum.inr y) 0) + k (P.side (Sum.inr y) 1))
    (hb : ∀ b : BoundarySide side₀, k (Label.old (side₀ b.1.1 b.1.2)) = P.num b) :
    P.IsClosed fun e => (k e : ℤ) := by
  refine ⟨fun b => congrArg Nat.cast (hb b), ?_, ?_, ?_⟩
  · rintro ⟨b, j, hj⟩
    have h := (P.spine_final_eq_of_le hle htri hb b j hj).1
    change ((k (Label.spine ⟨b, ⟨j, hj⟩⟩) : ℕ) : ℤ) = (P.num b : ℤ) - (j : ℕ) - 1
    omega
  · rintro ⟨s, ⟨b, j, hj⟩, rfl⟩
    have h := (P.spine_final_eq_of_le hle htri hb b j hj).2
    change ((k (Label.final (P.pair ⟨b, ⟨j, hj⟩⟩)) : ℕ) : ℤ) = 1
    rw [h, Nat.cast_one]
  · intro b
    have h := hle (P.cap b) 0
    rw [earNum_cap] at h
    simp only [side_inr, earSide_cap_zero, Matrix.cons_val_zero, Nat.le_zero] at h
    change ((k (Label.fold b) : ℕ) : ℤ) = 0
    rw [h, Nat.cast_zero]

/-- The edge numbers of a closure are determined by their values on the old labels. -/
theorem IsClosed.eq_of_old {k k' : P.Label → ℤ} (hk : P.IsClosed k) (hk' : P.IsClosed k')
    (h : ∀ e, k (Label.old e) = k' (Label.old e)) : k = k' := by
  funext l
  cases l with
  | old e => exact h e
  | spine x => rw [hk.2.1 x, hk'.2.1 x]
  | final s => rw [hk.2.2.1 s, hk'.2.2.1 s]
  | fold b => rw [hk.2.2.2 b, hk'.2.2.2 b]

variable [Finite F] [hs₀ : Fact (SideLeTwo side₀)]

/-- **Closure type of a plus normal tangle.**  Let `U` be a plus normal stated tangle of the
closure of type `(k, 0)`.  If `k` is at most the numbers of strands `earNum` on the sides of the
triangles of the fans, and `num b` on every boundary side `b`, then `k` are the edge numbers of
a closure. -/
theorem isClosed_of_isPlusNormal (hsurj : ∀ e, ∃ f k, side₀ f k = e)
    {χ' : P.Face → ModelTriangle.{u} → IdealRealization P.side}
    {U : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization P.side)} {k : P.Label → ℕ}
    (hU : IsPlusNormal (P.triangulation hsurj) χ' U fun e => (k e, 0))
    (hle : ∀ y i, k (P.side (Sum.inr y) i) ≤ P.earNum y i)
    (hb : ∀ b : BoundarySide side₀, k (Label.old (side₀ b.1.1 b.1.2)) = P.num b) :
    P.IsClosed fun e => (k e : ℤ) := by
  refine P.isClosed_of_le hle (fun y => ?_) hb
  have h := hU.total_le_add (Sum.inr y) 2
  have h0 : (2 : Fin 3) + 1 = 0 := rfl
  have h1 : (2 : Fin 3) + 2 = 1 := rfl
  simp only [h0, h1, add_zero] at h
  exact h

end ClosurePattern

end Surface
