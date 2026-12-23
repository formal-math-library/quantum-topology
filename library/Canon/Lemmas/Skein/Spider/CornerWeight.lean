/-
Weights of the corners of planar webs.
-/
import Canon.Lemmas.Skein.Spider.Shading

/-!
# Weights of the corners of a planar web

The legs of a vertex bound its corners. Weights of the corners, for instance formal angles, give
weights of the regions of a web which isotopies keep.

## Main definitions

* `Skein.PlanarWebSignature.Piece.corners`: the weight of the corners of a piece at shaded gaps.

## Main results

* `Skein.PlanarWebSignature.isWeight_corners`: it is a weight.
-/

namespace Skein.PlanarWebSignature

variable {S : PlanarWebSignature}

/-- The sum of the weights `w` of the corners of a piece at shaded gaps, where the gaps above the
piece have the colours `g`. The corner number `r` of a vertex lies before its leg number `r`, and
that with the number zero is below the vertex. -/
def Piece.corners (w : S.Vertex → ℕ → ℕ) (i : ℕ) (g : ℕ → Bool) : S.Piece → ℕ
  | .vertex v => ∑ r ∈ Finset.range (S.legs v).length, if g (i + r) = true then w v r else 0
  | _ => 0

/-- **Weights of corners** that are turned with the vertices are weights of pieces. -/
theorem isWeight_corners {w : S.Vertex → ℕ → ℕ} (hw : ∀ v, ∀ r < (S.legs v).length,
    w (S.turn v) r = w v ((r + 1) % (S.legs v).length)) : IsWeight (Piece.corners w) where
  congr {k i i' g g'} h := by
    cases k with
    | vertex v => exact Finset.sum_congr rfl fun r hr => by rw [h r (Finset.mem_range.1 hr).le]
    | cup => rfl
    | cap => rfl
  cup _ _ _ := rfl
  cap _ _ _ := rfl
  false i k := by cases k <;> simp [Piece.corners]
  mono {i k g g'} h := by
    cases k with
    | vertex v =>
      refine Finset.sum_le_sum fun r _ => ?_
      split_ifs with h₁ h₂
      exacts [le_rfl, absurd (h _ h₁) h₂, Nat.zero_le _, le_rfl]
    | cup => exact le_rfl
    | cap => exact le_rfl
  turn {i g v} hv h₀ _ := by
    obtain ⟨m, hm⟩ : ∃ m, (S.legs v).length = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hv).symm⟩
    have hw := hw v
    simp only [Piece.corners, S.legs_turn, List.length_rotate, hm] at h₀ hw ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ', hw m (by omega), Nat.mod_self]
    congr 1
    · refine Finset.sum_congr rfl fun r hr => ?_
      have hr := Finset.mem_range.1 hr
      rw [hw r (by omega), Nat.mod_eq_of_lt (by omega), Nat.add_assoc, Nat.add_comm 1]
    · rw [Nat.add_zero, Nat.add_right_comm, Nat.add_assoc, h₀, Nat.add_zero]

/-- If the corners of a vertex at shaded gaps have at least the weight `c`, so has the vertex when it
is at a shaded gap. -/
theorem Piece.mul_touch_le_corners {w : S.Vertex → ℕ → ℕ} {c i : ℕ} {g : ℕ → Bool} {k : S.Piece}
    (h : ∀ v, k = .vertex v → 0 < (S.legs v).length ∧ g (i + (S.legs v).length) = g i ∧
      ∀ r < (S.legs v).length, g (i + r) = true → c ≤ w v r) :
    c * k.touch i g ≤ k.corners w i g := by
  rcases Nat.eq_zero_or_pos (k.touch i g) with h₀ | h₀
  · rw [h₀]
    exact Nat.zero_le _
  have h₁ := le_antisymm (Piece.touch_le_one ..) h₀
  obtain ⟨⟨v, rfl⟩, r, hr, hr', hg⟩ := Piece.touch_eq_one_iff.1 h₁
  obtain ⟨hv, hturn, h⟩ := h v rfl
  obtain ⟨r, hr, hg⟩ : ∃ r < (S.legs v).length, g (i + r) = true := by
    rcases hr'.lt_or_eq with h | rfl
    · exact ⟨r - i, by rw [cod] at h; omega, by rwa [Nat.add_sub_cancel' hr]⟩
    · exact ⟨0, hv, hturn.symm.trans hg⟩
  rw [h₁, mul_one]
  refine le_trans ?_ (Finset.single_le_sum (f := fun r => if g (i + r) = true then w v r else 0)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hr))
  rw [if_pos hg]
  exact h r hr hg

end Skein.PlanarWebSignature
