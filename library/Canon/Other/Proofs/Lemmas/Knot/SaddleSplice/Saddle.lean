import Canon.Other.Proofs.Lemmas.Knot.SaddleSplice.Circles
import Canon.Other.Proofs.Lemmas.Knot.SaddleSplice.Edges

/-!
# Links that differ by a saddle over a disc are drawn by a saddle of codes

Whatever drawing the first link has, the second has one of a saddle of its code, along the band
that joins the places of the two arcs.

## Main results

* `Link.IsSplice.exists_saddle`.
-/

noncomputable section

open Set Function

namespace Canon.Link.IsSplice

open LinkDiagram

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- A whole number of turns changes no stretch of a component. -/
private theorem image_Icc_sub_int (L : Link) (i : Fin L.numComponents) (a b : ℝ) (k : ℤ) :
    L.curve i '' Icc (a - k) (b - k) = L.curve i '' Icc a b := by
  rw [← image_sub_const_Icc, image_image]
  refine image_congr fun u _ => ?_
  rw [sub_eq_add_neg, ← Int.cast_neg, L.curve_add_int]

variable {L K : Link} {centre : ℝ × ℝ} {radius : ℝ} {e₁ x₁ e₂ x₂ : R3} {A₁ A₂ B₁ B₂ : Set R3}

/-- The second link of a splice has a drawing of a saddle of any code drawn on the first, with
the band at the arcs. -/
theorem exists_saddle (h : IsSplice L K centre radius e₁ x₁ e₂ x₂ A₁ A₂ B₁ B₂) (hK : K.IsGeneric)
    {D : LinkDiagram} (V : D.Drawing L) :
    ∃ (band : D.SaddleBand) (W : (D.saddle band).Drawing K),
      V.IsSaddleOver W centre radius := by
  rcases V.exists_place h.arcA₁ with
      ⟨z₁, z₁', i₁, s₁, t₁, α₁, β₁, hE₁, hs₁, h₁, ht₁, he₁, hx₁, hA₁⟩ |
      ⟨k₁, α₁, β₁, h₁, h₁', he₁, hx₁, hA₁⟩ <;>
    rcases V.exists_place h.arcA₂ with
      ⟨z₂, z₂', i₂, s₂, t₂, α₂, β₂, hE₂, hs₂, h₂, ht₂, he₂, hx₂, hA₂⟩ |
      ⟨k₂, α₂, β₂, h₂, h₂', he₂, hx₂, hA₂⟩
  · by_cases hz : z₂ = z₁
    swap
    · exact h.exists_saddle_betweenEdges hK V hE₁ hE₂ (Ne.symm hz) hs₁ h₁ ht₁ he₁ hx₁ hA₁ hs₂ h₂
        ht₂ he₂ hx₂ hA₂
    subst hz
    obtain ⟨rfl, rfl, k, rfl, rfl⟩ := hE₁.exists_shift hE₂
    have hsh : ∀ u, L.curve i₂ (u - k) = L.curve i₂ u := fun u => by
      rw [sub_eq_add_neg, ← Int.cast_neg, L.curve_add_int]
    rw [← image_Icc_sub_int] at hA₂
    rw [← hsh] at he₂ hx₂
    rcases lt_or_ge β₁ (α₂ - k) with e | e
    · exact h.exists_saddle_onEdge hK V hE₁ hs₁ h₁ e (by linarith) (by linarith) he₁ hx₁ hA₁ he₂
        hx₂ hA₂
    refine h.symm.exists_saddle_onEdge hK V hE₁ (by linarith) (by linarith)
      (lt_of_not_ge fun hle => ?_) h₁ ht₁ he₂ hx₂ hA₂ he₁ hx₁ hA₁
    have hd := h.disjA
    rw [← hA₁, ← hA₂] at hd
    exact Set.disjoint_left.1 hd ⟨max α₁ (α₂ - k), ⟨le_max_left _ _, max_le h₁.le e⟩, rfl⟩
      ⟨_, ⟨le_max_right _ _, max_le hle (by linarith)⟩, rfl⟩
  · exact h.exists_saddle_edgeCircle hK V hE₁ hs₁ h₁ ht₁ he₁ hx₁ hA₁ h₂ h₂' he₂ hx₂ hA₂
  · exact h.symm.exists_saddle_edgeCircle hK V hE₂ hs₂ h₂ ht₂ he₂ hx₂ hA₂ h₁ h₁' he₁ hx₁ hA₁
  · by_cases hk : k₂ = k₁
    swap
    · exact h.exists_saddle_betweenCircles hK V (Ne.symm hk) h₁ h₁' he₁ hx₁ hA₁ h₂ h₂' he₂ hx₂
        hA₂
    subst hk
    set n := ⌊α₂ - α₁⌋
    have hn := Int.floor_le (α₂ - α₁)
    have hn' := Int.lt_floor_add_one (α₂ - α₁)
    have hsh : ∀ u, L.curve (V.freeCircle k₂).1 (u - n) = L.curve (V.freeCircle k₂).1 u :=
        fun u => by
      rw [sub_eq_add_neg, ← Int.cast_neg, L.curve_add_int]
    rw [← image_Icc_sub_int _ _ _ _ n] at hA₂
    rw [← hsh] at he₂ hx₂
    have hd := h.disjA
    rw [← hA₁, ← hA₂] at hd
    refine h.exists_saddle_onCircle hK V h₁ (lt_of_not_ge fun hle => ?_) (by linarith)
      (lt_of_not_ge fun hle => ?_) he₁ hx₁ hA₁ he₂ hx₂ hA₂
    · exact Set.disjoint_left.1 hd ⟨α₂ - n, ⟨by linarith, hle⟩, rfl⟩
        ⟨α₂ - n, ⟨le_rfl, by linarith⟩, rfl⟩
    · exact Set.disjoint_left.1 hd ⟨α₁, ⟨le_rfl, h₁.le⟩, rfl⟩
        ⟨α₁ + 1, ⟨by linarith, hle⟩, L.periodic _ α₁⟩

end Canon.Link.IsSplice
