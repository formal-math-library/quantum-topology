/-
The count of the waves against two zero pieces.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Pieces
import Mathlib.Data.Set.Card

/-!
# The count

Two disjoint waves and two disjoint zero pieces of a second curve give four pairs. A piece of a
wave of turning at least two meets a zero piece of its part, and two curves with two common
points cannot serve four pairs; so some wave is thin in the part of one of the zero pieces.

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.exists_isThinIn`
-/

open Set Function

noncomputable section

namespace Manifold3.SeifertIsotopy.LevelFrame

variable {M : Type*} [TopologicalSpace M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  {F : LevelFrame L A A' D D' α β}

/-- **Some wave is thin.** -/
theorem exists_isThinIn {γ γ' : ℝ → M} {a b a' b' u v u' v' : ℝ} {c c' : ℝ → ℂ} {i i' : Fin 3}
    {W W' : M → Circle} (h : F.IsReturn γ a b c) (h' : F.IsReturn γ a' b' c')
    (hW : F.IsPartTurn i W) (hW' : F.IsPartTurn i' W')
    (hwaves : Disjoint (γ '' Ioo a b) (γ '' Ioo a' b'))
    (hzero : Disjoint (γ' '' Ioo u v) (γ' '' Ioo u' v'))
    (hmeet : ∀ t₁ t₂ k, 2 ≤ |k| → F.IsPiece γ i t₁ t₂ → HasWinding W γ t₁ t₂ k →
      (γ '' Ioo t₁ t₂ ∩ γ' '' Ioo u v).Nonempty)
    (hmeet' : ∀ t₁ t₂ k, 2 ≤ |k| → F.IsPiece γ i' t₁ t₂ → HasWinding W' γ t₁ t₂ k →
      (γ '' Ioo t₁ t₂ ∩ γ' '' Ioo u' v').Nonempty)
    (hcount : (range γ ∩ range γ').encard ≤ 2) :
    IsThinIn α β i c a b ∨ IsThinIn α β i c' a' b' ∨ IsThinIn α β i' c a b ∨
      IsThinIn α β i' c' a' b' := by
  by_contra hcon
  -- a curve that is not thin has a point on the zero piece
  have hpoint : ∀ {j : Fin 3} {V : M → Circle} {p q r s : ℝ} {d : ℝ → ℂ}, F.IsReturn γ p q d →
      F.IsPartTurn j V → (∀ t₁ t₂ k, 2 ≤ |k| → F.IsPiece γ j t₁ t₂ → HasWinding V γ t₁ t₂ k →
        (γ '' Ioo t₁ t₂ ∩ γ' '' Ioo r s).Nonempty) → ¬IsThinIn α β j d p q →
      ∃ x ∈ γ '' Ioo p q, x ∈ γ' '' Ioo r s := by
    intro j V p q r s d hd hV hm hthin
    by_contra hno
    refine hthin (hd.isThinIn hV fun t₁ t₂ h₁ h₂ hp k hk => not_lt.1 fun h1 => hno ?_)
    obtain ⟨x, hx, hx'⟩ := hm t₁ t₂ k (by omega) hp hk
    exact ⟨x, image_mono (Ioo_subset_Ioo h₁.le h₂.le) hx, hx'⟩
  obtain ⟨x₁, h11, h12⟩ := hpoint h hW hmeet fun hh => hcon (Or.inl hh)
  obtain ⟨x₂, h21, h22⟩ := hpoint h' hW hmeet fun hh => hcon (Or.inr (Or.inl hh))
  obtain ⟨x₃, h31, h32⟩ := hpoint h hW' hmeet' fun hh => hcon (Or.inr (Or.inr (Or.inl hh)))
  have hsub : ({x₁, x₂, x₃} : Set M) ⊆ range γ ∩ range γ' := by
    rintro x (rfl | rfl | rfl)
    exacts [⟨image_subset_range _ _ h11, image_subset_range _ _ h12⟩,
      ⟨image_subset_range _ _ h21, image_subset_range _ _ h22⟩,
      ⟨image_subset_range _ _ h31, image_subset_range _ _ h32⟩]
  have hcard : ({x₁, x₂, x₃} : Set M).encard = 3 := by
    rw [Set.encard_insert_of_notMem, Set.encard_pair (fun e : x₂ = x₃ =>
      hwaves.le_bot ⟨e ▸ h31, h21⟩)]
    · norm_num
    · rintro (rfl | rfl)
      exacts [hwaves.le_bot ⟨h11, h21⟩, hzero.le_bot ⟨h12, h32⟩]
  have := (hcard ▸ Set.encard_le_encard hsub).trans hcount
  norm_num at this

end Manifold3.SeifertIsotopy.LevelFrame
