/-
Surgery along a disc in a three-dimensional complex of flags.
-/
import Canon.Lemmas.Links5.Proofs.FlagCollar
import Canon.Lemmas.Links5.Proofs.PushedBorder
import Canon.Published5.DiscSurgery

/-!
# Surgery along a disc in a complex of flags

In a three-dimensional complex let a disc end on a subcomplex of the boundary. The points of
nearness one half to the subcomplex make up a surface parallel to it, and the rest of the disc ends
on this surface. Surgery along it gives the points of nearness one half to the union of the
subcomplex and the disc.

## Main definitions

* `Links5.IsStraight`: the subcomplex is a product near the disc.

## Main results

* `Links5.isDiscSurgery_nearness`: the surgery.
-/

open Set Topology
open FlagSurface NormalSurfaces.Knottedness StateCircles

namespace Links5

variable {X Q : Type} {s : Fin 4 → Equiv.Perm X} {r₀ r₁ r₂ : Equiv.Perm Q}
  {f : Fin 3 → Q → Bool → X} {l : X → ℕ}

/-- A subcomplex meets the flags near a surface as a product over a part of its border. -/
structure IsStraight (r₁ r₂ : Equiv.Perm Q) (f : Fin 3 → Q → Bool → X) (l : X → ℕ) : Prop where
  /-- Over a side in the border the next region belongs to the subcomplex. -/
  side : ∀ j q c, r₂ q = q → l (f j q c) = if j = 2 then 2 else 3
  /-- Over a corner of the border the next edge belongs to it. -/
  corner : ∀ j q c, r₂ q ≠ q → r₂ (r₁ q) = r₁ q → l (f j q c) = if j = 0 then 2 else 1
  /-- Elsewhere no cell belongs to it. -/
  off : ∀ j q c, r₂ q ≠ q → r₂ (r₁ q) ≠ r₁ q → l (f j q c) = 0

open Classical in
/-- The nearness to the subcomplex is the weight on the border, at every height. -/
theorem IsStraight.nearness_overSurface (hs : IsStraight r₁ r₂ f l) (hl : IsLevel s l)
    (h : IsCollar s ![r₀, r₁, r₂] f) (q : Q) (a : stdSimplex ℝ (Fin 3)) (τ : ℝ) :
    nearness hl (overSurface h (.point _ q a, τ)) =
      if r₂ q = q then a 0 + a 1 else if r₂ (r₁ q) = r₁ q then a 0 else 0 := by
  have hsum : a 0 + a 1 + a 2 = 1 := by rw [← a.2.2, Fin.sum_univ_three]; rfl
  rw [overSurface_point, nearness_point]
  have hj := isStorey_storey a (height τ)
  generalize storey a (height τ) = j at hj
  generalize height τ = t at hj
  generalize decide (0 ≤ τ) = c
  have i₁ : ∀ z : stdSimplex ℝ (Fin 4), initialSum 1 z = z 0 := fun z => by
    simp [initialSum, Finset.sum_filter]
  have i₂ : ∀ z : stdSimplex ℝ (Fin 4), initialSum 2 z = z 0 + z 1 := fun z => by
    simp [initialSum, Finset.sum_filter, Fin.sum_univ_four]
  have i₃ : ∀ z : stdSimplex ℝ (Fin 4), initialSum 3 z = z 0 + z 1 + z 2 := fun z => by
    simp [initialSum, Finset.sum_filter, Fin.sum_univ_four]
  have i₀ : ∀ z : stdSimplex ℝ (Fin 4), initialSum 0 z = 0 := fun z => by simp [initialSum]
  split_ifs with h₂ h₁
  · rw [hs.side j q c h₂]
    match j, hj with
    | 0, hj =>
      obtain ⟨e₀, e₁, e₂, -⟩ := raise_zero hj
      exact (i₃ _).trans (by rw [e₀, e₁, e₂]; linarith)
    | 1, hj =>
      obtain ⟨e₀, e₁, e₂, -⟩ := raise_one hj.1 hj.2
      exact (i₃ _).trans (by rw [e₀, e₁, e₂]; linarith)
    | 2, hj =>
      obtain ⟨e₀, e₁, -⟩ := raise_two hj
      exact (i₂ _).trans (by rw [e₀, e₁])
  · rw [hs.corner j q c h₂ h₁]
    match j, hj with
    | 0, hj =>
      obtain ⟨e₀, e₁, e₂, -⟩ := raise_zero hj
      exact (i₂ _).trans (by rw [e₀, e₁]; linarith)
    | 1, hj =>
      obtain ⟨e₀, e₁, e₂, -⟩ := raise_one hj.1 hj.2
      exact (i₁ _).trans e₀
    | 2, hj =>
      obtain ⟨e₀, e₁, -⟩ := raise_two hj
      exact (i₁ _).trans e₀
  · rw [hs.off j q c h₂ h₁, i₀]

/-- **Surgery along a disc in a complex of flags.** -/
theorem isDiscSurgery_nearness [Finite X] [Finite Q] (h : IsCollar s ![r₀, r₁, r₂] f)
    (hb : IsBorderedSurface r₀ r₁ r₂) (hsc : HasSimpleCorners r₁ r₂) (hc : IsConnected r₀ r₁ r₂)
    (hχ : eulerChar r₀ r₁ r₂ = 1) {q₀ : Q} (hq₀ : r₂ q₀ = q₀) (hl : IsLevel s l)
    (hs : IsStraight r₁ r₂ f l) :
    Published5.IsDiscSurgery {p | nearness hl p = 1 / 2}
      {p | nearness h.isLevel p = 1 ∧ nearness hl p ≤ 1 / 2}
      {p | nearness (hl.max h.isLevel) p = 1 / 2} := by
  classical
  let μ : FlagSpace ![r₀, r₁, r₂] → ℝ := fun u => nearness hl (overSurface h (u, 0))
  have hμ : ∀ u τ, nearness hl (overSurface h (u, τ)) = μ u := fun u τ => by
    obtain ⟨q, a, rfl⟩ := FlagSpace.exists_point u
    exact (hs.nearness_overSurface hl h q a τ).trans (hs.nearness_overSurface hl h q a 0).symm
  obtain ⟨φ, hφ, -, hr, hφμ⟩ := exists_disc_of_borderWeight hb hsc hc hχ hq₀ (μ := μ)
    ((continuous_nearness hl).comp ((continuous_overSurface h).comp
      (continuous_id.prodMk continuous_const)))
    ⟨fun q z hq => by simp only [μ, hs.nearness_overSurface, if_pos hq],
      fun q z hq hq' => by simp only [μ, hs.nearness_overSurface, if_neg hq, if_pos hq'],
      fun q z hq hq' => by simp only [μ, hs.nearness_overSurface, if_neg hq, if_neg hq']⟩
  have hφle : ∀ z, μ (φ z) ≤ 1 / 2 ↔ ‖z‖ ≤ 1 := fun z => by
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq, (hφμ z).1, (hφμ z).2]
  -- heights between `-1` and `1` are near the disc
  have h0 : (height 0 : ℝ) = 0 := by
    show |(0 : ℝ)| / (1 + |(0 : ℝ)|) = 0
    norm_num
  have h1 : (height 1 : ℝ) = 1 / 2 := by
    show |(1 : ℝ)| / (1 + |(1 : ℝ)|) = 1 / 2
    norm_num
  have hlt : ∀ τ : ℝ, |τ| < 1 ↔ (1 : ℝ) / 2 < 1 - height τ := fun τ => by
    have := height_lt_height (τ := τ) (τ' := 1)
    rw [h1, abs_one] at this
    rw [← this]
    constructor <;> intro h <;> linarith
  have hgt : ∀ τ : ℝ, 1 < |τ| ↔ 1 - height τ < (1 : ℝ) / 2 := fun τ => by
    have := height_lt_height (τ := 1) (τ' := τ)
    rw [h1, abs_one] at this
    rw [← this]
    constructor <;> intro h <;> linarith
  have heq : ∀ τ : ℝ, |τ| = 1 ↔ 1 - height τ = (1 : ℝ) / 2 := fun τ => by
    rw [eq_iff_le_not_lt, eq_iff_le_not_lt, ← not_lt, ← not_lt, hlt, hgt, not_lt, not_lt]
    tauto
  have hD : ∀ {p}, 0 < nearness h.isLevel p → ∃ u τ, overSurface h (u, τ) = p := fun {p} hp => by
    have : p ∈ range (overSurface h) := h.range_overSurface ▸ hp
    obtain ⟨⟨u, τ⟩, e⟩ := this
    exact ⟨u, τ, e⟩
  refine ⟨fun p => overSurface h (φ p.1, p.2), ⟨?_, ?_, ?_⟩, ?_⟩
  · exact (isOpenEmbedding_overSurface h).comp (hφ.prodMap .id)
  · ext p
    constructor
    · rintro ⟨⟨z, τ⟩, ⟨hz, hτ⟩, rfl⟩
      obtain rfl : τ = 0 := hτ
      exact ⟨by rw [nearness_overSurface, h0, sub_zero], (hφle z).2 hz⟩
    · rintro ⟨hp, hu⟩
      obtain ⟨u, τ, rfl⟩ := hD (by rw [hp]; exact one_pos)
      have hτ : (height τ : ℝ) = 0 := by rw [nearness_overSurface] at hp; linarith
      obtain rfl : τ = 0 := by
        by_contra hne
        have := height_lt_height.2 (show |(0 : ℝ)| < |τ| by rw [abs_zero]; exact abs_pos.2 hne)
        linarith
      obtain ⟨z, rfl⟩ := hr hu
      exact ⟨(z, 0), ⟨(hφle z).1 hu, rfl⟩, rfl⟩
  · ext p
    show nearness hl (overSurface h (φ p.1, p.2)) = 1 / 2 ↔ ‖p.1‖ = 1
    rw [hμ, (hφμ p.1).2]
  · ext p
    show nearness (hl.max h.isLevel) p = 1 / 2 ↔ _
    rw [nearness_max]
    constructor
    · intro hp
      by_cases hW : nearness hl p = 1 / 2
      · refine .inl ⟨hW, ?_⟩
        rintro ⟨⟨z, τ⟩, hτ, rfl⟩
        have : (1 : ℝ) / 2 < nearness h.isLevel (overSurface h (φ z, τ)) := by
          rw [nearness_overSurface, ← hlt]
          exact hτ
        exact (this.trans_le (le_max_right _ _)).ne' hp
      · have hD' : nearness h.isLevel p = 1 / 2 := by
          rcases max_choice (nearness hl p) (nearness h.isLevel p) with e | e
          · exact absurd (e.symm.trans hp) hW
          · exact e.symm.trans hp
        obtain ⟨u, τ, rfl⟩ := hD (by rw [hD']; norm_num)
        have hu : μ u ≤ 1 / 2 := by rw [← hμ u τ, ← hp]; exact le_max_left _ _
        obtain ⟨z, rfl⟩ := hr hu
        rw [nearness_overSurface] at hD'
        exact .inr ⟨(z, τ), ⟨(hφle z).1 hu, (heq τ).2 hD'⟩, rfl⟩
    · rintro (⟨hW, hn⟩ | ⟨⟨z, τ⟩, ⟨hz, hτ⟩, rfl⟩)
      · have hW : nearness hl p = 1 / 2 := hW
        rw [hW]
        refine max_eq_left (not_lt.1 fun hlt' => hn ?_)
        obtain ⟨u, τ, rfl⟩ := hD (lt_trans (by norm_num) hlt')
        obtain ⟨z, rfl⟩ := hr (show μ u ≤ 1 / 2 by rw [← hμ u τ, hW])
        rw [nearness_overSurface] at hlt'
        exact ⟨(z, τ), (hlt τ).2 hlt', rfl⟩
      · show max (nearness hl (overSurface h (φ z, τ)))
          (nearness h.isLevel (overSurface h (φ z, τ))) = 1 / 2
        rw [hμ, nearness_overSurface, (heq τ).1 hτ]
        exact max_eq_right ((hφle z).2 hz)

end Links5
