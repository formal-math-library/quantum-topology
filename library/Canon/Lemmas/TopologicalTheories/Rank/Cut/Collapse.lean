/-
The collapse of the collar of a compact manifold inside a space.
-/
import Canon.Lemmas.TopManifold.CollarRestriction
import Canon.Lemmas.TopologicalFour.InfiniteRank.Assembly.Splitting

/-!
# Cutting along the boundary of a piece

Let a compact manifold `B` with boundary be embedded in a Hausdorff space `Y` with the image of
its interior open.  Then `Y` is the union of the image of `B` and the closed complement `A` of
that interior, they meet in the image of the boundary, and the collar of the boundary, squeezed
onto the boundary, collapses a neighbourhood of `A` onto `A` and keeps the image of `B` in itself
at every time.

## Main results

* `FarTopology.Rank.inter_range_eq_image_boundary`: the common part.
* `FarTopology.Rank.exists_collapse`: the collapse.
-/

open Set Topology TopologicalFour.InfiniteRank TopManifold
open scoped unitInterval

noncomputable section

namespace FarTopology.Rank

variable {n : ℕ} [NeZero n] {B Y : Type} [TopologicalSpace B] [TopologicalSpace Y] {e : C(B, Y)}

/-- The complement of the interior of a piece meets the piece in the image of its boundary. -/
theorem inter_range_eq_image_boundary (he : Function.Injective e) :
    (e '' (boundary n B)ᶜ)ᶜ ∩ range e = e '' boundary n B := by
  ext y
  constructor
  · rintro ⟨hy, b, rfl⟩
    exact ⟨b, not_not.1 fun h => hy ⟨b, h, rfl⟩, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨fun ⟨b', hb', h⟩ => hb' (he h ▸ hb), b, rfl⟩

/-- The change of heights that squeezes the lower half of a collar onto the height zero. -/
def squeeze : C(I × I, I) where
  toFun p := ⟨max 0 ((p.1 : ℝ) - (p.2 : ℝ) * min (p.1 : ℝ) (1 - p.1)), le_max_left _ _,
    max_le zero_le_one (by
      nlinarith [p.1.2.1, p.1.2.2, p.2.2.1, le_min p.1.2.1 (sub_nonneg.2 p.1.2.2)])⟩

/-- **The collapse onto the complement of a piece.** -/
theorem exists_collapse [CompactSpace B] [T2Space Y] (hB : IsTopologicalManifold n B)
    (he : IsEmbedding e) (hopen : IsOpen (e '' (boundary n B)ᶜ)) :
    ∃ c : Collapse (e '' (boundary n B)ᶜ)ᶜ (range e),
      IsOpen c.U ∧ ∀ t, ∀ y ∈ range e, c.H (t, y) ∈ range e := by
  classical
  obtain ⟨k, hk, hk0, hkY, hop⟩ := exists_boundaryCollar hB
  obtain ⟨G, hGk, hGout⟩ := exists_collarPush_map hk hop squeeze fun s =>
    Subtype.ext (by simp [squeeze])
  have hG0 : ∀ b, G (b, 0) = b := fun b => by
    by_cases hb : b ∈ range k
    · obtain ⟨⟨q, τ⟩, rfl⟩ := hb
      rw [hGk]
      exact congrArg (fun r => k (q, r)) (Subtype.ext (by simp [squeeze, τ.2.1]))
    · exact hGout b hb 0
  have hGbd : ∀ b ∈ boundary n B, ∀ s, G (b, s) = b := fun b hb s => by
    obtain ⟨q, rfl⟩ : ∃ q : boundary n B, k (q, 0) = b := ⟨⟨b, hb⟩, hk0 _⟩
    rw [hGk]
    exact congrArg (fun r => k (q, r)) (Subtype.ext (by simp [squeeze]))
  have hGhalf : ∀ q (τ : I), (τ : ℝ) < 1 / 2 → G (k (q, τ), 1) ∈ boundary n B := fun q τ hτ => by
    rw [hGk, show squeeze (τ, 1) = 0 from Subtype.ext (by
      simp [squeeze, min_eq_left (show (τ : ℝ) ≤ 1 - τ by linarith)]), hk0]
    exact q.2
  set H₀ : ℝ × Y → Y := fun p =>
    if h : p.2 ∈ range e then e (G (h.choose, projIcc 0 1 zero_le_one p.1)) else p.2 with hH₀
  have hHe : ∀ t b, H₀ (t, e b) = e (G (b, projIcc 0 1 zero_le_one t)) := fun t b => by
    have h : e b ∈ range e := ⟨b, rfl⟩
    rw [hH₀]
    simp only [dif_pos h]
    rw [he.injective h.choose_spec]
  have hHA : ∀ t, ∀ y ∈ (e '' (boundary n B)ᶜ)ᶜ, H₀ (t, y) = y := fun t y hy => by
    by_cases h : y ∈ range e
    · obtain ⟨b, rfl⟩ := h
      rw [hHe, hGbd b (not_not.1 fun hb => hy ⟨b, hb, rfl⟩)]
    · exact dif_neg h
  have hcont : Continuous H₀ := by
    have hP : IsClosed (range e) := (isCompact_range e.continuous).isClosed
    refine continuousOn_univ.1
      (((?_ : ContinuousOn H₀ ((univ : Set ℝ) ×ˢ range e)).union_of_isClosed
      (continuous_snd.continuousOn.congr fun p
          (hp : p ∈ (univ : Set ℝ) ×ˢ (e '' (boundary n B)ᶜ)ᶜ) =>
        hHA p.1 p.2 hp.2) (isClosed_univ.prod hP)
      (isClosed_univ.prod hopen.isClosed_compl)).mono ?_)
    · rw [show (univ : Set ℝ) ×ˢ range e = Prod.map id e '' univ by
        rw [image_univ, range_prodMap, range_id],
        (IsInducing.id.prodMap he.isInducing).continuousOn_image_iff, continuousOn_univ]
      exact (show Continuous fun p : ℝ × B => e (G (p.2, projIcc 0 1 zero_le_one p.1)) by
        fun_prop).congr fun p => (hHe p.1 p.2).symm
    · rintro ⟨t, y⟩ -
      by_cases h : y ∈ range e
      · exact Or.inl ⟨trivial, h⟩
      · exact Or.inr ⟨trivial, fun ⟨b, _, hb⟩ => h ⟨b, hb⟩⟩
  have hUo : IsOpen ((e '' (k '' {p | (p.2 : ℝ) < 1 / 2})ᶜ)ᶜ) :=
    (((isOpen_image_collar_lt hk hop (by norm_num)).isClosed_compl.isCompact.image
      e.continuous).isClosed).isOpen_compl
  have hAU : (e '' (boundary n B)ᶜ)ᶜ ⊆ (e '' (k '' {p | (p.2 : ℝ) < 1 / 2})ᶜ)ᶜ := by
    rintro y hy ⟨b, hb, rfl⟩
    have hbd : b ∈ boundary n B := not_not.1 fun h => hy ⟨b, h, rfl⟩
    exact hb ⟨(⟨b, hbd⟩, 0), by norm_num, hk0 _⟩
  refine ⟨{
    U := (e '' (k '' {p | (p.2 : ℝ) < 1 / 2})ᶜ)ᶜ
    subset := hAU
    cover := ?_
    H := ⟨H₀, hcont⟩
    zero := fun y => ?_
    fixed := fun y hy t => hHA t y hy
    mapsU := fun y hy => ?_
    mapsB := ?_ }, hUo, ?_⟩
  · rw [hUo.interior_eq]
    refine eq_univ_of_forall fun y => ?_
    by_cases hy : y ∈ (e '' (boundary n B)ᶜ)ᶜ
    · exact Or.inl (hAU hy)
    · exact Or.inr (interior_maximal (image_subset_range _ _) hopen (not_not.1 hy))
  · show H₀ (0, y) = y
    by_cases h : y ∈ range e
    · obtain ⟨b, rfl⟩ := h
      rw [hHe, projIcc_left]
      exact congrArg e (hG0 b)
    · exact dif_neg h
  · show H₀ (1, y) ∈ _
    by_cases h : y ∈ range e
    · obtain ⟨b, rfl⟩ := h
      have hb : b ∈ k '' {p | (p.2 : ℝ) < 1 / 2} := not_not.1 fun hb => hy ⟨b, hb, rfl⟩
      obtain ⟨⟨q, τ⟩, hτ, rfl⟩ := hb
      rw [hHe, projIcc_right]
      exact ((inter_range_eq_image_boundary he.injective).ge ⟨_, hGhalf q τ hτ, rfl⟩).1
    · rw [show H₀ (1, y) = y from dif_neg h]
      exact fun ⟨b, _, hb⟩ => h ⟨b, hb⟩
  · rintro y ⟨b, rfl⟩
    exact ⟨_, (hHe 1 b).symm⟩
  · rintro t y ⟨b, rfl⟩
    exact ⟨_, (hHe t b).symm⟩

end FarTopology.Rank

end
