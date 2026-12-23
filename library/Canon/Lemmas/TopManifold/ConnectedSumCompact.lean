/-
Connected sums of compact topological manifolds are compact.
-/
import Canon.TopManifold.ConnectedSum

/-!
# Connected sums of compact manifolds

The sum is covered by the images of the two summands, each minus a small open ball about its
removed centre: a point near one centre is the inverse of a point far from the other.
-/

open Set Topology Metric

universe u

namespace TopManifold

/-- A connected sum of compact manifolds is compact. -/
theorem IsConnectedSum.compactSpace_sum {n : ℕ} {M N P : OrientedManifold.{u} n}
    [CompactSpace M.carrier] [CompactSpace N.carrier] (h : IsConnectedSum M N P) :
    CompactSpace P.carrier := by
  obtain ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, -, -, h7, -, h9⟩ := h
  let K₁ := (i₁ '' ball 0 (1 / 2))ᶜ
  let K₂ := (i₂ '' ball 0 (1 / 2))ᶜ
  have hK₁ : K₁ ⊆ {i₁ 0}ᶜ := fun m hm h0 => hm ⟨0, mem_ball_self (by norm_num), h0.symm⟩
  have hK₂ : K₂ ⊆ {i₂ 0}ᶜ := fun m hm h0 => hm ⟨0, mem_ball_self (by norm_num), h0.symm⟩
  have hinv : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → dist x 0 < 1 / 2 →
      1 / 2 ≤ dist (EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin n)) 1 x) 0 := by
    intro x hx hx1
    rw [EuclideanGeometry.dist_inversion_center, one_pow, le_div_iff₀ (dist_pos.2 hx)]
    nlinarith [dist_nonneg (x := x) (y := (0 : EuclideanSpace ℝ (Fin n)))]
  have hne : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin n)) 1 x ≠ 0 := fun x hx => by
    simpa [EuclideanGeometry.inversion_eq_center'] using hx
  have hcover : j₁ '' K₁ ∪ j₂ '' K₂ = univ := by
    refine eq_univ_of_forall fun p => ?_
    rcases (h7.symm ▸ mem_univ p : p ∈ j₁ '' {i₁ 0}ᶜ ∪ j₂ '' {i₂ 0}ᶜ) with
      ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
    · by_cases hmb : m ∈ i₁ '' ball 0 (1 / 2)
      · obtain ⟨x, hx, rfl⟩ := hmb
        have hx0 : x ≠ 0 := fun h0 => hm (by rw [h0]; rfl)
        refine Or.inr ⟨_, ?_, (h9 x hx0).symm⟩
        rintro ⟨y, hy, hyx⟩
        exact (hinv x hx0 hx).not_gt (h2.injective hyx ▸ hy)
      · exact Or.inl ⟨m, hmb, rfl⟩
    · by_cases hmb : m ∈ i₂ '' ball 0 (1 / 2)
      · obtain ⟨x, hx, rfl⟩ := hmb
        have hx0 : x ≠ 0 := fun h0 => hm (by rw [h0]; rfl)
        refine Or.inl ⟨i₁ (EuclideanGeometry.inversion 0 1 x), ?_, ?_⟩
        · rintro ⟨y, hy, hyx⟩
          exact (hinv x hx0 hx).not_gt (h1.injective hyx ▸ hy)
        · rw [h9 _ (hne x hx0), EuclideanGeometry.inversion_inversion _ one_ne_zero]
      · exact Or.inr ⟨m, hmb, rfl⟩
  refine ⟨?_⟩
  rw [← hcover]
  exact ((h1.isOpenMap _ isOpen_ball).isClosed_compl.isCompact.image_of_continuousOn
    ((continuousOn_iff_continuous_domRestrict.2 h3.continuous).mono hK₁)).union
    ((h2.isOpenMap _ isOpen_ball).isClosed_compl.isCompact.image_of_continuousOn
    ((continuousOn_iff_continuous_domRestrict.2 h4.continuous).mono hK₂))

end TopManifold
