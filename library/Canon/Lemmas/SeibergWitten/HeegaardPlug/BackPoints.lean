/-
The points behind the pages of an aligned field.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Barrier
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClosedPages

/-!
# Points behind the pages

The part of the flat balls behind the pages of an aligned field is closed, and the time of its
points is that behind the edges of the pages, or a little less.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.isClosed_back`
* `SeibergWitten.HeegaardPlug.AlignedField.exists_of_mem_back`: the time of the points.
-/

open Complex Manifold Metric Set
open scoped ContDiff Manifold Real

namespace SeibergWitten.HeegaardPlug.AlignedField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B r ℓ : ℝ}
  {φ : Fin g ⊕ Fin g → OpenPartialHomeomorph (ℂ × ℝ) M}

/-- The points behind the pages form a closed set. -/
theorem isClosed_back [T2Space M] (N : AlignedField F A H P ν ε δ μ B)
    (hφ : ∀ j, ∀ q : ℂ × ℝ, ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ r ^ 2 → q ∈ (φ j).source) :
    IsClosed (N.back r ℓ φ) := by
  have h1 : IsCompact {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ r ^ 2} := by
    refine (isCompact_closedBall 0 |r|).of_isClosed_subset
      (isClosed_le (by fun_prop) continuous_const) fun q hq => ?_
    rw [mem_closedBall_zero_iff, norm_prod_le_iff]
    have h1 : ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ r ^ 2 := hq
    exact ⟨abs_norm q.1 ▸ sq_le_sq.1 (by nlinarith [sq_nonneg q.2]),
      sq_le_sq.1 (by nlinarith [sq_nonneg ‖q.1‖])⟩
  have h2 : N.back r ℓ φ = (⋃ j, φ j '' {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ r ^ 2}) \
      F.page '' (F.page.source ∩ {q | q.2 ∈ Ioo (1 + ε + ℓ) (2 - ε - ℓ)}) := by
    ext x
    simp only [back, mem_ofPred_eq, mem_sdiff, mem_iUnion, mem_image, mem_inter_iff, not_exists,
      not_and, and_imp, ne_eq]
  rw [h2]
  exact (isClosed_iUnion_of_finite fun j =>
    (h1.image_of_continuousOn ((φ j).continuousOn.mono fun q hq => hφ j q hq)).isClosed).sdiff
      (F.page.isOpen_image_of_subset_source (F.page.open_source.inter
        (isOpen_Ioo.preimage continuous_snd)) inter_subset_left)

/-- **The time of the points behind the pages**: they are at most the time `ℓ` before the edges. -/
theorem exists_of_mem_back (N : AlignedField F A H P ν ε δ μ B) (hT : 6 < T)
    {t : Fin g ⊕ Fin g → ℂ × ℝ → ℝ} (hε : ε ∈ Ioo 0 (1 / 8)) (hℓ : ℓ ∈ Ioo 0 (1 / 8))
    (ht : ∀ j, ∀ q : ℂ × ℝ, ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ r ^ 2 → |t j q| < 1 / 4 ∧ F.winding (φ j q) =
      exp (2 * π / T * ((3 / 2 - zeroSign j * (1 / 2 - ε + t j q) : ℝ) * I)))
    {x : M} (hx : x ∈ N.back r ℓ φ) :
    ∃ j, ∃ q : ℂ × ℝ, ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ r ^ 2 ∧ φ j q = x ∧ -ℓ ≤ t j q := by
  obtain ⟨⟨j, q, hq, rfl⟩, hx⟩ := hx
  refine ⟨j, q, hq, rfl, ?_⟩
  by_contra! h
  obtain ⟨h1, h2⟩ := ht j q hq
  replace h1 := abs_lt.1 h1
  set s := 3 / 2 - zeroSign j * (1 / 2 - ε + t j q) with hs
  have h3 : s ∈ Ioo (1 + ε + ℓ) (2 - ε - ℓ) := by
    have hσ : (zeroSign j : ℝ) = 1 ∨ (zeroSign j : ℝ) = -1 := by cases j <;> simp [zeroSign]
    rcases hσ with h4 | h4 <;> rw [hs, h4] <;> constructor <;> linarith [hε.2, hℓ.2]
  have h4 : φ j q ∈ F.slab s s := F.mem_slab ⟨le_rfl, le_rfl⟩ (h := 0) (by simpa using h2)
  obtain ⟨p, hp, hps, h5⟩ := F.exists_page_eq hT (by linarith [h3.1, hε.1, hℓ.1])
    (by linarith [h3.2, hε.1, hℓ.1]) h4 (by rw [h2]; exact exp_ne_zero _)
  rw [Icc_self, mem_singleton_iff] at hps
  exact hx p hp (hps ▸ h3) h5

end SeibergWitten.HeegaardPlug.AlignedField
