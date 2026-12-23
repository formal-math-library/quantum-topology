/-
Positions and phases of solutions from those near the points of a compact set.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.SteadySurface
import Canon.Lemmas.SeibergWitten.VortexPosition.PhaseCover

/-!
# Local positions and phases

The zeros of solutions of the Seiberg-Witten equations are near a surface if this is true over the
compact subsets of an open set and near each point of its complement. Two solutions differ by phases
over a compact set if they do so near each of its points.

## Main results

* `SeibergWitten.MovingPath.exists_isNearOver_of_local`: the positions of the zeros.
* `SeibergWitten.MovingPath.exists_hasPhaseNear_of_local`: the solutions.
-/

open Filter Manifold FurtherProofs.MonopoleKnot SeibergWitten.VortexPosition
open SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.MovingPath

/-- Disjoint closed subsets of a compact space have a distance. -/
theorem exists_le_dist {Y E : Type*} [TopologicalSpace Y] [CompactSpace Y] [MetricSpace E]
    {κ : Y → E} (hκ : Continuous κ) (hκ' : Function.Injective κ) {A B : Set Y} (hA : IsClosed A)
    (hB : IsClosed B) (hAB : Disjoint A B) : ∃ c > 0, ∀ y ∈ A, ∀ q ∈ B, c ≤ dist (κ y) (κ q) := by
  obtain ⟨c, hc, h⟩ := (hA.isCompact.prod hB.isCompact).exists_forall_le'
    (f := fun p : Y × Y => dist (κ p.1) (κ p.2)) (by fun_prop) (a := 0)
    fun p hp => dist_pos.2 fun h => disjoint_left.1 hAB hp.1 (hκ' h ▸ hp.2)
  exact ⟨c, hc, fun y hy q hq => h (y, q) ⟨hy, hq⟩⟩

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] {M : ℕ}
  {κ : Y → EuclideanSpace ℝ (Fin M)} {r : ℕ → ℝ} {S : Set (ℝ × Y)} {O : Set Y}

/-- **Positions from local positions**: near each point off `O` the points of `Z n` are as near to
`S` as over some compact subset of `O`, up to a factor. -/
theorem exists_isNearOver_of_local (hO : IsOpen O) {Z : ℕ → Set (ℝ × Y)}
    (h : ∀ y ∉ O, ∃ U ∈ 𝓝 y, ∃ (A' : Set Y) (C : ℝ), IsCompact A' ∧ A' ⊆ O ∧
      ∀ A, IsCompact A → A ⊆ O → ∀ η > 0, ∃ H₀ > 0, ∀ᶠ n in atTop, ∀ H, 0 ≤ H → H ≤ H₀ →
        IsNearOver κ A' H (Z n) S → IsNearOver κ (A ∩ U) (C * H + η / √(r n)) (Z n) S) :
    ∃ (A₀ : Set Y) (C : ℝ), IsCompact A₀ ∧ A₀ ⊆ O ∧ ∀ A, IsCompact A → A ⊆ O → ∀ η > 0,
      ∃ H₀ > 0, ∀ᶠ n in atTop, ∀ H, 0 ≤ H → H ≤ H₀ → IsNearOver κ A₀ H (Z n) S →
        IsNearOver κ A (C * H + η / √(r n)) (Z n) S := by
  choose! U hU A' C hA' hA'O h using h
  obtain ⟨t, ht, htU⟩ := hO.isClosed_compl.isCompact.elim_nhds_subcover (fun y => interior (U y))
    fun y hy => interior_mem_nhds.2 (hU y hy)
  refine ⟨(⋃ y ∈ t, interior (U y))ᶜ ∪ ⋃ y ∈ t, A' y, 1 + ∑ y ∈ t, |C y|, ?_, ?_,
    fun A hA hAO η hη => ?_⟩
  · exact (isOpen_biUnion fun _ _ => isOpen_interior).isClosed_compl.isCompact.union
      (t.isCompact_biUnion fun y hy => hA' y (ht y hy))
  · exact union_subset (compl_subset_comm.1 htU) (iUnion₂_subset fun y hy => hA'O y (ht y hy))
  have h1 (y : Y) (hy : y ∈ t) := h y (ht y hy) A hA hAO η hη
  choose! H₀ hH₀ h1 using h1
  obtain ⟨H₁, h2, hH₁⟩ : ∃ H₁ : ℝ, (∀ y ∈ t, H₁ ≤ H₀ y) ∧ 0 < H₁ := by
    have h2 : ∀ᶠ H₁ in 𝓝[>] (0 : ℝ), ∀ y ∈ t, H₁ ≤ H₀ y := (Finset.eventually_all t).2 fun y hy =>
      (eventually_le_nhds (hH₀ y hy)).filter_mono nhdsWithin_le_nhds
    exact (h2.and self_mem_nhdsWithin).exists
  refine ⟨H₁, hH₁, ?_⟩
  filter_upwards [(Finset.eventually_all t).2 h1] with n hn H hH hH' hZ p hp hpA
  have h3 : 0 ≤ η / √(r n) := by positivity
  by_cases h4 : p.2 ∈ ⋃ y ∈ t, interior (U y)
  · obtain ⟨y, hy, h4⟩ := mem_iUnion₂.1 h4
    obtain ⟨q, hq, h5⟩ := hn y hy H hH (hH'.trans (h2 y hy)) (fun p hp hpA =>
      hZ p hp (.inr (mem_iUnion₂.2 ⟨y, hy, hpA⟩))) p hp ⟨hpA, interior_subset h4⟩
    refine ⟨q, hq, h5.trans (add_le_add_left (mul_le_mul_of_nonneg_right ?_ hH) _)⟩
    have h6 := Finset.single_le_sum (f := fun y => |C y|) (fun _ _ => abs_nonneg _) hy
    linarith [le_abs_self (C y)]
  · obtain ⟨q, hq, h5⟩ := hZ p hp (.inl h4)
    refine ⟨q, hq, h5.trans ((le_mul_of_one_le_left hH ?_).trans (le_add_of_nonneg_right h3))⟩
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

omit [CompactSpace Y] in
/-- **Phases from local phases**: solutions that differ by phases near each point of a compact set
differ by phases over this set. -/
theorem exists_hasPhaseNear_of_local (hr : Tendsto r atTop atTop) {W : ℕ → ℝ → Y → Fin 3 → ℝ}
    {z : Fin 2 → ℕ → ℝ → MonopoleFloer.Field Y} {A : Set Y} (hA : IsCompact A)
    (h : ∀ y ∈ A, ∃ U ∈ 𝓝 y, ∃ K, ∀ δ X : ℝ, 0 < δ → 0 < X → ∀ᶠ n in atTop, ∀ t, ∀ y ∈ U,
      HasPhaseNear he u K X δ (localScale (W n) (r n) t y) (z 0 n) (z 1 n) (t, y)) :
    ∃ K, ∀ δ X : ℝ, 0 < δ → 0 < X → ∀ᶠ n in atTop, ∀ t, ∀ y ∈ A,
      HasPhaseNear he u K X δ (localScale (W n) (r n) t y) (z 0 n) (z 1 n) (t, y) := by
  refine hA.induction_on (p := fun A => ∃ K, ∀ δ X : ℝ, 0 < δ → 0 < X → ∀ᶠ n in atTop, ∀ t, ∀ y ∈ A,
    HasPhaseNear he u K X δ (localScale (W n) (r n) t y) (z 0 n) (z 1 n) (t, y)) ⟨0, by simp⟩
    (fun A B hAB ⟨K, hK⟩ => ⟨K, fun δ X hδ hX => (hK δ X hδ hX).mono fun n hn t y hy =>
      hn t y (hAB hy)⟩) (fun A B ⟨K, hK⟩ ⟨L, hL⟩ => ⟨max K L, fun δ X hδ hX => ?_⟩) fun y hy => ?_
  · filter_upwards [hK δ X hδ hX, hL δ X hδ hX, hr.eventually_gt_atTop 0] with n h1 h2 h3 t y hy
    exact hy.elim (fun hy => (h1 t y hy).mono (localScale_pos h3).le (le_max_left _ _) le_rfl)
      fun hy => (h2 t y hy).mono (localScale_pos h3).le (le_max_right _ _) le_rfl
  · obtain ⟨U, hU, hK⟩ := h y hy
    exact ⟨U, mem_nhdsWithin_of_mem_nhds hU, hK⟩

end SeibergWitten.MovingPath
