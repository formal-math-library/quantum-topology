/-
The collar of a compact manifold whose boundary is the two ends of a height.
-/
import Canon.Lemmas.Manifold.HalfSpaceBoundaryCollar
import Canon.Lemmas.Manifold.LevelCollar

/-!
# The collar of the two ends

Let the boundary of a compact manifold be the two ends of a height between `0` and `1`, which is not
critical there.  The boundary has a collar whose lines have speed one.

## Main results

* `Manifold.exists_collar_ends`
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- A smooth positive function on `(0, 1)` which is the distance to the nearer end near the ends. -/
theorem exists_contDiff_distance_to_ends :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ t ≤ 1 / 3, θ t = t) ∧ (∀ t, 2 / 3 ≤ t → θ t = 1 - t) ∧
      ∀ t ∈ Icc (1 / 3 : ℝ) (2 / 3), 1 / 3 ≤ θ t := by
  refine ⟨fun t => t + Real.smoothTransition (3 * t - 1) * (1 - 2 * t), ?_, fun t ht => ?_,
    fun t ht => ?_, fun t ht => ?_⟩
  · exact contDiff_id.add ((Real.smoothTransition.contDiff.comp (by fun_prop)).mul (by fun_prop))
  · simp [Real.smoothTransition.zero_of_nonpos (show 3 * t - 1 ≤ 0 by linarith)]
  · simp only [Real.smoothTransition.one_of_one_le (show 1 ≤ 3 * t - 1 by linarith)]
    ring
  · have h0 := Real.smoothTransition.nonneg (3 * t - 1)
    have h1 := Real.smoothTransition.le_one (3 * t - 1)
    obtain ⟨h2, h3⟩ := ht
    show _ ≤ t + Real.smoothTransition (3 * t - 1) * (1 - 2 * t)
    nlinarith [mul_nonneg h0 (show (0 : ℝ) ≤ 2 / 3 - t by linarith),
      mul_nonneg (sub_nonneg.2 h1) (show (0 : ℝ) ≤ t - 1 / 3 by linarith)]

variable {m : ℕ} {F : Type} [TopologicalSpace F] [T2Space F] [CompactSpace F]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) F] [IsManifold (𝓡∂ (m + 1)) ∞ F] {h : F → ℝ}

/-- **The collar of the ends.**  Let the boundary of a compact manifold be the two ends `0` and `1`
of a height between `0` and `1` which is not critical there.  Then the boundary has a collar whose
lines rise with speed one from the lower end and fall with speed one from the upper end, and which
holds all points near the two ends. -/
theorem exists_collar_ends (hs : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ h)
    (h01 : ∀ x, h x ∈ Icc (0 : ℝ) 1)
    (hb : ∀ x, (𝓡∂ (m + 1)).IsBoundaryPoint x ↔ h x = 0 ∨ h x = 1)
    (hreg : ∀ x, (𝓡∂ (m + 1)).IsBoundaryPoint x → ¬ IsCriticalPoint (𝓡∂ (m + 1)) h x) :
    letI : ChartedSpace (EuclideanSpace ℝ (Fin m)) ((𝓡∂ (m + 1)).boundary F) :=
      BoundaryChart.boundaryChartedSpace (m + 1) F
    ∃ (c : EuclideanHalfSpace 1 × (𝓡∂ (m + 1)).boundary F → F) (a : ℝ), 0 < a ∧ a ≤ 1 / 3 ∧
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c ∧ Injective c ∧
      (∀ y, c (halfLineMk 0, y) = y) ∧
      (∀ s y, halfLineCoord s < a → h (c (s, y)) = |h y - halfLineCoord s|) ∧
      ∀ x, h x < a ∨ 1 - a < h x → ∃ s y, halfLineCoord s < a ∧ c (s, y) = x := by
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin m)) ((𝓡∂ (m + 1)).boundary F) :=
    BoundaryChart.boundaryChartedSpace (m + 1) F
  have : IsManifold (𝓡 m) ∞ ((𝓡∂ (m + 1)).boundary F) :=
    BoundaryChart.isManifold_boundary (m + 1) F
  have : CompactSpace ((𝓡∂ (m + 1)).boundary F) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ (m + 1)) (M := F) (n := ∞) (by simp)).isCompact
  obtain ⟨θ, hθ, hθ0, hθ1, hθ2⟩ := exists_contDiff_distance_to_ends
  obtain ⟨c₀, hc₀, he₀, hc₀0, -⟩ := exists_collar_boundary_halfSpace (M := F) (m := m)
  have hθnn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ θ t := fun t ht => by
    rcases le_or_gt t (1 / 3) with h1 | h1
    · rw [hθ0 t h1]; exact ht.1
    rcases le_or_gt (2 / 3) t with h2 | h2
    · rw [hθ1 t h2]; linarith [ht.2]
    · linarith [hθ2 t ⟨h1.le, h2.le⟩]
  have hgs : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ fun x => θ (h x) := hθ.contMDiff.comp hs
  have hg0 : ∀ y : (𝓡∂ (m + 1)).boundary F, θ (h (c₀ (halfLineMk 0, y))) = 0 := fun y => by
    rw [hc₀0]
    rcases (hb y).1 y.2 with h0 | h0
    · rw [h0, hθ0 _ (by norm_num)]
    · rw [h0, hθ1 _ (by norm_num), sub_self]
  have hg1 : ∀ y : (𝓡∂ (m + 1)).boundary F,
      ¬ IsCriticalPoint (𝓡∂ (m + 1)) (fun x => θ (h x)) (c₀ (halfLineMk 0, y)) := fun y hy => by
    rw [hc₀0] at hy
    refine hreg y y.2 ⟨hs.mdifferentiableAt (by simp), ?_⟩
    rcases (hb y).1 y.2 with h0 | h0
    · have h1 : (fun x => θ (h x)) =ᶠ[𝓝 (y : F)] h := by
        filter_upwards [hs.continuous.continuousAt.eventually
          (gt_mem_nhds (show h y < 1 / 3 by rw [h0]; norm_num))] with x hx
        exact hθ0 _ hx.le
      rw [← h1.mfderiv_eq]
      exact hy.2
    · have h1 : (fun x => θ (h x)) =ᶠ[𝓝 (y : F)] fun x => 1 - h x := by
        filter_upwards [hs.continuous.continuousAt.eventually
          (lt_mem_nhds (show 2 / 3 < h y by rw [h0]; norm_num))] with x hx
        exact hθ1 _ hx.le
      have h2 := hy.2
      rw [h1.mfderiv_eq, show (fun x => 1 - h x) = (fun _ => (1 : ℝ)) - h from rfl,
        ((hasMFDerivAt_const (I := 𝓡∂ (m + 1)) (I' := 𝓘(ℝ, ℝ)) (1 : ℝ) (y : F)).sub
          (hs.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv] at h2
      exact neg_eq_zero.1 ((zero_sub _).symm.trans h2)
  obtain ⟨c, κ, hc, hi, hc0, -, hκ, hκm, a₁, ha₁, hκa⟩ := exists_collar_heights
    (g := fun x => θ (h x)) hc₀ he₀.injective
    (fun y => by rw [hc₀0]; exact y.2) hgs (fun x => hθnn _ (h01 x)) hg0 hg1
  simp only [hc₀0] at hc0
  -- the lines stay near their end for a while
  obtain ⟨a₂, ha₂, hside⟩ := exists_forall_halfLineCoord_lt_mem
    (O := {p : EuclideanHalfSpace 1 × (𝓡∂ (m + 1)).boundary F | |h (c p) - h p.2| < 1 / 3})
    (isOpen_lt ((((hs.continuous.comp hc.contMDiff.continuous).sub
      (hs.continuous.comp (continuous_subtype_val.comp continuous_snd)))).abs) continuous_const)
    (fun y => by simp [hc0])
  obtain ⟨b, hb0, hb1, hb2, hb3⟩ : ∃ b > 0, b ≤ a₁ ∧ b ≤ a₂ ∧ b ≤ 1 / 3 :=
    ⟨min (min a₁ a₂) (1 / 3), by positivity, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
  have hline : ∀ s y, halfLineCoord s < b →
      h (c (s, y)) = |h y - halfLineCoord s| ∧ θ (h (c (s, y))) = halfLineCoord s := by
    intro s y hs
    have h1 : θ (h (c (s, y))) = halfLineCoord s := by
      rw [← hκa _ (hs.le.trans hb1)]
      exact hκ s y
    have h2 : |h (c (s, y)) - h y| < 1 / 3 := hside (s, y) (hs.trans_le hb2)
    have h3 := halfLineCoord_nonneg s
    refine ⟨?_, h1⟩
    rw [abs_lt] at h2
    rcases (hb y).1 y.2 with h0 | h0 <;> rw [h0] at h2 ⊢
    · rw [hθ0 _ (by linarith)] at h1
      rw [h1, zero_sub, abs_neg, abs_of_nonneg h3]
    · rw [hθ1 _ (by linarith)] at h1
      rw [abs_of_nonneg (by linarith)]
      linarith
  -- the rest of the manifold is away from the ends
  have hK : IsCompact (c '' {p | halfLineCoord p.1 < b})ᶜ :=
    (hc.isOpenMap _ (isOpen_lt (continuous_halfLineCoord.comp continuous_fst)
      continuous_const)).isClosed_compl.isCompact
  obtain ⟨a', ha', hK'⟩ := hK.exists_forall_le' (f := fun x => θ (h x)) (a := 0)
    hgs.continuous.continuousOn fun x hx => by
      refine lt_of_le_of_ne (hθnn _ (h01 x)) fun h0 => hx ?_
      have hx : (𝓡∂ (m + 1)).IsBoundaryPoint x := by
        rw [hb]
        by_contra! h1
        have h2 := lt_of_le_of_ne (h01 x).1 (Ne.symm h1.1)
        have h3 := lt_of_le_of_ne (h01 x).2 h1.2
        rcases le_or_gt (h x) (1 / 3) with h4 | h4
        · rw [hθ0 _ h4] at h0
          exact h1.1 h0.symm
        rcases le_or_gt (2 / 3) (h x) with h5 | h5
        · rw [hθ1 _ h5] at h0
          exact h1.2 (sub_eq_zero.1 h0.symm).symm
        · linarith [hθ2 _ ⟨h4.le, h5.le⟩]
      exact ⟨(halfLineMk 0, ⟨x, hx⟩), by simpa using hb0, hc0 ⟨x, hx⟩⟩
  have hab := min_le_left b a'
  refine ⟨c, min b a', lt_min hb0 ha', hab.trans hb3, hc, hi, hc0,
    fun s y hs => (hline s y (hs.trans_le hab)).1, fun x hx => ?_⟩
  have hθx : θ (h x) < min b a' := by
    rcases hx with hx | hx
    · rwa [hθ0 _ (by linarith)]
    · rw [hθ1 _ (by linarith)]
      linarith
  by_contra! h1
  refine absurd (hK' x fun ⟨⟨s, y⟩, hs, he⟩ => h1 s y ?_ he)
    (not_le.2 (hθx.trans_le (min_le_right _ _)))
  have h2 := (hline s y hs).2
  rw [he] at h2
  rwa [← h2]

end Manifold
