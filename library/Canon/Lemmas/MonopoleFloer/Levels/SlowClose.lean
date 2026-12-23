/-
The complexes at the ends of slow paths of data.
-/
import Canon.Lemmas.MonopoleFloer.Levels.CloseTimes
import Canon.Lemmas.MonopoleFloer.Levels.ComplexExists
import Canon.Lemmas.MonopoleFloer.Levels.Path
import Canon.Lemmas.MonopoleFloer.Levels.SlowPath
import Canon.Lemmas.MonopoleFloer.Levels.TorsionPeriod
import Canon.Lemmas.MonopoleFloer.Levels.Values

/-!
# Complexes along slow paths

The metric and the perturbation change slowly along a path of data.  Then the complexes at its ends
are close to each other for all large multiples of the perturbation, up to each level.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_isClose_of_isSlow`
-/

open Filter Manifold MonopoleFloer MonopoleFloer.LevelComplex Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {N : ℕ}

/-- **The complexes at the ends of a slow path** are close to each other, for large perturbations in
degrees that are not too large. -/
theorem exists_isClose_of_isSlow (K a b : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ c > 0, ∀ (P : DataPath Y) l, P.IsSlow l K c →
      (∀ r t, ((P.scale r).datum t).HasDegreePeriod N) →
      (∀ r t, ((P.scale r).datum t).HasDegreePeriod 0 → N = 0) → ∀ S : Set ℤ, S.Finite →
      ∃ r₀, ∀ r ≥ r₀, ∀ c₀ c₁, |c₀| ≤ b → |c₁ - c₀| ≤ c → ∃ δ > 0,
        ∀ X ∈ ((P.scale r).datum 0).complexes (Real.pi * r)⁻¹ c₀ ⌊r⌋ N ℤ δ,
        ∀ X' ∈ ((P.scale r).datum 1).complexes (Real.pi * r)⁻¹ c₁ ⌊r⌋ N ℤ δ,
          IsClose S a η X X' := by
  obtain ⟨C, hC0, hC⟩ := exists_slope_le_of_isSlow (Y := Y) K
  set B := C * (|a| + |b| + 4 + C) + 1
  have hB : 1 ≤ B := le_add_of_nonneg_left (by positivity)
  refine ⟨min 1 (η / (2 * B)), by positivity, fun P l h hN hN0 S hS => ?_⟩
  set c := min 1 (η / (2 * B))
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := min_le_left _ _
  have hcB : c * B ≤ η / 2 := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq ?_
    field_simp
  obtain ⟨r₀, hr₀, hr⟩ := hC P l c h S hS
  obtain ⟨r₁, hr₁⟩ := eventually_atTop.1 (h.eventually_hasHighReducibles (isCompact_Icc
    (a := (0 : ℝ)) (b := 1)))
  obtain ⟨M, hM⟩ := hS.bddAbove
  refine ⟨max (max r₀ r₁) (M + 4), fun r hrr c₀ c₁ h0 h1 => ?_⟩
  simp only [max_le_iff] at hrr
  obtain ⟨⟨hrr, hr1⟩, hrM⟩ := hrr
  replace hr₁ := hr₁ r hr1
  have hr0 : 0 < r := hr₀.trans_le hrr
  have hPr := hN r
  have hκ : (0 : ℝ) < (Real.pi * r)⁻¹ := by positivity
  set w : ℝ → ℝ := fun t => c₀ + t * (c₁ - c₀)
  have hw : Continuous w := by fun_prop
  have hwd (t : ℝ) : HasDerivAt w (c₁ - c₀) t := by
    simpa [w] using ((hasDerivAt_id t).mul_const (c₁ - c₀)).const_add c₀
  have hw' {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 2) : |w t| ≤ |b| + 2 := by
    have h2 : |t| ≤ 2 := abs_le.2 ⟨by linarith [ht.1], ht.2⟩
    refine (abs_add_le _ _).trans (add_le_add (h0.trans (le_abs_self b)) ?_)
    rw [abs_mul]
    nlinarith [abs_nonneg t, abs_nonneg (c₁ - c₀)]
  obtain ⟨δ, hδ, hcl⟩ := exists_isClose_of_slope (S := S) (c := a) (M := fun _ => c * B)
    (D := fun t => (P.scale r).complexes (fun _ => (Real.pi * r)⁻¹) w (fun _ => ⌊r⌋) N ℤ t)
    zero_le_one continuousOn_const (fun _ _ => by positivity)
    (fun t ht δ hδ => complexes_nonempty (hPr t) (hr₁ t ht) hδ)
    (fun t _ => (P.scale r).monotone_complexes _ _ _ _ _ _)
    (fun t _ η hη => by
      obtain ⟨ρ, hρ, h⟩ := exists_forall_isClose (P := P.scale r) (N := N) (ν := fun _ => ⌊r⌋)
        (c₀ := w) (M := M + 3) (t := t) continuous_const (fun _ => hκ) hw
        (.of_forall fun _ => Int.le_floor.2 (by push_cast; linarith)) hS
        (fun h => ⟨hN0 r t (SliceDatum.hasDegreePeriod_zero_iff.2 h), fun k hk => by
          linarith [hM hk]⟩) (a + 1) hη
      exact ⟨ρ, hρ, fun s _ => h s⟩)
    (fun t ht => by
      refine (exists_values (P := P.scale r) (ν := fun _ => ⌊r⌋) (N := N) (R := ℤ) (S := S) (t := t)
        (κ := fun _ => (Real.pi * r)⁻¹) (c₀ := w) (b := -C - (|b| + 2)) (c := a + 1)
        (M := fun _ => c * B) contDiffAt_const hκ
        ((contDiff_const.add (contDiff_id.mul contDiff_const)).contDiffAt) continuousAt_const
        ?_).imp fun V hV => hV.imp_right fun h ε hε => (h ε hε).imp fun ρ h =>
          h.imp_right fun h s _ => h s
      have ht' : Icc (-1 : ℝ) 2 ∈ 𝓝 t := Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
      filter_upwards [ht'] with s hs x hx T hT hT1 m hm k hk hle
      obtain ⟨h2, h3⟩ := hr r hrr s hs x hx T hT hT1 m hm k hk
      have h4 : (P.scale r).levelAt (fun _ => (Real.pi * r)⁻¹) w s x (m - k) =
          (P.scale r).levelAt (fun _ => (Real.pi * r)⁻¹) (fun _ => 0) s x (m - k) + w :=
        funext fun t => by simp [levelAt]
      have h5 := abs_le.1 (hw' hs)
      set u := (P.scale r).levelAt (fun _ => (Real.pi * r)⁻¹) (fun _ => 0) s x (m - k)
      rw [h4] at hle ⊢
      rw [Pi.add_apply] at hle
      refine ⟨by rw [Pi.add_apply]; linarith, ?_⟩
      by_cases h6 : DifferentiableAt ℝ u s
      · rw [deriv_add h6 (hwd s).differentiableAt, (hwd s).deriv]
        refine (abs_add_le _ _).trans ((add_le_add h2 h1).trans ?_)
        have h7 : u s + C ≤ |a| + |b| + 4 + C := by linarith [le_abs_self a]
        have h8 := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ C * c)
        simp only [B]
        linarith
      · have h7 : ¬DifferentiableAt ℝ (u + w) s := fun h7 => h6 <| by
          simpa using h7.sub (hwd s).differentiableAt
        rw [deriv_zero_of_not_differentiableAt h7, abs_zero]
        positivity) (η := η / 2) (half_pos hη)
  refine ⟨δ, hδ, fun X hX X' hX' => ?_⟩
  have h2 := hcl X ?_ X' ?_
  · refine h2.mono subset_rfl le_rfl ?_
    rw [intervalIntegral.integral_const]
    simp only [sub_zero, one_smul]
    linarith
  · rw [complexes, show w 0 = c₀ by simp [w]]
    exact hX
  · rw [complexes, show w 1 = c₁ by simp [w]]
    exact hX'

end FurtherProofs.MonopoleKnot.DataPath
