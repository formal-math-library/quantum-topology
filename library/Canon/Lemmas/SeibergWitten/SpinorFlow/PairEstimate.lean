/-
The extended Hessian near spinors without zeros.
-/
import Canon.Lemmas.SeibergWitten.SpinorFlow.PairTube
import Canon.Lemmas.SeibergWitten.VortexLine.TubeCutoff

/-!
# The extended Hessian near spinors without zeros

Near a large multiple of two sections without common zeros in tubes about closed orbits, and with a
large spinor off the tubes, the extended Hessian has no kernel. We glue the estimates in the tubes
and off the tubes with cut-off functions.

## Main result

* `SeibergWitten.VortexLine.exists_le_sliceOperator_of_isHolomorphicPair`: the estimate.
-/

open Complex Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.PlaneVortex
open FarTopology.InstantonClosed (FrameFields jetNorm)
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexLine

variable {κ : ℝ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ}
  [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **The extended Hessian is bounded below near spinors without zeros.** -/
theorem exists_le_sliceOperator_of_isHolomorphicPair {ι : Type*} [Fintype ι] {T : ι → LinearTube e}
    (hT : ∀ i, (T i).IsAdapted he u v b)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hκ : 0 < κ) {q α β : ι → ℂ → ℂ} (h : ∀ i, IsHolomorphicPair (q i) (α i) (β i))
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hu0 : ∀ y, u y ≠ 0) :
    ∃ ε R₀ : ℝ, 0 < ε ∧ ∀ R, R₀ ≤ R → ∃ c ρ₀, 0 < c ∧ ∀ ρ s : ℝ, ρ₀ ≤ ρ → 1 ≤ s →
      ∀ (w : MonopoleFloer.Field Y) (hw : IsSmoothField w) (V : FrameFields he SpinorPair),
      (∀ i, ∀ p : ℝ × ℂ, ‖p.2‖ < 2 * R / ρ → ‖extendedSection (0, w) (T i p) -
        pairValue !₂[ρ * q i (ρ * p.2), s * ρ * √(2 * κ) * α i (ρ * p.2)]
          !₂[0, s * ρ * √(2 * κ) * β i (ρ * p.2)]‖ ≤ ε * (s * ρ)) →
      (∀ y, (∀ i, y ∉ (T i).image (R / ρ)) → s * ρ * √(2 * κ) / 2 ≤ ‖w.2 y‖ ∧
        ‖w.1 y‖ ≤ ε * (s * ρ) ∧ ∀ k, ‖frameDeriv e k w.2 y‖ ≤ ε * (s * ρ) ^ 2) →
      c * (s * ρ) * ‖V‖ ≤ ‖sliceOperator hn isSmoothMap_zero hw V‖ := by
  have hs2 : 0 < √(2 * κ) := by positivity
  choose ε₁ c₁ hε₁ hc₁ H₁ using fun i => (hT i).exists_le_pair (h i) hκ hn
  obtain ⟨ε₂, c₂, s₀, hε₂, hc₂, H₂⟩ := exists_le_sliceOperator_of_massive hn hu0
  choose C hC H₃ using fun i => (T i).exists_cutoff (he := he)
  have h0 {r : ℝ} (hr : 0 < r) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ r :=
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds hr)
  have h1 {r : ℝ} (hr : 0 < r) : ∀ᶠ c in 𝓝[>] (0 : ℝ), c ^ 2 ≤ r :=
    (h0 (Real.sqrt_pos.2 hr)).mp (eventually_mem_nhdsWithin.mono fun c hc hcr =>
      (pow_le_pow_left₀ (le_of_lt hc) hcr 2).trans_eq (Real.sq_sqrt hr.le))
  obtain ⟨ε, ⟨⟨hε, hε1⟩, hε2⟩, hε3⟩ := ((((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))
    (a := 0)).and (eventually_all.2 fun i => h0 (hε₁ i))).and (h0 (mul_pos hε₂ hs2))).and
      (h0 (mul_pos hε₂ (mul_pos two_pos hκ)))).exists
  obtain ⟨c, ⟨hc, hc1⟩, hc2⟩ := (((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))
    (a := 0)).and (eventually_all.2 fun i => h1 (hc₁ i))).and
      (h1 (mul_pos hc₂ (mul_pos two_pos hκ)))).exists
  replace hε : 0 < ε := hε
  replace hc : 0 < c := hc
  set n : ℝ := 2 * Fintype.card ι + 1
  have hn0 : 0 < n := by positivity
  refine ⟨ε, max 1 (12 * (∑ i, C i) / c), hε, fun R hR => ?_⟩
  have hR0 : 0 < R := one_pos.trans_le ((le_max_left _ _).trans hR)
  have hRK := (le_max_right _ _).trans hR
  rw [div_le_iff₀ hc] at hRK
  have h2 (i : ι) : ∀ᶠ ρ in atTop, 2 * R / ρ < (T i).radius :=
    (tendsto_const_nhds.div_atTop tendsto_id).eventually (gt_mem_nhds (T i).radius_pos)
  have h3 : ∀ᶠ ρ in atTop, s₀ ≤ ρ * √(2 * κ) :=
    (tendsto_id.atTop_mul_const hs2).eventually_ge_atTop s₀
  obtain ⟨ρ₀, hρ₀⟩ := eventually_atTop.1 (((((eventually_gt_atTop 0).and h3).and
    (eventually_all.2 h2)).and (eventually_all.2 fun i => H₁ i (2 * R))).and
      (eventually_all.2 fun i => H₃ i R hR0))
  refine ⟨c / (2 * n), ρ₀, by positivity, fun ρ s hρ hs w hw V hwv hV => ?_⟩
  obtain ⟨⟨⟨⟨hρ0, hρs⟩, hρR⟩, H₄⟩, H₅⟩ := hρ₀ ρ hρ
  choose χ hχ h4 h5 h6 h7 using H₅
  set L := sliceOperator hn isSmoothMap_zero hw
  set W : ι → FrameFields he SpinorPair := fun i =>
    .mk he (fun y => χ i y • V y) ((hχ i).smul V.contMDiff)
  have hsρ : 0 < s * ρ := mul_pos (one_pos.trans_le hs) hρ0
  have h8 (i : ι) : ‖L (W i)‖ ≤ ‖L V‖ + 3 * (C i * (ρ / R)) * ‖V‖ :=
    norm_sliceOperator_smul_le hn hw V (hχ i) (h6 i)
      (mul_nonneg (hC i) (div_nonneg hρ0.le hR0.le)) (h7 i)
  have h9 (i : ι) : c * (s * ρ) * ‖W i‖ ≤ ‖L (W i)‖ := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (le_trans ?_
      (H₄ i s hs w hw (W i) (fun p hp => (hwv i p hp).trans
        (mul_le_mul_of_nonneg_right (hε1 i) hsρ.le)) fun y hy => ?_))
    · rw [mul_pow, mul_pow]
      gcongr
      exact hc1 i
    · show χ i y • V y = 0
      rw [h5 i y hy, zero_smul]
  set W₀ := V - ∑ i, W i
  have h10 (y : Y) (i : ι) (hy : y ∈ (T i).image (R / ρ)) : W₀ y = 0 := by
    have h11 : (∑ j, W j) y = ∑ j, χ j y • V y := map_sum
      (⟨⟨fun U => U y, rfl⟩, fun _ _ => rfl⟩ : FrameFields he SpinorPair →+ SpinorPair) W _
    have h12 (j : ι) {r : ℝ} (hr : r ≤ (T j).radius) (h : y ∈ (T j).image r) :
        y ∈ (T j).image (T j).radius := by
      obtain ⟨p, hp, rfl⟩ := h
      exact ⟨p, lt_of_lt_of_le hp hr, rfl⟩
    have h13 : R / ρ ≤ 2 * R / ρ := div_le_div_of_nonneg_right (by linarith) hρ0.le
    rw [FrameFields.coe_sub, Pi.sub_apply, h11, Finset.sum_eq_single i (fun j _ hj => ?_)
      fun h => (h (Finset.mem_univ i)).elim, h4 i y hy, one_smul, sub_self]
    rw [h5 j y fun h => Set.disjoint_left.1 (hd hj) (h12 j (hρR j).le h)
      (h12 i (h13.trans (hρR i).le) hy), zero_smul]
  have h11 : c * (s * ρ) * ‖W₀‖ ≤ ‖L W₀‖ := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (le_trans ?_
      (H₂ (s * ρ * √(2 * κ)) (hρs.trans ?_) w hw W₀ fun y hy => ?_))
    · rw [mul_pow, mul_pow, mul_pow _ √(2 * κ), Real.sq_sqrt (by positivity)]
      have h12 := mul_le_mul_of_nonneg_right hc2 (show 0 ≤ (s * ρ) ^ 2 * ‖W₀‖ ^ 2 by positivity)
      have h13 := mul_nonneg hc₂.le (sq_nonneg (jetNorm e 1 W₀))
      linarith
    · rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) hs
    · obtain ⟨h12, h13, h14⟩ := hV y fun i hi => hy (h10 y i hi)
      refine ⟨h12, h13.trans ?_, fun k => (h14 k).trans ?_⟩
      · exact (mul_le_mul_of_nonneg_right hε2 hsρ.le).trans_eq (by ring)
      · rw [mul_pow _ √(2 * κ), Real.sq_sqrt (by positivity)]
        exact (mul_le_mul_of_nonneg_right hε3 (sq_nonneg _)).trans_eq (by ring)
  have h12 : ‖V‖ ≤ ‖W₀‖ + ∑ i, ‖W i‖ := by
    refine le_trans ?_ (add_le_add_right (norm_sum_le _ W) _)
    simpa [W₀] using norm_add_le W₀ (∑ i, W i)
  have h13 : ‖L W₀‖ ≤ ‖L V‖ + ∑ i, ‖L (W i)‖ := by
    rw [map_sub, map_sum]
    exact (norm_sub_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
  have h14 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h8 i
  have h15 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h9 i
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h14
  rw [← Finset.mul_sum] at h15
  have h16 : ∑ i, 3 * (C i * (ρ / R)) * ‖V‖ = 3 * (∑ i, C i) * (ρ / R) * ‖V‖ := by
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  have h17 : 12 * (∑ i, C i) * (ρ / R) ≤ c * ρ := by
    rw [← mul_div_assoc, div_le_iff₀ hR0]
    exact (mul_le_mul_of_nonneg_right hRK hρ0.le).trans_eq (by ring)
  have h18 := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hρ0.le hs) hc.le
  have h19 := mul_le_mul_of_nonneg_right (h17.trans h18) (norm_nonneg V)
  have h20 := mul_le_mul_of_nonneg_left h12 (mul_nonneg hc.le hsρ.le)
  have h21 : c * (s * ρ) * ‖V‖ ≤ 2 * n * ‖L V‖ := by
    rw [h16] at h14
    simp only [n]
    linarith
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm ‖L V‖]
  exact h21

end SeibergWitten.VortexLine
