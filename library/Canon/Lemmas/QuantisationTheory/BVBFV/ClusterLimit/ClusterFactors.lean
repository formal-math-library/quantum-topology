/-
Products of edges of shrinking clusters carry no mass.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.EdgeLimit
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.Negligible
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.WedgeDifference

/-!
# Factors of shrinking clusters

A velocity which respects the scales of configurations is, for each pair of linear positions,
one which scales the pair.  If each factor of a product is bounded on such velocities and tends
uniformly to a flat factor, and the flat product integrates to zero, the product carries no mass
at the cluster.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.exists_isEdgeTame`
* `QuantisationTheory.BVBFV.ClusterLimit.exists_negligible_of_factors`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Filter Set Metric Function BVBFV
open scoped Topology

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {n : ℕ} {J K : Type*}

/-- **A tame velocity is tame on every pair of linear positions.** -/
theorem exists_isEdgeTame {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {H : J → X →L[ℝ] ℝ} {D : K → X →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    (ℓ : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)
    (base pa pb : X →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) {j k : J} {a : K}
    (hj : H j = ℓ.comp pa) (hk : H k = ℓ.comp pb) (hD : D a = pa - pb) (C₀ : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ z σ, 0 < σ → ∀ v : X × ℝ, IsSeamTame H D C₀ z σ v →
      IsEdgeTame ℓ C (pa z) (pb z) σ (base v.1, pa v.1, pb v.1, v.2) := by
  obtain ⟨K₁, hK₁, hnorm⟩ := exists_norm_le_coordinateNorm (n := n)
  set B := ‖base‖ + ‖pb‖ + 2 * K₁
  refine ⟨|C₀| * B, by positivity, fun z σ hσ v hv => ?_⟩
  have hC₀ : 0 ≤ C₀ := (norm_nonneg v.1).trans hv.1
  rw [abs_of_nonneg hC₀]
  obtain ⟨lam, hlam, hlm, h0, hjv, hkv, hdv⟩ := exists_pair_scaling hC₀ hσ hv a j k
  simp only [hD, hj, hk, sub_apply, ContinuousLinearMap.coe_comp, Function.comp_apply]
    at hdv hjv hkv
  set m := pairScale H D a j k z σ with hm
  set e := edgeScale ℓ (pa z) (pb z) σ
  have hme : m ≤ e := by
    simp only [hm, pairScale, hD, hj, hk, sub_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply]
    exact max_le_max (max_le_max (coordinateNorm_le fun i =>
      (Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le _ i)) le_rfl) le_rfl
  have hem : e ≤ K₁ * m := by
    have h1 : ∀ {x : ℝ}, 0 ≤ x → x ≤ m → x ≤ K₁ * m := fun hx hxm =>
      hxm.trans (le_mul_of_one_le_left (hx.trans hxm) hK₁)
    simp only [hm, pairScale, hD, hj, hk, sub_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply] at h1 ⊢
    refine max_le (max_le ((hnorm _).trans (mul_le_mul_of_nonneg_left
      ((le_max_left _ _).trans (le_max_left _ _)) (zero_le_one.trans hK₁)))
      (h1 hσ.le ((le_max_right _ _).trans (le_max_left _ _)))) (max_le ?_ ?_)
    · exact h1 (abs_nonneg _) ((le_max_left _ _).trans (le_max_right _ _))
    · exact h1 (abs_nonneg _) ((le_max_right _ _).trans (le_max_right _ _))
  have he0 : 0 ≤ e := (hσ.le.trans ((le_max_right _ _).trans (le_max_left _ _)))
  have h2 : 2 * C₀ * m ≤ C₀ * B * e := by
    refine (mul_le_mul_of_nonneg_left hme (by linarith)).trans (mul_le_mul_of_nonneg_right ?_ he0)
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left
      (by simp only [B]; linarith [norm_nonneg base, norm_nonneg pb]) hC₀
  refine ⟨?_, ?_, lam, hlam, ?_, h0.trans h2, hjv.trans h2, hkv.trans h2, ?_⟩
  · refine (base.le_opNorm _).trans ((mul_le_mul_of_nonneg_left hv.1 (norm_nonneg _)).trans ?_)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left
      (by simp only [B]; linarith [norm_nonneg pb]) hC₀
  · refine (pb.le_opNorm _).trans ((mul_le_mul_of_nonneg_left hv.1 (norm_nonneg _)).trans ?_)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left
      (by simp only [B]; linarith [norm_nonneg base]) hC₀
  · refine (mul_le_mul_of_nonneg_left hem hlam).trans ?_
    rw [mul_left_comm, mul_comm C₀]
    exact (mul_le_mul_of_nonneg_left hlm (zero_le_one.trans hK₁)).trans
      (mul_le_mul_of_nonneg_right (by simp only [B]; linarith [norm_nonneg base, norm_nonneg pb])
        hC₀)
  · refine (hnorm _).trans ?_
    refine (mul_le_mul_of_nonneg_left hdv (zero_le_one.trans hK₁)).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hme (by linarith))
      (zero_le_one.trans hK₁)).trans ?_
    rw [show K₁ * (2 * C₀ * e) = C₀ * (2 * K₁) * e by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by simp only [B]; linarith [norm_nonneg base, norm_nonneg pb]) hC₀) he0

variable {W Y : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] [Fintype J] [Fintype K] {N : ℕ}
  {H : J → W × Y →L[ℝ] ℝ} {D : K → W × Y →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}

/-- **No mass at clusters, factor by factor.** -/
theorem exists_negligible_of_factors (μ : Measure W) [μ.IsAddHaarMeasure] (ν : Measure Y)
    [ν.IsAddHaarMeasure] (e : Basis (Fin N) ℝ (W × Y)) (hH : ∀ j, H j ≠ 0) (hD : ∀ a, D a ≠ 0) :
    ∃ C, ∀ (S : Set W), IsCompact S → ∀ (r₀ : ℝ), 0 < r₀ →
      ∀ {ι : Type} (L : List ι) (q : ι → ℕ)
        (a : ℝ → (W × Y) × ℝ → ∀ i, ((W × Y) × ℝ) [⋀^Fin (q i)]→L[ℝ] ℝ) (R : ℝ), 0 ≤ R →
      ∀ κ : ℝ → ℝ, Tendsto κ (𝓝[>] 0) (𝓝 0) →
      ∀ (f : ℝ → W × Y → ℝ) (Φ : W × Y → ℝ),
        (∀ w ∈ S, ∀ y ∈ closedBall (0 : Y) 1, ∀ σ ∈ Ioc (0 : ℝ) 1,
          ∀ i ∈ L, ∀ u : Fin (q i) → (W × Y) × ℝ, (∀ l, IsSeamTame H D C (w, y) σ (u l)) →
            |a 0 ((w, y), σ) i u| ≤ R ∧
            ∀ r ∈ Ioc (0 : ℝ) r₀, |a r ((w, y), σ) i u - a 0 ((w, y), σ) i u| ≤ κ r) →
        (∀ w ∈ S, ∀ y ∈ closedBall (0 : Y) 1, ∀ σ ∈ Ioc (0 : ℝ) 1,
          (σ ^ finrank ℝ Y)⁻¹ * Φ (w, σ⁻¹ • y) =
              wedgeValue (L.map fun i => (⟨q i, a 0 ((w, y), σ) i⟩ : HomForm ((W × Y) × ℝ)))
                (fun i => (e i, 0)) ∧
            ∀ r ∈ Ioc (0 : ℝ) r₀, r ^ finrank ℝ Y * f (r * σ) (w, r • y) =
              wedgeValue (L.map fun i => (⟨q i, a r ((w, y), σ) i⟩ : HomForm ((W × Y) × ℝ)))
                (fun i => (e i, 0))) →
        AEStronglyMeasurable Φ ((μ.restrict S).prod ν) →
        (∀ᶠ h in 𝓝[>] 0, AEStronglyMeasurable (f h) ((μ.restrict S).prod ν)) →
        (∀ᵐ w ∂μ.restrict S, ∫ y, Φ (w, y) ∂ν = 0) →
        ∀ χ : W × Y → ℝ, Continuous χ → HasCompactSupport χ → (∀ w, w ∉ S → ∀ y, χ (w, y) = 0) →
        ∀ θ : Y → ℝ, Continuous θ → (∀ y, |θ y| ≤ 1) → (∀ y, 1 < ‖y‖ → θ y = 0) →
        ∀ ε, 0 < ε → ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ),
          |∫ z, χ z * θ (r⁻¹ • z.2) * f h z ∂μ.prod ν| ≤ ε := by
  obtain ⟨C, hC⟩ := exists_negligible μ ν e hH hD
  refine ⟨C, fun S hS r₀ hr₀ ι L q a R hR κ hκ f Φ hfac hval hΦm hfm hzero => ?_⟩
  have hκ' : Tendsto (fun r => |κ r|) (𝓝[>] 0) (𝓝 0) := by simpa using hκ.abs
  obtain ⟨r₁, hr₁, hsmall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    (hκ'.eventually (ge_mem_nhds one_pos))
  obtain ⟨B, hB0, hB⟩ := exists_wedgeValue_bound (V := (W × Y) × ℝ) L q R hR N
  obtain ⟨B', hB'0, hB'⟩ :=
    exists_wedgeValue_sub_bound (V := (W × Y) × ℝ) L q (R + 1) (by linarith) N
  choose ω hω using fun (r : ℝ) (p : (W × Y) × ℝ) => exists_alternatingMap_eq_wedgeValue
    (L.map fun i => (⟨q i, a r p i⟩ : HomForm ((W × Y) × ℝ))) N
  refine hC S hS (min r₀ r₁) (lt_min hr₀ hr₁) ω B hB0 (fun r => B' * |κ r|)
    (by simpa using hκ'.const_mul B') f Φ
    (fun w hw y hy σ hσ _ _ v hv => ⟨?_, fun r hr => ?_⟩)
    (fun w hw y hy σ hσ _ _ => ?_) hΦm hfm hzero
  · rw [hω]
    exact hB {u | IsSeamTame H D C (w, y) σ u} _
      (fun i hi u hu => (hfac w hw y hy σ hσ i hi u hu).1) v hv
  · rw [hω, hω]
    refine hB' {u | IsSeamTame H D C (w, y) σ u} _ _ |κ r| (abs_nonneg _) (fun i hi u hu => ?_) v hv
    obtain ⟨h0, h1⟩ := hfac w hw y hy σ hσ i hi u hu
    have h2 := h1 r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩
    have h3 : |κ r| ≤ 1 := hsmall ⟨hr.1, hr.2.trans (min_le_right _ _)⟩
    refine ⟨?_, h0.trans (by linarith), h2.trans (le_abs_self _)⟩
    have := abs_sub_abs_le_abs_sub (a r ((w, y), σ) i u) (a 0 ((w, y), σ) i u)
    linarith [le_abs_self (κ r)]
  · obtain ⟨h0, h1⟩ := hval w hw y hy σ hσ
    simp only [hω]
    exact ⟨h0, fun r hr => h1 r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩⟩

end QuantisationTheory.BVBFV.ClusterLimit

end
