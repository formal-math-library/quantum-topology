/-
The quantum of energy for curves on the plane and the half plane.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.Local.Affine
import Canon.Lemmas.Symplectic.GromovCompactness.Local.Energy
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.PuncturedLimit

/-!
# The quantum

A square of any size in the plane or the half plane, blown down to a square of the strip, reduces
small energy estimates to those on the strip: energy below one amount `ħ` on a square of half side
`r` bounds the derivatives of order `k` on a quarter of it by `C / r ^ k`.

## Main results

* `IsCurveSide.exists_strip_reading`: the square in the strip.
* `IsCurveSetting.exists_quantum`: the bounds, uniform in structures, curves, points and scales.
-/

open Set Filter Metric MeasureTheory FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace Symplectic.GromovCompactness

/-- Any square of a side is the image of a square of half side `1 / 4` near the strip by a
reparametrisation that carries the strip to the side on an open set about that square, which does
not meet the far edge. -/
theorem IsCurveSide.exists_strip_reading {S : Set (ℝ × ℝ)} (hS : IsCurveSide S) (z : ℝ × ℝ)
    {r : ℝ} (hr : 0 < r) :
    ∃ (z₀ c : ℝ × ℝ) (U : Set (ℝ × ℝ)), IsOpen U ∧ closedBall z₀ (1 / 4) ⊆ U ∧
      affineMap c (4 * r) z₀ = z ∧
      ∀ ζ ∈ U, ζ.1 < 1 ∧ (affineMap c (4 * r) ζ ∈ S ↔ ζ ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := by
  have hball : ∀ {p q : ℝ × ℝ}, q ∈ closedBall p (1 / 4) → |q.1 - p.1| ≤ 1 / 4 := fun {p q} hq => by
    have h := (mem_closedBall.1 hq)
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq] at h
    exact h.1
  by_cases hfar : S = univ ∨ r < z.1
  · refine ⟨(1 / 2, 0), (z.1 - 2 * r, z.2),
      {ζ | 0 < ζ.1 ∧ ζ.1 < 1 ∧ (S = univ ∨ 0 < z.1 - 2 * r + 4 * r * ζ.1)}, ?_, ?_, ?_, ?_⟩
    · refine (isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_fst continuous_const).inter ?_)
      by_cases hu : S = univ
      · simp only [hu, true_or]; exact isOpen_univ
      · simp only [hu, false_or]
        exact isOpen_lt continuous_const (by fun_prop)
    · intro q hq
      have h := abs_le.1 (hball hq)
      simp only at h
      refine ⟨by linarith, by linarith, hfar.imp id fun hz => ?_⟩
      nlinarith
    · ext <;> simp <;> ring
    · rintro ζ ⟨h0, h1, h2⟩
      refine ⟨h1, iff_of_true ?_ ⟨⟨h0.le, h1.le⟩, mem_univ _⟩⟩
      rcases h2 with h2 | h2
      · rw [h2]; exact mem_univ _
      · rcases hS with rfl | rfl
        · exact mem_univ _
        · exact ⟨by simpa using h2.le, mem_univ _⟩
  · simp only [not_or, not_lt] at hfar
    obtain rfl := hS.resolve_left hfar.1
    refine ⟨(z.1 / (4 * r), 0), (0, z.2), {ζ | ζ.1 < 1}, isOpen_lt continuous_fst continuous_const,
      fun q hq => ?_, ?_, fun ζ hζ => ⟨hζ, ?_⟩⟩
    · have h := abs_le.1 (hball hq)
      have h2 : z.1 / (4 * r) ≤ 1 / 4 := by
        rw [div_le_iff₀ (by positivity)]; linarith [hfar.2]
      simp only at h
      show q.1 < 1
      linarith [h.2]
    · ext <;> simp
      field_simp
    · simp only [halfPlane, affineMap_apply, mem_prod, mem_Ici, mem_univ, and_true, mem_Icc,
        Prod.fst_add, Prod.smul_fst, smul_eq_mul, zero_add]
      exact ⟨fun h => ⟨nonneg_of_mul_nonneg_right h (by positivity), hζ.le⟩,
        fun h => mul_nonneg (by positivity) h.1⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type*}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {W : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] {L : Set X} {e : X → W}
  {Ω : X → W →L[ℝ] W →L[ℝ] ℝ}
  {J : Option ℕ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- **The quantum.**  Energy below `ħ` on a square of half side `r` bounds the derivatives of
order `k` on its quarter by `C / r ^ k`. -/
theorem IsCurveSetting.exists_quantum (h : IsCurveSetting L e Ω J) :
    ∃ ħ > 0, ∀ k : ℕ, ∃ C, ∀ (i : Option ℕ) (S D : Set (ℝ × ℝ)) (v : ℝ × ℝ → X), IsCurveSide S →
      IsHolomorphicOn L (J i) S D v → ∀ (z : ℝ × ℝ) (r : ℝ), 0 < r → closedBall z r ⊆ D →
      energyOn Ω e S v (closedBall z r) < ENNReal.ofReal ħ →
      ∀ p ∈ S ∩ closedBall z (r / 4), ‖iteratedFDerivWithin ℝ k (e ∘ v) S p‖ ≤ C / r ^ k := by
  have : CompactSpace X := isCompact_univ_iff.1 h.compact
  obtain ⟨q, hq, hbd⟩ := exists_quantum_deriv_bound_on h.target h.family
  obtain ⟨c, hc, C₀, -, hdens⟩ := h.exists_density_bounds
  refine ⟨c * q, mul_pos hc hq, fun k => ?_⟩
  obtain ⟨C, hC⟩ := hbd k (1 / 4) (by norm_num)
  refine ⟨C / 4 ^ k, fun i S D v hS hv z r hr hzD hE p hp => ?_⟩
  obtain ⟨z₀, b, U, hU, hzU, hz₀, hUS⟩ := hS.exists_strip_reading z hr
  have h4 : (0 : ℝ) < 4 * r := by positivity
  set T : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hT
  let a := affineMap b (4 * r)
  have ha : a = affineMap b (4 * r) := rfl
  set D' := U ∩ a ⁻¹' D with hD'
  have hD'o : IsOpen D' := hU.inter (hv.isOpen.preimage (contDiff_affineMap (n := 0)).continuous)
  have hiff : ∀ ζ ∈ D', a ζ ∈ S ↔ ζ ∈ T := fun ζ hζ => (hUS ζ hζ.1).2
  have hv' := hv.comp_affine (S' := T) h4.ne' hD'o (fun ζ hζ => hζ.2) hiff
  have hsol := hv'.isStripSolution fun t ht => lt_irrefl _ (hUS _ ht.1).1
  have himg : a '' closedBall z₀ (1 / 4) = closedBall z r := by
    rw [ha, affineMap_image_closedBall h4, hz₀]; congr 1; ring
  have hsub : closedBall z₀ (1 / 4) ⊆ D' := fun ζ hζ =>
    ⟨hzU hζ, hzD (himg ▸ mem_image_of_mem a hζ)⟩
  have hsq : squareIntegral (e ∘ (v ∘ a)) z₀ (1 / 4) < ENNReal.ofReal q := by
    have h1 : ENNReal.ofReal c * squareIntegral (e ∘ (v ∘ a)) z₀ (1 / 4) ≤
        energyOn Ω e T (v ∘ a) (closedBall z₀ (1 / 4)) := by
      rw [energyOn_eq_interior isSideSet_strip, squareIntegral, show interior T = Ioo (0 : ℝ) 1 ×ˢ univ from interior_strip,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' ((measurableSet_Ioo.prod MeasurableSet.univ).inter
        measurableSet_closedBall) fun x hx => ?_
      rw [← ENNReal.ofReal_mul hc.le]
      have hmem : x ∈ interior T := by rw [show interior T = Ioo (0 : ℝ) 1 ×ˢ univ from interior_strip]; exact hx.1
      have := (hdens i T D' (v ∘ a) isSideSet_strip hv' x
        ⟨hsub hx.2, interior_subset hmem⟩).1
      rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hmem)] at this
      exact ENNReal.ofReal_le_ofReal this
    rw [energyOn_comp_affine h4 hD'o hiff hS.isSideSet.uniqueDiffOn isSideSet_strip.uniqueDiffOn
      isSideSet_strip.isClosed.measurableSet measurableSet_closedBall hsub, himg] at h1
    refine lt_of_mul_lt_mul_left' (a := ENNReal.ofReal c) (h1.trans_lt ?_)
    rwa [← ENNReal.ofReal_mul hc.le]
  obtain ⟨p', rfl⟩ : ∃ p', a p' = p := ⟨(4 * r)⁻¹ • (p - b), by rw [ha, affineMap_apply, smul_inv_smul₀ h4.ne', add_sub_cancel]⟩
  have hp' : p' ∈ closedBall z₀ (1 / 4 / 4) := by
    refine (affineMap_mem_closedBall (c := b) h4).1 ?_
    rw [hz₀, show 4 * r * (1 / 4 / 4) = r / 4 by ring]
    exact hp.2
  have hp'D : p' ∈ D' := hsub (closedBall_subset_closedBall (by norm_num) hp')
  have hp'T : p' ∈ T := (hiff p' hp'D).1 hp.1
  have hfin := hC i D' (v ∘ a) hsol z₀ hsub hsq p' ⟨hp'T, hp'⟩
  rw [← Function.comp_assoc, iteratedFDerivWithin_comp_affine h4.ne' hD'o hiff
    hS.isSideSet.uniqueDiffOn (e ∘ v) hp'D hp'T k, norm_smul, norm_pow, Real.norm_eq_abs,
    abs_of_pos h4, mul_pow] at hfin
  rw [div_div, le_div_iff₀ (by positivity)]
  linarith

end Symplectic.GromovCompactness
