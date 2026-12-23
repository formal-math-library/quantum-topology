/-
Extension of curves over finitely many punctures.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.Puncture.Removal

/-!
# Finitely many punctures

A curve of finite energy off finitely many points of its domain agrees off them with a curve on
the whole domain; changing the values at finitely many points changes neither the derivatives
elsewhere nor the energy.

## Main results

* `Symplectic.GromovCompactness.iteratedFDerivWithin_eq_of_eqOn_compl`: the derivatives.
* `Symplectic.GromovCompactness.energyOn_congr_compl`: the energy.
* `Symplectic.GromovCompactness.TendstoSmoothlyOn.congr_compl`: smooth limits.
* `Symplectic.GromovCompactness.IsCurveSetting.exists_extend_finset`: the extension.
-/

open Set Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace Symplectic.GromovCompactness

variable {X : Type*} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Off a closed set on whose complement two maps agree their derivatives agree. -/
theorem iteratedFDerivWithin_eq_of_eqOn_compl {f g : ℝ × ℝ → W} {S C : Set (ℝ × ℝ)}
    (hC : IsClosed C) (h : EqOn f g (S \ C)) (k : ℕ) {z : ℝ × ℝ} (hz : z ∈ S \ C) :
    iteratedFDerivWithin ℝ k f S z = iteratedFDerivWithin ℝ k g S z :=
  ((h.eventuallyEq_of_mem (inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (hC.isOpen_compl.mem_nhds hz.2)))).iteratedFDerivWithin_eq (h hz) k)

variable {Ω : X → W →L[ℝ] W →L[ℝ] ℝ} {e : X → W}

/-- Changing the values at finitely many points does not change the energy. -/
theorem energyOn_congr_compl {S A : Set (ℝ × ℝ)} (hS : MeasurableSet S) (hA : MeasurableSet A)
    {v u : ℝ × ℝ → X} {B : Finset (ℝ × ℝ)} (h : EqOn u v (S \ B)) :
    energyOn Ω e S u A = energyOn Ω e S v A := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  refine setLIntegral_congr_fun_ae (hS.inter hA) ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (B.finite_toSet.measure_zero volume)] with z hz hzS
  have hev : e ∘ u =ᶠ[𝓝[S] z] e ∘ v := eventually_of_mem
    (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (B.finite_toSet.isClosed.isOpen_compl.mem_nhds hz)))
    fun y hy => congrArg e (h ⟨hy.1, hy.2⟩)
  have heq := h ⟨hzS.1, hz⟩
  simp only [energyDensity, heq, hev.fderivWithin_eq (congrArg e heq)]

/-- A smooth limit may be changed at the excluded points. -/
theorem TendstoSmoothlyOn.congr_compl {S U : Set (ℝ × ℝ)} {v : ℕ → ℝ × ℝ → X} {w u : ℝ × ℝ → X}
    (h : TendstoSmoothlyOn e S U v w) {B : Finset (ℝ × ℝ)} (hU : Disjoint U ↑B)
    (heq : EqOn u w (S \ B)) : TendstoSmoothlyOn e S U v u := fun k =>
  (h k).congr_right fun _ hz => (iteratedFDerivWithin_eq_of_eqOn_compl B.finite_toSet.isClosed
    (fun _ hy => congrArg e (heq hy)) k ⟨hz.2, disjoint_left.1 hU hz.1⟩).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {L : Set X}
  {J : Option ℕ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- **The extension over finitely many punctures.** -/
theorem IsCurveSetting.exists_extend_finset (h : IsCurveSetting L e Ω J) {i : Option ℕ}
    {S D : Set (ℝ × ℝ)} (hS : IsCurveSide S) (hD : IsOpen D) {B : Finset (ℝ × ℝ)}
    (hB : ↑B ⊆ D ∩ S) {v : ℝ × ℝ → X} (hv : IsHolomorphicOn L (J i) S (D \ B) v)
    (hE : energyOn Ω e S v D ≠ ⊤) :
    ∃ u, IsHolomorphicOn L (J i) S D u ∧ EqOn u v (B : Set (ℝ × ℝ))ᶜ := by
  classical
  induction B using Finset.induction_on generalizing D v with
  | empty => exact ⟨v, by simpa using hv, eqOn_refl _ _⟩
  | @insert z s hz ih =>
    rw [Finset.coe_insert, insert_subset_iff] at hB
    have hDs : IsOpen (D \ (s : Set (ℝ × ℝ))) := hD.sdiff s.finite_toSet.isClosed
    have hzD : z ∈ (D \ (s : Set (ℝ × ℝ))) ∩ S := ⟨⟨hB.1.1, by simpa using hz⟩, hB.1.2⟩
    obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hD.mem_nhds hB.1.1)
    have hset : D \ (↑(insert z s) : Set (ℝ × ℝ)) = (D \ ↑s) \ {z} := by
      rw [Finset.coe_insert, sdiff_sdiff]
      simp [union_singleton]
    obtain ⟨q, hq⟩ := h.exists_isHolomorphicOn_update hS hDs hzD (hset ▸ hv) hr
      (ne_top_of_le_ne_top hE (lintegral_mono_set (inter_subset_inter_right _ hsub)))
    have heq : EqOn (Function.update v z q) v ({z} : Set (ℝ × ℝ))ᶜ := fun y hy =>
      Function.update_of_ne hy _ _
    obtain ⟨u, hu, huv⟩ := ih hD hB.2 hq (by
      rw [energyOn_congr_compl hS.isSideSet.isClosed.measurableSet hD.measurableSet (B := {z})
        (v := v) fun y hy => heq (by simpa using hy.2)]
      exact hE)
    refine ⟨u, hu, fun y hy => ?_⟩
    simp only [Finset.coe_insert, mem_compl_iff, mem_insert_iff, not_or] at hy
    exact (huv hy.2).trans (heq hy.1)

end Symplectic.GromovCompactness
