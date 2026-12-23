/-
Curves of finite energy at infinity.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.Puncture.Conformal
import Canon.Lemmas.Symplectic.GromovCompactness.Puncture.Removal
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# The point at infinity

A curve of finite energy outside a square becomes, after the inversion, a curve of finite energy
on a punctured square, so it extends over the puncture: the curve has a limit at infinity, and the
plane with the point at infinity carries a curve.

## Main results

* `IsCurveSetting.exists_isHolomorphicOn_planeInv`: the curve about infinity.
* `energyOn_planeInv`: its energy.
-/

open Set Filter Metric MeasureTheory FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace Symplectic.GromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {L : Set X} {e : X → W}
  {Ω : X → W →L[ℝ] W →L[ℝ] ℝ} {S D : Set (ℝ × ℝ)} {v w : ℝ × ℝ → X}

omit [TopologicalSpace X] in
/-- A point carries no energy. -/
theorem energyOn_sdiff_singleton (v : ℝ × ℝ → X) (A : Set (ℝ × ℝ)) (z : ℝ × ℝ) :
    energyOn Ω e S v (A \ {z}) = energyOn Ω e S v A := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  exact setLIntegral_congr (ae_eq_set_inter (EventuallyEq.refl _ _)
    (sdiff_null_ae_eq_self (measure_singleton z)))

/-- The energy of a curve read about infinity. -/
theorem energyOn_planeInv {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hS : IsCurveSide S) (hv : IsHolomorphicOn L J S D v) (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e)
    (hself : ∀ x w, Ω x w w = 0) (hw : ∀ z, z ≠ 0 → w z = v (planeInv z)) {A : Set (ℝ × ℝ)}
    (hA : MeasurableSet A) (hAD : ∀ z ∈ A, z ≠ 0 → planeInv z ∈ D) :
    energyOn Ω e S w A = energyOn Ω e S v (planeInv '' (A \ {0})) := by
  rw [← energyOn_sdiff_singleton w A 0,
    ← energyOn_comp_conformal hv he hself hS.isSideSet hS.isSideSet
      (hA.diff (measurableSet_singleton 0)) (fun z hz => hAD z hz.1 hz.2)
      (fun z _ => planeInv_mem_interior_iff hS z) injective_planeInv.injOn
      (fun z hz => isConformalAt_planeInv hz.1.2)]
  refine setLIntegral_congr_fun (hS.isSideSet.isClosed.measurableSet.inter
    (hA.diff (measurableSet_singleton 0))) fun z hz => ?_
  have hev : e ∘ w =ᶠ[𝓝 z] e ∘ (v ∘ planeInv) := eventually_of_mem
    (isOpen_ne.mem_nhds hz.2.2) fun y hy => congrArg e (hw y hy)
  have hzero : w z = (v ∘ planeInv) z := hw z hz.2.2
  simp only [energyDensity, hzero,
    hev.fderivWithin_eq_of_nhds]

variable [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E]
  {J : Option ℕ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : Option ℕ}

/-- **A curve about infinity.**  A curve of finite energy outside a square gives, after the
inversion, a curve on a neighbourhood of `0`; of a whole plane or half plane one on the whole. -/
theorem IsCurveSetting.exists_isHolomorphicOn_planeInv (h : IsCurveSetting L e Ω J)
    (hS : IsCurveSide S) (hv : IsHolomorphicOn L (J i) S D v) {R : ℝ}
    (hR : (closedBall (0 : ℝ × ℝ) R)ᶜ ⊆ D)
    (hE : energyOn Ω e S v (closedBall 0 R)ᶜ ≠ ⊤) :
    ∃ w, IsHolomorphicOn L (J i) S (insert 0 (planeInv ⁻¹' D)) w ∧
      ∀ z, z ≠ 0 → w z = v (planeInv z) := by
  classical
  set ρ := (2 * max R 1)⁻¹ with hρdef
  have hρ : 0 < ρ := inv_pos.2 (by linarith [le_max_right R 1])
  have hfar : ∀ z ∈ ball (0 : ℝ × ℝ) ρ, z ≠ 0 → planeInv z ∈ (closedBall (0 : ℝ × ℝ) R)ᶜ :=
    fun z hz hz0 => planeInv_mem_compl_closedBall (mem_ball_zero_iff.1 hz) hz0
  set O := ({0}ᶜ : Set (ℝ × ℝ)) ∩ planeInv ⁻¹' D
  have hO : IsOpen O :=
    (contDiffOn_planeInv (n := 0)).continuousOn.isOpen_inter_preimage isOpen_compl_singleton
      hv.isOpen
  have hD' : IsOpen (insert 0 (planeInv ⁻¹' D)) := by
    have : insert 0 (planeInv ⁻¹' D) = O ∪ ball 0 ρ := by
      ext z
      rcases eq_or_ne z 0 with rfl | hz
      · simp [hρ]
      · simp only [O, mem_insert_iff, hz, false_or, mem_union, mem_inter_iff, mem_compl_iff,
          mem_singleton_iff, not_false_eq_true, true_and]
        exact ⟨Or.inl, fun h => h.elim id fun hb => hR (hfar z hb hz)⟩
    rw [this]
    exact hO.union isOpen_ball
  have hdiff : insert 0 (planeInv ⁻¹' D) \ {0} = O := by
    ext z; simp [O, and_comm]
  have hv' : IsHolomorphicOn L (J i) S O (v ∘ planeInv) :=
    hv.comp_isConformalAt (h.sq_apply i) hO (contDiffOn_planeInv.mono inter_subset_left)
      (fun z hz => hz.2) (fun z _ => planeInv_mem_iff hS z)
      (fun z _ => planeInv_mem_interior_iff hS z) fun z hz => isConformalAt_planeInv hz.1.1
  have h0S : (0 : ℝ × ℝ) ∈ S := by rcases hS with rfl | rfl <;> simp [halfPlane]
  obtain ⟨q, hq⟩ := h.exists_isHolomorphicOn_update hS hD' ⟨mem_insert _ _, h0S⟩
    (hdiff.symm ▸ hv') (half_pos hρ) (by
      rw [energyOn_planeInv (w := v ∘ planeInv) hS hv h.target.contMDiff h.form_self (fun z _ => rfl)
        measurableSet_closedBall fun z hz hz0 =>
          hR (hfar z (closedBall_subset_ball (half_lt_self hρ) hz) hz0)]
      refine ne_top_of_le_ne_top hE (energyOn_mono ?_)
      rintro _ ⟨z, hz, rfl⟩
      exact hfar z (closedBall_subset_ball (half_lt_self hρ) hz.1) hz.2)
  exact ⟨_, hq, fun z hz => Function.update_of_ne hz _ _⟩

end Symplectic.GromovCompactness
