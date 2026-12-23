/-
Smooth sections of the spinor line bundle with prescribed zeros.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.PrescribedZeros

/-!
# Smoothing of sections with given zeros

A continuous section that differs from smooth sections with given zeros by continuous factors
without zeros can be made smooth with the same zeros, and is not changed where it is smooth.

## Main result

* `SeibergWitten.VortexSurface.PrescribesZeros.exists_forall`: the smooth section.
-/

open Complex Filter Manifold Set Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {G : (ℝ → Y → ℍ[ℝ]) → ℝ × Y → Prop} {σ : ℝ → Y → ℍ[ℝ]}
  {A : Set (ℝ × Y)} (hG : PrescribesZeros he u G)
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hσ : ∀ p, ∃ τ, G τ p ∧ IsComparableAt he u σ τ p) (hA : IsClosed A) (hσA : ∀ p ∈ A, G σ p)
include hG hn1 hσ hA hσA

/-- Smooth sections near a point that differ from the given one by factors near `1`. -/
private theorem exists_isOpen_forall (p : ℝ × Y) :
    ∃ (W : Set (ℝ × Y)) (τ : ℝ → Y → ℍ[ℝ]) (h : ℝ × Y → ℂ), IsOpen W ∧ p ∈ W ∧ ∀ q ∈ W,
      G τ q ∧ ContinuousAt h q ∧ h q ∈ Metric.closedBall 1 (1 / 2) ∧
        τ q.1 q.2 = spinorSMul (direction he u q.2) (h q) (σ q.1 q.2) ∧
        (q ∈ A → τ q.1 q.2 = σ q.1 q.2) := by
  by_cases hp : p ∈ A
  · obtain ⟨W, h1, h2, h3⟩ := eventually_nhds_iff.1 (hG.eventually (hσA p hp))
    refine ⟨W, σ, fun _ => 1, h2, h3, fun q hq => ⟨h1 q hq, continuousAt_const, by simp, ?_,
      fun _ => rfl⟩⟩
    simp [spinorSMul]
  · obtain ⟨τ, h1, h2⟩ := hσ p
    obtain ⟨g, hg⟩ := h2.symm hn1
    have h3 : G (fun t y => spinorSMul (direction he u y) (g p)⁻¹ (τ t y)) p :=
      hG.of_sum (s := {p}) (c := fun _ _ => (g p)⁻¹) (ρ := fun _ => τ) h1
        ⟨fun _ => (g p)⁻¹, .of_forall fun q =>
          ⟨continuousAt_const, inv_ne_zero hg.self_of_nhds.2.1, rfl⟩⟩
        (fun _ _ => h1) (fun _ _ => .of_forall fun _ => contMDiffAt_const) (by simp)
    have h4 : ContinuousAt (fun q => (g p)⁻¹ * g q) p := hg.self_of_nhds.1.const_mul _
    have h5 : ∀ᶠ q in 𝓝 p, (g p)⁻¹ * g q ∈ Metric.closedBall 1 (1 / 2) := by
      refine h4.eventually_mem ?_
      rw [inv_mul_cancel₀ hg.self_of_nhds.2.1]
      exact Metric.closedBall_mem_nhds _ (by norm_num)
    obtain ⟨W, h1, h2, h3⟩ := eventually_nhds_iff.1 ((hG.eventually h3).and
      (hg.and (h5.and (hA.isOpen_compl.mem_nhds hp))))
    refine ⟨W, _, fun q => (g p)⁻¹ * g q, h2, h3, fun q hq => ⟨(h1 q hq).1,
      (h1 q hq).2.1.1.const_mul _, (h1 q hq).2.2.1, ?_, fun h => absurd h (h1 q hq).2.2.2⟩⟩
    rw [(h1 q hq).2.1.2.2, spinorSMul_spinorSMul (sum_sq_direction hn1 q.2), mul_comm]

/-- **A continuous section with given zeros can be made smooth.** -/
theorem PrescribesZeros.exists_forall [T2Space Y] [CompactSpace Y] :
    ∃ σ' : ℝ → Y → ℍ[ℝ], (∀ p, G σ' p) ∧ ∀ p ∈ A, σ' p.1 p.2 = σ p.1 p.2 := by
  choose W τ h hW hpW hτ using exists_isOpen_forall hG hn1 hσ hA hσA
  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, ℝ).prod (𝓡 3)) isClosed_univ W
    hW fun p _ => mem_iUnion.2 ⟨p, hpW p⟩
  have hχ' {i q : ℝ × Y} (hi : χ i q ≠ 0) : q ∈ W i := hχ i (subset_tsupport _ hi)
  have hr (n : Fin 3 → ℝ) (r : ℝ) (a : ℍ[ℝ]) : spinorSMul n r a = r • a := by
    simp [spinorSMul, Quaternion.mul_coe_eq_smul]
  refine ⟨fun t y => ∑ᶠ i, χ i (t, y) • τ i t y, fun p => ?_, fun p hp => ?_⟩
  · obtain ⟨τ₀, h1, h2⟩ := hσ p
    have h3 : IsComparableAt he u (fun t y => ∑ᶠ i, χ i (t, y) • τ i t y) σ p := by
      refine ⟨fun q => ∑ᶠ i, χ i q • h i q, .of_forall fun q => ⟨?_, ?_, ?_⟩⟩
      · refine (χ.toPartitionOfUnity.continuous_finsum_smul fun i q hq => ?_).continuousAt
        exact (hτ i q (hχ i hq)).2.1
      · have h3 := χ.finsum_smul_mem_convex (mem_univ q) (fun i hi => (hτ i q (hχ' hi)).2.2.1)
          (convex_closedBall (1 : ℂ) (1 / 2))
        rintro h4
        dsimp only at h3 h4
        rw [h4] at h3
        norm_num at h3
      · dsimp only
        rw [← χ.sum_finsupport_smul_eq_finsum q h, ← χ.sum_finsupport_smul_eq_finsum q fun i q =>
          τ i q.1 q.2, ← sum_spinorSMul]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [(hτ i q (hχ' ((χ.mem_finsupport q).1 hi))).2.2.2.1, real_smul,
          mul_comm, ← spinorSMul_spinorSMul (sum_sq_direction hn1 q.2), hr]
    refine hG.of_sum (s := χ.fintsupport p) (c := fun i q => χ i q) (ρ := τ) h1 (h3.trans hn1 h2)
      (fun i hi => (hτ i p (hχ i ((χ.mem_fintsupport_iff p i).1 hi))).1)
      (fun i _ => .of_forall fun q => (ofRealCLM.contDiff.comp_contMDiff (χ i).contMDiff) q) ?_
    filter_upwards [χ.eventually_finsupport_subset p] with q h8
    simp only [hr]
    rw [← χ.sum_finsupport_smul_eq_finsum _ fun i q => τ i q.1 q.2]
    exact Finset.sum_subset h8 fun j _ hj => by rw [show χ j _ = 0 by simpa using hj, zero_smul]
  · exact χ.finsum_smul_mem_convex (g := fun i q => τ i q.1 q.2) (mem_univ p)
      (fun i hi => (hτ i p (hχ' hi)).2.2.2.2 hp) (convex_singleton (σ p.1 p.2))

end SeibergWitten.VortexSurface
