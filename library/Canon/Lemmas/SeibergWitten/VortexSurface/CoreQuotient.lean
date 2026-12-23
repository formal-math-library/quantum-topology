/-
Sections with multiple zeros along closed orbits, divided by the power of the coordinate.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatPolynomial

/-!
# Division by powers in a tube

In a tube about a closed orbit a section with zeros of order `k` along the orbit is a smooth
function times `z ^ k`. The zeros of this function are the other zeros of the section.

## Main result

* `SeibergWitten.VortexSurface.exists_core_quotient`
-/

open Filter Set Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

open VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ} {ι : Type*} {T : ι → LinearTube e}
  {k : ι → ℕ} {C : Set (ℝ × Y)} {σ : ℝ → Y → ℍ[ℝ]}

/-- **Division by the power** of the coordinate of a tube. -/
theorem exists_core_quotient
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hk : ∀ p ∈ C, ∀ i t, k i ≠ 0 → p.2 ≠ T i (t, 0)) {i : ι}
    (hσ : ∀ s, ∀ p : ℝ × ℂ, ‖p.2‖ < (T i).radius → IsSectionAt he u v T k C σ (s, T i p))
    (hT : ∀ p : ℝ × ℂ, ‖p.2‖ < (T i).radius →
      v (T i p) = ![1, 0, 0] ∧ direction he u (T i p) = ![-1, 0, 0]) :
    ∃ F : ℝ × ℝ × ℂ → ℂ, (∀ s t z, F (s, t + (T i).period, z) = F (s, t, z)) ∧
      ∀ x : ℝ × ℝ × ℂ, ‖x.2.2‖ < (T i).radius → ContDiffAt ℝ ∞ F x ∧
        σ x.1 (T i x.2) = orbitSpinor (F x * x.2.2 ^ k i) ∧ (F x = 0 ↔ (x.1, T i x.2) ∈ C) := by
  set g : ℝ × ℝ × ℂ → ℂ := fun x => firstValue ((T i).pull (σ x.1) x.2) with hg
  have hg' (x : ℝ × ℝ × ℂ) (hx : ‖x.2.2‖ < (T i).radius) : σ x.1 (T i x.2) = orbitSpinor (g x) := by
    have h1 : imQ (v (T i x.2)) * σ x.1 (T i x.2) =
      σ x.1 (T i x.2) * imQ (direction he u (T i x.2)) :=
        (hσ x.1 x.2 hx).eventually_imQ_mul.self_of_nhds
    rw [(hT x.2 hx).1, (hT x.2 hx).2] at h1
    exact (orbitSpinor_firstValue h1).symm.trans
      (congrArg (fun q => orbitSpinor (firstValue q)) ((T i).pull_apply hx).symm)
  have hR (x : ℝ × ℝ × ℂ) (hx : ‖x.2.2‖ < (T i).radius) : ∀ᶠ y in 𝓝 x, ‖y.2.2‖ < (T i).radius :=
    (continuous_snd.comp continuous_snd).norm.continuousAt.eventually_lt_const hx
  set F : ℝ × ℝ × ℂ → ℂ := fun x =>
    limUnder (𝓝[≠] x.2.2) fun z => g (x.1, x.2.1, z) / z ^ k i with hF
  have key (x : ℝ × ℝ × ℂ) (hx : ‖x.2.2‖ < (T i).radius) : ∃ f : ℝ × ℝ × ℂ → ℂ,
      (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y ∧ g y = f y * y.2.2 ^ k i) ∧
        (f x = 0 ↔ (x.1, T i x.2) ∈ C) := by
    by_cases h : k i ≠ 0 ∧ x.2.2 = 0
    · obtain ⟨s, t, z⟩ := x
      obtain rfl : z = 0 := h.2
      obtain ⟨f, h1, h2⟩ := (hσ s (t, 0) hx).exists_eq i t h.1 rfl
      refine ⟨f, ?_, iff_of_false h1 fun h3 => hk _ h3 i t h.1 rfl⟩
      filter_upwards [h2, hR _ hx] with y hy hy'
      exact ⟨hy.1, orbitSpinor_injective ((hg' y hy').symm.trans hy.2)⟩
    · have h1 : x.2.2 ^ k i ≠ 0 := fun h1 => h (pow_eq_zero_iff'.1 h1).symm
      refine ⟨fun y => g y * (y.2.2 ^ k i)⁻¹, ?_, ?_⟩
      · have h2 : ContinuousAt (fun y : ℝ × ℝ × ℂ => y.2.2 ^ k i) x := by fun_prop
        filter_upwards [hR x hx, h2.eventually_ne h1] with y hy hy'
        have h3 : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ × ℂ => σ x.1 (T i x.2)) y :=
          (ContMDiffAt.comp (g := fun q : ℝ × Y => σ q.1 q.2) y
            (hσ _ _ hy).eventually_contMDiffAt.self_of_nhds (contMDiffAt_tube (T i) hy)).contDiffAt
        refine ⟨((firstValue.contDiff.contDiffAt.comp y h3).congr_of_eventuallyEq ?_).mul
          (((contDiff_snd.comp contDiff_snd).pow _).contDiffAt.inv hy'),
          (inv_mul_cancel_right₀ hy' _).symm⟩
        filter_upwards [hR y hy] with q hq
        exact congrArg firstValue ((T i).pull_apply hq)
      · have h2 : σ x.1 (T i x.2) = 0 ↔ g x = 0 := by
          rw [hg' x hx, ← norm_eq_zero, norm_orbitSpinor, norm_eq_zero]
        rw [mul_eq_zero, or_iff_left (inv_ne_zero h1), ← h2,
          (hσ x.1 x.2 hx).eventually_eq_zero_iff.self_of_nhds]
        refine or_iff_left fun ⟨j, t, hj, ht⟩ => h ?_
        have h3 : ‖((t, 0) : ℝ × ℂ).2‖ < (T j).radius := by simpa using (T j).radius_pos
        obtain rfl : j = i := by
          by_contra h4
          exact disjoint_left.1 (hd h4) ⟨_, h3, rfl⟩ ⟨x.2, hx, ht⟩
        exact ⟨hj, (((T j).eq_iff _ _ hx h3).1 ht).1⟩
  refine ⟨F, fun s t z => ?_, fun x hx => ?_⟩
  · simp only [hF, hg, (T i).pull_add_period]
  · obtain ⟨f, h1, h2⟩ := key x hx
    have h3 : F =ᶠ[𝓝 x] f := by
      filter_upwards [eventually_eventually_nhds.2 h1] with y hy
      refine Tendsto.limUnder_eq ?_
      have h3 : Tendsto (fun z : ℂ => (y.1, y.2.1, z)) (𝓝 y.2.2) (𝓝 y) :=
        tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)
      refine ((hy.self_of_nhds.1.continuousAt.tendsto.comp h3).mono_left
        nhdsWithin_le_nhds).congr' ?_
      have h4 : ∀ᶠ z in 𝓝[≠] y.2.2, z ≠ 0 := by
        by_cases h4 : y.2.2 = 0
        · rw [h4]
          exact self_mem_nhdsWithin
        · exact (continuousAt_id.eventually_ne h4).filter_mono nhdsWithin_le_nhds
      filter_upwards [h4, (h3.eventually hy).filter_mono nhdsWithin_le_nhds] with z hz hz'
      rw [hz'.2, mul_div_cancel_right₀ _ (pow_ne_zero _ hz), Function.comp_apply]
    refine ⟨h1.self_of_nhds.1.congr_of_eventuallyEq h3, ?_, ?_⟩
    · rw [hg' x hx, h3.eq_of_nhds, ← h1.self_of_nhds.2]
    · rw [h3.eq_of_nhds, h2]

end SeibergWitten.VortexSurface
