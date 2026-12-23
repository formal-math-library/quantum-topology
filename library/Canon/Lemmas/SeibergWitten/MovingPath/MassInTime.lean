/-
The mass of solutions in intervals of time, from their energy.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.LargeSequence
import Canon.Lemmas.SeibergWitten.MovingPath.LineOver

/-!
# The mass in intervals of time

Let the energy of a solution for the perturbation `r • F` in all intervals of time of length one be
at most a multiple of `r`. On compact sets where the field `F` is not small, the mass of the
solution in such intervals is bounded by a constant that does not depend on `r`.

## Main results

* `SeibergWitten.MovingPath.setIntegral_Icc_le`: integrals over long intervals of time.
* `SeibergWitten.MovingPath.exists_forall_mass_le`: the mass.
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.MovingPath

/-- Integrals over long intervals, from those over intervals of length one. -/
theorem setIntegral_Icc_le {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {ν : Measure Y} [IsFiniteMeasure ν] {g : ℝ × Y → ℝ}
    (hg : Continuous g) (hg0 : ∀ p, 0 ≤ g p) {A : Set Y} (hA : IsCompact A) {κ : ℝ}
    (h : ∀ s, ∫ p in Icc s (s + 1) ×ˢ A, g p ∂(volume.prod ν) ≤ κ) (a : ℝ) (m : ℕ) :
    ∫ p in Icc a (a + (m + 1)) ×ˢ A, g p ∂(volume.prod ν) ≤ (m + 1) * κ := by
  have hi (a b : ℝ) : IntegrableOn g (Icc a b ×ˢ A) (volume.prod ν) :=
    hg.continuousOn.integrableOn_compact (isCompact_Icc.prod hA)
  induction m with
  | zero => simpa using h a
  | succ m ih =>
    have h1 : Icc a (a + ((m + 1 : ℕ) + 1)) ×ˢ A ⊆
        Icc a (a + (m + 1)) ×ˢ A ∪ Icc (a + (m + 1)) (a + (m + 1) + 1) ×ˢ A := by
      rw [← union_prod]
      refine prod_mono_left fun x hx => ?_
      push_cast at hx
      rcases le_total x (a + (m + 1)) with h2 | h2
      · exact .inl ⟨hx.1, h2⟩
      · exact .inr ⟨h2, by linarith [hx.2]⟩
    have h2 := (hi a (a + (m + 1))).union (hi (a + (m + 1)) (a + (m + 1) + 1))
    refine (setIntegral_mono_set h2 (ae_of_all _ hg0) (.of_forall h1)).trans ?_
    refine (integral_mono_measure (Measure.restrict_union_le _ _) (ae_of_all _ hg0)
      (Integrable.add_measure (hi _ _) (hi _ _))).trans ?_
    rw [integral_add_measure (hi _ _) (hi _ _)]
    push_cast
    linarith [h (a + (m + 1))]

/-- A function below a multiple of a density, over an interval of length five. -/
theorem setIntegral_le_of_le_div {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {ν : Measure Y} [IsFiniteMeasure ν] {g ε : ℝ × Y → ℝ}
    (hε : Continuous ε) (hε0 : ∀ p, 0 ≤ ε p) (hg0 : ∀ p, 0 ≤ g p) {K' : Set Y}
    (hK' : IsCompact K') {r κ E : ℝ} (hr0 : 0 < r)
    (hE : ∀ s, ∫ p in Icc s (s + 1) ×ˢ univ, ε p ∂(volume.prod ν) ≤ κ) (s : ℝ)
    (h6 : ∀ p ∈ Icc (-2 + s) (3 + s) ×ˢ K', g p ≤ ε p / r)
    (h : ((4 : ℕ) + 1) * κ = 5 * E * r) :
    ∫ p in Icc (-2 + s) (3 + s) ×ˢ K', g p ∂(volume.prod ν) ≤ 5 * E := by
  have h7 := setIntegral_Icc_le hε hε0 isCompact_univ hE (-2 + s) 4
  have h8 : -2 + s + ((4 : ℕ) + 1) = 3 + s := by push_cast; ring
  rw [h8] at h7
  have hi := hε.continuousOn.integrableOn_compact (μ := volume.prod ν)
    ((isCompact_Icc (a := -2 + s) (b := 3 + s)).prod (isCompact_univ (X := Y)))
  have hs : Icc (-2 + s) (3 + s) ×ˢ K' ⊆ Icc (-2 + s) (3 + s) ×ˢ univ :=
    prod_mono_right (subset_univ K')
  refine (integral_mono_of_nonneg (.of_forall fun p => hg0 p)
    ((hi.mono_set hs).div_const r) (ae_restrict_of_forall_mem
      (measurableSet_Icc.prod hK'.measurableSet) h6)).trans ?_
  rw [integral_div, div_le_iff₀ hr0]
  exact (setIntegral_mono_set hi (.of_forall hε0) hs.eventuallyLE).trans (h7.trans_eq h)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

-- The proof of the bound of the mass is long.
set_option maxHeartbeats 4000000

/-- **The mass in intervals of time**, where the field is not small. -/
theorem exists_forall_mass_le (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (D E : ℝ) {c : ℝ} (hc : 0 < c)
    {K K' : Set Y} (hK : IsCompact K) (hK' : IsCompact K') (hKK' : K ⊆ interior K') :
    ∃ C, 1 ≤ C ∧ ∀ {F : ℝ → Y → Fin 3 → ℝ} {r : ℝ} {z : ℝ → MonopoleFloer.Field Y}, C ≤ r →
      IsSmoothFunctionFamily F →
      (∀ t y, derivSize e 3 F t y ≤ D ∧ (y ∈ K' → c ≤ F t y ⬝ᵥ F t y)) →
      IsFlowOn he u (fun t _ => (r • F t, 0)) univ z →
      (∀ s, ∫ p in Icc s (s + 1) ×ˢ univ, energyDensity he u (fun t => r • F t) z p.1 p.2
        ∂(volume.prod (frameVolume e)) ≤ E * r) →
      ∀ s, ∫ p in Icc (s - 1) (s + 2) ×ˢ K, |r * √(F p.1 p.2 ⬝ᵥ F p.1 p.2) - ‖(z p.1).2 p.2‖ ^ 2|
        ∂(volume.prod (frameVolume e)) ≤ C := by
  have := isFiniteMeasure_frameVolume he
  obtain ⟨D', hD'⟩ := exists_isFieldAt he (Real.sqrt_pos.2 hc) D
  have hI : Icc (-1 : ℝ) 2 ×ˢ K ⊆ interior (Icc (-2) 3 ×ˢ K') := by
    rw [interior_prod_eq, interior_Icc]
    exact prod_mono (Icc_subset_Ioo (by norm_num) (by norm_num)) hKK'
  obtain ⟨C, hC, h1⟩ := exists_mass_le_of_energy (he := he) hdir hn D' (5 * E)
    (isCompact_Icc.prod hK') (isCompact_Icc.prod hK) hI
  refine ⟨C, hC, fun {F r z} hr hF hFD hz hE s => ?_⟩
  have hr0 : 0 < r := by linarith
  obtain ⟨l, v, hlv, h2⟩ := hD' F hF
  have h3 (t : ℝ) (y : Y) (hy : y ∈ K') := h2 t y (Real.sqrt_le_sqrt ((hFD t y).2 hy))
  let w : ℝ → MonopoleFloer.Field Y := fun t => ((z t).1, (√r)⁻¹ • (z t).2)
  have h4 (t : ℝ) (y : Y) : IsPathAt he u l v r w t y := by
    exact isPathAt_of_timeDeriv_eq (w := fun t => r • F t) hr0 hz.1 (fun t => hz.2 t trivial)
      (.of_forall fun q => by
        rw [mul_smul, (hlv q.1 q.2).2]; rfl)
  have hw (t : ℝ) (y : Y) : ‖(w t).2 y‖ ^ 2 = ‖(z t).2 y‖ ^ 2 / r := by
    change ‖(√r)⁻¹ • (z t).2 y‖ ^ 2 = _
    rw [norm_smul, mul_pow, norm_inv, inv_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt hr0.le, inv_mul_eq_div]
  have hg (m : ℝ → Y → ℝ) (t : ℝ) (y : Y) (h : m t y = √(F t y ⬝ᵥ F t y)) :
      gradientNorm he u (fun t => (w t).1) (fun t => (w t).2) t y ^ 2 + r * defect m w t y ^ 2 ≤
        energyDensity he u (fun t => r • F t) z t y / r := by
    -- The path is found from the hypotheses, not by unification with the scaled path.
    have h' := gradientNorm_scaledPath_sq_add_le hn hr0 hz.1 h
    dsimp only [w] at h' ⊢
    exact h'
  -- From here on only these properties of the scaled path matter.
  clear_value w
  have h5 := h1 (fun t => l (t + s)) (fun t => v (t + s)) r (fun t => w (t + s)) hr
    (fun p hp => ⟨((h3 _ _ hp.2).2 (hFD _ _).1).comp_add_const s, (h4 _ _).comp_add_const s⟩) ?_
  · have h6 (p : ℝ × Y) (hp : p ∈ Icc (s - 1) (s + 2) ×ˢ K) :
        |r * √(F p.1 p.2 ⬝ᵥ F p.1 p.2) - ‖(z p.1).2 p.2‖ ^ 2| =
          r * |defect l w p.1 p.2| := by
      change _ = r * |l p.1 p.2 - ‖(w p.1).2 p.2‖ ^ 2|
      rw [hw p.1 p.2, (h3 p.1 p.2 (interior_subset (hKK' hp.2))).1, ← abs_of_pos hr0, ← abs_mul,
        abs_of_pos hr0, mul_sub, mul_div_cancel₀ _ hr0.ne']
    rw [setIntegral_congr_fun (measurableSet_Icc.prod hK.measurableSet) h6]
    have h7 : Icc (s - 1) (s + 2) = Icc (-1 + s) (2 + s) := by ring_nf
    rw [h7, ← setIntegral_comp_add_const]
    exact h5
  · let g : ℝ × Y → ℝ := fun p => gradientNorm he u (fun t => (w t).1)
      (fun t => (w t).2) p.1 p.2 ^ 2 + r * defect l w p.1 p.2 ^ 2
    let ε : ℝ × Y → ℝ := fun p => energyDensity he u (fun t => r • F t) z p.1 p.2
    have hε : Continuous ε := continuous_energyDensity hdir (hF.const_smul r) hz.1
    have hε0 (p : ℝ × Y) : 0 ≤ ε p := by
      change 0 ≤ energyDensity he u (fun t => r • F t) z p.1 p.2
      obtain ⟨m, hm⟩ : ∃ m : ℝ → Y → ℝ, ∀ t y, m t y = √(F t y ⬝ᵥ F t y) :=
        ⟨fun t y => √(F t y ⬝ᵥ F t y), fun _ _ => rfl⟩
      have h : 0 ≤ energyDensity he u (fun t => r • F t) z p.1 p.2 / r := by
        refine le_trans ?_ (hg m p.1 p.2 (hm p.1 p.2))
        exact add_nonneg (sq_nonneg _) (mul_nonneg hr0.le (sq_nonneg _))
      exact (zero_mul r).symm.trans_le ((le_div_iff₀ hr0).1 h)
    have h6 : ∀ p ∈ Icc (-2 + s) (3 + s) ×ˢ K', g p ≤ ε p / r := fun p hp =>
      hg l p.1 p.2 (h3 p.1 p.2 hp.2).1
    have hg0 (p : ℝ × Y) : 0 ≤ g p :=
      add_nonneg (sq_nonneg _) (mul_nonneg hr0.le (sq_nonneg _))
    have h9 : ∫ p in Icc (-2 + s) (3 + s) ×ˢ K', g p ∂(volume.prod (frameVolume e)) ≤ 5 * E := by
      refine setIntegral_le_of_le_div hε hε0 hg0 hK' hr0 hE s h6 ?_
      push_cast
      ring
    rw [← setIntegral_comp_add_const g K' s (-2) 3] at h9
    refine (integral_congr_ae (.of_forall fun p => ?_)).trans_le h9
    rw [gradientNorm_comp_add_const (fun t => (w t).1) fun t => (w t).2]
    rfl

end SeibergWitten.MovingPath
