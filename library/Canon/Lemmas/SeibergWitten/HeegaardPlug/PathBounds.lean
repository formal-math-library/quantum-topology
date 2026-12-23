/-
The size of solutions for a path of exact fields, where the fields agree.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SegmentMass
import Canon.Lemmas.SeibergWitten.LargeField.SameStructure
import Canon.Lemmas.SeibergWitten.MovingPath.BoundsOver
import Canon.Lemmas.SeibergWitten.MovingPath.FieldLength
import Canon.Lemmas.SeibergWitten.MovingPath.SteadySurface

/-!
# Bounds for a path of fields

Let the frames and the fields of a path of exact fields agree over an open set. There all stationary
solutions of bounded energy solve the equations for one field, and they have the expected size, off
the zeros of this field.

## Main results

* `SeibergWitten.HeegaardPlug.haveBoundsOver_of_integral_le`: solutions of bounded mass.
* `SeibergWitten.HeegaardPlug.IsMildPath.haveBoundsOver`: solutions of bounded energy.
-/

open Filter Manifold MeasureTheory Set Topology
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {n : M → Fin 3 → ℝ}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ x, n x ⬝ᵥ n x = 1)
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : M) → TangentSpace (𝓡 3) x} {v : M → Fin 3 → ℝ} {O : Set M}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hu : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {d : ℝ → M → Fin 3 → ℝ}
  (hd : ∀ t, ∀ y ∈ O, v y ≠ 0 → d t y = (√(v y ⬝ᵥ v y))⁻¹ • v y) {J : Type*} [Finite J]
  {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {x : J → ℕ → MonopoleFloer.Field M}
include hn hn1 hdir hu hd hr

/-- **The size of stationary solutions** of bounded mass, for fields that agree over the open set
`O`. -/
theorem haveBoundsOver_of_integral_le {G : J → ℕ → ExactField o} {F : M → Fin 3 → ℝ}
    (hF : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ F) (hvF : ∀ y ∈ O, F y = v y) (hOo : IsOpen O)
    (hO : ∀ j i, IsSameOn (G j i).isFrame he (fun y => (G j i).vector (n y) y) u (G j i).field v O)
    {B : ℝ} (hx : ∀ j, ∀ᶠ i in atTop, IsPath (G j i).isFrame (fun y => (G j i).vector (n y) y)
      (G j i).field 0 (r i) (fun _ => x j i) ∧
        ∫ y, r i * ‖spinorVector (n y) ((x j i).2 y) - (G j i).field y‖ ∂frameVolume (G j i).frame ≤
          B) :
    MovingPath.HaveBoundsOver he u r (fun i _ => r i • v) d (O ∩ {y | v y ≠ 0})
      fun j i _ => ((x j i).1, √(r i) • (x j i).2) := by
  intro A hA hAO
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) M
  -- the length and direction of the field
  have hO' : IsOpen (O ∩ {y | F y ≠ 0}) :=
    hOo.inter (isOpen_ne_fun hF.continuous continuous_const)
  obtain ⟨A₁, hA₁, hAA₁, hA₁O⟩ := exists_compact_between hA hO' fun y hy =>
    ⟨(hAO hy).1, (hvF y (hAO hy).1).trans_ne (hAO hy).2⟩
  obtain ⟨A₂, hA₂, hA₁₂, hA₂O⟩ := exists_compact_between hA₁ hO' hA₁O
  obtain ⟨c, hc, hcF⟩ := hA₂.exists_forall_le' (a := 0)
    (hF.continuous.dotProduct hF.continuous).sqrt.continuousOn fun y hy => Real.sqrt_pos.2
      ((Finset.sum_nonneg fun _ _ => mul_self_nonneg _).lt_of_ne'
        (dotProduct_self_eq_zero.not.2 (hA₂O hy).2))
  obtain ⟨K, -, hK⟩ := MovingPath.exists_derivSize_const_le he hF 3
  obtain ⟨D, hD⟩ := MovingPath.exists_isFieldAt he hc K
  obtain ⟨l, w, hlw, hl⟩ := hD (fun _ => F) (isSmoothFunctionFamily_const hF)
  have hl1 (t : ℝ) (y : M) (hy : y ∈ A₂) := (hl t y (hcF y hy)).1
  have hl2 (t : ℝ) (y : M) (hy : y ∈ A₂) := (hl t y (hcF y hy)).2 (hK t y)
  obtain ⟨κ, hκ, h1⟩ := MovingPath.exists_isBoundedAt_of_mass (he := he) (u := u) hdir hu D
    (4 * |B|) isOpen_interior hA₁ hA₁₂ hA hAA₁
  have hA₁₂' : A₁ ⊆ A₂ := hA₁₂.trans interior_subset
  have hAA₁' : A ⊆ A₁ := hAA₁.trans interior_subset
  refine ⟨max κ (max D (4 * |B|)), ?_⟩
  filter_upwards [eventually_all.2 hx, hr.eventually_ge_atTop κ] with i hi hri
  have hr0 : 0 < r i := by linarith
  refine ⟨l, w, fun t y hy => ⟨?_, (hl2 t y (hA₁₂' (hAA₁' hy))).mono ((le_max_left _ _).trans
    (le_max_right _ _)), ?_⟩, fun j => ?_⟩
  · rw [mul_smul, (hlw t y).2, hvF y (hAO hy).1]
    rfl
  · have h2 : w t y = d t y := by
      rw [hd t y (hAO hy).1 (hAO hy).2, ← hvF y (hAO hy).1, ← hl1 t y (hA₁₂' (hAA₁' hy)),
        ← (hlw t y).2, inv_smul_smul₀ (hlw t y).1.ne']
    rw [h2, sub_self, norm_zero, mul_zero]
    exact (zero_le_one.trans hκ).trans (le_max_left _ _)
  obtain ⟨h2, h3⟩ := hi j
  have hz : (fun _ : ℝ => ((x j i).1, (√(r i))⁻¹ • √(r i) • (x j i).2)) = fun _ => x j i := by
    rw [inv_smul_smul₀ (Real.sqrt_pos.2 hr0).ne']
  simp only [hz]
  have hO₁ := hO j i
  have hx2 := (isPath_const_iff.1 h2).1.2.continuous
  have hc₁ {a b : ℝ} : IntegrableOn (fun p : ℝ × M => r i * |MovingPath.defect l (fun _ => x j i)
      p.1 p.2|) (Icc a b ×ˢ A₁) (volume.prod (frameVolume e)) := by
    have := isFiniteMeasure_frameVolume he
    have h4 : Continuous fun y => r i * |√(F y ⬝ᵥ F y) - ‖(x j i).2 y‖ ^ 2| :=
      continuous_const.mul ((hF.continuous.dotProduct hF.continuous).sqrt.sub (hx2.norm.pow 2)).abs
    refine ((h4.comp continuous_snd).continuousOn.congr fun p hp => ?_).integrableOn_compact
      (isCompact_Icc.prod hA₁)
    rw [MovingPath.defect, hl1 p.1 p.2 (hA₁₂' hp.2)]
    rfl
  -- the mass
  have h4 {a b : ℝ} (hab : a ≤ b) (hba : b - a ≤ 2) :
      ∫ p in Icc a b ×ˢ A₁, r i * |MovingPath.defect l (fun _ => x j i) p.1 p.2|
        ∂(volume.prod (frameVolume e)) ≤ 4 * |B| := by
    have := isFiniteMeasure_frameVolume he
    let f (y : M) : ℝ :=
      2 * (r i * ‖spinorVector (n y) ((x j i).2 y) - (G j i).field y‖)
    have hf : Continuous f := by
      refine continuous_const.mul (continuous_const.mul ((continuous_pi fun k => ?_).sub
        (G j i).contMDiff.continuous).norm)
      unfold spinorVector
      exact (continuous_const.mul hx2).inner (hx2.mul (imQCLM.continuous.comp hn.continuous))
    have hI := (isCompact_Icc (a := a) (b := b)).prod hA₁
    have h6 : ∫ y in A₁, f y ∂frameVolume e ≤ 2 * |B| := by
      rw [← hO₁.restrict_eq fun y hy => (hA₁O hy).1]
      refine (setIntegral_le_integral (MonopoleFloer.integrable_frameVolume (G j i).isFrame hf)
        (.of_forall fun y => by positivity)).trans ?_
      rw [integral_const_mul]
      linarith [le_abs_self B, h3]
    calc _ ≤ ∫ p in Icc a b ×ˢ A₁, 1 * f p.2 ∂(volume.prod (frameVolume e)) := by
          refine setIntegral_mono_on hc₁ ((continuous_const.mul (hf.comp
            continuous_snd)).continuousOn.integrableOn_compact hI) hI.measurableSet fun p hp => ?_
          have h7 := mul_le_mul_of_nonneg_left (abs_norm_sq_sub_sqrt_le (hn1 p.2) ((x j i).2 p.2)
            ((G j i).field p.2)) hr0.le
          rw [MovingPath.defect, hl1 p.1 p.2 (hA₁₂' hp.2), hvF _ (hA₁O hp.2).1,
            ← hO₁.field_eq _ (hA₁O hp.2).1, abs_sub_comm]
          simp only [f]
          linarith
      _ = (b - a) * ∫ y in A₁, f y ∂frameVolume e := by
          rw [setIntegral_prod_mul (fun _ => 1) f]
          simp [hab]
      _ ≤ 2 * (2 * |B|) := mul_le_mul hba h6 (integral_nonneg fun y => by positivity) two_pos.le
      _ = 4 * |B| := by ring
  have h5 : MovingPath.IsLineOver he u (interior A₂) D (4 * |B|) l w (r i) fun _ => x j i := by
    refine ⟨h2.smooth, fun t y hy => hl2 t y (interior_subset hy), fun t y hy => ?_, fun a b => ?_⟩
    · have h6 := hO₁.isPathAt (hA₂O (interior_subset hy)).1 (h2.isPathAt t y)
      refine ⟨h6.smooth, ?_, h6.deriv_spinor⟩
      filter_upwards [h6.deriv_form, continuous_snd.continuousAt.eventually_mem
        (hO₁.isOpen.mem_nhds (hA₂O (interior_subset hy)).1)] with p hp hpO k
      have h7 := congrFun (hlw p.1 p.2).2 k
      rw [hp k, ← hvF _ hpO, ← h7]
      simp
    · simp
      positivity
  refine ⟨fun t y hy => (h1 l w (r i) _ hri h5 t (h4 (by linarith) (by linarith)) y hy).mono
    (le_max_left _ _) hr0, fun t => ?_⟩
  exact (setIntegral_mono_set hc₁ (.of_forall fun _ => by positivity)
    (prod_mono_right hAA₁').eventuallyLE).trans ((h4 (by linarith) (by linarith)).trans
      ((le_max_right _ _).trans (le_max_right _ _)))

/-- **The size of stationary solutions for a path of fields**, over an open set where the fields
agree. -/
theorem IsMildPath.haveBoundsOver {G : ℝ → ExactField o} (hG : IsMildPath G) {W : ℝ → M → Fin 3 → ℝ}
    {τ : ℝ → M → Fin 3 → Fin 3 → ℝ}
    (hW : ∀ s, IsVacuumData (G s).isFrame (fun x => (G s).vector (n x) x) (G s).field (W s) (τ s))
    (hO : ∀ s ∈ Icc (0 : ℝ) 1,
      IsSameOn (G s).isFrame he (fun y => (G s).vector (n y) y) u (G s).field v O) {s : J → ℕ → ℝ}
    (hs : ∀ j i, s j i ∈ Icc (0 : ℝ) 1) {C : ℝ}
    (hx : ∀ j, ∀ᶠ i in atTop, IsPath (G (s j i)).isFrame (fun y => (G (s j i)).vector (n y) y)
      (G (s j i)).field 0 (r i) (fun _ => x j i) ∧
        VortexLine.energy (G (s j i)).isFrame (fun y => (G (s j i)).vector (n y) y)
          (fun y k => (G (s j i)).form y fun _ => (G (s j i)).frame k y) (W (s j i)) (x j i) ≤ C) :
    MovingPath.HaveBoundsOver he u r (fun i _ => r i • v) d (O ∩ {y | v y ≠ 0})
      fun j i _ => ((x j i).1, √(r i) • (x j i).2) := by
  have h0 := hO 0 (left_mem_Icc.2 zero_le_one)
  obtain ⟨B, hB⟩ := hG.exists_integral_le hn hn1 hW C
  refine haveBoundsOver_of_integral_le hn hn1 hdir hu hd hr (G 0).contMDiff h0.field_eq h0.isOpen
    (fun j i => hO _ (hs j i)) (B := B) fun j => ?_
  filter_upwards [hx j, hr.eventually_ge_atTop 1] with i hi hri
  exact ⟨hi.1, hB _ (hs j i) _ hri _ hi.1 hi.2⟩

end SeibergWitten.HeegaardPlug
