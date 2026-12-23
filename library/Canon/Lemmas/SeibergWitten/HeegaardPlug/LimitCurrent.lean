/-
The limit current of a sequence of stationary solutions.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GrowingBounds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineCurrent
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MildMass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Stationary
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SteadyOn
import Canon.Lemmas.SeibergWitten.HeegaardPlug.VacuumFlux
import Canon.Lemmas.SeibergWitten.HeegaardPlug.VanishingCurrent
import Canon.Lemmas.SeibergWitten.LargeField.VacuumZeros

/-!
# The limit current

For stationary solutions with bounded masses the differences between the curvature of the vacua and
the curvature of the solutions tend to a current along the field.

## Main result

* `SeibergWitten.HeegaardPlug.PathSequence.IsStationary.exists_isCurrent`: this current.
-/

open Filter Manifold MeasureTheory Set Topology
open MonopoleFloer (starCurvature)
open SeibergWitten.LargeField (IsVacuumData isPath_const_iff spinorVector)
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug.PathSequence.IsStationary

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [MeasurableSpace M] [BorelSpace M]
  {P : PathSequence o} {G : ExactField o} {x : ℕ → MonopoleFloer.Field M}
  {W : M → Fin 3 → ℝ} {τ : M → Fin 3 → Fin 3 → ℝ} (h : P.IsStationary G x)

include h

/-- The direction of the unit field to which the spinors belong. -/
theorem direction_eq : SeibergWitten.direction G.isFrame (fun y => G.vector (P.direction y) y) =
    P.direction :=
  h.field_eq 0 ▸ P.direction_eq 0

/-- The curvature of the solutions. -/
theorem starCurvature_eq (n : ℕ) (y : M) :
    starCurvature G.isFrame (fun y => G.vector (P.direction y) y) (x n).1 y =
      P.strength n • (spinorVector (P.direction y) ((x n).2 y) - G.field y) := funext fun k => by
  have h1 := (isPath_const_iff.1 (h.isPath n)).2.1 y k
  rw [h.direction_eq] at h1
  simpa using h1

/-- The curvature of the solutions is smooth. -/
theorem contMDiff_starCurvature (n : ℕ) (k : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y =>
    starCurvature G.isFrame (fun y => G.vector (P.direction y) y) (x n).1 y k :=
  (LargeField.isSmoothFunctionFamily_starCurvature (h.direction_eq.symm ▸ P.contMDiff_direction)
    (LargeField.isSmoothFunctionFamily_const (isPath_const_iff.1 (h.isPath n)).1.1) k).contMDiff 0

variable [CompactSpace M]

theorem integrable_starCurvature (n : ℕ) : Integrable
    (starCurvature G.isFrame (fun y => G.vector (P.direction y) y) (x n).1) (frameVolume G.frame) :=
  .of_eval fun k =>
    MonopoleFloer.integrable_frameVolume G.isFrame (h.contMDiff_starCurvature n k).continuous

/-- The energies of a one-form are bounded by its largest value. -/
theorem exists_abs_energy_le (hWi : Integrable W (frameVolume G.frame)) :
    ∃ C, ∀ᶠ n in atTop, ∀ (η : M → Fin 3 → ℝ) (B : ℝ), Continuous η → (∀ z, ‖η z‖ ≤ B) →
      |VortexLine.energy G.isFrame (fun y => G.vector (P.direction y) y) η W (x n)| ≤ C * B := by
  obtain hM | ⟨⟨y₀⟩⟩ := isEmpty_or_nonempty M
  · exact ⟨0, .of_forall fun n η B _ _ => by
      simp [VortexLine.energy, Measure.eq_zero_of_isEmpty]⟩
  obtain ⟨C, hC⟩ := h.exists_integral_le
  refine ⟨∫ y, ‖W y‖ ∂frameVolume G.frame + C, ?_⟩
  filter_upwards [P.tendsto_strength.eventually_ge_atTop 0] with n hn η B hη hB
  refine (ExactField.abs_energy_le P.contMDiff_direction P.direction_self hWi hη hB hn
    (h.isPath n)).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (by gcongr; exact hC n) ((norm_nonneg _).trans (hB y₀))

/-- **The limit current** of a sequence of solutions. -/
theorem exists_isCurrent [T2Space M] {J : Type*} [Fintype J] {y z : J → M}
    (hG : G.HasMildZeros) (hy : ∀ j, G.IsSimpleZero (-1) (y j)) (hz : ∀ j, G.IsSimpleZero 1 (z j))
    (hyz : Function.Injective (Sum.elim y z)) (h0 : ∀ x, G.field x = 0 → ∃ j, x = y j ∨ x = z j)
    (hW : IsVacuumData G.isFrame (fun y => G.vector (P.direction y) y) G.field W τ)
    (hWi : Integrable W (frameVolume G.frame)) {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop) :
    ∃ Λ, G.IsCurrent y z Λ ∧ ∀ η, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η → Tendsto (fun n =>
      VortexLine.energy G.isFrame (fun y => G.vector (P.direction y) y) η W (x n)) U (𝓝 (Λ η)) := by
  obtain ⟨C, hC⟩ := h.exists_abs_energy_le hWi
  set E : ℕ → (M → Fin 3 → ℝ) → ℝ := fun n η =>
    VortexLine.energy G.isFrame (fun y => G.vector (P.direction y) y) η W (x n)
  have h1 (η : M → Fin 3 → ℝ) : ∃ a, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η →
      Tendsto (fun n => E n η) U (𝓝 a) := by
    by_cases hη : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η
    swap
    · exact ⟨0, fun h => absurd h hη⟩
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hη.continuous.continuousOn
    obtain ⟨a, -, ha⟩ := (isCompact_Icc (a := -(C * B)) (b := C * B)).ultrafilter_le_nhds
      (U.map fun n => E n η) (le_principal_iff.2 (mem_map.2 ((hC.filter_mono hU).mono fun n hn =>
        abs_le.1 (hn η B hη.continuous fun z => hB z (mem_univ z)))))
    exact ⟨a, fun _ => ha⟩
  choose Λ hΛ using h1
  have hdir := h.direction_eq
  have hi {η : M → Fin 3 → ℝ} (hη : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η) (n : ℕ) :=
    integrable_dotProduct hη.continuous (hWi.sub (h.integrable_starCurvature n))
  refine ⟨Λ, ⟨fun hη hζ => ?_, fun {η} hη hp hη0 => ?_, ⟨C, fun η B hη hB => ?_⟩,
    fun {f} hf hfz => ?_⟩, hΛ⟩
  · refine tendsto_nhds_unique (hΛ _ (hη.add hζ)) (((hΛ _ hη).add (hΛ _ hζ)).congr fun n => ?_)
    simp only [E, VortexLine.energy, ← mul_add, Pi.add_apply, add_dotProduct]
    exact congrArg _ (integral_add (hi hη n) (hi hζ n)).symm
  · obtain ⟨K, hK⟩ := h.exists_integral_le
    obtain ⟨A, hA⟩ := hG.exists_volume_le_sq
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨R, -, hR⟩ := LargeField.exists_le_integral_sub_starCurvature_of_eq_zero (M := {(0 : ℝ)})
      (he := fun _ => G.isFrame) (u := fun _ y => G.vector (P.direction y) y)
      (LargeField.isFrameFamily_const G.isFrame)
      (LargeField.isSmoothFunctionFamily_const (hdir.symm ▸ P.contMDiff_direction))
      (fun _ y => by rw [hdir, P.direction_self])
      (LargeField.isSmoothFunctionFamily_const G.contMDiff) (fun _ => G.codifferential_eq_zero)
      isCompact_singleton ⟨A, fun _ _ => hA⟩ (fun _ => hW) (fun _ _ => hWi) (fun _ _ => le_rfl)
      (isClosed_eq G.contMDiff.continuous continuous_const) (fun _ _ _ h => h)
      (LargeField.isSmoothFunctionFamily_const hη) (fun _ _ => hp) (fun _ _ => hη0)
      (ε := 4 * π * δ / (|K| + 1)) (by positivity)
    have h2 : ∀ᶠ n in (U : Filter ℕ), -δ ≤ E n η := by
      filter_upwards [(P.tendsto_strength.eventually_ge_atTop R).filter_mono hU] with n hn
      have h3 := hR 0 rfl (P.strength n) hn (x n) (h.isPath n)
      simp only [hdir] at h3
      have h4 : 4 * π * δ / (|K| + 1) * (∫ y, P.strength n *
          ‖spinorVector (P.direction y) ((x n).2 y) - G.field y‖ ∂frameVolume G.frame + 1) ≤
          4 * π * δ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        gcongr
        exact (hK n).trans (le_abs_self K)
      calc -δ = (4 * π)⁻¹ * -(4 * π * δ) := by field_simp
        _ ≤ E n η := mul_le_mul_of_nonneg_left ((neg_le_neg h4).trans h3) (by positivity)
    linarith [ge_of_tendsto (hΛ η hη) h2]
  · exact le_of_tendsto (hΛ η hη).abs ((hC.filter_mono hU).mono fun n hn => hn η B hη.continuous hB)
  · have h2 := G.integral_gradient_dotProduct (s := Sum.elim (fun _ => -1) fun _ => 1) hyz
      (Sum.forall.2 ⟨fun j => ⟨(by decide : (-1 : SignType) ≠ 0), hy j⟩,
        fun j => ⟨(by decide : (1 : SignType) ≠ 0), hz j⟩⟩)
      (fun x hx => Sum.exists.2 (exists_or.1 (h0 x hx))) P.contMDiff_direction P.direction_self hW
      hWi hf (Sum.forall.2
        ⟨fun j => hfz _ (hy j).1, fun j => hfz _ (hz j).1⟩)
    refine tendsto_nhds_unique (hΛ _ (G.contMDiff_gradient hf))
      (tendsto_const_nhds.congr fun n => ?_)
    have h3 : ∫ y, G.gradient f y ⬝ᵥ starCurvature G.isFrame (fun y => G.vector (P.direction y) y)
        (x n).1 y ∂frameVolume G.frame = 0 :=
      (integral_sum_frameDeriv_mul_eq_zero G.isFrame hf (h.contMDiff_starCurvature n)
        (LargeField.sum_frameDeriv_starCurvature (hdir.symm ▸ P.contMDiff_direction)
          (fun y => by rw [hdir, P.direction_self]) (isPath_const_iff.1 (h.isPath n)).1.1)).2
    simp only [E, VortexLine.energy, dotProduct_sub]
    rw [integral_sub (integrable_dotProduct (G.contMDiff_gradient hf).continuous hWi)
      (integrable_dotProduct (G.contMDiff_gradient hf).continuous (h.integrable_starCurvature n)),
      h2, h3, sub_zero, inv_mul_cancel_left₀ (by positivity), Fintype.sum_sum_type]
    simp [Finset.sum_add_distrib, sub_eq_neg_add]

end SeibergWitten.HeegaardPlug.PathSequence.IsStationary
