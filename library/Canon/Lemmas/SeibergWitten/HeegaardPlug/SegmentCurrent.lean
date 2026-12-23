/-
The limit current of stationary solutions for a path of exact fields.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineCurrent
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SegmentMass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.VacuumFlux
import Canon.Lemmas.SeibergWitten.HeegaardPlug.VanishingCurrent
import Canon.Lemmas.SeibergWitten.LargeField.FamilyBounds
import Canon.Lemmas.SeibergWitten.LargeField.VacuumZeros

/-!
# The limit current for a path of fields

We look at stationary solutions with bounded energies for larger and larger multiples of the fields
of a path. The differences between the curvature of the vacua and the curvature of the solutions
tend to a current along the limit of the fields.

## Main results

* `SeibergWitten.HeegaardPlug.exists_eventually_le_dotProduct`: a one-form that is positive on a
  field is nearly positive on the fields close by.
* `SeibergWitten.HeegaardPlug.IsMildPath.exists_isCurrent`: the current.
* `SeibergWitten.HeegaardPlug.IsMildPath.exists_isCurrent_inv_mul`: the same for large energies.
-/

open Filter Manifold MeasureTheory MonopoleFloer Set Topology
open FurtherProofs.MonopoleKnot (IsSmoothFunctionFamily)
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {n : M → Fin 3 → ℝ}

namespace ExactField

section Single

variable {G : ExactField o} {r : ℝ} {x : MonopoleFloer.Field M} (hn1 : ∀ x, n x ⬝ᵥ n x = 1)
  (hx : IsPath G.isFrame (fun y => G.vector (n y) y) G.field 0 r fun _ => x)
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n)

include hn1 hx hn

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The curvature of a stationary solution is smooth. -/
theorem contMDiff_starCurvature (k : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y =>
    starCurvature G.isFrame (fun y => G.vector (n y) y) x.1 y k :=
  (isSmoothFunctionFamily_starCurvature (by rwa [direction_eq hn1])
    (isSmoothFunctionFamily_const (isPath_const_iff.1 hx).1.1) k).contMDiff (0 : ℝ)

theorem integrable_starCurvature : Integrable
    (starCurvature G.isFrame (fun y => G.vector (n y) y) x.1) (frameVolume G.frame) :=
  .of_eval fun k => integrable_frameVolume G.isFrame
    (contMDiff_starCurvature hn1 hx hn k).continuous

end Single

end ExactField

omit [MeasurableSpace M] [BorelSpace M] in
/-- A one-form that is positive on a field and vanishes at its zeros is nearly positive on all
fields close by. -/
theorem exists_eventually_le_dotProduct [T2Space M] {v : ℝ → M → Fin 3 → ℝ}
    (hv : IsSmoothFunctionFamily v) {s : ℝ} {η : M → Fin 3 → ℝ}
    (hη : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η)
    (h : ∀ y, 0 ≤ η y ⬝ᵥ v s y) (h0 : ∀ y, v s y = 0 → η y = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ζ : M → Fin 3 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ζ ∧ (∀ y, v s y = 0 → ζ y = 0) ∧
      (∀ y, ‖(η - ζ) y‖ ≤ δ) ∧ ∀ᶠ t in 𝓝 s, ∀ y, 0 ≤ ζ y ⬝ᵥ v t y := by
  have hvs := hv.contMDiff s
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hvs.continuous.continuousOn
  have ha : 0 < δ / (2 * (|K| + 1)) := by positivity
  set a := δ / (2 * (|K| + 1))
  have haK : a * |K| ≤ δ / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg K]
  have hZ : IsClosed {y | v s y = 0} := isClosed_eq hvs.continuous continuous_const
  have hU : IsOpen {y | ‖η y‖ < δ / 2} := isOpen_lt hη.continuous.norm continuous_const
  have hZU : {y | v s y = 0} ⊆ {y | ‖η y‖ < δ / 2} := fun y hy => by
    rw [mem_ofPred_eq, h0 y hy, norm_zero]
    positivity
  obtain ⟨f, hf1, hf0, hf⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) (𝓡 3) hZ
    (hU.interior_eq.symm ▸ hZU)
  refine ⟨fun y => (1 - f y) • (η y + a • v s y), (contMDiff_const.sub f.contMDiff).smul
    (hη.add ((contMDiff_const (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ)) (c := a)).smul hvs)), fun y hy => ?_,
    fun y => ?_, ?_⟩
  · simp only [h0 y hy, hy, smul_zero, add_zero]
  · have h1 : (η - fun y => (1 - f y) • (η y + a • v s y)) y =
        f y • η y - ((1 - f y) * a) • v s y := by
      rw [Pi.sub_apply]
      module
    rw [h1]
    refine (norm_sub_le _ _).trans ((add_le_add (b := δ / 2) (d := δ / 2) ?_ ?_).trans_eq
      (add_halves δ))
    · by_cases hy : y ∈ {y | ‖η y‖ < δ / 2}
      · rw [norm_smul, Real.norm_of_nonneg (hf y).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hf y).2).trans hy.le
      · rw [hf0 y hy, zero_smul, norm_zero]
        positivity
    · rw [norm_smul, norm_mul, Real.norm_of_nonneg (sub_nonneg.2 (hf y).2),
        Real.norm_of_nonneg ha.le, mul_assoc]
      exact (mul_le_of_le_one_left (by positivity) (sub_le_self 1 (hf y).1)).trans
        ((mul_le_mul_of_nonneg_left ((hK y trivial).trans (le_abs_self K)) ha.le).trans haK)
  · have h1 : ∀ᶠ t in 𝓝 s, ∀ y ∈ closure {y | f y ≠ 1}, 0 ≤ (η y + a • v s y) ⬝ᵥ v t y := by
      refine isClosed_closure.isCompact.eventually_forall_of_forall_eventually fun y hy => ?_
      have h2 : Continuous fun p : ℝ × M => (η p.2 + a • v s p.2) ⬝ᵥ v p.1 p.2 :=
        ((hη.continuous.comp continuous_snd).add
          ((hvs.continuous.comp continuous_snd).const_smul a)).dotProduct hv.continuous
      refine ((h2.tendsto (s, y)).eventually_const_lt ?_).mono fun p hp => hp.le
      have h3 : v s y ≠ 0 := fun h3 => (mem_closure_iff_frequently.1 hy)
        ((eventually_nhdsSet_iff_forall.1 hf1 y h3).mono fun z hz hz' => hz' hz)
      have h4 := mul_pos ha (Matrix.dotProduct_self_star_pos_iff.2 h3)
      rw [star_trivial] at h4
      rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
      exact add_pos_of_nonneg_of_pos (h y) h4
    filter_upwards [h1] with t ht y
    by_cases hy : y ∈ closure {y | f y ≠ 1}
    · rw [smul_dotProduct]
      exact mul_nonneg (sub_nonneg.2 (hf y).2) (ht y hy)
    · rw [not_not.1 fun h => hy (subset_closure h), sub_self, zero_smul, zero_dotProduct]

namespace IsMildPath

variable {G : ℝ → ExactField o} (hG : IsMildPath G)

include hG

/-- The fields of a path are small on small sets only. -/
theorem exists_volume_le_sq : ∃ C, ∀ s ∈ Icc (0 : ℝ) 1, ∀ ε > 0,
    (frameVolume (G s).frame).real {y | √((G s).field y ⬝ᵥ (G s).field y) ≤ ε} ≤ C * ε ^ 2 := by
  borelize M
  obtain ⟨C, p, hp, hC⟩ := hG.exists_volume_le
  obtain ⟨V, hV, h⟩ := hG.isFrameFamily.exists_frameVolume_le (fun s => (G s).isFrame)
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  refine ⟨|C| + V, fun s hs ε hε => ?_⟩
  have := isFiniteMeasure_frameVolume (G s).isFrame
  rcases le_total ε 1 with h1 | h1
  · rw [← Real.rpow_two]
    exact (hC s hs ε hε).trans (mul_le_mul (by linarith [le_abs_self C])
      (Real.rpow_le_rpow_of_exponent_ge hε h1 hp.le) (by positivity) (by positivity))
  · exact ((measureReal_mono (subset_univ _)).trans (h s hs)).trans ((le_add_of_nonneg_left
      (abs_nonneg C)).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1)))

variable [T2Space M] (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ x, n x ⬝ᵥ n x = 1)
  {W : ℝ → M → Fin 3 → ℝ} {τ : ℝ → M → Fin 3 → Fin 3 → ℝ}
  (hW : ∀ s, IsVacuumData (G s).isFrame (fun x => (G s).vector (n x) x) (G s).field (W s) (τ s))

include hn hn1 hW

/-- The masses of solutions whose energies are at most multiples of `E`. -/
private theorem exists_integral_le_mul (E : ℝ) : ∃ C, 0 ≤ C ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ≥ 1, ∀ x,
    IsPath (G s).isFrame (fun y => (G s).vector (n y) y) (G s).field 0 r (fun _ => x) → ∀ k ≥ 1,
      VortexLine.energy (G s).isFrame (fun y => (G s).vector (n y) y)
        (fun y k => (G s).form y fun _ => (G s).frame k y) (W s) x ≤ k * E →
          ∫ y, r * ‖spinorVector (n y) (x.2 y) - (G s).field y‖ ∂frameVolume (G s).frame ≤
            k * C := by
  obtain ⟨a, b, ha, h⟩ := hG.exists_integral_le_mul_energy_add hn hn1 hW
  refine ⟨a * |E| + |b|, by positivity, fun s hs r hr x hx k hk hE => (h s hs r hr x hx).trans ?_⟩
  have h1 := hE.trans (mul_le_mul_of_nonneg_left (le_abs_self E) (zero_le_one.trans hk))
  nlinarith [mul_le_mul_of_nonneg_left h1 ha, le_abs_self b, abs_nonneg b]

/-- The energies of a one-form are bounded by its largest value. -/
theorem exists_abs_energy_le (E : ℝ) : ∃ C, ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ≥ 1, ∀ x,
    IsPath (G s).isFrame (fun y => (G s).vector (n y) y) (G s).field 0 r (fun _ => x) → ∀ k ≥ 1,
      VortexLine.energy (G s).isFrame (fun y => (G s).vector (n y) y)
        (fun y k => (G s).form y fun _ => (G s).frame k y) (W s) x ≤ k * E →
          ∀ (η : M → Fin 3 → ℝ) (B : ℝ), Continuous η → (∀ y, ‖η y‖ ≤ B) →
            |VortexLine.energy (G s).isFrame (fun y => (G s).vector (n y) y) η (W s) x| ≤
              k * (C * B) := by
  obtain hM | ⟨⟨y₀⟩⟩ := isEmpty_or_nonempty M
  · exact ⟨0, fun s _ r _ x _ _ _ _ η B _ _ => by
      simp [VortexLine.energy, Measure.eq_zero_of_isEmpty]⟩
  obtain ⟨K, -, hK⟩ := exists_integral_le_mul hG hn hn1 hW E
  obtain ⟨C, hC⟩ := hG.exists_integral_norm_le hn hn1 hW
  refine ⟨|C| + K, fun s hs r hr x hx k hk hE η B hη hB => ?_⟩
  refine (ExactField.abs_energy_le hn hn1 (hC s hs).1 hη hB (zero_le_one.trans hr) hx).trans ?_
  have h1 := (hC s hs).2.trans ((le_abs_self C).trans (le_mul_of_one_le_left (abs_nonneg C) hk))
  refine (mul_le_mul_of_nonneg_left (add_le_add h1 (hK s hs r hr x hx k hk hE))
    ((norm_nonneg _).trans (hB y₀))).trans_eq ?_
  ring

/-- The energies of a one-form that is positive on the fields near `s₀` and vanishes at the zeros
are nearly positive. -/
theorem exists_neg_le_energy (E : ℝ) {s₀ : ℝ} {ζ : M → Fin 3 → ℝ}
    (hζ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ζ)
    (h : ∀ᶠ s in 𝓝 s₀, ∀ y, 0 ≤ ζ y ⬝ᵥ (G s).field y) {Z : Set M} (hZ : IsClosed Z)
    (hGZ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, (G s).field y = 0 → y ∈ Z) (hζ0 : ∀ y ∈ Z, ζ y = 0) {ε : ℝ}
    (hε : 0 < ε) : ∃ R, ∀ᶠ s in 𝓝 s₀, s ∈ Icc (0 : ℝ) 1 → ∀ r ≥ R, ∀ x,
      IsPath (G s).isFrame (fun y => (G s).vector (n y) y) (G s).field 0 r (fun _ => x) → ∀ k ≥ 1,
        VortexLine.energy (G s).isFrame (fun y => (G s).vector (n y) y)
          (fun y k => (G s).form y fun _ => (G s).frame k y) (W s) x ≤ k * E →
            -(k * ε) ≤
              VortexLine.energy (G s).isFrame (fun y => (G s).vector (n y) y) ζ (W s) x := by
  have hdir (s : ℝ) := ExactField.direction_eq (G := G s) hn1
  obtain ⟨K, hK0, hK⟩ := exists_integral_le_mul hG hn hn1 hW E
  obtain ⟨B, hB⟩ := hG.exists_integral_norm_le hn hn1 hW
  obtain ⟨A, hA⟩ := hG.exists_volume_le_sq
  obtain ⟨ρ, hρ, hζρ⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h
  obtain ⟨R, -, hR⟩ := exists_le_integral_sub_starCurvature_of_eq_zero
    (M := Icc (0 : ℝ) 1 ∩ Metric.closedBall s₀ ρ) (he := fun s => (G s).isFrame)
    (u := fun s y => (G s).vector (n y) y) hG.isFrameFamily
    (by simpa only [hdir] using isSmoothFunctionFamily_const hn) (fun s y => by rw [hdir, hn1])
    hG.isSmoothFunctionFamily_field (fun s => (G s).codifferential_eq_zero)
    (isCompact_Icc.inter_right Metric.isClosed_closedBall) ⟨A, fun s hs => hA s hs.1⟩ hW
    (fun s hs => (hB s hs.1).1) (fun s hs => (hB s hs.1).2) hZ (fun s hs => hGZ s hs.1)
    (isSmoothFunctionFamily_const hζ) (fun s hs => hζρ hs.2) (fun _ _ => hζ0)
    (ε := 4 * π * ε / (K + 1)) (by positivity)
  refine ⟨max R 1, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds s₀ hρ] with s hs hs1 r hr x hx k hk hE
  have h3 := hR s ⟨hs1, hs⟩ r ((le_max_left _ _).trans hr) x hx
  simp only [hdir] at h3
  have h4 : 4 * π * ε / (K + 1) * (∫ y, r * ‖spinorVector (n y) (x.2 y) - (G s).field y‖
      ∂frameVolume (G s).frame + 1) ≤ 4 * π * (k * ε) := by
    have h5 := hK s hs1 r ((le_max_right _ _).trans hr) x hx k hk hE
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left (c := k * (K + 1)) ?_ (by positivity)).trans_eq (by ring)
    linarith
  calc -(k * ε) = (4 * π)⁻¹ * -(4 * π * (k * ε)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left ((neg_le_neg h4).trans h3) (by positivity)

/-- The limit current of stationary solutions for the fields of a path whose energies are at most
multiples of `E`. The energies are divided by the factors `k i`. -/
theorem exists_isCurrent_inv_mul {J J' : Type*} [Fintype J] [Fintype J'] {y z : J → M}
    {y' z' : J' → M}
    (hy : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, (G s).IsSimpleZero (-1) (y j))
    (hz : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, (G s).IsSimpleZero 1 (z j))
    (hyz : Function.Injective (Sum.elim y z))
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, (G s).field x = 0 → ∃ j, x = y j ∨ x = z j)
    {U : Ultrafilter ℕ} {s r k : ℕ → ℝ} {s₀ κ : ℝ} (hs : ∀ i, s i ∈ Icc (0 : ℝ) 1)
    (hs₀ : Tendsto s U (𝓝 s₀)) (hr : Tendsto r U atTop) (hk : ∀ i, 1 ≤ k i)
    (hkκ : Tendsto (fun i => (k i)⁻¹) U (𝓝 κ))
    (hκ : ∀ f : M → ℝ, κ * ∑ j, (f (z j) - f (y j)) = ∑ j, (f (z' j) - f (y' j)))
    {x : ℕ → MonopoleFloer.Field M}
    (hx : ∀ i, IsPath (G (s i)).isFrame (fun y => (G (s i)).vector (n y) y) (G (s i)).field 0 (r i)
      fun _ => x i) {E : ℝ}
    (hE : ∀ i, VortexLine.energy (G (s i)).isFrame (fun y => (G (s i)).vector (n y) y)
      (fun y k => (G (s i)).form y fun _ => (G (s i)).frame k y) (W (s i)) (x i) ≤ k i * E) :
    ∃ Λ, (G s₀).IsCurrent y' z' Λ ∧ ∀ η : ℝ → M → Fin 3 → ℝ, IsSmoothFunctionFamily η →
      Tendsto (fun i => (k i)⁻¹ * VortexLine.energy (G (s i)).isFrame
        (fun y => (G (s i)).vector (n y) y) (η (s i)) (W (s i)) (x i)) U (𝓝 (Λ (η s₀))) := by
  have hk0 (i : ℕ) : 0 < k i := zero_lt_one.trans_le (hk i)
  have hs₀' : s₀ ∈ Icc (0 : ℝ) 1 := isClosed_Icc.mem_of_tendsto hs₀ (.of_forall hs)
  obtain ⟨C, hC⟩ := hG.exists_abs_energy_le hn hn1 hW E
  set F : ℕ → (M → Fin 3 → ℝ) → ℝ := fun i η => (k i)⁻¹ *
    VortexLine.energy (G (s i)).isFrame (fun y => (G (s i)).vector (n y) y) η (W (s i)) (x i)
  have hF : ∀ᶠ i in (U : Filter ℕ), ∀ (η : M → Fin 3 → ℝ) (B : ℝ), Continuous η →
      (∀ y, ‖η y‖ ≤ B) → |F i η| ≤ C * B :=
    (hr.eventually_ge_atTop 1).mono fun i hi η B hη hB => by
      rw [abs_mul, abs_of_pos (inv_pos.2 (hk0 i)), inv_mul_le_iff₀ (hk0 i)]
      exact hC _ (hs i) _ hi _ (hx i) _ (hk i) (hE i) η B hη hB
  have h1 (η : M → Fin 3 → ℝ) : ∃ a, Continuous η → Tendsto (fun i => F i η) U (𝓝 a) := by
    by_cases hη : Continuous η
    swap
    · exact ⟨0, fun h => absurd h hη⟩
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hη.continuousOn
    obtain ⟨a, -, ha⟩ := (isCompact_Icc (a := -(C * B)) (b := C * B)).ultrafilter_le_nhds
      (U.map fun i => F i η) (le_principal_iff.2 (mem_map.2 (hF.mono fun i hi =>
        abs_le.1 (hi η B hη fun z => hB z (mem_univ z)))))
    exact ⟨a, fun _ => ha⟩
  choose Λ hΛ using h1
  obtain ⟨B, hB⟩ := hG.exists_integral_norm_le hn hn1 hW
  have hi {η : M → Fin 3 → ℝ} (hη : Continuous η) (i : ℕ) := integrable_dotProduct hη
    ((hB _ (hs i)).1.sub (ExactField.integrable_starCurvature hn1 (hx i) hn))
  have hadd {η ζ : M → Fin 3 → ℝ} (hη : Continuous η) (hζ : Continuous ζ) (i : ℕ) :
      F i (η + ζ) = F i η + F i ζ := by
    simp only [F, VortexLine.energy, ← mul_add, Pi.add_apply, add_dotProduct]
    exact congrArg _ (congrArg _ (integral_add (hi hη i) (hi hζ i)))
  have hΛadd {η ζ : M → Fin 3 → ℝ} (hη : Continuous η) (hζ : Continuous ζ) :
      Λ (η + ζ) = Λ η + Λ ζ :=
    tendsto_nhds_unique (hΛ _ (hη.add hζ)) (((hΛ _ hη).add (hΛ _ hζ)).congr fun i =>
      (hadd hη hζ i).symm)
  have hΛB {η : M → Fin 3 → ℝ} (hη : Continuous η) {B : ℝ} (hB : ∀ z, ‖η z‖ ≤ B) :
      |Λ η| ≤ C * B :=
    le_of_tendsto (hΛ η hη).abs (hF.mono fun i hi => hi η B hη hB)
  have hΛt (η : ℝ → M → Fin 3 → ℝ) (hη : IsSmoothFunctionFamily η) :
      Tendsto (fun i => F i (η (s i))) U (𝓝 (Λ (η s₀))) := by
    have hηs (t : ℝ) := (hη.contMDiff t).continuous
    have h2 : Tendsto (fun i => F i (η (s i) - η s₀)) U (𝓝 0) := by
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      have h3 : ∀ᶠ t in 𝓝 s₀, ∀ w ∈ (univ : Set M), ‖(η t - η s₀) w‖ ≤ ε / (2 * (|C| + 1)) := by
        refine isCompact_univ.eventually_forall_of_forall_eventually fun w _ => ?_
        have h4 : Continuous fun p : ℝ × M => ‖(η p.1 - η s₀) p.2‖ :=
          (hη.continuous.sub ((hηs s₀).comp continuous_snd)).norm
        refine ((h4.tendsto (s₀, w)).eventually_lt_const ?_).mono fun p hp => hp.le
        simp only [sub_self, Pi.zero_apply, norm_zero]
        positivity
      filter_upwards [hF, hs₀.eventually h3] with i hi hi'
      rw [Real.dist_0_eq_abs]
      refine (hi _ _ ((hηs _).sub (hηs s₀)) fun w => hi' w trivial).trans_lt ?_
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith [le_abs_self C, abs_nonneg C]
    refine (((hΛ _ (hηs s₀)).add h2).congr fun i => ?_).trans_eq (by rw [add_zero])
    rw [← hadd (hηs s₀) ((hηs _).sub (hηs s₀)), add_sub_cancel]
  refine ⟨Λ, ⟨fun hη hζ => hΛadd hη.continuous hζ.continuous, fun {η} hη hp hη0 => ?_,
    ⟨C, fun η B hη hB => hΛB hη.continuous hB⟩, fun {f} hf hfz => ?_⟩, hΛt⟩
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨ζ, hζ, hζ0, hηζ, hζs⟩ := exists_eventually_le_dotProduct
      hG.isSmoothFunctionFamily_field hη hp hη0 (δ := ε / (2 * (|C| + 1))) (by positivity)
    obtain ⟨R, hR⟩ := hG.exists_neg_le_energy hn hn1 hW E hζ hζs
      (isClosed_eq (G s₀).contMDiff.continuous continuous_const) (fun s hs w hw => by
        obtain ⟨j, rfl | rfl⟩ := h0 s hs w hw
        exacts [(hy s₀ hs₀' j).1, (hz s₀ hs₀' j).1]) hζ0 (half_pos hε)
    have h2 : -(ε / 2) ≤ Λ ζ := by
      refine ge_of_tendsto (hΛ ζ hζ.continuous) ?_
      filter_upwards [hs₀.eventually hR, hr.eventually_ge_atTop R] with i hi hri
      rw [le_inv_mul_iff₀ (hk0 i), mul_neg]
      exact hi (hs i) _ hri _ (hx i) _ (hk i) (hE i)
    have h3 : Continuous (η - ζ) := hη.continuous.sub hζ.continuous
    have h4 := hΛadd hζ.continuous h3
    rw [add_sub_cancel] at h4
    replace h3 := hΛB h3 hηζ
    have h5 : C * (ε / (2 * (|C| + 1))) ≤ ε / 2 := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [le_abs_self C, abs_nonneg C]
    linarith [neg_le_of_abs_le h3]
  · have hgr : IsSmoothFunctionFamily fun t => (G t).gradient f :=
      contMDiff_pi_space.2 (hG.isFrameFamily.frameDeriv (isSmoothFunctionFamily_const hf))
    have h2 (i : ℕ) := (G (s i)).integral_gradient_dotProduct
      (s := Sum.elim (fun _ => -1) fun _ => 1) hyz
      (Sum.forall.2 ⟨fun j => ⟨(by decide : (-1 : SignType) ≠ 0), hy _ (hs i) j⟩,
        fun j => ⟨(by decide : (1 : SignType) ≠ 0), hz _ (hs i) j⟩⟩)
      (fun x hx => Sum.exists.2 (exists_or.1 (h0 _ (hs i) x hx))) hn hn1 (hW (s i))
      (hB _ (hs i)).1 hf (Sum.forall.2
        ⟨fun j => hfz _ (hy _ hs₀' j).1, fun j => hfz _ (hz _ hs₀' j).1⟩)
    refine tendsto_nhds_unique (hΛt _ hgr) (((hkκ.mul_const _).congr fun i => ?_).trans_eq
      (congrArg 𝓝 (hκ f)))
    have hcurv := ExactField.contMDiff_starCurvature hn1 (hx i) hn
    have hgc := ((G (s i)).contMDiff_gradient hf).continuous
    have h3 : ∫ y, (G (s i)).gradient f y ⬝ᵥ starCurvature (G (s i)).isFrame
        (fun y => (G (s i)).vector (n y) y) (x i).1 y ∂frameVolume (G (s i)).frame = 0 :=
      (integral_sum_frameDeriv_mul_eq_zero (G (s i)).isFrame hf hcurv
        (sum_frameDeriv_starCurvature (by rwa [ExactField.direction_eq hn1])
          (fun y => by rw [ExactField.direction_eq hn1, hn1])
            (isPath_const_iff.1 (hx i)).1.1)).2
    simp only [F, VortexLine.energy, dotProduct_sub]
    rw [integral_sub (integrable_dotProduct hgc (hB _ (hs i)).1)
      (integrable_dotProduct hgc (ExactField.integrable_starCurvature hn1 (hx i) hn)),
      h2, h3, sub_zero, inv_mul_cancel_left₀ (by positivity), Fintype.sum_sum_type]
    simp [Finset.sum_add_distrib, sub_eq_neg_add]

/-- **The limit current** of stationary solutions for the fields of a path. -/
theorem exists_isCurrent {J : Type*} [Fintype J] {y z : J → M}
    (hy : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, (G s).IsSimpleZero (-1) (y j))
    (hz : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, (G s).IsSimpleZero 1 (z j))
    (hyz : Function.Injective (Sum.elim y z))
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, (G s).field x = 0 → ∃ j, x = y j ∨ x = z j)
    {U : Ultrafilter ℕ} {s r : ℕ → ℝ} {s₀ : ℝ} (hs : ∀ i, s i ∈ Icc (0 : ℝ) 1)
    (hs₀ : Tendsto s U (𝓝 s₀)) (hr : Tendsto r U atTop) {x : ℕ → MonopoleFloer.Field M}
    (hx : ∀ i, IsPath (G (s i)).isFrame (fun y => (G (s i)).vector (n y) y) (G (s i)).field 0 (r i)
      fun _ => x i) {E : ℝ}
    (hE : ∀ i, VortexLine.energy (G (s i)).isFrame (fun y => (G (s i)).vector (n y) y)
      (fun y k => (G (s i)).form y fun _ => (G (s i)).frame k y) (W (s i)) (x i) ≤ E) :
    ∃ Λ, (G s₀).IsCurrent y z Λ ∧ ∀ η : ℝ → M → Fin 3 → ℝ, IsSmoothFunctionFamily η →
      Tendsto (fun i => VortexLine.energy (G (s i)).isFrame (fun y => (G (s i)).vector (n y) y)
        (η (s i)) (W (s i)) (x i)) U (𝓝 (Λ (η s₀))) := by
  simpa using hG.exists_isCurrent_inv_mul hn hn1 hW hy hz hyz h0 hs hs₀ hr (k := fun _ => 1)
    (κ := 1) (y' := y) (z' := z) (fun _ => le_rfl) (by simp) (by simp) hx (E := E) (by simpa)

end IsMildPath

end SeibergWitten.HeegaardPlug
