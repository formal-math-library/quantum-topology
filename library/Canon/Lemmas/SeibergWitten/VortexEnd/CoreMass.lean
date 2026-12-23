/-
Variations of the vacuum in a set where nothing moves are small.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceStart
import Canon.Lemmas.SeibergWitten.VortexSurface.LargeSpinor
import Canon.Lemmas.SeibergWitten.VortexSurface.StaticVacuum

/-!
# Variations near the vacuum

On the core of a set where the perturbation does not move its field has a vacuum without zeros. For
the width `ρ⁻¹` its spinor is of size `ρ`. So the linearised equations at fields near it bound
variations in the core, with the factor `ρ⁻¹`.

## Main result

* `SeibergWitten.VortexEnd.StillSet.exists_pathMean_smul_le`
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- **In the core** the linearised equations bound variations with the factor `ρ⁻¹`. -/
theorem StillSet.exists_pathMean_smul_le
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {J : Type*}
    (N : StillSet he u J) {κ : ℝ} (hκ : 0 < κ) {χ : ℝ → Y → ℝ} (hχ : HasBoundedDerivs e χ)
    (hχN : ∀ t y, χ t y ≠ 0 → y ∈ N.core) :
    ∃ C ρ₀ : ℝ, ∀ (s ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (U : ℝ → Y → SpinorPair), s = 1 ∨ s = -1 → ρ₀ ≤ ρ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      (∀ t, ∀ y ∈ N.core, ‖A t y - harmonicForm he u (fun _ => N.vacuum) t y‖ ≤ 1 ∧
        ‖φ t y - (ρ * √(2 * κ)) • N.vacuum y‖ ≤ 1) → IsTestField univ U →
        ρ * pathMean e (fun t y => χ t y • U t y) ≤
          C * (pathMean e U + pathMean e (pathHessian he u s A φ U)) := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  obtain ⟨V, hV, hNV, h⟩ := eventually_nhdsSet_iff_exists.1 N.eventually_vacuum
  have h1 : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ N.vacuum V := fun y hy => (h y hy).2.1.contMDiffWithinAt
  obtain ⟨h2, -⟩ := exists_norm_pathError_harmonicForm_le (he := he) hn hn1 hκ hV
    N.isCompact_core hNV (F := N.field) (b₀ := fun _ => 0) contMDiffOn_const h1
    (fun y hy => (h y hy).2.2.1) fun y hy => (h y hy).2.2.2
  -- smooth fields on the whole manifold
  obtain ⟨η, hη0, hη1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) (𝓡 3)
    hV.isClosed_compl N.isCompact_core.isClosed
    (disjoint_compl_left_iff_subset.2 hNV)
  have h3 {f : Y → ℍ[ℝ]} (hf : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f V) :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => η y • f y := fun y => by
    by_cases hy : y ∈ V
    · exact (η.contMDiff y).smul (hf.contMDiffAt (hV.mem_nhds hy))
    · refine (contMDiffAt_const (c := (0 : ℍ[ℝ]))).congr_of_eventuallyEq ?_
      filter_upwards [eventually_nhdsSet_iff_forall.1 hη0 y hy] with z hz
      rw [hz, zero_smul]
  have h4 : HasBoundedDerivs e fun _ y => η y • N.vacuum y :=
    hasBoundedDerivs_const (he := he) (h3 h1)
  have h5 : HasBoundedDerivs e fun _ y => η y • harmonicForm he u (fun _ => N.vacuum) 0 y :=
    hasBoundedDerivs_const (he := he) (h3 h2)
  obtain ⟨D₀, hD₀⟩ := h4.exists_norm_le []
  choose D hD using fun i => h4.exists_norm_le [i]
  obtain ⟨Q, hQ⟩ := h5.exists_norm_le []
  obtain ⟨c, hc, hNc⟩ := N.isCompact_core.exists_forall_le' (h1.continuousOn.mono hNV).norm
    (a := 0) fun y hy => norm_pos_iff.2 (h y (hNV hy)).2.2.1
  obtain ⟨M, hM⟩ := hχ.exists_norm_le []
  choose M' hM' using fun i => hχ.exists_norm_le [i]
  have hr : 0 < √(2 * κ) := Real.sqrt_pos.2 (by positivity)
  obtain ⟨L, hL⟩ : ∃ L, ∀ x ∈ ({1, M, ∑ i, |M' i|, (√(2 * κ) * c)⁻¹,
      √(2 * κ) * (∑ i, |D i| + |Q| * |D₀|)} : Finset ℝ), x ≤ L := Finset.exists_le _
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hL
  obtain ⟨a1, a2, a3, a4, a5⟩ := hL
  obtain ⟨C, ρ₀, h6⟩ := exists_pathMean_smul_le_of_le_norm (he := he) hu hu0 L
  refine ⟨C, max 1 ρ₀, fun s ρ A φ U hs hρ hA hφ hd hU => ?_⟩
  obtain ⟨hρ1, hρ₀⟩ := max_le_iff.1 hρ
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ1
  have h7 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun _ : ℝ × Y => ρ * √(2 * κ) :=
    contMDiff_const
  refine h6 s ρ (fun _ y => η y • harmonicForm he u (fun _ => N.vacuum) 0 y)
    (fun _ y => (ρ * √(2 * κ)) • η y • N.vacuum y) A φ χ U hs hρ₀ h5.contMDiff
    (h7.smul h4.contMDiff) hA hφ hχ.contMDiff (fun t y => ⟨(hM t y).trans a2, fun i =>
      (hM' i t y).trans ((le_abs_self _).trans ((Finset.single_le_sum (f := fun i => |M' i|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans a3))⟩) (fun t y h0 => ?_) hU
  have hy := hχN t y h0
  have h7 : η y = 1 := (eventually_nhdsSet_iff_forall.1 hη1 y hy).self_of_nhds
  have h8 : harmonicForm he u (fun _ => N.vacuum) t y =
      harmonicForm he u (fun _ => N.vacuum) 0 y := by
    simp only [harmonicForm, pathDirac, deriv_const, Pi.zero_apply]
  refine ⟨?_, fun i => ?_, ?_⟩
  · rw [inv_le_iff_one_le_mul₀ (by positivity)] at a4
    simp only [h7, one_smul]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc ρ ≤ ρ * (L * (√(2 * κ) * c)) := le_mul_of_one_le_right hρ0.le a4
      _ ≤ ρ * (L * (√(2 * κ) * ‖N.vacuum y‖)) := by
        gcongr
        exact hNc y hy
      _ = _ := by ring
  · have h9 : ‖pathDeriv e (fun _ y => η y • N.vacuum y) t y (unit i)‖ ≤ ∑ i, |D i| :=
      (hD i t y).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |D i|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
    have h10 : ‖η y • N.vacuum y‖ ≤ |D₀| := (hD₀ t y).trans (le_abs_self _)
    have h11 : ‖1 / 2 * ⟪η y • harmonicForm he u (fun _ => N.vacuum) 0 y, unit i⟫‖ ≤ |Q| := by
      have h12 := norm_inner_le_norm (𝕜 := ℝ) (η y • harmonicForm he u (fun _ => N.vacuum) 0 y)
        (unit i)
      have h13 : ‖η y • harmonicForm he u (fun _ => N.vacuum) 0 y‖ ≤ |Q| :=
        (hQ t y).trans (le_abs_self Q)
      rw [norm_unit, mul_one] at h12
      rw [norm_mul, Real.norm_of_nonneg (by norm_num)]
      linarith [norm_nonneg ⟪η y • harmonicForm he u (fun _ => N.vacuum) 0 y, unit i⟫]
    rw [VortexSurface.spinorDeriv, pathDeriv_smul mdifferentiableAt_const
      (h4.contMDiff.mdifferentiableAt (by simp)), VortexSurface.pathDeriv_const, zero_smul,
      zero_add, smul_mul_assoc, smul_comm _ (ρ * √(2 * κ)), ← smul_sub, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    have h12 := norm_sub_le_of_le h9 ((norm_smul_le _ _).trans (mul_le_mul h11 ((norm_mul _ (imQ
      (direction he u y))).trans_le ((mul_le_mul h10 (norm_imQ (hn1 y)).le (norm_nonneg _)
        (abs_nonneg _)).trans_eq (mul_one _))) (norm_nonneg _) (abs_nonneg Q)))
    calc _ ≤ ρ * √(2 * κ) * (∑ i, |D i| + |Q| * |D₀|) := by gcongr
      _ = ρ * (√(2 * κ) * (∑ i, |D i| + |Q| * |D₀|)) := by ring
      _ ≤ ρ * L := by gcongr
      _ = L * ρ := mul_comm _ _
  · simp only [h7, one_smul, ← h8]
    exact hd t y hy

end SeibergWitten.VortexEnd
