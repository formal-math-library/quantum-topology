/-
Bounds of monopoles which do not depend on the length of the neck.
-/
import Canon.Lemmas.Manifold.FrameDerivLocal
import Canon.Lemmas.SeibergWitten.Cylinder.Stretch
import Canon.Lemmas.SeibergWitten.Cylinder.NeckRemainder
import Canon.Lemmas.SeibergWitten.Cylinder.Stretch.SpinorMaximum
import Canon.Lemmas.SeibergWitten.Generic.Regularity

/-!
# Bounds independent of the length of the neck

The remainder field of the formula of Weitzenböck is the same for all stretched frames, as their
structure functions and directions are.  So one constant bounds the spinor and the curvature of
the smooth monopoles of all of them at every point, and the covariant derivative of the spinor in
mean square against test functions, for perturbations with a common bound.

## Main results

* `SeibergWitten.Cylinder.IsCollar.spinorRemainder_stretchFrame`: the remainder field.
* `SeibergWitten.Cylinder.IsCollar.exists_uniform_bound`: the bounds.
* `SeibergWitten.exists_contMDiff_solution_of_isMonopole`: smooth solutions at every point.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Set Quaternion Manifold MeasureTheory Filter Module

noncomputable section

namespace SeibergWitten

namespace Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {U : Set M} {τ : M → ℝ}

namespace IsCollar

variable (hU : IsCollar he u U τ)
include hU

omit [FiniteDimensional ℝ E] in
/-- On functions constant along the last field of the collar the stretched derivatives are those
of the frame. -/
theorem frameDeriv_stretchFrame_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : M → V} (hf : ∀ y ∈ U, frameDeriv e 2 f y = 0) {ρ : ℝ → ℝ} (hρ : IsNeckProfile ρ)
    (i : Fin 3) :
    frameDeriv (stretchFrame U τ ρ e) i f = frameDeriv e i f := by
  funext x
  rw [frameDeriv_stretchFrame]
  by_cases hx : x ∈ U
  · by_cases hi : i = 2
    · rw [hi, hf x hx, smul_zero]
    · simp [stretchFactor, hi]
  · rw [(hU.eventually_stretchFactor_eq_one hx hρ i).self_of_nhds, one_smul]

variable [BoundarylessManifold I M]

/-- A function constant along the last field of the collar has derivatives which are so as
well. -/
theorem frameDeriv_two_frameDeriv_eq_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : M → V} (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) (h0 : ∀ y ∈ U, frameDeriv e 2 f y = 0) (j : Fin 3)
    {x : M} (hx : x ∈ U) : frameDeriv e 2 (frameDeriv e j f) x = 0 := by
  have h := frameDeriv_frameDeriv_sub he 2 j hf x
  rw [frameDeriv_eq_zero_of_eqOn hU.isOpen h0 hx j, sub_zero] at h
  rw [h]
  exact Finset.sum_eq_zero fun k _ => by
    rw [hU.structureFunction_eq_zero hx (Or.inl rfl), zero_smul]

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
/-- The direction read as a quaternion is constant along the last field. -/
theorem frameDeriv_imQ_direction {x : M} (hx : x ∈ U) :
    frameDeriv e 2 (fun y => imQ (direction he u y)) x = 0 := by
  have hd : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) (direction he u) x :=
    (hU.contMDiffOn_direction.contMDiffAt (hU.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
  exact (frameDeriv_clm_apply e 2 imQCLM hd).trans
    ((congrArg imQCLM (hU.frameDeriv_direction x hx)).trans (map_zero imQCLM))

/-- The connections are constant along the last field. -/
theorem frameDeriv_two_connection (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (j : Fin 3) {x : M} (hx : x ∈ U) :
    frameDeriv e 2 (spinCoeff he j) x = 0 ∧ frameDeriv e 2 (baseConnection he u j) x = 0 := by
  set N : M → ℍ[ℝ] := fun y => imQ (direction he u y)
  have hN : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ N := imQCLM.contMDiff.comp hdir
  have hd : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (frameDeriv e j N) :=
    contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he j) hN
  have h0 := hU.frameDeriv_imQ_direction hx
  have h1 := hU.frameDeriv_two_frameDeriv_eq_zero hN (fun y hy => hU.frameDeriv_imQ_direction hy) j hx
  have hm : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) N x := hN.mdifferentiableAt (by simp)
  have hm' : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (frameDeriv e j N) x := hd.mdifferentiableAt (by simp)
  constructor
  · have hc : ∀ m, ContMDiff I 𝓘(ℝ) ∞ fun y => direction he u y m := contMDiff_pi_space.1 hdir
    have hc0 : ∀ m, ∀ y ∈ U, frameDeriv e 2 (fun z => direction he u z m) y = 0 := fun m y hy => by
      have h := frameDeriv_clm_apply e 2 (ContinuousLinearMap.proj (φ := fun _ : Fin 3 => ℝ) m)
        (hdir.mdifferentiableAt (x := y) (by simp))
      rw [hU.frameDeriv_direction y hy, map_zero] at h
      exact h
    have hcd : ∀ m, ContMDiff I 𝓘(ℝ) ∞ (frameDeriv e j fun y => direction he u y m) := fun m =>
      contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he j) (hc m)
    have hh : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have ht : frameDeriv e 2 (turningForm he u j) x = 0 := by
      refine (frameDeriv_mul_sub_mul (e := e) 2 ((hc 0).mdifferentiableAt hh)
        ((hcd 1).mdifferentiableAt hh) ((hc 1).mdifferentiableAt hh)
        ((hcd 0).mdifferentiableAt hh)).trans ?_
      rw [hc0 0 x hx, hc0 1 x hx, hU.frameDeriv_two_frameDeriv_eq_zero (hc 1) (hc0 1) j hx,
        hU.frameDeriv_two_frameDeriv_eq_zero (hc 0) (hc0 0) j hx]
      ring
    have htm : MDifferentiableAt I 𝓘(ℝ) (turningForm he u j) x :=
      (((hc 0).mul (hcd 1)).sub ((hc 1).mul (hcd 0))).mdifferentiableAt hh
    have hev : spinCoeff he j =ᶠ[𝓝 x] fun y =>
        ContinuousLinearMap.toSpanSingleton ℝ (-imQ (Pi.single 2 1)) (turningForm he u j y) :=
      eventually_of_mem (hU.isOpen.mem_nhds hx) fun y hy =>
        ((hU.toIsRotatedFlatRegion.isTurningRegion hdir).spinCoeff_eq hy j).trans
          (ContinuousLinearMap.toSpanSingleton_apply (R₁ := ℝ) _ _).symm
    refine (congrArg (fun L : TangentSpace I x →L[ℝ] ℍ[ℝ] => L (e 2 x)) hev.mfderiv_eq).trans ?_
    refine (frameDeriv_clm_apply e 2 _ htm).trans ?_
    rw [ht, map_zero]
  · refine (frameDeriv_clm_apply e 2 ((-(1 / 2 : ℝ)) • ContinuousLinearMap.id ℝ ℍ[ℝ])
      (hm'.mul hm)).trans ?_
    rw [show (frameDeriv e j N * N) = fun y => frameDeriv e j N y * N y from rfl,
      frameDeriv_fun_mul e 2 hm' hm, h0, h1]
    simp

/-- **The remainder field does not depend on the length.** -/
theorem spinorRemainder_stretchFrame (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    {ρ : ℝ → ℝ} (hρ : IsNeckProfile ρ) :
    spinorRemainder (hU.isLocalFrameOn_stretchFrame hρ) u = spinorRemainder he u := by
  have hc := hU.structureFunction_stretchFrame hρ
  have hd := hU.direction_stretchFrame hρ
  have hspin : spinCoeff (hU.isLocalFrameOn_stretchFrame hρ) = spinCoeff he := by
    funext i x
    ext <;> simp [spinCoeff, frameLeviCivitaCoeff, hc]
  have hdiv : frameDivergence (hU.isLocalFrameOn_stretchFrame hρ) = frameDivergence he := by
    funext i x
    simp [frameDivergence, hc]
  have hdn : ∀ i, frameDeriv (stretchFrame U τ ρ e) i (fun y => imQ (direction he u y)) =
      frameDeriv e i fun y => imQ (direction he u y) := fun i =>
    hU.frameDeriv_stretchFrame_eq (fun _ hy => hU.frameDeriv_imQ_direction hy) hρ i
  have hdd : ∀ i, frameDeriv (stretchFrame U τ ρ e) i (direction he u) =
      frameDeriv e i (direction he u) := fun i =>
    hU.frameDeriv_stretchFrame_eq hU.frameDeriv_direction hρ i
  have hbase : baseConnection (hU.isLocalFrameOn_stretchFrame hρ) u = baseConnection he u := by
    funext i x
    simp only [baseConnection, hd, hdn]
  have hdS : ∀ i j, frameDeriv (stretchFrame U τ ρ e) i (spinCoeff he j) =
      frameDeriv e i (spinCoeff he j) := fun i j =>
    hU.frameDeriv_stretchFrame_eq (fun _ hy => (hU.frameDeriv_two_connection hdir j hy).1) hρ i
  have hdP : ∀ i j, frameDeriv (stretchFrame U τ ρ e) i (baseConnection he u j) =
      frameDeriv e i (baseConnection he u j) := fun i j =>
    hU.frameDeriv_stretchFrame_eq (fun _ hy => (hU.frameDeriv_two_connection hdir j hy).2) hρ i
  funext k x
  simp only [spinorRemainder, baseRemainder, curvature, hc, hd, hspin, hdiv, hbase, hdd, hdS, hdP]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [CompactSpace M]

/-- **The bounds do not depend on the length of the neck.** -/
theorem exists_uniform_bound (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1)
    (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ : ℝ → ℝ) (hρ : IsNeckProfile ρ)
        (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ),
      (∀ x, ∑ k, η x ![stretchFrame U τ ρ e (k + 1) x, stretchFrame U τ ρ e (k + 2) x] ^ 2 ≤ B) →
      ∀ w : M → ℍ[ℝ] × (Fin 3 → ℝ), ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ w →
      (∀ x, seibergWittenAt (hU.isLocalFrameOn_stretchFrame hρ) u η x
        (w x, fun i => frameDeriv (stretchFrame U τ ρ e) i w x) = 0) →
      (∀ x, ‖(w x).1‖ ^ 2 ≤ C) ∧
      (∀ x, ∑ k : Fin 3, curvature (hU.isLocalFrameOn_stretchFrame hρ) u x (w x).2
        (fun m => (frameDeriv (stretchFrame U τ ρ e) m w x).2) (k + 1) (k + 2) ^ 2 ≤ C) ∧
      ∀ χ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ χ → (∀ x, 0 ≤ χ x) →
        ∫ x, χ x * ∑ i, ‖spinorDeriv (hU.isLocalFrameOn_stretchFrame hρ) u x (w x).2 (w x).1
            (fun j => (frameDeriv (stretchFrame U τ ρ e) j w x).1) i‖ ^ 2
            ∂frameVolume (stretchFrame U τ ρ e) ≤
          C * (∫ x, χ x ∂frameVolume (stretchFrame U τ ρ e)
            + ∫ x, |∑ i, (frameDeriv (stretchFrame U τ ρ e) i
                  (frameDeriv (stretchFrame U τ ρ e) i χ) x
                + frameDivergence (hU.isLocalFrameOn_stretchFrame hρ) i x
                  * frameDeriv (stretchFrame U τ ρ e) i χ x)|
              ∂frameVolume (stretchFrame U τ ρ e)) := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_spinorRemainder hdir
  set Q := 128 * (3 * K + 14 * K ^ 2) ^ 2 + 32 * B
  set A := 16 * (3 * K + 14 * K ^ 2) ^ 2 + 4 * B
  refine ⟨|A| + √Q + |2 * B + (1 / 8) * Q|, by positivity, fun ρ hρ η hη w hw heq => ?_⟩
  have hd := hU.direction_stretchFrame hρ
  have hdir' : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞
      (direction (hU.isLocalFrameOn_stretchFrame hρ) u) := by rwa [hd]
  have hn' : ∀ x, direction (hU.isLocalFrameOn_stretchFrame hρ) u x 0 ^ 2
      + direction (hU.isLocalFrameOn_stretchFrame hρ) u x 1 ^ 2
      + direction (hU.isLocalFrameOn_stretchFrame hρ) u x 2 ^ 2 = 1 := by rwa [hd]
  have hK' : ∀ k x, ‖spinorRemainder (hU.isLocalFrameOn_stretchFrame hρ) u k x‖ ≤ K := by
    rwa [hU.spinorRemainder_stretchFrame hdir hρ]
  have h4 := norm_pow_four_le_of_monopole hdir' hn' hK0 hK' hw heq hη
  refine ⟨fun x => ?_, fun x => ?_, fun χ hχ hχ0 => ?_⟩
  · have h : ‖(w x).1‖ ^ 2 ≤ √Q := Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact h4 x)
    linarith [abs_nonneg A, abs_nonneg (2 * B + (1 / 8) * Q)]
  · have h := sum_curvature_sq_le_of_monopole (hn' x) (heq x)
    linarith [abs_nonneg A, le_abs_self (2 * B + (1 / 8) * Q), Real.sqrt_nonneg Q, h4 x, hη x]
  · refine (integral_mul_sq_spinorDeriv_le hdir' hn' hK0 hK' hw heq hη hχ hχ0).trans ?_
    rw [mul_add]
    refine add_le_add (mul_le_mul_of_nonneg_right ?_ (integral_nonneg hχ0))
      (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun x => abs_nonneg _))
    · linarith [le_abs_self A, Real.sqrt_nonneg Q, abs_nonneg (2 * B + (1 / 8) * Q)]
    · linarith [abs_nonneg A, abs_nonneg (2 * B + (1 / 8) * Q)]

end IsCollar

end Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {u : (x : M) → TangentSpace I x}

/-- **A monopole with co-closed one-form is a smooth solution at every point**, almost
everywhere. -/
theorem exists_contMDiff_solution_of_isMonopole (hE : finrank ℝ E = 3)
    (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => η x ![e i x, e j x]) {c : Configuration he}
    (hc : IsMonopole he u η c)
    (hdiv : ∀ᵐ x ∂frameVolume e,
      ∑ i, (((c.1 x).2 i).2 i + frameDivergence he i x * (c.1 x).1.2 i) = 0) :
    ∃ w : M → ℍ[ℝ] × (Fin 3 → ℝ), ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ w ∧
      (∀ᵐ x ∂frameVolume e, c.1 x = (w x, fun i => frameDeriv e i w x)) ∧
      ∀ x, seibergWittenAt he u η x (w x, fun i => frameDeriv e i w x) = 0 := by
  obtain ⟨w, hw, hcw⟩ := exists_contMDiff_ae_eq_of_isMonopole he hu hE hη hc hdiv
  have := isOpenPosMeasure_frameVolume he
  have hd : ∀ i, Continuous (frameDeriv e i w) := fun i =>
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hw).continuous
  have hdir := contMDiff_direction he u hu.1 hu.2
  have hs := fun i => (contMDiff_spinCoeff (he := he) i).continuous
  have hb := fun i => (contMDiff_baseConnection hdir i).continuous
  have hN : Continuous fun y => imQ (direction he u y) := continuous_imQ.comp hdir.continuous
  have hsf : ∀ i j m, Continuous (structureFunction he i j m) := fun i j m =>
    (contMDiff_structureFunction he i j m).continuous
  have hn0 := hdir.continuous
  have hdn : ∀ i, Continuous (frameDeriv e i (direction he u)) := fun i =>
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hdir).continuous
  have hηc : ∀ i j, Continuous fun x => η x ![e i x, e j x] := fun i j => (hη i j).continuous
  have hwc := hw.continuous
  have hcont : Continuous fun x => seibergWittenAt he u η x (w x, fun i => frameDeriv e i w x) := by
    simp only [seibergWittenAt, dirac_eq_sum, clifford, spinorDeriv_eq_covariantJet, covariantJet,
      im_quadratic_eq_cliffordCLM, curvature, dotProduct, cross_apply, Fin.sum_univ_three]
    fun_prop
  have h0 : (fun x => seibergWittenAt he u η x (w x, fun i => frameDeriv e i w x)) =
      fun _ => 0 := by
    refine (hcont.ae_eq_iff_eq (frameVolume e) continuous_const).1 ?_
    filter_upwards [hc, hcw] with x h1 h2
    rw [← h2]
    exact h1
  exact ⟨w, hw, hcw, congrFun h0⟩

end SeibergWitten
