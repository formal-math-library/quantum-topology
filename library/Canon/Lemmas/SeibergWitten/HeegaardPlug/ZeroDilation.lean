/-
Dilations at the zeros of an exact field.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MildZeros
import Canon.Lemmas.SeibergWitten.LargeField.FieldVacuumExists
import Canon.Lemmas.SeibergWitten.LargeField.VacuumDilation
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebCurl

/-!
# Vacua near the zeros of an exact field

At a flat zero an exact field is linear, so a dilation of the chart carries vacua to vacua.  The
curvature of the vacua is then at most of the order of the inverse square of the distance from the
zero.

## Main results

* `SeibergWitten.HeegaardPlug.ExactField.exists_isVacuumData`: the vacua of an exact field.
* `SeibergWitten.HeegaardPlug.ExactField.IsFlatZero.exists_dilation`: the dilations.
* `SeibergWitten.HeegaardPlug.ExactField.IsFlatZero.exists_norm_mul_le`: the bound of the curvature.
-/

open Manifold Metric Set Topology
open FurtherProofs.MonopoleKnot (IsSmoothFunctionFamily)
open SeibergWitten.Cylinder SeibergWitten.LargeField SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug.ExactField

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {F : ExactField o} {σ ρ s : ℝ}
  {f : OpenPartialHomeomorph (ℂ × ℝ) M}

/-- The direction of the field with the components `n`. -/
theorem direction_vector (F : ExactField o) (n : M → Fin 3 → ℝ) (x : M) :
    direction F.isFrame (fun x => F.vector (n x) x) x = (√(∑ j, n x j ^ 2))⁻¹ • n x := by
  have h (i : Fin 3) : F.isFrame.coeff i x (F.vector (n x) x) = n x i := by
    simp [vector, map_sum, map_smul, F.isFrame.coeff_self (mem_univ x)]
  simp only [direction, h]

/-- The direction of a smooth family of fields without zeros. -/
theorem isSmoothFunctionFamily_direction_vector (F : ExactField o) {n : ℝ → M → Fin 3 → ℝ}
    (hn : IsSmoothFunctionFamily n) (hn0 : ∀ w x, n w x ≠ 0) :
    IsSmoothFunctionFamily fun w => direction F.isFrame fun x => F.vector (n w x) x := fun p => by
  have h0 : ∑ j, n p.1 p.2 j ^ 2 ≠ 0 := fun h => hn0 p.1 p.2 (dotProduct_self_eq_zero.1 (by
    simpa only [dotProduct, sq] using h))
  have h1 := (contDiffAt_inv_sqrt_smul h0).comp_contMDiffAt (f := fun p : ℝ × M => n p.1 p.2) (hn p)
  exact h1.congr_of_eventuallyEq (.of_forall fun p => F.direction_vector (n p.1) p.2)

section Vacua

variable [CompactSpace M] [T2Space M]

/-- An exact field has no divergence. -/
theorem codifferential_field (F : ExactField o) (x : M) :
    FrameHodge.codifferential F.isFrame (fun k x => F.field x k) x = 0 := by
  borelize M
  have h := FrameHodge.codifferential_frameCurl F.isFrame
    (contMDiff_pi_space.2 fun k => contMDiff_apply_frame F.isFrame F.isSmoothForm k) x
  simpa only [frameCurl_eq_of_extDeriv_apply F.isSmoothForm F.extDeriv_apply] using h

/-- **The vacua of an exact field**, for the spin-c structures of the fields with the components
`n`. -/
theorem exists_isVacuumData (F : ExactField o) {n : ℝ → M → Fin 3 → ℝ}
    (hn : IsSmoothFunctionFamily n) (hn0 : ∀ w x, n w x ≠ 0) :
    ∃ (A : ℝ → M → Fin 3 → ℝ) (τ : ℝ → M → Fin 3 → Fin 3 → ℝ),
      (∀ w, IsVacuumData F.isFrame (fun x => F.vector (n w x) x) F.field (A w) (τ w)) ∧
      ∀ w x, F.field x ≠ 0 →
        (∃ y, IsVacuumAt F.isFrame (fun x => F.vector (n w x) x) F.field y x) ∧
        ContinuousAt (fun p : ℝ × M => A p.1 p.2) (w, x) := by
  obtain ⟨A, τ, hA, h⟩ := LargeField.exists_isVacuumData (W := ℝ) (he := fun _ => F.isFrame)
    (u := fun w x => F.vector (n w x) x) (v := fun _ => F.field) (isFrameFamily_const F.isFrame)
    (F.isSmoothFunctionFamily_direction_vector hn hn0)
    (fun w x => dotProduct_direction_self F.isFrame _ fun h => hn0 w x (by
      rw [← F.coord_vector x (n w x), h, map_zero]))
    (isSmoothFunctionFamily_const F.contMDiff) fun _ => F.codifferential_field
  exact ⟨A, τ, hA, fun w x hx => ⟨(h w x hx).1, (h w x hx).2.1.continuousAt⟩⟩

end Vacua

namespace IsFlatZero

/-- The dilation in a chart is a homothety of the metric. -/
theorem exists_dilation (hf : F.IsFlatZero σ ρ f) (hρ : 0 < ρ) (hs : 0 < s) (hs1 : s ≤ 1) :
    ∃ j : OpenPartialHomeomorph M M, IsFrameIdentification (scaledFrame s⁻¹ F.frame) F.frame j ∧
      j.source = f.target ∧ ∀ p ∈ f.source, j (f p) = f (s • p) := by
  set d : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ) :=
    (Homeomorph.smulOfNeZero s hs.ne').toOpenPartialHomeomorph
  have hd {c : ℝ} : ContMDiff 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ fun p : ℂ × ℝ => c • p :=
    (contDiff_const_smul c).contMDiff
  have h0 {p : ℂ × ℝ} (hp : p ∈ f.source) : s • p ∈ f.source :=
    hf.smul_mem hp (by rwa [abs_of_pos hs])
  set j := f.symm.trans (d.trans f)
  have h1 : j.source = f.target :=
    subset_antisymm (fun x hx => hx.1) fun x hx => ⟨hx, mem_univ _, h0 (f.map_target hx)⟩
  have h2 (p : ℂ × ℝ) (hp : p ∈ f.source) : j (f p) = f (s • p) :=
    congrArg (fun p => f (s • p)) (f.left_inv hp)
  have hj : ContMDiffOn (𝓡 3) (𝓡 3) ∞ j f.target :=
    hf.isSmoothChart.contMDiffOn.comp (hd.comp_contMDiffOn hf.isSmoothChart.contMDiffOn_symm)
      fun x hx => h0 (f.map_target hx)
  refine ⟨j, ⟨h1 ▸ hj, ?_, ?_⟩, h1, h2⟩
  · exact hf.isSmoothChart.contMDiffOn.comp (hd.comp_contMDiffOn
      (hf.isSmoothChart.contMDiffOn_symm.mono fun x hx => hx.1.1)) fun x hx => hx.2
  · intro x hx i
    rw [h1] at hx
    obtain ⟨p, hp, rfl⟩ : ∃ p ∈ f.source, f p = x := ⟨f.symm x, f.map_target hx, f.right_inv hx⟩
    set b : ℂ × ℝ := ρ⁻¹ • ![(1, 0), (Complex.I, 0), (0, 1)] i with hb
    have h3 {q : ℂ × ℝ} (hq : q ∈ f.source) :
        mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f q b = F.frame i (f q) := by
      rw [hf.mfderiv_apply q hq]
      have h4 : F.vector (Pi.single i 1) (f q) = F.frame i (f q) := by
        simp [vector, Pi.single_apply, ite_smul]
      rw [← h4]
      refine congrArg (F.vector · (f q)) (funext fun k => ?_)
      fin_cases i <;> fin_cases k <;> simp [hb, hρ.ne']
    have h4 : j ∘ f =ᶠ[𝓝 p] f ∘ fun q => s • q := by
      filter_upwards [f.open_source.mem_nhds hp] with q hq using h2 q hq
    have h5 := h4.mfderiv_eq (I := 𝓘(ℝ, ℂ × ℝ)) (I' := 𝓡 3)
    rw [mfderiv_comp p ((hj.contMDiffAt (f.open_target.mem_nhds hx)).mdifferentiableAt (by simp))
      (hf.isSmoothChart.mdifferentiable.mdifferentiableAt hp), mfderiv_comp p
      (hf.isSmoothChart.mdifferentiable.mdifferentiableAt (h0 hp)) (hd.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv, fderiv_fun_const_smul differentiableAt_fun_id, fderiv_fun_id] at h5
    set L : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p
    set L' : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f (s • p)
    set K : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 3) (𝓡 3) j (f p)
    have h6 : K (L (s⁻¹ • b)) = L' (s • s⁻¹ • b) :=
      congrArg (fun A : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => A (s⁻¹ • b)) h5
    rw [smul_inv_smul₀ hs.ne', map_smul L] at h6
    rw [h2 p hp, ← h3 (h0 hp)]
    exact (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => K (s⁻¹ • v)) (h3 hp).symm).trans h6

/-- The dilations of a chart extend to the manifold. -/
theorem exists_extend_dilation [T2Space M] (hf : F.IsFlatZero σ ρ f) : ∃ D : ℝ × M → M,
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ D ∧
      ∀ w, ∀ p ∈ closedBall (0 : ℂ × ℝ) (3 / 8), D (w, f p) = f (Real.sin w • p) := by
  classical
  let χ : ContDiffBump (0 : ℂ × ℝ) := ⟨3 / 8, 1 / 2, by norm_num, by norm_num⟩
  let g (q : ℝ × (ℂ × ℝ)) : ℂ × ℝ := (1 - χ q.2 * (1 - Real.sin q.1)) • q.2
  have hg : ContDiff ℝ ∞ g := (contDiff_const.sub ((χ.contDiff.comp contDiff_snd).mul
    (contDiff_const.sub (Real.contDiff_sin.comp contDiff_fst)))).smul contDiff_snd
  have hgf {q : ℝ × (ℂ × ℝ)} (hq : q.2 ∈ f.source) : g q ∈ f.source := by
    refine hf.smul_mem hq (abs_le.2 ?_)
    have h1 := χ.nonneg (x := q.2)
    have h2 := χ.le_one (x := q.2)
    have h3 := Real.neg_one_le_sin q.1
    have h4 := Real.sin_le_one q.1
    constructor <;> nlinarith
  refine ⟨fun q => if q.2 ∈ f.target then f (g (q.1, f.symm q.2)) else q.2, fun q => ?_,
    fun w p hp => ?_⟩
  · by_cases hq : q.2 ∈ f.target
    · have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × (ℂ × ℝ)) ∞
          (fun q : ℝ × M => (q.1, f.symm q.2)) q :=
        contMDiffAt_fst.prodMk_space ((hf.isSmoothChart.contMDiffOn_symm.contMDiffAt
          (f.open_target.mem_nhds hq)).comp q contMDiffAt_snd)
      have h2 := (hf.isSmoothChart.contMDiffOn.contMDiffAt (f.open_source.mem_nhds
        (hgf (f.map_target hq)))).comp q (hg.contMDiff.contMDiffAt.comp q h1)
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.eventually (f.open_target.mem_nhds hq)] with r hr
      exact if_pos hr
    · have h1 : IsClosed (f '' closedBall 0 (1 / 2)) :=
        ((isCompact_closedBall _ _).image_of_continuousOn
          (f.continuousOn.mono hf.closedBall_subset)).isClosed
      have h2 : q.2 ∉ f '' closedBall 0 (1 / 2) := fun ⟨p, hp, h⟩ =>
        hq (h ▸ f.map_source (hf.closedBall_subset hp))
      refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.eventually (h1.isOpen_compl.mem_nhds h2)]
        with r hr
      split_ifs with h3
      · have h4 : χ (f.symm r.2) = 0 := χ.zero_of_le_dist (not_lt.1 fun h =>
          hr ⟨_, ball_subset_closedBall h, f.right_inv h3⟩)
        simp [g, h4, f.right_inv h3]
      · rfl
  · have h1 := hf.closedBall_subset (closedBall_subset_closedBall (by norm_num) hp)
    have h2 : χ p = 1 := χ.one_of_mem_closedBall hp
    simp only [if_pos (f.map_source h1), f.left_inv h1, g, h2, one_mul, sub_sub_cancel]

variable [CompactSpace M] [T2Space M] {n n' : M → Fin 3 → ℝ}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn0 : ∀ x, n x ≠ 0) {A A' : M → Fin 3 → ℝ}
  {τ τ' : M → Fin 3 → Fin 3 → ℝ}
  (hA : IsVacuumData F.isFrame (fun x => F.vector (n x) x) F.field A τ)

include hn hn0 hA

/-- At a flat zero the curvature of the vacua is homogeneous of degree `-2`, up to a change of the
spin-c structure. -/
theorem eq_smul_of_isVacuumData (hf : F.IsFlatZero σ ρ f) (hσ : |σ| = 1) (hρ : 0 < ρ)
    (hA' : IsVacuumData F.isFrame (fun x => F.vector (n' x) x) F.field A' τ') {q : ℂ × ℝ}
    (hq : q ∈ f.source) (hq0 : q ≠ 0) (hs : 0 < s) (hs1 : s ≤ 1)
    (hd : ∀ᶠ r in 𝓝 q, n' (f r) = n (f (s • r))) : A' (f q) = s ^ 2 • A (f (s • q)) := by
  have hs1' : |s| ≤ 1 := by rwa [abs_of_pos hs]
  have hsq := hf.field_ne_zero hσ (hf.smul_mem hq hs1') (smul_ne_zero hs.ne' hq0)
  have hn' : IsSmoothFunctionFamily fun _ : ℝ => n := isSmoothFunctionFamily_const hn
  obtain ⟨j, hj, hjs, hjf⟩ := hf.exists_dilation hρ hs hs1
  obtain ⟨_, _, -, h1⟩ := F.exists_isVacuumData hn' fun _ => hn0
  obtain ⟨y, hy⟩ := (h1 0 _ hsq).1
  rw [← hjf q hq] at hy hsq ⊢
  obtain ⟨y', hy', h2⟩ := hy.exists_dilation (u' := fun x => F.vector (n' x) x) (v' := F.field)
    hs hj ((F.isSmoothFunctionFamily_direction_vector hn' fun _ => hn0).contMDiff 0)
    (hjs ▸ f.map_source hq) (by
      filter_upwards [f.image_mem_nhds hq (Filter.inter_mem (f.open_source.mem_nhds hq) hd)]
        with z hz
      obtain ⟨r, hr, rfl⟩ := hz
      rw [Function.comp_apply, hjf r hr.1, direction_vector, direction_vector, hr.2]) (by
      filter_upwards [f.open_target.mem_nhds (f.map_source hq)] with z hz
      obtain ⟨r, hr, rfl⟩ : ∃ r ∈ f.source, f r = z := ⟨f.symm z, f.map_target hz, f.right_inv hz⟩
      rw [hjf r hr, hf.field_smul hr hs1'])
  rwa [hA'.starCurvature_eq (hf.field_ne_zero hσ hq hq0) hy', hA.starCurvature_eq hsq hy] at h2

/-- Near a flat zero the curvature of the vacua is at most of the order of the inverse square of the
length of the field. -/
theorem exists_norm_mul_le (hf : F.IsFlatZero σ ρ f) (hσ : |σ| = 1) (hρ : 0 < ρ) :
    ∃ B, ∀ p ∈ closedBall (0 : ℂ × ℝ) (1 / 4),
      ‖A (f p)‖ * (F.field (f p) ⬝ᵥ F.field (f p)) ≤ B := by
  obtain ⟨D, hD, hDf⟩ := hf.exists_extend_dilation
  obtain ⟨A', τ', hA', h1⟩ := F.exists_isVacuumData (n := fun w x => n (D (w, x))) (hn.comp hD)
    fun w x => hn0 _
  have hsub {r : ℝ} (hr : r ≤ 1 / 2) : closedBall (0 : ℂ × ℝ) r ⊆ f.source :=
    (closedBall_subset_closedBall hr).trans hf.closedBall_subset
  have hS : IsCompact (f '' sphere (0 : ℂ × ℝ) (1 / 4)) :=
    (isCompact_sphere _ _).image_of_continuousOn
      (f.continuousOn.mono (sphere_subset_closedBall.trans (hsub (by norm_num))))
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := 0)
    (b := Real.pi / 2)).prod hS).exists_bound_of_continuousOn
    (f := fun q : ℝ × M => ‖A' q.1 q.2‖ * (F.field q.2 ⬝ᵥ F.field q.2)) (by
      rintro ⟨w, _⟩ ⟨-, q, hq, rfl⟩
      have h2 := (h1 w (f q) (hf.field_ne_zero hσ (hsub (by norm_num) (sphere_subset_closedBall hq))
        (ne_zero_of_mem_sphere (by norm_num) ⟨q, hq⟩))).2
      have h3 : Continuous fun q : ℝ × M => F.field q.2 ⬝ᵥ F.field q.2 :=
        (F.contMDiff.continuous.dotProduct F.contMDiff.continuous).comp continuous_snd
      exact (h2.norm.mul h3.continuousAt).continuousWithinAt)
  refine ⟨|B|, fun p hp => ?_⟩
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [hf.field_zero, zero_dotProduct, mul_zero]
    exact abs_nonneg B
  -- `p` is a multiple of a point of the sphere
  obtain ⟨s, hs0, hs1, q, hq, rfl⟩ :
      ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ∃ q : ℂ × ℝ, ‖q‖ = 1 / 4 ∧ s • q = p := by
    have hp1 : 0 < ‖p‖ := norm_pos_iff.2 hp0
    rw [mem_closedBall_zero_iff] at hp
    refine ⟨4 * ‖p‖, by positivity, by linarith, (4 * ‖p‖)⁻¹ • p, ?_,
      smul_inv_smul₀ (by positivity) p⟩
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity)]
    field_simp
  have hqf : q ∈ f.source := hsub (by norm_num) (mem_closedBall_zero_iff.2 hq.le)
  have hw : Real.sin (Real.arcsin s) = s := Real.sin_arcsin (by linarith) hs1
  have h2 := eq_smul_of_isVacuumData hn hn0 hA hf hσ hρ (hA' (Real.arcsin s)) hqf
    (right_ne_zero_of_smul hp0) hs0 hs1 (by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hq.trans_lt (by norm_num)) :
        q ∈ ball (0 : ℂ × ℝ) (3 / 8))] with r hr
      rw [hDf _ r (ball_subset_closedBall hr), hw])
  have h3 := hB (Real.arcsin s, f q) ⟨⟨Real.arcsin_nonneg.2 hs0.le, Real.arcsin_le_pi_div_two s⟩,
    mem_image_of_mem f (mem_sphere_zero_iff_norm.2 hq)⟩
  refine le_trans (le_of_eq ?_) ((le_abs_self _).trans (h3.trans (le_abs_self B)))
  rw [h2, hf.field_smul hqf (by rwa [abs_of_pos hs0]), smul_dotProduct, dotProduct_smul, norm_smul,
    norm_pow, Real.norm_of_nonneg hs0.le, smul_eq_mul, smul_eq_mul]
  ring

end IsFlatZero

end SeibergWitten.HeegaardPlug.ExactField
