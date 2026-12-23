/-
Test fields near the ray of vortices of a zero of the perturbation.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatRegion
import Canon.Lemmas.SeibergWitten.VortexSurface.PathIntegral
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowField
import Canon.Lemmas.SeibergWitten.ZeroLine.Static

/-!
# Test fields near the ray of vortices

On a piece of size `l` near the ray of vortices a small variation solves the linearised
Seiberg-Witten equations up to their quadratic part. Its values and derivatives are small against
the variation.

## Main definition

* `SeibergWitten.ZeroLine.IsRayField`: a test field with another small part of the equations.

## Main results

* `SeibergWitten.VortexSurface.IsFlatRegion.norm_fderiv_le`: derivatives along the time and a line.
* `SeibergWitten.VortexSurface.norm_fderiv_smul_pathQuadratic_le`: those of the quadratic part.
* `SeibergWitten.VortexSurface.IsFlatRegion.isRayField_smul`: small variations that are cut off.
* `SeibergWitten.ZeroLine.isRayField_zero`: test fields for the linear equations.
-/

open Complex Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

set_option maxSynthPendingDepth 3

noncomputable section

namespace SeibergWitten

namespace VortexSurface

/-- The derivative of the product of a function with the quadratic part of the equations. -/
theorem norm_fderiv_smul_pathQuadratic_le {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) {F : ℂ → ℝ}
    {G : ℂ → SpinorPair} {b : ℂ} (hF : DifferentiableAt ℝ F b) (hG : DifferentiableAt ℝ G b) :
    ‖fderiv ℝ (fun b => F b • pathQuadratic n (G b) (G b)) b‖ ≤
      4 * ‖G b‖ * (‖fderiv ℝ (fun b => F b • G b) b‖ + ‖fderiv ℝ F b‖ * ‖G b‖) := by
  have h1 : HasFDerivAt (fun b => F b • G b) _ b := hF.hasFDerivAt.smul hG.hasFDerivAt
  have h2 : HasFDerivAt (fun b => F b • quadraticBilin n (G b) (G b)) _ b :=
    hF.hasFDerivAt.smul ((quadraticBilin n).hasFDerivAt_of_bilinear hG.hasFDerivAt hG.hasFDerivAt)
  have h3 (V W : SpinorPair) : quadraticBilin n V W = quadraticBilin n W V := by
    rw [quadraticBilin_apply, quadraticBilin_apply, pathQuadratic, pathQuadratic, add_comm,
      add_comm (V.fst * W.snd)]
  have h4 : fderiv ℝ (fun b => F b • pathQuadratic n (G b) (G b)) b = _ := h2.fderiv
  rw [h4]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have h5 : (F b • ((quadraticBilin n).precompR ℂ (G b) (fderiv ℝ G b) +
      (quadraticBilin n).precompL ℂ (fderiv ℝ G b) (G b)) +
      (fderiv ℝ F b).smulRight (quadraticBilin n (G b) (G b))) v =
        (2 : ℝ) • quadraticBilin n (G b) (fderiv ℝ (fun b => F b • G b) b v) -
          fderiv ℝ F b v • quadraticBilin n (G b) (G b) := by
    rw [h1.fderiv]
    change F b • (quadraticBilin n (G b) (fderiv ℝ G b v) +
      quadraticBilin n (fderiv ℝ G b v) (G b)) + fderiv ℝ F b v • quadraticBilin n (G b) (G b) =
        (2 : ℝ) • quadraticBilin n (G b) (F b • fderiv ℝ G b v + fderiv ℝ F b v • G b) -
          fderiv ℝ F b v • quadraticBilin n (G b) (G b)
    rw [h3 (fderiv ℝ G b v), map_add, map_smul, map_smul]
    module
  rw [h5]
  have h6 := norm_pathQuadratic_le_mul hn (G b) (fderiv ℝ (fun b => F b • G b) b v)
  have h7 := norm_pathQuadratic_le_mul hn (G b) (G b)
  have h8 := mul_le_mul_of_nonneg_left ((fderiv ℝ (fun b => F b • G b) b).le_opNorm v)
    (norm_nonneg (G b))
  have h9 := mul_le_mul ((fderiv ℝ F b).le_opNorm v) h7 (norm_nonneg _) (by positivity)
  rw [← quadraticBilin_apply] at h6 h9
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_two]
  have h10 : 0 ≤ ‖fderiv ℝ F b‖ * ‖v‖ * (‖G b‖ * ‖G b‖) := by positivity
  linarith

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- The derivative along the plane with the time and the line of a flat region. -/
theorem IsFlatRegion.norm_fderiv_le {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {v m : Fin 3 → ℝ} {D : Set (ℝ × ℂ)} {f : ℝ × ℂ → Y} (hf : IsFlatRegion e v m D f) {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {F : ℝ → Y → W} {b z : ℂ} (hb : (b.im, z) ∈ D)
    (hF : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) (fun q : ℝ × Y => F q.1 q.2)
      (b.re, f (b.im, z))) :
    DifferentiableAt ℝ (fun b : ℂ => F b.re (f (b.im, z))) b ∧
      ‖fderiv ℝ (fun b : ℂ => F b.re (f (b.im, z))) b‖ ≤
        ∑ i, ‖VortexSurface.pathDeriv e F b.re (f (b.im, z)) (unit i)‖ := by
  have h1 : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℂ => F q.1 (f q.2)) (b.re, b.im, z) := by
    have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3))
        (fun q : ℝ × ℝ × ℂ => (q.1, f q.2)) (b.re, b.im, z) :=
      differentiableAt_fst.mdifferentiableAt.prodMk
        (((hf.contMDiffAt hb).mdifferentiableAt (by simp)).comp (b.re, b.im, z)
          differentiableAt_snd.mdifferentiableAt)
    exact (hF.comp (b.re, b.im, z) h2).differentiableAt
  obtain ⟨L, hL⟩ : ∃ L, L = fderiv ℝ (fun q : ℝ × ℝ × ℂ => F q.1 (f q.2)) (b.re, b.im, z) :=
    ⟨_, rfl⟩
  have hL1 := h1.hasFDerivAt
  rw [← hL] at hL1
  have h2 (k : Fin 3) : frameDeriv e k (F b.re) (f (b.im, z)) =
      v k • L (0, 1, 0) + m k • L (0, 0, 1) + (v ⨯₃ m) k • L (0, 0, I) := by
    have h3 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, W) (F b.re) (f (b.im, z)) :=
      hF.comp (f (b.im, z)) (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
    have h4 : HasFDerivAt (fun p => F b.re (f p)) _ (b.im, z) := hL1.comp (b.im, z)
      (f := fun p => (b.re, p)) (hasFDerivAt_prodMk_right b.re (b.im, z))
    rw [hf.frameDeriv_apply hb h3, h4.fderiv, ← map_smul, ← map_smul, ← map_smul, ← map_add,
      ← map_add]
    refine congrArg L (Prod.ext ?_ (Prod.ext ?_ (Complex.ext ?_ ?_))) <;> simp
  have h3 : deriv (fun t => F t (f (b.im, z))) b.re = L (1, 0, 0) :=
    (hL1.comp_hasDerivAt b.re (f := fun t => (t, b.im, z))
      ((hasDerivAt_id b.re).prodMk (hasDerivAt_const b.re (b.im, z)))).deriv
  have h4 : HasFDerivAt (fun b : ℂ => F b.re (f (b.im, z))) _ b :=
    hL1.comp b (f := fun b : ℂ => (b.re, b.im, z))
      (reCLM.hasFDerivAt.prodMk (imCLM.hasFDerivAt.prodMk (hasFDerivAt_const z b)))
  have h5 : L (0, 1, 0) = ∑ k, v k • frameDeriv e k (F b.re) (f (b.im, z)) := by
    have h6 := hf.dotProduct_line
    have h7 := hf.dotProduct_eq_zero
    have h8 : v ⬝ᵥ (v ⨯₃ m) = 0 := dot_self_cross v m
    rw [dotProduct, Fin.sum_univ_three] at h6 h7 h8
    simp only [h2, smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul,
      Fin.sum_univ_three, h6, h7, h8, one_smul, zero_smul, add_zero]
  have h6 (k : Fin 3) : |v k| ≤ 1 := by
    refine abs_le_one_iff_mul_self_le_one.2 ?_
    exact (Finset.single_le_sum (f := fun i => v i * v i) (fun i _ => mul_self_nonneg (v i))
      (Finset.mem_univ k)).trans_eq hf.dotProduct_line
  refine ⟨h4.differentiableAt, ?_⟩
  rw [h4.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun β => ?_
  have h7 : L (β.re, β.im, 0) = β.re • L (1, 0, 0) + β.im • L (0, 1, 0) := by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  have h8 : VortexSurface.pathDeriv e F b.re (f (b.im, z)) (unit 0) = L (1, 0, 0) := by
    rw [← h3]
    simp [VortexSurface.pathDeriv, unit]
  have h9 (k : Fin 3) : VortexSurface.pathDeriv e F b.re (f (b.im, z)) (unit k.succ) =
      frameDeriv e k (F b.re) (f (b.im, z)) := by
    fin_cases k <;> simp [VortexSurface.pathDeriv, unit]
  change ‖L (β.re, β.im, 0)‖ ≤ _
  rw [h7, h5, Fin.sum_univ_succ fun i => ‖VortexSurface.pathDeriv e F b.re (f (b.im, z)) (unit i)‖,
    h8, add_mul]
  simp only [h9]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (abs_re_le_norm β) (norm_nonneg _)
  · rw [norm_smul, mul_comm]
    refine mul_le_mul ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_))
      (abs_im_le_norm β) (norm_nonneg _) (by positivity)
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (h6 k)

end VortexSurface

namespace ZeroLine

private theorem slowHalf_zero (s : ℝ) (v m n : Fin 3 → ℝ) : slowHalf s v m n 0 = 0 := by
  unfold slowHalf
  split_ifs
  · exact (isLinearMap_slowPart _ _ _).map_zero
  · exact (isLinearMap_slowValue _ _ _).map_zero

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {v m n : Fin 3 → ℝ}
  {D : Set (ℝ × ℂ)} {f : ℝ × ℂ → Y} {μ : ℂ} {c : ℝ → ℝ} {ε K s l : ℝ}

/-- Near the ray of vortices the test field `W` lives on the length `l`. The values `Q` are small,
in particular their slow part, and the test fields `P` bound their derivatives. -/
structure IsRayField (v n : Fin 3 → ℝ) (D : Set (ℝ × ℂ)) (f : ℝ × ℂ → Y) (μ : ℂ) (c : ℝ → ℝ)
    (ε K s l : ℝ) (W Q : ℝ → Y → SpinorPair) (P : Fin 4 → ℝ → Y → SpinorPair) : Prop where
  isTestField : IsTestField {q | q.2 ∈ f '' D} W
  isTestField_value : IsTestField {q | q.2 ∈ f '' D} Q
  isTestField_error (i : Fin 4) : IsTestField {q | q.2 ∈ f '' D} (P i)
  norm_le (t : ℝ) (p : ℝ × ℂ) (hp : p ∈ D) (h : W t (f p) ≠ 0) : ‖p.2‖ ≤ K * l ∧
    |c p.1| ≤ K * (‖μ‖ * l) ∧ ‖μ‖ * l ≤ K * (c p.1 + ‖μ‖ ^ (2 / 3 : ℝ))
  norm_value_le (t : ℝ) (p : ℝ × ℂ) (hp : p ∈ D) :
    ‖slowHalf (-s) v (-v) n (Q t (f p))‖ ≤ ε * √(fieldSize (c p.1) μ p.2) *
        ‖W t (f p) - slowHalf s v (-v) n (W t (f p))‖ ∧
      ‖Q t (f p)‖ ≤ ε * √(fieldSize (c p.1) μ p.2) * ‖W t (f p)‖
  norm_fderiv_le (b z : ℂ) (hb : (b.im, z) ∈ D) :
    ‖fderiv ℝ (fun b : ℂ => Q (s * b.re) (f (b.im, z))) b‖ ≤ ε * √(fieldSize (c b.im) μ z) *
      (‖fderiv ℝ (fun b : ℂ => W (s * b.re) (f (b.im, z))) b‖ +
        ∑ i, ‖P i (s * b.re) (f (b.im, z))‖)

/-- Test fields without another part of the equations. -/
theorem isRayField_zero {W : ℝ → Y → SpinorPair} (hW : IsTestField {q | q.2 ∈ f '' D} W)
    (hε : 0 ≤ ε) (h : ∀ t, ∀ p ∈ D, W t (f p) ≠ 0 → ‖p.2‖ ≤ K * l ∧ |c p.1| ≤ K * (‖μ‖ * l) ∧
      ‖μ‖ * l ≤ K * (c p.1 + ‖μ‖ ^ (2 / 3 : ℝ))) :
    IsRayField v n D f μ c ε K s l W (fun _ _ => 0) fun _ _ _ => 0 := by
  have h0 : IsTestField {q : ℝ × Y | q.2 ∈ f '' D} fun _ _ => (0 : SpinorPair) :=
    ⟨contMDiff_const, HasCompactSupport.zero, by
      rw [show (fun _ : ℝ × Y => (0 : SpinorPair)) = 0 from rfl, tsupport_zero]
      exact empty_subset _⟩
  refine ⟨hW, h0, fun _ => h0, h, fun t p _ => ⟨?_, ?_⟩, fun b z _ => ?_⟩
  · rw [slowHalf_zero, norm_zero]
    positivity
  · rw [norm_zero]
    positivity
  · rw [fderiv_fun_const, Pi.zero_apply, norm_zero]
    positivity

/-- The product of a small variation with a test function. -/
theorem _root_.SeibergWitten.VortexSurface.IsFlatRegion.isRayField_smul [T2Space Y]
    [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} (hf : IsFlatRegion e v m D f)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hnD : ∀ p ∈ D, direction he u (f p) = n) (hn1 : n ⬝ᵥ n = 1) {F : ℝ → Y → ℝ}
    {V : ℝ → Y → SpinorPair} (hF : IsTestField {q | q.2 ∈ f '' D} F)
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V p.1 p.2)
    (hε : 0 ≤ ε) (h : ∀ t, ∀ p ∈ D, (t, f p) ∈ tsupport (fun p : ℝ × Y => F p.1 p.2) →
      (‖p.2‖ ≤ K * l ∧ |c p.1| ≤ K * (‖μ‖ * l) ∧ ‖μ‖ * l ≤ K * (c p.1 + ‖μ‖ ^ (2 / 3 : ℝ))) ∧
        4 * ‖V t (f p)‖ ≤ ε * √(fieldSize (c p.1) μ p.2)) :
    IsRayField v n D f μ c ε K 1 l (fun t y => F t y • V t y)
      (fun t y => F t y • pathQuadratic (direction he u y) (V t y) (V t y))
      fun i t y => VortexSurface.pathDeriv e F t y (unit i) • V t y := by
  have hF0 (t : ℝ) (y : Y) (h : (t, y) ∉ tsupport fun p : ℝ × Y => F p.1 p.2) : F t y = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Y => F p.1 p.2) h
  refine ⟨hF.bilin (ContinuousLinearMap.lsmul ℝ ℝ) hV, hF.bilin (ContinuousLinearMap.lsmul ℝ ℝ)
    ((((contMDiff_quadraticBilin hn).comp contMDiff_snd).clm_apply hV).clm_apply hV),
    fun i => (hF.pathDeriv he (unit i)).bilin (ContinuousLinearMap.lsmul ℝ ℝ) hV,
    fun t p hp h1 => (h t p hp (by_contra fun h2 => h1 (by rw [hF0 t _ h2, zero_smul]))).1,
    fun t p hp => ?_, fun b z hb => ?_⟩
  · by_cases h1 : (t, f p) ∈ tsupport fun p : ℝ × Y => F p.1 p.2
    · obtain ⟨-, h2⟩ := h t p hp h1
      have hv := hf.dotProduct_line
      have h3 := norm_smul_slowValue_pathQuadratic_le hv (m := -v) (by simp [hv]) hn1 (V t (f p))
        (V t (f p)) (c := 1) ⟨zero_le_one, le_rfl⟩
      have h4 := norm_pathQuadratic_le_mul hn1 (V t (f p)) (V t (f p))
      have h5 : 2 * ‖V t (f p)‖ ≤ 4 * ‖V t (f p)‖ := by linarith [norm_nonneg (V t (f p))]
      rw [one_smul, one_smul] at h3
      rw [hnD p hp, slowHalf, slowHalf, if_neg (by norm_num), if_pos one_pos,
        (isLinearMap_slowValue _ _ _).map_smul, (isLinearMap_slowPart _ _ _).map_smul, ← smul_sub]
      simp only [norm_smul]
      have h6 := mul_le_mul_of_nonneg_left h3 (norm_nonneg (F t (f p)))
      have h7 := mul_le_mul_of_nonneg_left h4 (norm_nonneg (F t (f p)))
      have h8 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ ‖F t (f p)‖ *
        ‖V t (f p) - slowPart v (-v) n (V t (f p))‖)
      have h9 := mul_le_mul_of_nonneg_right (h5.trans h2)
        (by positivity : 0 ≤ ‖F t (f p)‖ * ‖V t (f p)‖)
      exact ⟨by linarith, by linarith⟩
    · simp [hF0 t _ h1, slowHalf_zero]
  · simp only [one_mul]
    by_cases h1 : (b.re, f (b.im, z)) ∈ tsupport fun p : ℝ × Y => F p.1 p.2
    · obtain ⟨-, h2⟩ := h b.re _ hb h1
      obtain ⟨h3, h4⟩ := hf.norm_fderiv_le hb (hF.1.mdifferentiableAt (x := (b.re, f (b.im, z)))
        (by simp))
      obtain ⟨h5, -⟩ := hf.norm_fderiv_le hb (hV.mdifferentiableAt (x := (b.re, f (b.im, z)))
        (by simp))
      have h6 := norm_fderiv_smul_pathQuadratic_le hn1 h3 h5
      have h7 : (fun b : ℂ => F b.re (f (b.im, z)) • pathQuadratic (direction he u (f (b.im, z)))
          (V b.re (f (b.im, z))) (V b.re (f (b.im, z)))) =ᶠ[nhds b] fun b : ℂ =>
            F b.re (f (b.im, z)) •
              pathQuadratic n (V b.re (f (b.im, z))) (V b.re (f (b.im, z))) := by
        filter_upwards [(hf.isOpen.preimage (continuous_im.prodMk continuous_const)).mem_nhds hb]
          with b' hb'
        rw [hnD _ hb']
      rw [h7.fderiv_eq]
      refine h6.trans (mul_le_mul h2 (add_le_add le_rfl ?_) (by positivity) (by positivity))
      simp only [norm_smul, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
    · have h2 : ContinuousAt (fun b : ℂ => (b.re, f (b.im, z))) b :=
        continuous_re.continuousAt.prodMk (ContinuousAt.comp (g := f) (f := fun b : ℂ => (b.im, z))
          (hf.contMDiffAt hb).continuousAt (continuous_im.prodMk continuous_const).continuousAt)
      have h3 : (fun b : ℂ => F b.re (f (b.im, z)) • pathQuadratic (direction he u (f (b.im, z)))
          (V b.re (f (b.im, z))) (V b.re (f (b.im, z)))) =ᶠ[nhds b] fun _ => 0 := by
        filter_upwards [h2.eventually ((isClosed_tsupport _).isOpen_compl.mem_nhds h1)] with b' hb'
        rw [hF0 _ _ hb', zero_smul]
      rw [h3.fderiv_eq, fderiv_fun_const, Pi.zero_apply, norm_zero]
      positivity

end ZeroLine

end SeibergWitten
