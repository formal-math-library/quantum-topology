/-
The parts of vortices across the orbits as fields on a three-manifold.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.Framed
import Canon.Lemmas.SeibergWitten.VortexLine.OperatorBound
import Canon.Lemmas.SeibergWitten.VortexLine.PairNorm
import Canon.Lemmas.SeibergWitten.VortexLine.ParityOperator
import Canon.Lemmas.SeibergWitten.VortexLine.TubeGradient
import Canon.Lemmas.SeibergWitten.VortexLine.TubeMode

/-!
# The odd parts of vortices along closed orbits

A vortex along a closed orbit is the sum of a field with values in the odd pairs, which depends only
on the coordinate across the orbit, and of a field that is bounded. The first field changes slowly
along the orbit.

## Main definitions

* `SeibergWitten.VortexLine.innerCutoff`: a function that is one near the orbits.
* `SeibergWitten.VortexLine.oddField`: the odd parts of the vortices.

## Main result

* `SeibergWitten.VortexLine.exists_norm_oddField_le`: the size of the odd parts and of their
  derivatives along the orbits.
-/

open Complex Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.PlaneVortex
open scoped ContDiff Manifold Topology

noncomputable section

namespace SeibergWitten.VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {ι : Type*} [Fintype ι] {T : ι → LinearTube e}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {F : ι → ℝ × ℂ → W}
  {κ : ℝ} {q α : ι → ℂ → ℂ} {d : ι → ℕ}

omit [NormedSpace ℝ W] in
/-- A sum of fields on disjoint tubes at a point. -/
theorem sum_extend_eq (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius)
      ((T j).image (T j).radius)) (hF : ∀ i t z, F i (t + (T i).period, z) = F i (t, z)) (y : Y) :
    ∑ i, (T i).extend (F i) y = 0 ∨
      ∃ i p, ‖p.2‖ < (T i).radius ∧ T i p = y ∧ ∑ i, (T i).extend (F i) y = F i p := by
  by_cases h : ∃ i, y ∈ (T i).image (T i).radius
  · obtain ⟨i, p, hp, rfl⟩ := h
    exact .inr ⟨i, p, hp, rfl, sum_extend_apply hd (hF i) hp⟩
  · exact .inl (Finset.sum_eq_zero fun i _ => (T i).extend_eq_zero fun hi => h ⟨i, hi⟩)

/-- The derivatives of a sum of fields on disjoint tubes. -/
theorem norm_frameDeriv_sum_extend_le [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hF : ∀ i t z, F i (t + (T i).period, z) = F i (t, z)) (hs : ∀ i, ContDiff ℝ ∞ (F i))
    (h0 : ∀ i p, 2 * (T i).radius / 3 ≤ ‖p.2‖ → F i p = 0) {k : Fin 3} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i p, ‖p.2‖ < (T i).radius → ‖fderiv ℝ (F i) p ((T i).field k p)‖ ≤ C) (y : Y) :
    ‖frameDeriv e k (fun y => ∑ i, (T i).extend (F i) y) y‖ ≤ C := by
  have hr (i : ι) : 2 * (T i).radius / 3 < (T i).radius := by linarith [(T i).radius_pos]
  have hsm : ContMDiff (𝓡 3) 𝓘(ℝ, W) ∞ fun y => ∑ i, (T i).extend (F i) y :=
    contMDiff_finsetSum fun i _ => (T i).contMDiff_extend he (hs i) (hF i) (hr i) (h0 i)
  by_cases hy : ∃ i, y ∈ (T i).image (T i).radius
  · obtain ⟨i, p, hp, rfl⟩ := hy
    have h1 : (fun p => ∑ j, (T j).extend (F j) (T i p)) =ᶠ[𝓝 p] F i := by
      filter_upwards [LinearTube.eventually_lt hp] with p' hp' using sum_extend_apply hd (hF i) hp'
    rw [LinearTube.frameDeriv_apply (hsm.mdifferentiableAt (by simp)) hp, h1.fderiv_eq]
    exact h i p hp
  · have h1 (i : ι) : (T i).extend (F i) =ᶠ[𝓝 y] 0 := by
      refine (T i).eventuallyEq_zero (hr i) (fun y' hy' => ?_) fun ⟨p, hp, h⟩ => hy ⟨i, p,
        lt_of_le_of_lt hp (hr i), h⟩
      by_cases h2 : y' ∈ (T i).image (T i).radius
      · obtain ⟨p, hp, rfl⟩ := h2
        rw [(T i).extend_apply (hF i) hp]
        exact h0 i p (not_lt.1 fun h => hy' ⟨p, h, rfl⟩)
      · exact (T i).extend_eq_zero h2
    have h2 : (fun y => ∑ i, (T i).extend (F i) y) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [Filter.eventually_all.2 h1] with y' hy'
      exact Finset.sum_eq_zero fun i _ => hy' i
    have h3 : frameDeriv e k (fun y => ∑ i, (T i).extend (F i) y) y = 0 := by
      unfold frameDeriv
      rw [h2.mfderiv_eq, mfderiv_const]
      rfl
    rw [h3, norm_zero]
    exact hC

variable (T) in
/-- A function that is one near the orbits and vanishes outside thinner tubes. -/
def innerCutoff (y : Y) : ℝ :=
  ∑ i, (T i).extend (fun p => (T i).cutoff (3 * p.2)) y

variable (T) in
/-- The vortices along the orbits without their parts along the orbits, cut off in the tubes. -/
def oddField (κ : ℝ) (q α : ι → ℂ → ℂ) (ρ : ℝ) (y : Y) : SpinorPair :=
  ∑ i, (T i).extend ((T i).firstField ρ fun _ z => !₂[q i z, √(2 * κ) * α i z]) y

/-- The cut-off function of the thinner tubes in the coordinates. -/
theorem LinearTube.contDiff_cutoff_three_mul (T : LinearTube e) :
    ContDiff ℝ ∞ fun p : ℝ × ℂ => T.cutoff (3 * p.2) :=
  T.contDiff_cutoff.comp (contDiff_const.mul contDiff_snd)

/-- The cut-off function of the thinner tubes vanishes outside them. -/
theorem LinearTube.cutoff_three_mul_eq_zero (T : LinearTube e) {z : ℂ}
    (hz : 2 * T.radius / 9 ≤ ‖z‖) : T.cutoff (3 * z) = 0 :=
  T.cutoff_eq_zero (by rw [norm_mul, Complex.norm_ofNat]; linarith)

section Cutoff

variable (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
include hd

/-- The cut-off function of the thinner tubes lies between zero and one. -/
theorem innerCutoff_mem (y : Y) : innerCutoff T y ∈ Set.Icc 0 1 := by
  rcases sum_extend_eq (F := fun i p => (T i).cutoff (3 * p.2)) hd (fun _ _ _ => rfl) y with h | h
  · rw [innerCutoff, h]
    exact ⟨le_rfl, zero_le_one⟩
  · obtain ⟨i, p, -, -, h⟩ := h
    rw [innerCutoff, h]
    exact (T i).cutoff_mem_Icc _

/-- The cut-off function of the thinner tubes is one near the orbits. -/
theorem innerCutoff_eq_one {i : ι} {y : Y} (hy : y ∈ (T i).image ((T i).radius / 9)) :
    innerCutoff T y = 1 := by
  obtain ⟨p, hp, rfl⟩ := hy
  have hp' : ‖p.2‖ < (T i).radius / 9 := hp
  have h := sum_extend_apply (F := fun i p => (T i).cutoff (3 * p.2)) hd (i := i) (fun _ _ => rfl)
    (show ‖p.2‖ < (T i).radius by linarith [(T i).radius_pos])
  rw [innerCutoff, h]
  exact (T i).cutoff_eq_one (by rw [norm_mul, Complex.norm_ofNat]; linarith)

omit hd in
/-- The cut-off function of the thinner tubes is smooth. -/
theorem contMDiff_innerCutoff [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (innerCutoff T) :=
  contMDiff_finsetSum fun i _ => (T i).contMDiff_extend he (T i).contDiff_cutoff_three_mul
    (fun _ _ => rfl) (show 2 * (T i).radius / 9 < (T i).radius by linarith [(T i).radius_pos])
    fun _ hp => (T i).cutoff_three_mul_eq_zero hp

/-- The support of the cut-off function lies in thinner tubes. -/
theorem exists_of_mem_tsupport_innerCutoff [T2Space Y] {y : Y} (hy : y ∈ tsupport (innerCutoff T)) :
    ∃ i p, ‖p.2‖ ≤ 2 * (T i).radius / 9 ∧ T i p = y := by
  have hr (i : ι) : 2 * (T i).radius / 9 < (T i).radius := by linarith [(T i).radius_pos]
  have h1 : tsupport (innerCutoff T) ⊆ ⋃ i, T i '' {p | ‖p.2‖ ≤ 2 * (T i).radius / 9} := by
    refine closure_minimal (fun y hy => ?_) (isClosed_iUnion_of_finite fun i =>
      (T i).isClosed_image_le (hr i))
    rcases sum_extend_eq (F := fun i p => (T i).cutoff (3 * p.2)) hd (fun _ _ _ => rfl) y
      with h | ⟨i, p, -, h1, h2⟩
    · exact (hy h).elim
    · refine Set.mem_iUnion.2 ⟨i, p, ?_, h1⟩
      by_contra h3
      exact hy (h2.trans ((T i).cutoff_three_mul_eq_zero (not_le.1 h3).le))
  obtain ⟨i, p, h2, h3⟩ := Set.mem_iUnion.1 (h1 hy)
  exact ⟨i, p, h2, h3⟩

end Cutoff

section Tube

variable (T : LinearTube e) {x : ℂ → EuclideanSpace ℂ (Fin 2)} {ρ : ℝ}

/-- The field of a smooth map in a tube is smooth. -/
theorem LinearTube.contDiff_firstField (hx : ContDiff ℝ ∞ x) :
    ContDiff ℝ ∞ (T.firstField ρ fun _ => x) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => (x (ρ * p.2), (0 : EuclideanSpace ℂ (Fin 2))) :=
    (hx.comp (contDiff_const.mul contDiff_snd)).prodMk contDiff_const
  exact (contDiff_const.mul (T.contDiff_cutoff.comp contDiff_snd)).smul (pairEquiv.contDiff.comp h1)

/-- A field `(x, 0)` in a tube, in lengths `ρ⁻¹`, and its derivative along the orbit. -/
theorem LinearTube.exists_norm_firstField_le (hx : ContDiff ℝ ∞ x)
    (hx' : ∃ B : ℝ, ∀ z, ‖x z‖ ≤ B ∧ ‖fderiv ℝ x z‖ * ‖z‖ ≤ B) : ∃ K : ℝ, 0 ≤ K ∧
      ∀ ρ, 0 ≤ ρ → ∀ p : ℝ × ℂ, ‖p.2‖ < T.radius → ‖T.firstField ρ (fun _ => x) p‖ ≤ K * ρ ∧
        ‖fderiv ℝ (T.firstField ρ fun _ => x) p (T.field 0 p)‖ ≤ K * ρ := by
  obtain ⟨B, hB⟩ := hx'
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0).1
  obtain ⟨N, hN⟩ := T.exists_norm_le
  have hN0 : 0 ≤ N := (abs_nonneg _).trans (hN 0).1
  have hs : HasCompactSupport T.cutoff := .intro (isCompact_closedBall 0 (2 * T.radius / 3))
    fun z hz => T.cutoff_eq_zero (by simpa using (not_le.1 fun h => hz (by simpa using h)).le)
  obtain ⟨C, hC⟩ := (hs.fderiv ℝ).exists_bound_of_continuous
    (T.contDiff_cutoff.continuous_fderiv (by simp))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hr := T.radius_pos
  refine ⟨B + 2 * N * (B + C * T.radius * B), by positivity, fun ρ hρ p hp => ⟨?_, ?_⟩⟩
  · have h1 := (T.cutoff_mem_Icc p.2)
    have h2 := norm_pairValue_le_add (x (ρ * p.2)) 0
    rw [firstField, norm_smul, norm_mul, Real.norm_of_nonneg hρ, Real.norm_of_nonneg h1.1]
    rw [norm_zero, add_zero] at h2
    have h3 := h2.trans (hB _).1
    have h4 : ρ * T.cutoff p.2 ≤ ρ := mul_le_of_le_one_right hρ h1.2
    have h5 := mul_le_mul h4 h3 (norm_nonneg _) hρ
    have h6 : 0 ≤ 2 * N * (B + C * T.radius * B) * ρ := by positivity
    linarith
  · obtain ⟨t, z⟩ := p
    have hz : ‖z‖ < T.radius := hp
    set w := flow (T.rotation t) (T.shear t) z with hw
    have hw' : ‖w‖ ≤ 2 * N * ‖z‖ := norm_flow_le (hN t).1 (hN t).2 le_rfl
    have e1 : HasFDerivAt (fun p : ℝ × ℂ => ρ * T.cutoff p.2)
        (ρ • (fderiv ℝ T.cutoff z).comp (.snd ℝ ℝ ℂ)) (t, z) :=
      (HasFDerivAt.comp (g := T.cutoff) (f := Prod.snd) (t, z)
        (T.contDiff_cutoff.differentiable (by simp) z).hasFDerivAt hasFDerivAt_snd).const_mul ρ
    have e2 : HasFDerivAt (fun p : ℝ × ℂ => (ρ : ℂ) * p.2) (ρ • .snd ℝ ℝ ℂ) (t, z) := by
      have := (hasFDerivAt_snd (𝕜 := ℝ) (p := (t, z))).const_smul ρ
      exact this.congr_of_eventuallyEq (.of_forall fun p => (real_smul (x := ρ) (z := p.2)).symm)
    have e3 := (pairEquiv.hasFDerivAt (x := (x (ρ * z), 0))).comp (t, z)
      (((hx.differentiable (by simp) (ρ * z)).hasFDerivAt.comp (t, z) e2).prodMk
        (hasFDerivAt_const (0 : EuclideanSpace ℂ (Fin 2)) (t, z)))
    have e4 : fderiv ℝ (T.firstField ρ fun _ => x) (t, z) (1, w) =
        (ρ * T.cutoff z) • pairValue (fderiv ℝ x (ρ * z) (ρ • w)) 0 +
          (ρ * fderiv ℝ T.cutoff z w) • pairValue (x (ρ * z)) 0 :=
      congrArg (fun L : ℝ × ℂ →L[ℝ] SpinorPair => L (1, w)) (e1.smul e3).fderiv
    have e5 : fderiv ℝ (T.firstField ρ fun _ => x) (t, z) (T.field 0 (t, z)) = _ := e4
    have h1 := T.cutoff_mem_Icc z
    have h2 : ‖pairValue (fderiv ℝ x (ρ * z) (ρ • w)) 0‖ ≤ 2 * N * B := by
      refine (norm_pairValue_le_add _ _).trans ?_
      rw [norm_zero, add_zero]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hρ]
      have h3 := (hB (ρ * z)).2
      rw [norm_mul, norm_real, Real.norm_of_nonneg hρ] at h3
      calc _ ≤ ‖fderiv ℝ x (ρ * z)‖ * (ρ * (2 * N * ‖z‖)) := by gcongr
        _ = 2 * N * (‖fderiv ℝ x (ρ * z)‖ * (ρ * ‖z‖)) := by ring
        _ ≤ _ := by gcongr
    have h3 : ‖(ρ * fderiv ℝ T.cutoff z w) • pairValue (x (ρ * z)) 0‖ ≤
        2 * N * (C * T.radius * B) * ρ := by
      have h4 := norm_pairValue_le_add (x (ρ * z)) 0
      rw [norm_zero, add_zero] at h4
      rw [norm_smul, norm_mul, Real.norm_of_nonneg hρ]
      calc _ ≤ ρ * (C * (2 * N * T.radius)) * B := by
            gcongr
            · refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
              exact mul_le_mul (hC z) (hw'.trans (by gcongr)) (norm_nonneg _) hC0
            · exact h4.trans (hB _).1
        _ = _ := by ring
    have h4 : ‖(ρ * T.cutoff z) • pairValue (fderiv ℝ x (ρ * z) (ρ • w)) 0‖ ≤ 2 * N * B * ρ := by
      rw [norm_smul, norm_mul, Real.norm_of_nonneg hρ, Real.norm_of_nonneg h1.1]
      have h5 := mul_le_mul (mul_le_of_le_one_right hρ h1.2) h2 (norm_nonneg _) hρ
      linarith
    rw [e5]
    refine (norm_add_le _ _).trans ?_
    have h5 := mul_nonneg hB0 hρ
    linarith

end Tube

/-- The length of a pair of complex numbers. -/
theorem norm_vec_le (a b : ℂ) : ‖(!₂[a, b] : EuclideanSpace ℂ (Fin 2))‖ ≤ ‖a‖ + ‖b‖ := by
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [norm_nonneg a, norm_nonneg b]

/-- The vortices along the orbits, without their parts along the orbits. -/
theorem exists_norm_oddField_le [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (h : ∀ i, IsFramed κ (d i) (q i) (α i)) : ∃ K : ℝ, 0 ≤ K ∧ ∀ ρ, 0 ≤ ρ →
      ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ (oddField T κ q α ρ) ∧ ∀ y,
        parity (oddField T κ q α ρ y) = -oddField T κ q α ρ y ∧ ‖oddField T κ q α ρ y‖ ≤ K * ρ ∧
          ‖frameDeriv e 0 (oddField T κ q α ρ) y‖ ≤ K * ρ := by
  have hx (i : ι) :
      ContDiff ℝ ∞ fun z => (!₂[q i z, √(2 * κ) * α i z] : EuclideanSpace ℂ (Fin 2)) :=
    contDiff_pair (h i).isVortex.contDiff_connection
      (contDiff_const.mul (h i).isVortex.contDiff_section)
  have hB (i : ι) :
      ∃ B : ℝ, ∀ z, ‖(!₂[q i z, √(2 * κ) * α i z] : EuclideanSpace ℂ (Fin 2))‖ ≤ B ∧
        ‖fderiv ℝ (fun z => (!₂[q i z, √(2 * κ) * α i z] : EuclideanSpace ℂ (Fin 2))) z‖ * ‖z‖ ≤
          B := by
    obtain ⟨B₀, h0⟩ := (h i).exists_connection_le 0
    obtain ⟨B₁, h1⟩ := (h i).exists_connection_le 1
    obtain ⟨B₂, h2⟩ := (h i).exists_section_le 0
    obtain ⟨B₃, h3⟩ := (h i).exists_section_le 1
    have hq := (h i).isVortex.contDiff_connection.differentiable (by simp)
    have hα := (h i).isVortex.contDiff_section.differentiable (by simp)
    refine ⟨max (B₀ + √(2 * κ) * B₂) (B₁ + √(2 * κ) * B₃), fun z => ⟨?_, ?_⟩⟩
    · have h4 := (h0 z).1
      have h5 := (h2 z).1
      rw [norm_iteratedFDeriv_zero] at h4 h5
      refine (norm_vec_le _ _).trans ((add_le_add h4 ?_).trans (le_max_left _ _))
      rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left h5 (Real.sqrt_nonneg _)
    · have h4 := h1 z
      have h5 := (h3 z).2
      rw [norm_iteratedFDeriv_one] at h4 h5
      rw [pow_one] at h5
      have h6 : ‖fderiv ℝ (q i) z‖ * ‖z‖ ≤ B₁ := by
        rcases le_total ‖z‖ 1 with hz | hz
        · exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans h4.1
        · refine le_trans ?_ h4.2
          exact mul_le_mul_of_nonneg_left (le_self_pow₀ hz (by norm_num)) (norm_nonneg _)
      have h7 : ‖fderiv ℝ (fun z => (!₂[q i z, √(2 * κ) * α i z] : EuclideanSpace ℂ (Fin 2))) z‖ ≤
          ‖fderiv ℝ (q i) z‖ + √(2 * κ) * ‖fderiv ℝ (α i) z‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
        rw [(fderiv_vec (hq z) ((hα z).const_mul _)).2 v, add_mul]
        refine (norm_vec_le _ _).trans (add_le_add (ContinuousLinearMap.le_opNorm _ _) ?_)
        have h8 := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (fderiv_const_mul (hα z) (√(2 * κ) : ℂ))
        rw [show fderiv ℝ (fun z => (√(2 * κ) : ℂ) * α i z) z v = _ from h8]
        show ‖(√(2 * κ) : ℂ) * fderiv ℝ (α i) z v‖ ≤ _
        rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
        exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (Real.sqrt_nonneg _)
      refine (mul_le_mul_of_nonneg_right h7 (norm_nonneg z)).trans (le_trans ?_ (le_max_right _ _))
      have h8 := mul_le_mul_of_nonneg_left h5 (Real.sqrt_nonneg (2 * κ))
      linarith
  choose K hK0 hK using fun i => (T i).exists_norm_firstField_le (hx i) (hB i)
  have hle (i : ι) : K i ≤ ∑ i, K i := Finset.single_le_sum (fun i _ => hK0 i) (Finset.mem_univ i)
  have hr (i : ι) : 2 * (T i).radius / 3 < (T i).radius := by linarith [(T i).radius_pos]
  refine ⟨∑ i, K i, Finset.sum_nonneg fun i _ => hK0 i, fun ρ hρ => ⟨contMDiff_finsetSum fun i _ =>
    (T i).contMDiff_extend he ((T i).contDiff_firstField (hx i)) (fun _ _ => rfl) (hr i)
      fun p hp => (T i).firstField_eq_zero hp, fun y => ⟨?_, ?_, ?_⟩⟩⟩
  · rcases sum_extend_eq (F := fun i => (T i).firstField ρ fun _ z => !₂[q i z, √(2 * κ) * α i z])
      hd (fun _ _ _ => rfl) y with h1 | ⟨i, p, -, -, h1⟩
    · rw [oddField, h1, map_zero, neg_zero]
    · rw [oddField, h1, LinearTube.firstField, map_smul, parity_pairValue, ← smul_neg]
      congr 1
      have h2 := map_neg pairEquiv ((!₂[q i (ρ * p.2), √(2 * κ) * α i (ρ * p.2)] :
        EuclideanSpace ℂ (Fin 2)), (0 : EuclideanSpace ℂ (Fin 2)))
      refine Eq.trans ?_ h2
      rw [Prod.neg_mk, neg_zero]
      rfl
  · rcases sum_extend_eq (F := fun i => (T i).firstField ρ fun _ z => !₂[q i z, √(2 * κ) * α i z])
      hd (fun _ _ _ => rfl) y with h1 | ⟨i, p, h2, -, h1⟩
    · rw [oddField, h1, norm_zero]
      have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hK0 i
      positivity
    · rw [oddField, h1]
      exact ((hK i ρ hρ p h2).1).trans (mul_le_mul_of_nonneg_right (hle i) hρ)
  · exact norm_frameDeriv_sum_extend_le he hd (fun _ _ _ => rfl)
      (fun i => (T i).contDiff_firstField (hx i)) (fun i p hp => (T i).firstField_eq_zero hp)
      (mul_nonneg (Finset.sum_nonneg fun i _ => hK0 i) hρ)
      (fun i p hp => ((hK i ρ hρ p hp).2).trans (mul_le_mul_of_nonneg_right (hle i) hρ)) y

end SeibergWitten.VortexLine
