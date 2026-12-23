/-
The flux of the vacua of an exact field out of its zeros.
-/
import Canon.Lemmas.Manifold.CoordinateMapIntegral
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Current
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ZeroDilation
import Canon.Lemmas.SeibergWitten.LargeField.FlatVacuum
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatRegion

/-!
# The flux of the vacua

Off its zeros an exact field has vacua, and their curvature is a field without divergence. Near a
zero where the metric is flat it is, up to the sign and an exact part, the area of the unit sphere
pulled back by the direction of the field. So each simple zero is a source or a sink of strength
`4 π`.

## Main result

* `SeibergWitten.HeegaardPlug.ExactField.integral_gradient_dotProduct`: the flux.
-/

open Filter Manifold MeasureTheory Metric Set Topology
open SeibergWitten.LargeField (IsVacuumAt IsVacuumData)
open SeibergWitten.VortexSurface (IsFlatRegion)
open scoped ContDiff Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug.ExactField

/-- The integral over space of a radial derivative. -/
private theorem integral_deriv_dotProduct_div {θ : ℝ → ℝ} (hθ : ContDiff ℝ 1 θ) {R : ℝ}
    (hR : ∀ s, R ≤ s → θ s = 0) :
    ∫ x : Fin 3 → ℝ, deriv θ (x ⬝ᵥ x) / √(x ⬝ᵥ x) = -(2 * π * θ 0) := by
  set g : ℝ → ℝ := fun r => deriv θ (r ^ 2) / r with hg
  have h1 (x : Fin 3 → ℝ) : deriv θ (x ⬝ᵥ x) / √(x ⬝ᵥ x) = g ‖WithLp.toLp 2 x‖ := by
    have h3 : ‖WithLp.toLp 2 x‖ = √(x ⬝ᵥ x) := by
      simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs, dotProduct, ← sq]
    have h4 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    rw [h3, hg]
    simp only [Real.sq_sqrt h4]
  simp only [h1]
  rw [(PiLp.volume_preserving_toLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding fun q => g ‖q‖]
  have h3 : ContDiff ℝ 1 fun r : ℝ => θ (r ^ 2) := hθ.comp (contDiff_id.pow 2)
  have h4 : HasCompactSupport fun r : ℝ => θ (r ^ 2) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -√(max R 0)) (b := √(max R 0)))
      fun r hr => hR _ ?_
    by_contra h5
    exact hr (abs_le.1 (Real.abs_le_sqrt (le_max_of_le_left (not_le.1 h5).le)))
  have h5 := h4.integral_Ioi_deriv_eq h3 0
  have h6 : ∫ y in Ioi (0 : ℝ), y ^ (3 - 1) • g y = -θ 0 / 2 := by
    rw [zero_pow two_ne_zero] at h5
    rw [← h5, ← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have h7 : HasDerivAt (fun r : ℝ => θ (r ^ 2)) (deriv θ (r ^ 2) * (2 * r)) r := by
      have h8 := (hθ.differentiable one_ne_zero (r ^ 2)).hasDerivAt.comp r (hasDerivAt_pow 2 r)
      simpa [Function.comp_def] using h8
    have h8 : r ≠ 0 := ne_of_gt hr
    simp only [h7.deriv, hg, smul_eq_mul]
    field_simp
  have h7 : volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) = π * 4 / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.toReal_ofReal (by positivity)]
  rw [integral_fun_norm_addHaar, finrank_euclideanSpace_fin, h6, h7, nsmul_eq_mul, smul_eq_mul,
    Nat.cast_ofNat]
  ring

/-- A cut-off function and an inverse of the square root away from zero. -/
private theorem exists_cutoff {R : ℝ} (hR : 0 < R) : ∃ θ κ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧
    ContDiff ℝ ∞ κ ∧ (∀ s ≤ R / 4, θ s = 1) ∧ (∀ s, R / 2 ≤ s → θ s = 0) ∧
      ∀ s, R / 8 ≤ s → κ s = (√s)⁻¹ := by
  have h1 (a b : ℝ) : ContDiff ℝ ∞ fun s => Real.smoothTransition (a + b / R * s) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  have h2 {a b s : ℝ} (h : a * R + b * s ≤ 0) : Real.smoothTransition (a + b / R * s) = 0 := by
    refine Real.smoothTransition.zero_of_nonpos ?_
    have h3 : a + b / R * s = (a * R + b * s) / R := by field_simp
    rw [h3]
    exact div_nonpos_of_nonpos_of_nonneg h hR.le
  have h3 {a b s : ℝ} (h : R ≤ a * R + b * s) : Real.smoothTransition (a + b / R * s) = 1 := by
    refine Real.smoothTransition.one_of_one_le ?_
    have h3 : a + b / R * s = (a * R + b * s) / R := by field_simp
    rwa [h3, one_le_div hR]
  set χ : ℝ → ℝ := fun s => Real.smoothTransition (-1 + 16 / R * s)
  have h4 (s : ℝ) : 0 < χ s * s + (1 - χ s) := by
    rcases le_or_gt s 0 with h | h
    · have h5 : χ s = 0 := h2 (by linarith)
      rw [h5]
      norm_num
    · have h5 : 0 ≤ χ s := Real.smoothTransition.nonneg _
      have h6 : χ s ≤ 1 := Real.smoothTransition.le_one _
      rcases h5.eq_or_lt with h7 | h7
      · rw [← h7]
        norm_num
      · nlinarith
  refine ⟨_, fun s => (√(χ s * s + (1 - χ s)))⁻¹, h1 2 (-4), ?_, fun s h => h3 (by linarith),
    fun s h => h2 (by linarith), fun s h => ?_⟩
  · exact ((((h1 _ _).mul contDiff_id).add (contDiff_const.sub (h1 _ _))).sqrt
      fun s => (h4 s).ne').inv fun s => (Real.sqrt_pos.2 (h4 s)).ne'
  · have h5 : χ s = 1 := h3 (by linarith)
    simp only [h5, one_mul, sub_self, add_zero]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {G : ExactField o}

/-- The derivative of a function of the length of the field. -/
private theorem frameDeriv_comp_dotProduct {θ : ℝ → ℝ} (hθ : Differentiable ℝ θ) (k : Fin 3)
    (x : M) : frameDeriv G.frame k (fun x => θ (G.field x ⬝ᵥ G.field x)) x =
      deriv θ (G.field x ⬝ᵥ G.field x) *
        (2 * (G.field x ⬝ᵥ frameDeriv G.frame k G.field x)) := by
  set P : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ := fun i => ContinuousLinearMap.proj i
  have h1 : HasFDerivAt (fun w : Fin 3 → ℝ => w ⬝ᵥ w) _ (G.field x) :=
    HasFDerivAt.fun_sum fun i _ => (P i).hasFDerivAt.mul (P i).hasFDerivAt
  have h2 := HasDerivAt.comp_hasFDerivAt (f := fun w : Fin 3 → ℝ => w ⬝ᵥ w) (G.field x)
    (hθ (G.field x ⬝ᵥ G.field x)).hasDerivAt h1
  have h3 := ((hasMFDerivAt_iff_hasFDerivAt.2 h2).comp x
    (G.contMDiff.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt).mfderiv
  refine (congrArg (fun L : TangentSpace (𝓡 3) x →L[ℝ] ℝ => L (G.frame k x)) h3).trans ?_
  change (deriv θ (G.field x ⬝ᵥ G.field x) • ∑ i, (P i (G.field x) • P i + G.field x i • P i))
    (frameDeriv G.frame k G.field x) = _
  simp [P, dotProduct, Fin.sum_univ_three]
  ring

section Chart

variable {f : OpenPartialHomeomorph (ℂ × ℝ) M} {ρ : ℝ}
  (hf : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f) (hρ : 0 < ρ)
  (hfp : ∀ p ∈ f.source, ∀ v, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p v =
    G.vector ![ρ * v.1.re, ρ * v.1.im, ρ * v.2] (f p))
include hf hρ hfp

/-- The coordinates are flat. -/
private theorem isFlatRegion : IsFlatRegion G.frame ![0, 0, 1] ![1, 0, 0]
    ((fun p : ℝ × ℂ => (ρ⁻¹ • p.2, ρ⁻¹ • p.1)) ⁻¹' f.source)
    (fun p => f (ρ⁻¹ • p.2, ρ⁻¹ • p.1)) := by
  set L : ℝ × ℂ →L[ℝ] ℂ × ℝ := (ρ⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℂ).prod
    (ρ⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℂ)
  have hL (p : ℝ × ℂ) : (ρ⁻¹ • p.2, ρ⁻¹ • p.1) = L p := rfl
  simp only [hL]
  refine ⟨f.open_source.preimage L.continuous, ?_, by simp, by simp, by simp, fun p hp q => ?_⟩
  · exact hf.contMDiffOn.comp L.contDiff.contMDiff.contMDiffOn fun p hp => hp
  · have h1 := mfderiv_comp p (hf.mdifferentiable.mdifferentiableAt hp)
      L.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, L.fderiv] at h1
    refine (congrArg (fun A : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => A q) h1).trans ?_
    refine (hfp _ hp (L q)).trans ?_
    rw [vector]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    fin_cases k <;> simp [L, hρ.ne', crossProduct]

variable {x : M} (hx : x ∈ f.target)
include hx

/-- The structure functions vanish. -/
private theorem structureFunction_eq_zero (i j k : Fin 3) :
    structureFunction G.isFrame i j k x = 0 := by
  obtain ⟨p, hp, rfl⟩ : ∃ p ∈ f.source, f p = x := ⟨_, f.map_target hx, f.right_inv hx⟩
  have h1 : (ρ⁻¹ • ρ • p.1, ρ⁻¹ • ρ • p.2) = p := by simp only [inv_smul_smul₀ hρ.ne']
  have h2 : (ρ⁻¹ • ρ • p.1, ρ⁻¹ • ρ • p.2) ∈ f.source := by rwa [h1]
  have h3 := (isFlatRegion hf hρ hfp).structureFunction_eq_zero (he := G.isFrame)
    (p := (ρ • p.2, ρ • p.1)) h2 i j k
  rwa [h1] at h3

/-- The field has no divergence. -/
private theorem sum_frameDeriv_eq_zero [CompactSpace M] [T2Space M] :
    ∑ i, frameDeriv G.frame i G.field x i = 0 := by
  have h1 := G.codifferential_field x
  have h2 (i : Fin 3) : frameDeriv G.frame i (fun x => G.field x i) x =
      frameDeriv G.frame i G.field x i :=
    frameDeriv_clm_apply G.frame i (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i)
      (G.contMDiff.mdifferentiableAt (by simp))
  simpa [FrameHodge.codifferential, h2, frameDivergence, structureFunction_eq_zero hf hρ hfp hx]
    using h1

end Chart

section Vacua

variable [CompactSpace M] [T2Space M] {n : M → Fin 3 → ℝ}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ x, n x ⬝ᵥ n x = 1) {W : M → Fin 3 → ℝ}
  {τ : M → Fin 3 → Fin 3 → ℝ} (hW : IsVacuumData G.isFrame (fun x => G.vector (n x) x) G.field W τ)

omit [CompactSpace M] [T2Space M] in
include hn hn1 in
/-- The direction of a unit field. -/
private theorem direction_vector_spec :
    ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction G.isFrame fun x => G.vector (n x) x) ∧
      ∀ x, direction G.isFrame (fun x => G.vector (n x) x) x ⬝ᵥ
        direction G.isFrame (fun x => G.vector (n x) x) x = 1 := by
  have h1 : direction G.isFrame (fun x => G.vector (n x) x) = n := funext fun x => by
    have h2 : ∑ j, n x j ^ 2 = 1 := by simpa only [dotProduct, ← sq] using hn1 x
    rw [G.direction_vector, h2, Real.sqrt_one, inv_one, one_smul]
  rw [h1]
  exact ⟨hn, hn1⟩

include hn hn1 hW

/-- Off the zeros of the field there are vacua with the given curvature. -/
private theorem exists_eventuallyEq {x : M} (hx : G.field x ≠ 0) : ∃ y : MonopoleFloer.Field M,
    IsVacuumAt G.isFrame (fun x => G.vector (n x) x) G.field y x ∧
      W =ᶠ[𝓝 x] MonopoleFloer.starCurvature G.isFrame (fun x => G.vector (n x) x) y.1 := by
  have h0 (x : M) : n x ≠ 0 := fun h => by simpa [h] using hn1 x
  obtain ⟨_, _, -, h1⟩ := G.exists_isVacuumData
    (LargeField.isSmoothFunctionFamily_const (P := ℝ) hn) fun _ => h0
  obtain ⟨y, hy⟩ := (h1 0 x hx).1
  refine ⟨y, hy, ?_⟩
  filter_upwards [hy.spinorVector_eq.eventually_nhds, hy.dirac_eq_zero.eventually_nhds,
    G.contMDiff.continuous.continuousAt.eventually_ne hx] with z h2 h3 h4
  exact (hW.starCurvature_eq h4 ⟨hy.isSmoothField, h2, h3⟩).symm

variable [MeasurableSpace M] [BorelSpace M]

/-- Off the zeros of the field the curvature of the vacua has no flux. -/
private theorem integral_gradient_dotProduct_eq_zero {h : M → ℝ}
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (h0 : ∀ x, G.field x = 0 → h =ᶠ[𝓝 x] 0) :
    ∫ x, G.gradient h x ⬝ᵥ W x ∂frameVolume G.frame = 0 := by
  obtain ⟨hd, hd1⟩ := direction_vector_spec (G := G) hn hn1
  have h1 (x : M) : (∀ i, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => h y * W y i) x) ∧
      ∑ i, (frameDeriv G.frame i (fun y => h y * W y i) x +
        frameDivergence G.isFrame i x • (h x * W x i)) = G.gradient h x ⬝ᵥ W x := by
    by_cases hx : G.field x = 0
    · have h2 (i : Fin 3) : (fun y => h y * W y i) =ᶠ[𝓝 x] fun _ => 0 :=
        (h0 x hx).mono fun y hy => by simp [hy]
      refine ⟨fun i => contMDiffAt_const.congr_of_eventuallyEq (h2 i), ?_⟩
      have h3 (i : Fin 3) : frameDeriv G.frame i (fun y => h y * W y i) x = 0 := by
        rw [frameDeriv_eq_of_eventuallyEq (h2 i)]
        exact frameDeriv_fun_const G.frame i 0 x
      have h4 (i : Fin 3) : G.gradient h x i = 0 := by
        rw [gradient, frameDeriv_eq_of_eventuallyEq (h0 x hx)]
        exact frameDeriv_fun_const G.frame i 0 x
      simp [h3, h4, dotProduct, (h0 x hx).self_of_nhds]
    · obtain ⟨y, hy, h2⟩ := exists_eventuallyEq hn hn1 hW hx
      set F := MonopoleFloer.starCurvature G.isFrame (fun x => G.vector (n x) x) y.1
      have hF (i : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => F y i :=
        (LargeField.isSmoothFunctionFamily_starCurvature hd
          (LargeField.isSmoothFunctionFamily_const (P := ℝ) hy.isSmoothField.1) i).contMDiff 0
      have h3 (i : Fin 3) : (fun y => h y * W y i) =ᶠ[𝓝 x] fun y => h y * F y i :=
        h2.mono fun y hy => by simp only [hy]
      refine ⟨fun i => (hh.mul (hF i)).contMDiffAt.congr_of_eventuallyEq (h3 i), ?_⟩
      have h4 := LargeField.sum_frameDeriv_starCurvature hd hd1 hy.isSmoothField.1 x
      have h5 (i : Fin 3) : frameDeriv G.frame i (fun y => h y * W y i) x =
          h x * frameDeriv G.frame i (fun y => F y i) x + G.gradient h x i * F x i := by
        rw [frameDeriv_eq_of_eventuallyEq (h3 i)]
        exact frameDeriv_mul_of_contMDiff hh (hF i) i x
      simp only [h5, dotProduct, h2.self_of_nhds, smul_eq_mul]
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← mul_zero (h x), ← h4, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  have h2 (i : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => h y * W y i := fun x => (h1 x).1 i
  simp only [← (h1 _).2]
  rw [integral_finsetSum]
  · exact Finset.sum_eq_zero fun i _ => integral_frameDeriv_add_frameDivergence_smul G.isFrame i
      ((h2 i).of_le (by simp)) (HasCompactSupport.of_compactSpace _)
  · refine fun i _ => MonopoleFloer.integrable_frameVolume G.isFrame ?_
    exact (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn G.isFrame i)
      (h2 i)).continuous.add ((contMDiff_frameDivergence G.isFrame i).continuous.smul
        (h2 i).continuous)

omit [T2Space M] hn hn1 hW in
/-- The flux is integrable. -/
private theorem integrable_gradient_dotProduct (hWi : Integrable W (frameVolume G.frame))
    {h : M → ℝ} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) :
    Integrable (fun x => G.gradient h x ⬝ᵥ W x) (frameVolume G.frame) := by
  refine integrable_finsetSum _ fun i _ => ?_
  have h1 : Continuous fun x => G.gradient h x i :=
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn G.isFrame i) hh).continuous
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn h1.continuousOn
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).integrable_comp
    hWi).bdd_mul h1.aestronglyMeasurable (.of_forall fun x => hC x (mem_univ x))

omit [MeasurableSpace M] [BorelSpace M] in
/-- The flux where the metric is flat, up to an exact part. -/
private theorem gradient_dotProduct_eq {x : M} (hx : G.field x ≠ 0)
    (hs : ∀ᶠ y in 𝓝 x, ∀ i j k, structureFunction G.isFrame i j k y = 0)
    (hd : ∀ᶠ y in 𝓝 x, ∑ i, frameDeriv G.frame i G.field y i = 0) {ψ : M → ℝ} {θ κ : ℝ → ℝ}
    (hθ : Differentiable ℝ θ) (hψ : ψ =ᶠ[𝓝 x] fun y => θ (G.field y ⬝ᵥ G.field y))
    (hκ : ∀ᶠ y in 𝓝 x, κ (G.field y ⬝ᵥ G.field y) = (√(G.field y ⬝ᵥ G.field y))⁻¹) :
    G.gradient ψ x ⬝ᵥ W x = -2 * (deriv θ (G.field x ⬝ᵥ G.field x) / √(G.field x ⬝ᵥ G.field x)) *
      (Matrix.of fun i => frameDeriv G.frame i G.field x).det -
        ∑ k, G.gradient ψ x k * frameCurl G.isFrame (fun i y => κ (G.field y ⬝ᵥ G.field y) *
          frameCurl G.isFrame (fun j y => G.field y j) i y) k x := by
  obtain ⟨hn', hn1'⟩ := direction_vector_spec (G := G) hn hn1
  obtain ⟨y, hy, h1⟩ := exists_eventuallyEq hn hn1 hW hx
  have h2 (k : Fin 3) := hy.starCurvature_eq_sub hn' hn1' hx G.contMDiff hs hd k
  have h3 (k : Fin 3) : frameCurl G.isFrame (fun i y => κ (G.field y ⬝ᵥ G.field y) *
      frameCurl G.isFrame (fun j y => G.field y j) i y) k x = frameCurl G.isFrame (fun i y =>
        frameCurl G.isFrame (fun j y => G.field y j) i y / √(G.field y ⬝ᵥ G.field y)) k x :=
    frameCurl_congr G.isFrame (fun i => hκ.mono fun y hy => by rw [hy, div_eq_inv_mul]) k
  have h4 (k : Fin 3) : G.gradient ψ x k = deriv θ (G.field x ⬝ᵥ G.field x) *
      (2 * (G.field x ⬝ᵥ frameDeriv G.frame k G.field x)) := by
    rw [gradient, frameDeriv_eq_of_eventuallyEq hψ]
    exact frameDeriv_comp_dotProduct hθ k x
  have h5 : 0 ≤ G.field x ⬝ᵥ G.field x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h6 : √(G.field x ⬝ᵥ G.field x) ≠ 0 := fun h =>
    hx (dotProduct_self_eq_zero.1 ((Real.sqrt_eq_zero h5).1 h))
  have h7 := Real.sq_sqrt h5
  simp only [h3]
  rw [h1.self_of_nhds, dotProduct, ← sub_eq_zero, sub_sub_eq_add_sub, ← Finset.sum_add_distrib]
  simp only [h2, ← mul_add, sub_add_cancel, h4]
  set s := √(G.field x ⬝ᵥ G.field x)
  generalize deriv θ (G.field x ⬝ᵥ G.field x) = t
  have h8 : ∑ k, (G.field x ⬝ᵥ frameDeriv G.frame k G.field x) * (G.field x ⬝ᵥ
      (frameDeriv G.frame (k + 1) G.field x ⨯₃ frameDeriv G.frame (k + 2) G.field x)) =
        s ^ 2 * (Matrix.of fun i => frameDeriv G.frame i G.field x).det := by
    rw [h7]
    simp [Fin.sum_univ_three, dotProduct, crossProduct, Matrix.det_fin_three]
    ring
  have h9 := congrArg (-2 * t / s ^ 3 * ·) h8
  simp only [Finset.mul_sum] at h9
  rw [sub_eq_zero]
  refine (Finset.sum_congr rfl fun k _ => ?_).trans (h9.trans ?_)
  · ring
  · field_simp

/-- At a simple zero there is a function that is one near the zero and zero near the others, with
the flux of the zero. -/
private theorem IsSimpleZero.exists_function (hWi : Integrable W (frameVolume G.frame))
    {s : SignType} {z : M} (hz : G.IsSimpleZero s z) (hs : s ≠ 0) : ∃ ψ : M → ℝ,
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ψ ∧ (∀ᶠ x in 𝓝 z, ψ x = 1) ∧
        (∀ x, G.field x = 0 → x ≠ z → ∀ᶠ y in 𝓝 x, ψ y = 0) ∧
          ∫ x, G.gradient ψ x ⬝ᵥ W x ∂frameVolume G.frame = 4 * π * s := by
  classical
  obtain ⟨hz, hmap, f, ρ, hf, h0, rfl, hρ, hinj, hfp⟩ := hz
  set V : M → ℝ := fun x => G.field x ⬝ᵥ G.field x with hV
  have hVs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ V := by
    simp only [hV, dotProduct]
    exact contMDiff_finsetSum fun i _ =>
      (contMDiff_pi_space.1 G.contMDiff i).mul (contMDiff_pi_space.1 G.contMDiff i)
  obtain ⟨ε, hε, hεf⟩ := nhds_basis_closedBall.mem_iff.1 (f.open_source.mem_nhds h0)
  have hεf' : ball 0 ε ⊆ f.source := ball_subset_closedBall.trans hεf
  set O := f '' ball 0 ε with hOf
  have hO : IsOpen O := f.isOpen_image_of_subset_source isOpen_ball hεf'
  have hOt : O ⊆ f.target := by
    rintro _ ⟨p, hp, rfl⟩
    exact f.map_source (hεf' hp)
  have hzO : f 0 ∈ O := mem_image_of_mem f (mem_ball_self hε)
  -- the length of the field on the sphere, and values that it takes in the ball
  obtain ⟨R₁, hR₁, h1⟩ : ∃ R > 0, ∀ p ∈ sphere (0 : ℂ × ℝ) ε, R ≤ V (f p) := by
    have h1 : ContinuousOn (fun p => V (f p)) (sphere 0 ε) :=
      hVs.continuous.comp_continuousOn (f.continuousOn.mono (sphere_subset_closedBall.trans hεf))
    rcases (sphere (0 : ℂ × ℝ) ε).eq_empty_or_nonempty with h2 | h2
    · exact ⟨1, one_pos, by simp [h2]⟩
    · obtain ⟨q, hq, h3⟩ := (isCompact_sphere _ _).exists_isMinOn h2 h1
      refine ⟨V (f q), (Finset.sum_nonneg fun i _ => mul_self_nonneg _).lt_of_ne fun h4 => ?_, h3⟩
      have h5 := hinj (f.map_source (hεf (sphere_subset_closedBall hq))) (f.map_source h0)
        ((dotProduct_self_eq_zero.1 h4.symm).trans hz.symm)
      have h6 := f.injOn (hεf (sphere_subset_closedBall hq)) h0 h5
      rw [h6, mem_sphere, dist_self] at hq
      exact hε.ne hq
  obtain ⟨R₂, hR₂, h2⟩ : ∃ R > 0, ∀ w : Fin 3 → ℝ, w ⬝ᵥ w < R → w ∈ G.field '' O := by
    obtain ⟨r, hr, h2⟩ := Metric.mem_nhds_iff.1 (hmap (image_mem_map (hO.mem_nhds hzO)))
    refine ⟨r ^ 2, by positivity, fun w hw => h2 (mem_ball_zero_iff.2 ?_)⟩
    refine (pi_norm_lt_iff hr).2 fun i => abs_lt_of_sq_lt_sq (lt_of_le_of_lt ?_ hw) hr.le
    rw [sq]
    exact Finset.single_le_sum (f := fun i => w i * w i) (fun i _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  obtain ⟨R, hR, hR1, hR2⟩ : ∃ R > 0, R ≤ R₁ ∧ R ≤ R₂ :=
    ⟨min R₁ R₂, lt_min hR₁ hR₂, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨θ, κ, hθ, hκ, hθ1, hθ0, hκ1⟩ := exists_cutoff hR
  -- the function
  set ψ : M → ℝ := fun x => if x ∈ O then θ (V x) else 0 with hψ
  have hψ1 {x : M} (hx : x ∈ O) : ψ =ᶠ[𝓝 x] fun x => θ (V x) := by
    filter_upwards [hO.mem_nhds hx] with y hy using if_pos hy
  have hK : IsClosed (f '' closedBall 0 ε) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (f.continuousOn.mono hεf)).isClosed
  have hψ0 {x : M} (hx : x ∉ O) : ψ =ᶠ[𝓝 x] fun _ => 0 := by
    by_cases h3 : x ∈ f '' closedBall 0 ε
    · obtain ⟨p, hp, rfl⟩ := h3
      have h4 := h1 p (mem_sphere.2 (hp.antisymm (not_lt.1 fun h => hx ⟨p, h, rfl⟩)))
      filter_upwards [hVs.continuous.continuousAt.eventually
        (lt_mem_nhds (show R / 2 < V (f p) by linarith))] with y hy
      exact ite_eq_right_iff.2 fun _ => hθ0 _ hy.le
    · filter_upwards [hK.isOpen_compl.mem_nhds h3] with y hy
      exact if_neg fun h => hy (image_mono ball_subset_closedBall h)
  have hψs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ψ := fun x => by
    by_cases hx : x ∈ O
    · exact (hθ.comp_contMDiff hVs).contMDiffAt.congr_of_eventuallyEq (hψ1 hx)
    · exact contMDiffAt_const.congr_of_eventuallyEq (hψ0 hx)
  refine ⟨ψ, hψs, ?_, fun x hx hxz => hψ0 fun h =>
    hxz (hinj (hOt h) (hOt hzO) (hx.trans hz.symm)), ?_⟩
  · have h3 : V (f 0) < R / 4 := by
      rw [hV]
      simp only [hz, dotProduct_zero]
      positivity
    filter_upwards [hψ1 hzO, hVs.continuous.continuousAt.eventually (gt_mem_nhds h3)] with x h4 h5
    rw [h4, hθ1 _ h5.le]
  -- the exact part
  set w : Fin 3 → M → ℝ := fun i y => κ (V y) * frameCurl G.isFrame (fun j y => G.field y j) i y
  have hψk (k : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => G.gradient ψ x k :=
    contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn G.isFrame k) hψs
  obtain ⟨h3, h4⟩ := integral_sum_mul_frameCurl G.isFrame hψk (μ := w) (fun i =>
    (hκ.comp_contMDiff hVs).mul (contMDiff_pi_space.1
      (FrameHodge.contMDiff_frameCurl_pi G.isFrame G.contMDiff) i))
    fun k x => frameCurl_frameDeriv G.isFrame hψs k x
  have h5 := integral_add (integrable_gradient_dotProduct hWi hψs) h3
  rw [h4, add_zero] at h5
  rw [← h5]
  set h : (Fin 3 → ℝ) → ℝ := fun w => -2 * (deriv θ (w ⬝ᵥ w) / √(w ⬝ᵥ w))
  have hψd {x : M} (hx : x ∉ O) (k : Fin 3) : G.gradient ψ x k = 0 := by
    rw [gradient, frameDeriv_eq_of_eventuallyEq (hψ0 hx)]
    exact frameDeriv_fun_const G.frame k 0 x
  have h6 (x : M) (hx : x ∈ O) : G.gradient ψ x ⬝ᵥ W x + ∑ k, G.gradient ψ x k *
      frameCurl G.isFrame w k x = h (G.field x) *
        (Matrix.of fun i => frameDeriv G.frame i G.field x).det := by
    rcases lt_or_ge (V x) (R / 4) with h7 | h7
    · have h8 : deriv θ (V x) = 0 := by
        have h8 : θ =ᶠ[𝓝 (V x)] fun _ => 1 := by
          filter_upwards [gt_mem_nhds h7] with s hs using hθ1 s hs.le
        rw [h8.deriv_eq, deriv_const]
      have h9 (k : Fin 3) : G.gradient ψ x k = 0 := by
        rw [gradient, frameDeriv_eq_of_eventuallyEq (hψ1 hx)]
        exact (frameDeriv_comp_dotProduct (hθ.differentiable (by simp)) k x).trans
          (mul_eq_zero_of_left h8 _)
      have h10 : h (G.field x) = 0 := by
        refine mul_eq_zero_of_right _ ?_
        exact (congrArg (· / _) h8).trans (zero_div _)
      simp only [dotProduct, h9, zero_mul, Finset.sum_const_zero, add_zero, h10]
    · have h8 : G.field x ≠ 0 := fun h8 => by
        have h9 : V x = 0 := by simp only [hV, h8, dotProduct_zero]
        linarith
      have h9 := f.open_target.mem_nhds (hOt hx)
      have h10 := gradient_dotProduct_eq hn hn1 hW h8 (mem_of_superset h9 fun y hy i j k =>
        structureFunction_eq_zero hf hρ (fun p hp => (hfp p hp).2) hy i j k)
        (mem_of_superset h9 fun y hy => sum_frameDeriv_eq_zero hf hρ (fun p hp => (hfp p hp).2) hy)
        (hθ.differentiable (by simp)) (hψ1 hx) (κ := κ) ((hVs.continuous.continuousAt.eventually
          (lt_mem_nhds (show R / 8 < V x by linarith))).mono fun y hy => hκ1 _ hy.le)
      exact eq_sub_iff_add_eq.1 h10
  -- the coordinates
  set L : (Fin 3 → ℝ) →L[ℝ] ℂ × ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun v => (⟨ρ⁻¹ * v 0, ρ⁻¹ * v 1⟩, ρ⁻¹ * v 2)
      map_add' := fun v w => Prod.ext (Complex.ext (mul_add _ _ _) (mul_add _ _ _)) (mul_add _ _ _)
      map_smul' := fun c v => Prod.ext (Complex.ext (by simp; ring) (by simp; ring))
        (by simp; ring) }
  have hL (v : Fin 3 → ℝ) : L v = (⟨ρ⁻¹ * v 0, ρ⁻¹ * v 1⟩, ρ⁻¹ * v 2) := rfl
  have hLs (p : ℂ × ℝ) : L ![ρ * p.1.re, ρ * p.1.im, ρ * p.2] = p := by simp [hL, hρ.ne']
  have hLi : Function.Injective L := fun v w h => by
    simp only [hL, Prod.mk.injEq, Complex.mk.injEq, mul_eq_mul_left_iff, inv_eq_zero, hρ.ne',
      or_false] at h
    funext k
    fin_cases k
    exacts [h.1.1, h.1.2, h.2]
  have hLO : (fun v => f (L v)) '' (L ⁻¹' ball 0 ε) = O := by
    rw [← image_image f L, image_preimage_eq _ fun p => ⟨_, hLs p⟩]
  have h7 {v : Fin 3 → ℝ} (hv : L v ∈ f.source) :
      HasMFDerivAt 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (fun v => f (L v)) v
        ((mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f (L v)).comp L) :=
    (hf.mdifferentiable.mdifferentiableAt hv).hasMFDerivAt.comp v
      (hasMFDerivAt_iff_hasFDerivAt.2 L.hasFDerivAt)
  have h8 {v : Fin 3 → ℝ} (hv : L v ∈ f.source) (w : Fin 3 → ℝ) :
      mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f (L v) (L w) = G.vector w (f (L v)) := by
    refine ((hfp _ hv).2 (L w)).trans (congrArg (G.vector · (f (L v))) (funext fun k => ?_))
    fin_cases k <;> simp [hL, hρ.ne']
  set A : M → Matrix (Fin 3) (Fin 3) ℝ := fun x => .of fun i => frameDeriv G.frame i G.field x
  have h9 {v : Fin 3 → ℝ} (hv : L v ∈ f.source) : HasFDerivAt (fun v => G.field (f (L v)))
      (Matrix.toLin' (A (f (L v)))ᵀ).toContinuousLinearMap v := by
    have h9 := (G.contMDiff.mdifferentiableAt (x := f (L v)) (by simp)).hasMFDerivAt.comp v (h7 hv)
    refine (hasMFDerivAt_iff_hasFDerivAt.1 h9).congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    refine (congrArg (mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) G.field (f (L v))) (h8 hv w)).trans ?_
    have h10 : mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) G.field (f (L v)) (∑ i, w i • G.frame i (f (L v))) =
        ∑ i, w i • frameDeriv G.frame i G.field (f (L v)) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
    refine h10.trans (funext fun k => ?_)
    change _ = ((A (f (L v)))ᵀ *ᵥ w) k
    simp [A, Matrix.mulVec, dotProduct, mul_comm]
  -- the integral
  have hF (x : M) (hx : x ∉ (fun v => f (L v)) '' (L ⁻¹' ball 0 ε)) :
      G.gradient ψ x ⬝ᵥ W x + ∑ k, G.gradient ψ x k * frameCurl G.isFrame w k x = 0 := by
    rw [hLO] at hx
    simp [dotProduct, hψd hx]
  have hS : MeasurableSet (L ⁻¹' ball 0 ε) := measurableSet_ball.preimage L.continuous.measurable
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hF,
    setIntegral_image_of_coordinateMap G.isFrame (f.open_source.preimage L.continuous)
      (fun v hv => (h7 hv).mdifferentiableAt) (A := fun _ => 1) (fun x => by simp)
      (fun v hv i => ?_) hS (fun v hv => hεf' hv)
      (fun v hv w hw h => hLi (f.injOn (hεf' hv) (hεf' hw) h)) ?_]
  · have h10 (v : Fin 3 → ℝ) (hv : v ∈ L ⁻¹' ball 0 ε) :
        G.gradient ψ (f (L v)) ⬝ᵥ W (f (L v)) + ∑ k, G.gradient ψ (f (L v)) k *
          frameCurl G.isFrame w k (f (L v)) =
            s * (|(Matrix.toLin' (A (f (L v)))ᵀ).toContinuousLinearMap.det| •
              h (G.field (f (L v)))) := by
      have h10 : (A (f (L v))).det = s * |(A (f (L v))).det| := by
        have h10 := (hfp _ (hεf' hv)).1
        change 0 ≤ s * (A (f (L v))).det at h10
        cases s
        · exact (hs rfl).elim
        · simp at h10
          simp [abs_of_nonpos h10]
        · simp at h10
          simp [abs_of_nonneg h10]
      rw [h6 _ (mem_image_of_mem f hv), LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin',
        Matrix.det_transpose, smul_eq_mul, ← mul_assoc, ← h10, mul_comm]
    have h11 : (fun v => G.field (f (L v))) '' (L ⁻¹' ball 0 ε) = G.field '' O := by
      rw [← hLO, image_image]
    rw [setIntegral_congr_fun hS h10, integral_const_mul,
      ← integral_image_eq_integral_abs_det_fderiv_smul volume hS
        (fun v hv => (h9 (hεf' hv)).hasFDerivWithinAt) (fun v hv w hw h => hLi (f.injOn (hεf' hv)
          (hεf' hw) (hinj (f.map_source (hεf' hv)) (f.map_source (hεf' hw)) h))) h,
      h11, setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_, integral_const_mul,
      integral_deriv_dotProduct_div (hθ.of_le (by simp)) hθ0, hθ1 0 (by positivity)]
    · ring
    · have h12 : R₂ ≤ w ⬝ᵥ w := not_lt.1 fun h => hw (h2 w h)
      have h13 : θ =ᶠ[𝓝 (w ⬝ᵥ w)] fun _ => 0 := by
        filter_upwards [lt_mem_nhds (show R / 2 < w ⬝ᵥ w by linarith)] with s hs using hθ0 s hs.le
      simp only [h, h13.deriv_eq, deriv_const, zero_div, mul_zero]
  · exact ((integrable_gradient_dotProduct hWi hψs).add h3).aestronglyMeasurable.restrict
  · rw [(h7 hv).mfderiv]
    refine (h8 hv (Pi.single i 1)).trans (Finset.sum_congr rfl fun k _ => ?_)
    congr 1
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]

end Vacua

variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- **The flux of the vacua** out of the zeros of the field. -/
theorem integral_gradient_dotProduct {J : Type*} [Fintype J] {z : J → M} {s : J → SignType}
    (hz : Function.Injective z) (hs : ∀ j, s j ≠ 0 ∧ G.IsSimpleZero (s j) (z j))
    (h0 : ∀ x, G.field x = 0 → ∃ j, x = z j) {n : M → Fin 3 → ℝ}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ x, n x ⬝ᵥ n x = 1) {W : M → Fin 3 → ℝ}
    {τ : M → Fin 3 → Fin 3 → ℝ}
    (hW : IsVacuumData G.isFrame (fun x => G.vector (n x) x) G.field W τ)
    (hWi : Integrable W (frameVolume G.frame)) {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hfz : ∀ j, ∀ᶠ x in 𝓝 (z j), f x = f (z j)) :
    ∫ x, G.gradient f x ⬝ᵥ W x ∂frameVolume G.frame = 4 * π * ∑ j, s j * f (z j) := by
  choose ψ hψ h1 h2 h3 using fun j => (hs j).2.exists_function hn hn1 hW hWi (hs j).1
  have h4 (j : J) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => f (z j) * ψ j x := contMDiff_const.mul (hψ j)
  have h4' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => ∑ j, f (z j) * ψ j x :=
    contMDiff_finsetSum fun j _ => h4 j
  have h5 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => f x - ∑ j, f (z j) * ψ j x := hf.sub h4'
  have h6 := integral_gradient_dotProduct_eq_zero hn hn1 hW h5 fun x hx => by
    obtain ⟨j, rfl⟩ := h0 x hx
    have h7 : ∀ᶠ y in 𝓝 (z j), ∀ i, i ≠ j → ψ i y = 0 := by
      refine eventually_all.2 fun i => ?_
      by_cases hi : i = j
      · exact .of_forall fun y h => (h hi).elim
      · exact (h2 i (z j) hx fun h => hi (hz h).symm).mono fun y hy _ => hy
    filter_upwards [hfz j, h1 j, h7] with y h8 h9 h10
    rw [Pi.zero_apply, sub_eq_zero, h8, Finset.sum_eq_single j
      (fun i _ hi => by rw [h10 i hi, mul_zero]) fun h => (h (Finset.mem_univ j)).elim, h9, mul_one]
  have h7 (x : M) : G.gradient f x ⬝ᵥ W x = G.gradient (fun x => f x - ∑ j, f (z j) * ψ j x) x ⬝ᵥ
      W x + ∑ j, f (z j) * (G.gradient (ψ j) x ⬝ᵥ W x) := by
    have h8 (k : Fin 3) : G.gradient f x k =
        G.gradient (fun x => f x - ∑ j, f (z j) * ψ j x) x k +
          ∑ j, f (z j) * G.gradient (ψ j) x k := by
      have h9 := frameDeriv_fun_add G.frame k (h5.mdifferentiableAt (x := x) (by simp))
        (h4'.mdifferentiableAt (by simp))
      simp only [sub_add_cancel] at h9
      rw [frameDeriv_finsetSum G.frame k _ fun j _ => (h4 j).mdifferentiableAt (by simp)] at h9
      refine h9.trans (congrArg _ (Finset.sum_congr rfl fun j _ => ?_))
      exact frameDeriv_clm_apply G.frame k (f (z j) • .id ℝ ℝ)
        ((hψ j).mdifferentiableAt (by simp))
    simp only [dotProduct, h8, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  simp only [h7]
  rw [integral_add (integrable_gradient_dotProduct hWi h5) (integrable_finsetSum _ fun j _ =>
    (integrable_gradient_dotProduct hWi (hψ j)).const_mul _), h6, zero_add, integral_finsetSum _
      fun j _ => (integrable_gradient_dotProduct hWi (hψ j)).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, h3]
  ring

end SeibergWitten.HeegaardPlug.ExactField
