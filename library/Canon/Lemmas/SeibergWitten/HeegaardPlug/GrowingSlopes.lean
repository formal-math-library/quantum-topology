/-
The slopes of the levels along growing paths of exact fields.
-/
import Canon.Lemmas.MonopoleFloer.Levels.PathSpeed
import Canon.Lemmas.MonopoleFloer.Levels.ScaledSlope
import Canon.Lemmas.MonopoleFloer.Levels.ZeroBounds
import Canon.Lemmas.MonopoleFloer.Levels.ZerosLevel
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FieldLevels
import Canon.Lemmas.SeibergWitten.LargeField.OppositeVacuum
import Canon.Lemmas.SeibergWitten.LargeField.VacuumZeros

/-!
# The slopes of the levels along growing paths

Along a growing path of exact fields the integrals of the one-forms over closed orbits grow, at a
bounded rate.  The levels of the monopoles for large multiples of the fields do so, too, up to
errors that are small against the levels.

The level of a monopole is nearly the integral of the one-form over the difference between the
curvature of the vacua and its own, and its slope is nearly that of the change of the one-form.
Both forms are nonnegative on the field and vanish at its zeros, so their integrals are nearly
nonnegative.

## Main results

* `SeibergWitten.HeegaardPlug.IsGrowing.exists_isZeroEnergy_slope`: **the slopes**.
* `SeibergWitten.HeegaardPlug.IsGrowing.eventually_hasHighReducibles`: reducible zeros.
-/

open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology
open Filter Manifold MeasureTheory MonopoleFloer MonopoleFloer.LevelComplex
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexSurface Set
open FurtherProofs.PropertyP (frameDeriv_neg_frame frameVolume_neg_frame)

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The level `w` and its slope, by the energy `a`. -/
private theorem exists_slope_mem_Icc {C C' P ε : ℝ} (hC : 0 ≤ C) (hC' : 0 ≤ C') (hP : 0 ≤ P)
    (hε : 0 < ε) : ∃ δ > 0, ∀ I a b s w p m : ℝ, 0 ≤ I → I ≤ C * a + C' →
      |w - (4 * Real.pi)⁻¹ * a| ≤ δ * I → -(δ * I) ≤ a → -(δ * I) ≤ b → -(δ * I) ≤ p * a - b →
      |s| ≤ δ * I → |p| ≤ P → m ≤ p → p ≤ m + ε / 2 → 0 ≤ w + ε ∧
        (4 * Real.pi)⁻¹ * (b - 2 * s) ∈ Icc (-(ε * (w + 1))) (m * w + ε * (w + 1)) := by
  set N := 32 * C + 4 * C' + 1 with hN
  have hN0 : 0 < N := by positivity
  have h1 : 0 < min ε 1 := lt_min hε one_pos
  refine ⟨min ε 1 / (8 * (P + 3) * N), by positivity, fun I a b s w p m hI h2 h3 h4 h5 h6 h7 h8 h9
    h10 => ?_⟩
  set δ := min ε 1 / (8 * (P + 3) * N) with hδ
  have hδ0 : 0 < δ := by positivity
  have h11 : (P + 3) * (δ * N) = min ε 1 / 8 := by
    rw [hδ]
    field_simp
  have h12 : δ * N ≤ min ε 1 / 24 := by nlinarith [mul_pos hδ0 hN0]
  have h13 := min_le_left ε 1
  have h14 := min_le_right ε 1
  set k := (4 * Real.pi)⁻¹ with hk
  have hπ := Real.pi_gt_three
  have hπ' := Real.pi_lt_four
  have hk0 : 0 < k := by positivity
  have hk1 : k ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hka : a = 4 * Real.pi * (k * a) := by rw [hk]; field_simp
  obtain ⟨h15, h16⟩ := abs_le.1 h3
  obtain ⟨h17, h18⟩ := abs_le.1 h7
  have hδI : 0 ≤ δ * I := by positivity
  have h19 : -(2 * (δ * I)) ≤ w := by nlinarith
  -- the energy is bounded by the level
  have h20 : a ≤ 16 * (w + 2 * (δ * I)) := by
    have h21 := mul_le_mul_of_nonneg_left (by linarith : k * a ≤ w + 2 * (δ * I))
      (by positivity : 0 ≤ 4 * Real.pi)
    have h22 := mul_le_mul_of_nonneg_right (by linarith : 4 * Real.pi ≤ 16)
      (by linarith : 0 ≤ w + 2 * (δ * I))
    linarith
  have h21 : I ≤ 32 * C * w + 2 * C' := by
    have h22 := mul_le_mul_of_nonneg_left h20 hC
    have h23 := mul_le_mul_of_nonneg_right (by linarith : δ * N ≤ 1 / 24) hI
    have h24 : 0 ≤ δ * I * (4 * C' + 1) := by positivity
    rw [hN] at h23
    linarith
  have h22 : -(min ε 1 / 24) ≤ w := by
    by_contra! h
    have h23 := mul_le_mul_of_nonneg_left h21 hδ0.le
    have h24 : δ * C * w ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    have h25 : 0 ≤ δ * (32 * C + 1) := by positivity
    rw [hN] at h12
    linarith
  have h23 : I ≤ N * (w + 1) := by
    have h24 := mul_le_mul_of_nonneg_left (by linarith : 1 / 2 ≤ w + 1) hC'
    rw [hN]
    linarith
  have h24 : (P + 3) * (δ * I) ≤ ε / 8 * (w + 1) := by
    have h25 := mul_le_mul_of_nonneg_left h23 (by positivity : 0 ≤ (P + 3) * δ)
    have h26 := mul_le_mul_of_nonneg_right h13 (by linarith : 0 ≤ w + 1)
    have h27 : (P + 3) * δ * (N * (w + 1)) = min ε 1 / 8 * (w + 1) := by rw [← h11]; ring
    linarith
  have h25 : 0 ≤ P * (δ * I) := by positivity
  have h26 : 0 ≤ ε * (w + 1) := mul_nonneg hε.le (by linarith)
  refine ⟨by linarith, ?_, ?_⟩
  · have h27 := mul_le_mul_of_nonneg_left (by linarith : -(3 * (δ * I)) ≤ b - 2 * s) hk0.le
    have h28 := mul_le_mul_of_nonneg_right hk1 hδI
    linarith
  · have h27 := mul_le_mul_of_nonneg_left (by linarith : b - 2 * s ≤ p * a + 3 * (δ * I)) hk0.le
    have h28 := mul_le_mul_of_nonneg_right hk1 hδI
    have h29 : p * (k * a - w) ≤ P * (δ * I) := (le_abs_self _).trans <| by
      rw [abs_mul, abs_sub_comm]
      exact mul_le_mul h8 h3 (abs_nonneg _) hP
    have h30 : (p - m) * w ≤ ε / 2 * (w + 1) := by
      rcases le_total 0 w with hw | hw
      · have := mul_le_mul_of_nonneg_right (by linarith : p - m ≤ ε / 2) hw
        linarith
      · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) hw).trans (by linarith)
    linarith

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
  {F : ℝ → ExactField o} {m : ℝ → ℝ}

variable (F) in
/-- The components of the one-forms in the frames of a path of data. -/
private def formPath (Q : DataPath M) (t : ℝ) (y : M) (k : Fin 3) : ℝ :=
  (F t).form y fun _ => Q.frame t k y

section

variable (hF : IsGrowing F m) {Q : DataPath M} (hQf : ∀ t, Q.form t = (F t).field)
  (hQ : ∀ t k x, Q.frame t k x = -(F t).frame k x)

include hQ in
private theorem formPath_eq (t : ℝ) (y : M) :
    formPath F Q t y = -fun k => (F t).form y fun _ => (F t).frame k y := funext fun k => by
  rw [formPath, hQ]
  exact map_neg ((ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) ℝ
    (0 : Fin 1)).symm ((F t).form y)) ((F t).frame k y)

include hF hQ in
private theorem isSmoothFunctionFamily_formPath : IsSmoothFunctionFamily (formPath F Q) :=
  hF.isSmoothFunctionFamily_form.neg.congr fun p => formPath_eq hQ p.1 p.2

include hQf hQ in
private theorem frameCurl_formPath (t : ℝ) (k : Fin 3) (y : M) :
    frameCurl (Q.isLocalFrameOn t) (fun k y => formPath F Q t y k) k y = Q.form t y k := by
  refine (frameCurl_eq_of_extDeriv_apply (he := Q.isLocalFrameOn t) (F t).isSmoothForm
    (fun y a b => ?_) k y).trans (congrFun₂ (hQf t) y k).symm
  have h := (F t).extDeriv_apply y (-a) (-b)
  simp only [map_neg, LinearMap.neg_apply, neg_neg, Pi.neg_apply, neg_smul, ← smul_neg, ← hQ] at h
  exact h

include hF in
omit [CompactSpace M] [T2Space M] in
private theorem differentiableAt_form (t : ℝ) {y : M} (w : TangentSpace (𝓡 3) y) :
    DifferentiableAt ℝ (fun s => (F s).form y fun _ => w) t := by
  have h1 (s : ℝ) : ((F s).form y fun _ => w) =
      ∑ k, (F 0).coord y w k * (F s).form y fun _ => (F 0).frame k y :=
    (congrArg ((F s).form y) (funext fun _ => ((F 0).vector_coord y w).symm)).trans
      (form_sum (E := EuclideanSpace ℝ (Fin 3)) ((F s).form y) _ fun k => (F 0).frame k y)
  have h2 (k : Fin 3) : IsSmoothFunctionFamily fun s y => (F s).form y fun _ => (F 0).frame k y :=
    hF.contMDiff_form k
  simp only [h1]
  exact .fun_sum fun k _ => ((h2 k).differentiableAt y t).const_mul _

private theorem formSpeed_formPath (t : ℝ) (y : M) (k : Fin 3) : Q.formSpeed (formPath F Q) t y k =
    deriv (fun s => (F s).form y fun _ => Q.frame t k y) t := by
  refine congrArg (deriv · t) (funext fun s => ?_)
  exact (apply_eq_sum_frameMatrix_mul (Q.isLocalFrameOn s) (Q.frame t) ((F s).form y) k).symm

include hQf hQ in
private theorem formPath_dotProduct (t : ℝ) (y : M) :
    -formPath F Q t y ⬝ᵥ Q.form t y = (F t).density y := by
  rw [formPath_eq hQ, neg_neg, hQf, (F t).density_eq_dotProduct]

include hF hQf hQ in
private theorem formSpeed_dotProduct (t : ℝ) (y : M) :
    -Q.formSpeed (formPath F Q) t y ⬝ᵥ Q.form t y ∈ Icc 0 (m t * (F t).density y) := by
  have h1 : (fun s => (F s).form y fun _ => (F t).vector ((F t).field y) y) =
      fun s => ∑ k, (F t).field y k * (F s).form y fun _ => (F t).frame k y := funext fun s =>
    form_sum (E := EuclideanSpace ℝ (Fin 3)) ((F s).form y) _ fun k => (F t).frame k y
  have h2 (k : Fin 3) : deriv (fun s => (F s).form y fun _ => (F t).frame k y) t =
      -Q.formSpeed (formPath F Q) t y k := by
    rw [formSpeed_formPath, ← deriv.fun_neg]
    refine congrArg (deriv · t) (funext fun s => ?_)
    rw [hQ]
    exact (neg_eq_iff_eq_neg.2 (map_neg ((ContinuousAlternatingMap.ofSubsingleton ℝ
      (EuclideanSpace ℝ (Fin 3)) ℝ (0 : Fin 1)).symm ((F s).form y)) ((F t).frame k y))).symm
  convert hF.deriv_mem_Icc t y using 1
  rw [h1, deriv_fun_sum fun k _ => (differentiableAt_form hF t _).const_mul _, hQf, dotProduct]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [deriv_const_mul_field, h2, mul_comm]
  rfl

include hF hQf in
private theorem form_eq_zero_iff (t : ℝ) (y : M) : Q.form t y = 0 ↔ (F 0).field y = 0 := by
  rw [hQf]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra h1
    have h2 := hF.density_pos t y h1
    rw [(F t).density_eq_dotProduct, h, dotProduct_zero] at h2
    exact h2.false
  · obtain ⟨μ, -, -, h1⟩ := hF.exists_eventually_eq h
    rw [(h1.self_of_nhds t).2.2, h, smul_zero]

include hF hQf hQ in
private theorem formPath_dotProduct_nonneg (t : ℝ) (y : M) :
    0 ≤ -formPath F Q t y ⬝ᵥ Q.form t y := by
  by_cases hy : (F 0).field y = 0
  · rw [(form_eq_zero_iff hF hQf t y).2 hy, dotProduct_zero]
  · rw [formPath_dotProduct hQf hQ]
    exact (hF.density_pos t y hy).le

include hF hQ in
private theorem exists_eventually_eq_smul {y : M} (hy : (F 0).field y = 0) : ∃ μ : ℝ → ℝ,
    (∀ s, μ s ≠ 0) ∧ ∀ᶠ z in 𝓝 y, ∀ s, formPath F Q s z = μ s • formPath F Q 0 z ∧
      (F s).form z = (F 0).form z ∧ ∀ i, Q.frame s i z = μ s • Q.frame 0 i z := by
  obtain ⟨μ, -, hμ, h⟩ := hF.exists_eventually_eq hy
  refine ⟨μ, fun s => (hμ s).ne', h.mono fun z hz s => ⟨?_, (hz s).1, fun i => ?_⟩⟩
  · rw [formPath_eq hQ, formPath_eq hQ, (hz s).1, smul_neg]
    refine congrArg Neg.neg (funext fun k => ?_)
    rw [(hz s).2.1]
    exact form_smul (E := EuclideanSpace ℝ (Fin 3)) _ _ _
  · rw [hQ, hQ, (hz s).2.1, smul_neg]

include hF hQ in
private theorem formPath_eq_zero {y : M} (hy : (F 0).field y = 0) (t : ℝ) :
    formPath F Q t y = 0 := by
  obtain ⟨μ, -, h⟩ := exists_eventually_eq_smul hF hQ hy
  have h1 : formPath F Q 0 y = 0 := funext fun k => by
    rw [formPath, hF.hasMildZeros.form_eq_zero y hy]
    rfl
  rw [(h.self_of_nhds t).1, h1, smul_zero]

include hF hQ in
private theorem formSpeed_eq_zero {y : M} (hy : (F 0).field y = 0) (t : ℝ) :
    Q.formSpeed (formPath F Q) t y = 0 := funext fun k => by
  obtain ⟨μ, -, h⟩ := exists_eventually_eq_smul hF hQ hy
  rw [formSpeed_formPath]
  simp only [fun s => (h.self_of_nhds s).2.1]
  exact deriv_const _ _

include hF hQ in
private theorem eventually_strain_eq {y : M} (hy : (F 0).field y = 0) : ∀ᶠ z in 𝓝 y, ∀ t,
    ∃ σ : ℝ, ∀ j k, Q.strain t z j k = if j = k then σ else 0 := by
  obtain ⟨μ, hμ, h⟩ := exists_eventually_eq_smul hF hQ hy
  refine h.mono fun z hz t => ?_
  have h1 (s : ℝ) : frameMatrix (Q.isLocalFrameOn t) (Q.frame s) z = (μ s / μ t) • 1 := by
    refine frameMatrix_eq_of_forall_eq_sum_smul _ fun i => ?_
    have h2 : Q.frame s i z = (μ s / μ t) • Q.frame t i z := by
      rw [(hz s).2.2, (hz t).2.2, smul_smul, div_mul_cancel₀ _ (hμ t)]
    rw [h2]
    simp [Matrix.one_apply]
  refine ⟨deriv (fun s => μ s / μ t) t, fun j k => ?_⟩
  simp only [DataPath.strain, h1]
  obtain rfl | hjk := eq_or_ne j k
  · simp
  · simp [hjk, hjk.symm]

include hQ in
private theorem frameVolume_eq [MeasurableSpace M] [BorelSpace M] (t : ℝ) :
    frameVolume (F t).frame = frameVolume (Q.frame t) := by
  rw [← frameVolume_neg_frame (F t).isFrame]
  exact congrArg frameVolume (funext₂ fun k x => (hQ t k x).symm)

include hF hQf hQ in
private theorem exists_volume_le_rpow [MeasurableSpace M] [BorelSpace M] {I : Set ℝ}
    (hI : IsCompact I) : ∃ C p : ℝ, 2 < p ∧ ∀ t ∈ I, ∀ ε > 0,
      (frameVolume (Q.frame t)).real {y | √(Q.form t y ⬝ᵥ Q.form t y) ≤ ε} ≤ C * ε ^ p := by
  simpa only [frameVolume_eq hQ, ← hQf] using hF.exists_volume_le hI

include hF hQf hQ in
private theorem exists_volume_le_sq [MeasurableSpace M] [BorelSpace M] {I : Set ℝ}
    (hI : IsCompact I) : ∃ C, ∀ t ∈ I, ∀ ε > 0,
      (frameVolume (Q.frame t)).real {y | √(Q.form t y ⬝ᵥ Q.form t y) ≤ ε} ≤ C * ε ^ 2 := by
  have hE : IsFrameFamily Q.frame := ⟨_, Q.isLocalFrameOn 0, Q.contMDiff_frame⟩
  obtain ⟨C, p, hp, hC⟩ := exists_volume_le_rpow hF hQf hQ hI
  obtain ⟨V, hV, hV'⟩ := hE.exists_frameVolume_le Q.isLocalFrameOn hI
  refine ⟨|C| + V, fun t ht ε hε => ?_⟩
  have h2 : C ≤ |C| + V := by linarith [le_abs_self C]
  rcases le_total ε 1 with h | h
  · rw [← Real.rpow_two]
    exact (hC t ht ε hε).trans (mul_le_mul h2 (Real.rpow_le_rpow_of_exponent_ge hε h hp.le)
      (by positivity) (by positivity))
  · have := isFiniteMeasure_frameVolume (Q.isLocalFrameOn t)
    exact (measureReal_mono (subset_univ _)).trans (((hV' t ht).trans (le_add_of_nonneg_left
      (abs_nonneg C))).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h)))

include hF hQf hQ in
private theorem codifferential_form (t : ℝ) (y : M) :
    FrameHodge.codifferential (Q.isLocalFrameOn t) (fun k x => Q.form t x k) y = 0 := by
  borelize M
  simp only [← frameCurl_formPath hQf hQ]
  exact FrameHodge.codifferential_frameCurl (Q.isLocalFrameOn t)
    ((isSmoothFunctionFamily_formPath hF hQ).contMDiff t) y

variable [ConnectedSpace M]

include hQ in
private theorem areOpposite (t : ℝ) : AreOpposite (Q.frame t) (F t).frame (Q.datum t).field
    (fun x => (F t).vector (Q.direction x) x) 0 0 where
  frame := funext₂ fun k x => by rw [hQ, neg_neg]
  field := funext fun x => by
    change _ = -∑ k, Q.direction x k • Q.frame t k x
    simp only [hQ, smul_neg, Finset.sum_neg_distrib, neg_neg]
    rfl
  perturbation _ := Prod.ext (neg_neg (0 : M → Fin 3 → ℝ)).symm (neg_zero (G := M → ℍ[ℝ])).symm

include hQf hQ in
private theorem isZeroEnergy [MeasurableSpace M] [BorelSpace M] {t : ℝ} {A : M → Fin 3 → ℝ}
    {τ : M → Fin 3 → Fin 3 → ℝ}
    (hA : IsVacuumData (Q.isLocalFrameOn t) (Q.datum t).field (Q.form t) A τ)
    (hi : Integrable A (frameVolume (Q.frame t))) : (F t).IsZeroEnergy Q.direction
      (-(4 * Real.pi)⁻¹ * ∫ y, formPath F Q t y ⬝ᵥ (A y -
        starCurvature (Q.isLocalFrameOn t) (Q.datum t).field 0 y) ∂frameVolume (Q.frame t)) := by
  borelize M
  have h := areOpposite hQ t
  have hV := frameVolume_eq hQ t
  have h1 : IsVacuumData (F t).isFrame (fun x => (F t).vector (Q.direction x) x) (Q.form t) A
    (-τ) := hA.opposite h
  have h2 (y : M) : starCurvature (F t).isFrame (fun x => (F t).vector (Q.direction x) x) 0 y =
      starCurvature (Q.isLocalFrameOn t) (Q.datum t).field 0 y := by
    have h3 := congrFun (h.starCurvature (Q.isLocalFrameOn t) (F t).isFrame 0) y
    rwa [neg_zero] at h3
  rw [hQf] at h1
  refine ⟨A, -τ, h1, by rwa [hV], ?_⟩
  rw [VortexLine.energy, hV, neg_mul, ← mul_neg, ← integral_neg]
  refine congrArg (_ * ·) (integral_congr_ae (ae_of_all _ fun y => ?_))
  rw [formPath_eq hQ, neg_dotProduct, neg_neg]
  exact congrArg (fun z => _ ⬝ᵥ (A y - z)) (h2 y)

include hF hQf hQ in
private theorem integrable_of_isZeroEnergy [MeasurableSpace M] [BorelSpace M] {A : M → Fin 3 → ℝ}
    {τ : M → Fin 3 → Fin 3 → ℝ}
    (hA : IsVacuumData (Q.isLocalFrameOn 0) (Q.datum 0).field (Q.form 0) A τ)
    (hx : ∀ y, Q.form 0 y ≠ 0 →
      ∃ x, IsVacuumAt (Q.isLocalFrameOn 0) (Q.datum 0).field (Q.form 0) x y) {c : ℝ}
    (hc : (F 0).IsZeroEnergy Q.direction c) : Integrable A (frameVolume (Q.frame 0)) := by
  borelize M
  obtain ⟨A', τ', hA', hi, -⟩ := hc
  have h := areOpposite hQ 0
  rw [← frameVolume_eq hQ]
  refine hi.congr (hF.hasMildZeros.ae_ne_zero.mono fun y hy => ?_)
  rw [← hQf] at hy hA'
  obtain ⟨x, hx⟩ := hx y hy
  rw [← hA.starCurvature_eq hy hx, ← hA'.starCurvature_eq hy (hx.opposite h)]
  exact congrFun (h.starCurvature (Q.isLocalFrameOn 0) (F 0).isFrame x.1) y

private theorem integrable_starCurvature [MeasurableSpace M] [BorelSpace M] (Q : DataPath M) (t : ℝ)
    {a : M → Fin 3 → ℝ} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) : Integrable
      (starCurvature (Q.isLocalFrameOn t) (Q.datum t).field a) (frameVolume (Q.frame t)) := by
  have hE : IsFrameFamily Q.frame := ⟨_, Q.isLocalFrameOn 0, Q.contMDiff_frame⟩
  exact .of_eval fun k => integrable_frameVolume (Q.isLocalFrameOn t) ((continuous_apply k).comp
    ((hE.starCurvature Q.isSmoothFunctionFamily_direction
      (LargeField.isSmoothFunctionFamily_const ha)).contMDiff t).continuous)

include hF hQf hQ in
private theorem exists_integral_norm_le [MeasurableSpace M] [BorelSpace M] {I : Set ℝ}
    (hI : IsCompact I) {A : ℝ → M → Fin 3 → ℝ} {B : ℝ}
    (hAi : ∀ t ∈ I, Integrable (A t) (frameVolume (Q.frame t)))
    (hAB : ∀ t ∈ I, ∫ y, ‖A t y‖ ∂frameVolume (Q.frame t) ≤ B) :
    ∃ C C' : ℝ, 0 ≤ C ∧ 0 ≤ C' ∧ ∀ t ∈ I, ∀ r, 1 ≤ r → ∀ x,
      IsPath (Q.isLocalFrameOn t) (Q.datum t).field (Q.form t) 0 r (fun _ => x) →
        ∫ y, r * ‖spinorVector (direction (Q.isLocalFrameOn t) (Q.datum t).field y) (x.2 y) -
          Q.form t y‖ ∂frameVolume (Q.frame t) + 1 ≤
        C * ∫ y, -formPath F Q t y ⬝ᵥ (A t y - starCurvature (Q.isLocalFrameOn t)
          (Q.datum t).field x.1 y) ∂frameVolume (Q.frame t) + C' := by
  have hE : IsFrameFamily Q.frame := ⟨_, Q.isLocalFrameOn 0, Q.contMDiff_frame⟩
  have hdir := Q.isSmoothFunctionFamily_direction
  have hl : IsSmoothFunctionFamily fun t y => -formPath F Q t y :=
    (isSmoothFunctionFamily_formPath hF hQ).neg
  obtain ⟨K, c, hc, -, hg⟩ := hF.exists_energy hI
  obtain ⟨κ, hκ, h⟩ := exists_integral_norm_spinorVector_sub_le_family hE hdir.contMDiff
    (fun t y => dotProduct_direction_self (Q.isLocalFrameOn t) (Q.datum t).field
      ((Q.datum t).field_ne_zero y)) hI Q.contMDiff_form
    (LargeField.isSmoothFunctionFamily_const contMDiff_const) hl hc (M := K)
    (fun t ht ε hε => by
      obtain ⟨g, hg1, hg2⟩ := hg ε hε
      refine ⟨-g, hg1.neg, fun y => ?_⟩
      have h1 : (-formPath F Q t y + fun i => frameDeriv (Q.frame t) i (-g) y) = fun i =>
          ((F t).form y fun _ => (F t).frame i y) + frameDeriv (F t).frame i g y := by
        rw [formPath_eq hQ, neg_neg]
        refine funext fun i => congrArg (fun z => ((F t).form y fun _ => (F t).frame i y) + z) ?_
        refine (frameDeriv_clm_apply (Q.frame t) i (-ContinuousLinearMap.id ℝ ℝ)
          (hg1.mdifferentiableAt (by simp))).trans ((frameDeriv_neg_frame i g y).symm.trans ?_)
        exact congrArg (frameDeriv · i g y) (funext₂ fun k x => by rw [hQ, neg_neg])
      rw [h1, hQf]
      exact hg2 t ht y) (exists_volume_le_rpow hF hQf hQ hI)
  obtain ⟨N, hN0, hN⟩ := exists_norm_le_of_isCompact hI (ι := Unit) fun _ => hl
  refine ⟨8 / c, 8 / c * (3 * (N * |B|)) + κ + 1, by positivity, by positivity,
    fun t ht r hr x hx => ?_⟩
  have h1 := h t ht r hr x hx
  have hx1 := isPath_const_iff.1 hx
  have hF := integrable_starCurvature Q t hx1.1.1
  have h2 (y : M) : r * (-formPath F Q t y ⬝ᵥ (Q.form t y -
      spinorVector (direction (Q.isLocalFrameOn t) (Q.datum t).field y) (x.2 y))) =
        -formPath F Q t y ⬝ᵥ (A t y - starCurvature (Q.isLocalFrameOn t) (Q.datum t).field x.1 y) -
          -formPath F Q t y ⬝ᵥ A t y := by
    have h3 : starCurvature (Q.isLocalFrameOn t) (Q.datum t).field x.1 y = -(r • (Q.form t y -
        spinorVector (direction (Q.isLocalFrameOn t) (Q.datum t).field y) (x.2 y))) :=
      funext fun k => (hx1.2.1 y k).trans (by simp [mul_sub])
    rw [h3, sub_neg_eq_add, dotProduct_add, add_sub_cancel_left, dotProduct_smul, smul_eq_mul]
  have h3 : |∫ y, -formPath F Q t y ⬝ᵥ A t y ∂frameVolume (Q.frame t)| ≤ 3 * (N * |B|) := by
    refine (norm_integral_le_of_norm_le (f := fun y => -formPath F Q t y ⬝ᵥ A t y)
      ((hAi t ht).norm.const_mul (3 * N)) (ae_of_all _ fun y =>
        (abs_dotProduct_le (-formPath F Q t y) (A t y)).trans ?_)).trans ?_
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hN () t ht y) (norm_nonneg _))
        (by norm_num)
    · rw [integral_const_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((hAB t ht).trans (le_abs_self B))
        hN0) (by norm_num)
  have h5 : ∫ y, (-formPath F Q t y ⬝ᵥ (A t y - starCurvature (Q.isLocalFrameOn t)
      (Q.datum t).field x.1 y) - -formPath F Q t y ⬝ᵥ A t y) ∂frameVolume (Q.frame t) = _ :=
    integral_sub (integrable_dotProduct (hl.contMDiff t).continuous ((hAi t ht).sub hF))
      (integrable_dotProduct (hl.contMDiff t).continuous (hAi t ht))
  rw [integral_congr_ae (ae_of_all _ h2), h5] at h1
  have h4 := mul_le_mul_of_nonneg_left (neg_le_of_abs_le h3) (by positivity : 0 ≤ 8 / c)
  linarith

include hF hQf hQ in
private theorem exists_bounds [MeasurableSpace M] [BorelSpace M] {I : Set ℝ} (hI : IsCompact I)
    {A : ℝ → M → Fin 3 → ℝ} {τ : ℝ → M → Fin 3 → Fin 3 → ℝ}
    (hA : ∀ t, IsVacuumData (Q.isLocalFrameOn t) (Q.datum t).field (Q.form t) (A t) (τ t))
    (hτ : ∀ t y, Q.form t y ≠ 0 →
      (∃ x, IsVacuumAt (Q.isLocalFrameOn t) (Q.datum t).field (Q.form t) x y) ∧
        ContinuousAt (τ t) y)
    (hAi : ∀ t, Integrable (A t) (frameVolume (Q.frame t))) {B : ℝ}
    (hAB : ∀ t ∈ I, ∫ y, ‖A t y‖ ∂frameVolume (Q.frame t) ≤ B) {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)
    (hpm : ∀ t ∈ I, m t ≤ p t) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C, 0 < C ∧ ∀ t ∈ I, ∀ r, C ≤ r → ∀ x,
      IsPath (Q.isLocalFrameOn t) (Q.datum t).field (Q.form t) 0 r (fun _ => x) →
        let J := ∫ y, r * ‖spinorVector (direction (Q.isLocalFrameOn t) (Q.datum t).field y)
          (x.2 y) - Q.form t y‖ ∂frameVolume (Q.frame t) + 1
        let D (y : M) := A t y - starCurvature (Q.isLocalFrameOn t) (Q.datum t).field x.1 y
        let a := ∫ y, -formPath F Q t y ⬝ᵥ D y ∂frameVolume (Q.frame t)
        let b := ∫ y, -Q.formSpeed (formPath F Q) t y ⬝ᵥ D y ∂frameVolume (Q.frame t)
        |∫ y, ∑ j, ∑ k, Q.strain t y j k * ⟪x.2 y, imQ (Pi.single k 1) * spinorDeriv
            (Q.isLocalFrameOn t) (Q.datum t).field y (x.1 y) (x.2 y)
              (fun i => frameDeriv (Q.frame t) i x.2 y) j⟫ ∂frameVolume (Q.frame t) -
          ∫ y, ∑ j, ∑ k, Q.strain t y j k * τ t y j k ∂frameVolume (Q.frame t)| ≤ δ * J ∧
            -(δ * J) ≤ a ∧ -(δ * J) ≤ b ∧ -(δ * J) ≤ p t * a - b := by
  have hE : IsFrameFamily Q.frame := ⟨_, Q.isLocalFrameOn 0, Q.contMDiff_frame⟩
  have hdir := Q.isSmoothFunctionFamily_direction
  have hn (t : ℝ) (y : M) := dotProduct_direction_self (Q.isLocalFrameOn t) (Q.datum t).field
    ((Q.datum t).field_ne_zero y)
  have hv0 := codifferential_form hF hQf hQ
  have hZ : IsClosed {y | (F 0).field y = 0} :=
    isClosed_eq (F 0).contMDiff.continuous continuous_const
  have hZv : ∀ t ∈ I, ∀ y, Q.form t y = 0 → y ∈ {y | (F 0).field y = 0} := fun t _ y =>
    (form_eq_zero_iff hF hQf t y).1
  have hl : IsSmoothFunctionFamily fun t y => -formPath F Q t y :=
    (isSmoothFunctionFamily_formPath hF hQ).neg
  have hs : IsSmoothFunctionFamily fun t y => -Q.formSpeed (formPath F Q) t y :=
    (Q.contMDiff_formSpeed (isSmoothFunctionFamily_formPath hF hQ)).neg
  have hps : IsSmoothFunctionFamily fun t y => p t • -formPath F Q t y -
      -Q.formSpeed (formPath F Q) t y := ((hp.contMDiff.comp contMDiff_fst).smul hl).sub hs
  obtain ⟨D, k, hk, hD⟩ := exists_volume_le_rpow hF hQf hQ hI
  have hvol := exists_volume_le_sq hF hQf hQ hI
  have h1 := fun (η : ℝ → M → Fin 3 → ℝ) hη hη1 hη2 =>
    exists_le_integral_sub_starCurvature_of_eq_zero hE hdir hn Q.contMDiff_form hv0 hI hvol hA
      (fun t _ => hAi t) hAB hZ hZv (η := η) hη hη1 hη2 hδ
  obtain ⟨C₁, hC₁, h₁⟩ := h1 _ hl (fun t _ => formPath_dotProduct_nonneg hF hQf hQ t)
    fun t _ y hy => neg_eq_zero.2 (formPath_eq_zero hF hQ hy t)
  obtain ⟨C₂, hC₂, h₂⟩ := h1 _ hs (fun t _ y => (formSpeed_dotProduct hF hQf hQ t y).1)
    fun t _ y hy => neg_eq_zero.2 (formSpeed_eq_zero hF hQ hy t)
  obtain ⟨C₃, hC₃, h₃⟩ := h1 _ hps (fun t ht y => by
      have h2 := (formSpeed_dotProduct hF hQf hQ t y).2
      have h3 := formPath_dotProduct_nonneg hF hQf hQ t y
      rw [← formPath_dotProduct hQf hQ] at h2
      rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, sub_nonneg]
      exact h2.trans (mul_le_mul_of_nonneg_right (hpm t ht) h3)) fun t _ y hy => by
    rw [formPath_eq_zero hF hQ hy t, formSpeed_eq_zero hF hQ hy t, neg_zero, smul_zero, sub_zero]
  obtain ⟨C₄, hC₄, h₄⟩ := exists_abs_integral_stress_sub_le_of_eq hE hdir hn Q.contMDiff_form hv0 hI
    hvol hA (fun t _ => hτ t) (fun t ht => by
      have := isFiniteMeasure_frameVolume (Q.isLocalFrameOn t)
      exact (ae_pos_of_rpow (by linarith) (hD t ht)).mono fun y hy h => by simp [h] at hy) hZ hZv
    (S := Q.strain)
    (contMDiff_pi_space.2 fun j => contMDiff_pi_space.2 fun k => Q.contMDiff_strain j k)
    (eventually_nhdsSet_iff_forall.2 fun y hy => eventually_strain_eq hF hQ hy)
  have hC : 0 < C₄ / δ := by positivity
  refine ⟨C₁ + C₂ + C₃ + C₄ + C₄ / δ, by positivity, fun t ht r hr x hx => ?_⟩
  have hi : Integrable
      (fun y => A t y - starCurvature (Q.isLocalFrameOn t) (Q.datum t).field x.1 y)
        (frameVolume (Q.frame t)) :=
    (hAi t).sub (integrable_starCurvature Q t (isPath_const_iff.1 hx).1.1)
  have hr0 : 0 < r := by linarith
  refine ⟨(h₄ t ht r (by linarith) x hx).trans (mul_le_mul_of_nonneg_right ?_ ?_),
    h₁ t ht r (by linarith) x hx, h₂ t ht r (by linarith) x hx,
    (h₃ t ht r (by linarith) x hx).trans_eq ?_⟩
  · rw [div_le_iff₀ hr0, ← div_le_iff₀' hδ]
    linarith
  · exact add_nonneg (integral_nonneg fun y => by positivity) zero_le_one
  · rw [← integral_const_mul, ← integral_sub ((integrable_dotProduct (hl.contMDiff t).continuous
      hi).const_mul _) (integrable_dotProduct (hs.contMDiff t).continuous hi)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]

private theorem integral_neg_dotProduct [MeasurableSpace M] [BorelSpace M] {A : M → Fin 3 → ℝ}
    {t : ℝ} (hA : Integrable A (frameVolume (Q.frame t))) {a η : M → Fin 3 → ℝ}
    (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) (hη : Continuous η) :
    ∫ y, -η y ⬝ᵥ (A y - starCurvature (Q.isLocalFrameOn t) (Q.datum t).field a y)
        ∂frameVolume (Q.frame t) =
      ∫ y, η y ⬝ᵥ (starCurvature (Q.isLocalFrameOn t) (Q.datum t).field a y -
        starCurvature (Q.isLocalFrameOn t) (Q.datum t).field 0 y) ∂frameVolume (Q.frame t) -
      ∫ y, η y ⬝ᵥ (A y - starCurvature (Q.isLocalFrameOn t) (Q.datum t).field 0 y)
        ∂frameVolume (Q.frame t) := by
  have i1 := integrable_starCurvature Q t ha
  have i2 := integrable_starCurvature Q t (a := 0) contMDiff_const
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_)) (integral_sub
    (integrable_dotProduct hη (i1.sub i2)) (integrable_dotProduct hη (hA.sub i2)))
  simp only [neg_dotProduct, dotProduct_sub]
  ring

include hF hQf hQ in
private theorem eventually_slope_mem_Icc [MeasurableSpace M] [BorelSpace M]
    {A : ℝ → M → Fin 3 → ℝ} {τ : ℝ → M → Fin 3 → Fin 3 → ℝ}
    (hA : ∀ t, IsVacuumData (Q.isLocalFrameOn t) (Q.datum t).field (Q.form t) (A t) (τ t))
    (hτ : ∀ t y, Q.form t y ≠ 0 →
      (∃ x, IsVacuumAt (Q.isLocalFrameOn t) (Q.datum t).field (Q.form t) x y) ∧
        ContinuousAt (τ t) y)
    (hAi : ∀ t, Integrable (A t) (frameVolume (Q.frame t))) {c : ℝ → ℝ}
    (hc : ∀ t, c t = -(4 * Real.pi)⁻¹ * ∫ y, formPath F Q t y ⬝ᵥ (A t y -
        starCurvature (Q.isLocalFrameOn t) (Q.datum t).field 0 y) ∂frameVolume (Q.frame t))
    (hc' : ∀ t, HasDerivAt c (-(4 * Real.pi)⁻¹ * (∫ y, Q.formSpeed (formPath F Q) t y ⬝ᵥ (A t y -
        starCurvature (Q.isLocalFrameOn t) (Q.datum t).field 0 y) ∂frameVolume (Q.frame t) -
      2 * ∫ y, ∑ j, ∑ k, Q.strain t y j k * τ t y j k ∂frameVolume (Q.frame t))) t) {a b B ε : ℝ}
    (hAB : ∀ t ∈ Icc a b, ∫ y, ‖A t y‖ ∂frameVolume (Q.frame t) ≤ B) (hε : 0 < ε) {S : Set ℤ}
    (hS : S.Finite) :
    ∀ᶠ r in atTop, ∀ t ∈ Icc a b, ∀ x,
        let D := (Q.scale r).datum t
        IsStationary D.isLocalFrameOn D.field D.perturbation x →
          ∀ T ∈ FarTopology.InstantonClosed.symmOps _, ‖T - D.zeroPart x‖ ≤ 1 →
            ∀ j, D.HasFlow T j → ∀ k ∈ S,
              let w := (Q.scale r).levelAt (fun _ => (Real.pi * r)⁻¹) c t x (j - k)
              0 ≤ w t + ε ∧ deriv w t ∈ Icc (-(ε * (w t + 1))) (m t * w t + ε * (w t + 1)) := by
  have hl := isSmoothFunctionFamily_formPath hF hQ
  have hs : IsSmoothFunctionFamily fun t y => Q.formSpeed (formPath F Q) t y :=
    Q.contMDiff_formSpeed hl
  have hdl := frameCurl_formPath hQf hQ
  have hI := isCompact_Icc (a := a) (b := b)
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn a b (fun t => m t + ε / 4)
    (hF.continuous_rate.add continuous_const).continuousOn (ε / 4) (by positivity)
  obtain ⟨P, hP⟩ := hI.exists_bound_of_continuousOn q.continuous.continuousOn
  obtain ⟨C, C', hC, hC', hJ⟩ := exists_integral_norm_le hF hQf hQ hI (fun t _ => hAi t) hAB
  obtain ⟨δ, hδ, halg⟩ := exists_slope_mem_Icc hC hC' (abs_nonneg P) hε
  obtain ⟨C₁, hC₁, h₁⟩ := exists_bounds hF hQf hQ hI hA hτ hAi hAB (p := fun t => q.eval t)
    (q.contDiff_aeval ∞) (fun t ht => by linarith [abs_lt.1 (hq t ht)]) hδ
  obtain ⟨C₂, hC₂, h₂⟩ := Q.exists_abs_levelAt_sub_le hl hdl hI
    (exists_volume_le_sq hF hQf hQ hI) hS c
  have h3 : Tendsto (fun r : ℝ => C₂ * r ^ (-(1 / 24) : ℝ)) atTop (𝓝 (C₂ * 0)) :=
    (tendsto_rpow_neg_atTop (by norm_num)).const_mul C₂
  filter_upwards [eventually_ge_atTop (1 + C₁ + C₂), h3.eventually_le_const (u := δ) (by simpa)]
    with r hr h3 t ht x D hx T hT hTZ j hj k hk w
  have hr0 : 0 < r := by linarith
  set φ : M → ℍ[ℝ] := (√r)⁻¹ • x.2 with hφ
  have hx1 : IsPath (Q.isLocalFrameOn t) (Q.datum t).field (Q.form t) 0 r fun _ => (x.1, φ) := by
    have h4 : D.perturbation = LargeField.perturbation (Q.form t) 0 r :=
      funext fun _ => Prod.ext
        (funext fun y => funext fun k => (sub_zero (r * Q.form t y k)).symm) rfl
    exact isPath_of_isStationary hr0 (h4 ▸ hx)
  have h4 := hJ t ht r (by linarith) _ hx1
  have h5 := h₁ t ht r (by linarith) _ hx1
  have h6 : |w t - c t - (4 * Real.pi)⁻¹ * ∫ y, formPath F Q t y ⬝ᵥ (starCurvature
      (Q.isLocalFrameOn t) (Q.datum t).field x.1 y - starCurvature (Q.isLocalFrameOn t)
        (Q.datum t).field 0 y) ∂frameVolume (Q.frame t)| ≤ _ :=
    h₂ r (by linarith) t ht x hx T hT hTZ j hj k hk
  have h7 := (Q.hasDerivAt_levelAt_scale hl hdl hr0 hx hφ (hc' t) (j - k)).deriv
  have h9 := integral_neg_dotProduct (hAi t) hx.smooth.1 (hl.contMDiff t).continuous
  have h10 := integral_neg_dotProduct (hAi t) hx.smooth.1 (hs.contMDiff t).continuous
  dsimp only at h4 h5
  have hJ0 : 0 ≤ ∫ y, r * ‖spinorVector (direction (Q.isLocalFrameOn t) (Q.datum t).field y) (φ y) -
      Q.form t y‖ ∂frameVolume (Q.frame t) + 1 :=
    add_nonneg (integral_nonneg fun y => by positivity) zero_le_one
  have h8 : |w t - (4 * Real.pi)⁻¹ * ∫ y, -formPath F Q t y ⬝ᵥ (A t y -
      starCurvature (Q.isLocalFrameOn t) (Q.datum t).field x.1 y) ∂frameVolume (Q.frame t)| ≤ _ :=
    ((congrArg abs (by rw [h9, hc]; ring)).trans_le h6).trans (mul_le_mul_of_nonneg_right h3 hJ0)
  have h11 := halg _ _ _ _ (w t) (q.eval t) (m t) hJ0 h4 h8 h5.2.1 h5.2.2.1 h5.2.2.2 h5.1
    ((hP t ht).trans (le_abs_self P)) (by linarith [abs_lt.1 (hq t ht)])
      (by linarith [abs_lt.1 (hq t ht)])
  refine ⟨h11.1, ?_⟩
  convert h11.2 using 1
  refine h7.trans ?_
  rw [h10]
  ring

end

variable [ConnectedSpace M]

/-- **The slopes of the levels** along a growing path: the levels grow, at the rate `m` at most, up
to small errors. -/
theorem IsGrowing.exists_isZeroEnergy_slope (hF : IsGrowing F m) {Q : DataPath M}
    (hQf : ∀ t, Q.form t = (F t).field) (hQ : ∀ t k x, Q.frame t k x = -(F t).frame k x) {c₀ : ℝ}
    (hc₀ : (F 0).IsZeroEnergy Q.direction c₀) :
    ∃ c : ℝ → ℝ, ContDiff ℝ 1 c ∧ (∀ t, (F t).IsZeroEnergy Q.direction (c t)) ∧
      ∀ S : Set ℤ, S.Finite → ∀ a b ε, 0 < ε → ∀ᶠ r in atTop, ∀ t ∈ Icc a b, ∀ x,
        let D := (Q.scale r).datum t
        IsStationary D.isLocalFrameOn D.field D.perturbation x →
          ∀ T ∈ FarTopology.InstantonClosed.symmOps _, ‖T - D.zeroPart x‖ ≤ 1 →
            ∀ j, D.HasFlow T j → ∀ k ∈ S,
              let w := (Q.scale r).levelAt (fun _ => (Real.pi * r)⁻¹) c t x (j - k)
              0 ≤ w t + ε ∧ deriv w t ∈ Icc (-(ε * (w t + 1))) (m t * w t + ε * (w t + 1)) := by
  borelize M
  have hE : IsFrameFamily Q.frame := ⟨_, Q.isLocalFrameOn 0, Q.contMDiff_frame⟩
  have hl := isSmoothFunctionFamily_formPath hF hQ
  have hdl := frameCurl_formPath hQf hQ
  obtain ⟨A, τ, hA, hτ⟩ := exists_isVacuumData hE Q.isSmoothFunctionFamily_direction
    (fun t y => dotProduct_direction_self (Q.isLocalFrameOn t) (Q.datum t).field
      ((Q.datum t).field_ne_zero y)) Q.contMDiff_form (codifferential_form hF hQf hQ)
  have hA0 := integrable_of_isZeroEnergy hF hQf hQ (hA 0) (fun y hy => (hτ 0 y hy).1) hc₀
  have hz : frameVolume (Q.frame 0) {y | Q.form 0 y = 0} = 0 := by
    have h := ae_iff.1 hF.hasMildZeros.ae_ne_zero
    simpa only [frameVolume_eq hQ, ← hQf, not_not] using h
  have h0 (t : ℝ) (y : M) (hy : Q.form t y = 0) : ∃ μ : ℝ → ℝ, ∀ᶠ z in 𝓝 y, ∀ s,
      formPath F Q s z = μ s • formPath F Q 0 z ∧ ∀ i, Q.frame s i z = μ s • Q.frame 0 i z := by
    obtain ⟨μ, -, h⟩ := exists_eventually_eq_smul hF hQ ((form_eq_zero_iff hF hQf t y).1 hy)
    exact ⟨μ, h.mono fun z hz s => ⟨(hz s).1, (hz s).2.2⟩⟩
  obtain ⟨hAi, hE1, hE2⟩ := Q.contDiff_integral_sub_starCurvature_zero hl hdl hA hA0 hz h0
  refine ⟨_, contDiff_const.mul hE1, fun t => isZeroEnergy hQf hQ (hA t) (hAi t),
    fun S hS a b ε hε => ?_⟩
  obtain ⟨B, hB⟩ := Q.exists_integral_norm_le hl hdl h0 hA hA0 hz (isCompact_Icc (a := a) (b := b))
  exact eventually_slope_mem_Icc hF hQf hQ hA (fun t y hy => ⟨(hτ t y hy).1,
    (hτ t y hy).2.2.continuousAt.comp (f := fun y => (t, y)) (by fun_prop)⟩) hAi (fun _ => rfl)
      (fun t => hE2 t ▸ (hE1.differentiable (by simp) t).hasDerivAt.const_mul _) hB hε hS

/-- **Reducible zeros have large degrees** along a growing path, for large multiples of the
fields. -/
theorem IsGrowing.eventually_hasHighReducibles (hF : IsGrowing F m) {Q : DataPath M}
    (hQf : ∀ t, Q.form t = (F t).field) (hQ : ∀ t k x, Q.frame t k x = -(F t).frame k x)
    {I : Set ℝ} (hI : IsCompact I) :
    ∀ᶠ r in atTop, ∀ t ∈ I, ((Q.scale r).datum t).HasHighReducibles ⌊r⌋ := by
  borelize M
  have hl := isSmoothFunctionFamily_formPath hF hQ
  let f (t : ℝ) : ℝ := ∫ y, -formPath F Q t y ⬝ᵥ Q.form t y ∂frameVolume (Q.frame t)
  have hf0 (t : ℝ) : 0 < f t := by
    have h1 := (hF.hasMildZeros_apply t).integral_density_pos
    rwa [frameVolume_eq hQ, ← funext (formPath_dotProduct hQf hQ t)] at h1
  have hf : Continuous f := by
    have h1 (t : ℝ) := integral_frameVolume_eq_integral_frameRatio_smul (Q.isLocalFrameOn 0)
      (Q.isLocalFrameOn t) fun y => -formPath F Q t y ⬝ᵥ Q.form t y
    have h2 : Continuous fun p : ℝ × M => frameRatio (Q.isLocalFrameOn 0) (Q.frame p.1) p.2 :=
      (Continuous.matrix_det (continuous_matrix fun i j =>
        (Q.contMDiff_frameMatrix 0 i j).continuous)).abs.inv₀ fun p => abs_ne_zero.2
          (isUnit_det_frameMatrix (Q.isLocalFrameOn 0) (Q.isLocalFrameOn p.1) p.2).ne_zero
    simp only [f, h1]
    exact continuous_integral_frameVolume (Q.isLocalFrameOn 0)
      (h2.smul (hl.continuous.neg.dotProduct Q.contMDiff_form.continuous))
  obtain ⟨κ, hκ, h1⟩ : ∃ κ > 0, ∀ t ∈ I, κ ≤ f t := by
    rcases I.eq_empty_or_nonempty with rfl | hI0
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨t₀, -, h⟩ := hI.exists_isMinOn hI0 hf.continuousOn
      exact ⟨f t₀, hf0 t₀, fun t ht => h ht⟩
  obtain ⟨C, hC⟩ := Q.exists_hasHighReducibles_of_zeros Q.contMDiff_form hl
    (frameCurl_formPath hQf hQ) hI (exists_volume_le_sq hF hQf hQ hI) hκ fun t ht => by
      rw [← neg_le_neg_iff, neg_neg, ← integral_neg]
      simpa only [← neg_dotProduct] using h1 t ht
  filter_upwards [eventually_ge_atTop C] with r hr t ht
  exact hC t ht r hr (Q.scale r) t rfl rfl rfl

end SeibergWitten.HeegaardPlug
