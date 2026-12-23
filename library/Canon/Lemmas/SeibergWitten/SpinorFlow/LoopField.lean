/-
Fields in a linear tube that are multiples of a fixed field on the planes.
-/
import Canon.Lemmas.EmbeddedContact.Ends.LoopNorm
import Canon.Lemmas.Manifold.AngularForm.ParametricIntegral
import Canon.Lemmas.SeibergWitten.VortexLine.TubeMode

/-!
# Loops as fields in a linear tube

A loop `b` in the plane and a field `m` on the plane give the field `b m` in a linear tube, cut off
near its boundary. Its adjoint sends a field to its parts along `m` on the planes.

## Main definitions

* `SeibergWitten.VortexLine.LinearTube.loopField`: the field.
* `SeibergWitten.VortexLine.LinearTube.loopPart`: the adjoint.

## Main results

* `SeibergWitten.VortexLine.LinearTube.inner_loopPart`: they are adjoint.
* `SeibergWitten.VortexLine.LinearTube.norm_sq_le_of_pull`: a bound for the square mean.
* `SeibergWitten.VortexLine.LinearTube.norm_loopPart_sub_le`: an estimate for the parts along `m`.
-/

open Complex Manifold MeasureTheory FurtherProofs.MonopoleKnot
open EmbeddedContact.Ends (loops contDiff_loop periodic_loop inner_eq_integral)
open FarTopology.InstantonClosed (FrameFields)
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexLine

/-- The first parts as pairs of quaternions. -/
def firstPair : EuclideanSpace ℂ (Fin 2) →L[ℝ] SpinorPair :=
  pairEquiv.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ _)

theorem firstPart_firstPair (x : EuclideanSpace ℂ (Fin 2)) : firstPart (firstPair x) = x :=
  firstPart_pairValue x 0

/-- The inner product of a pair with a first part. -/
theorem inner_firstPair (V : SpinorPair) (x : EuclideanSpace ℂ (Fin 2)) :
    ⟪V, firstPair x⟫ = (inner ℂ (firstPart V) x).re := by
  have h1 := norm_add_sq_real V (firstPair x)
  have h2 := norm_add_sq (𝕜 := ℂ) (firstPart V) x
  have h0 : firstPair x = pairValue x 0 := rfl
  have h3 : V + pairValue x 0 = pairValue (firstPart V + x) (secondPart V) := by
    have := pairValue_add_smul (firstPart V) (secondPart V) x 0 1
    rwa [pairValue_parts, one_smul, ofReal_one, one_smul, smul_zero, add_zero] at this
  rw [h0, h3, norm_pairValue_sq, norm_pairValue_sq, norm_zero, ← norm_parts_sq V, h2] at h1
  change _ = RCLike.re (inner ℂ (firstPart V) x)
  rw [h0]
  linarith

theorem firstPart_smul (c : ℝ) (V : SpinorPair) : firstPart (c • V) = c • firstPart V :=
  congrArg Prod.fst (map_smul pairEquiv.symm c V)

theorem firstPart_add (V W : SpinorPair) : firstPart (V + W) = firstPart V + firstPart W :=
  congrArg Prod.fst (map_add pairEquiv.symm V W)

private theorem mul_inner_eq (r χ : ℝ) (s : ℂ) (x y : EuclideanSpace ℂ (Fin 2)) :
    r * ⟪s, inner ℂ x (χ • y)⟫ = (inner ℂ y ((r * χ) • s • x)).re := by
  simp only [inner_smul_right_eq_smul, Complex.inner]
  rw [← inner_conj_symm x y]
  generalize inner ℂ y x = c
  simp
  ring

namespace LinearTube

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (T : LinearTube e) (ρ : ℝ) {m m' : ℂ → EuclideanSpace ℂ (Fin 2)} {p : ℝ × ℂ}

/-- The multiples of a field on the plane in the tube. -/
theorem firstField_smul (s : ℝ → ℂ) (p : ℝ × ℂ) : T.firstField ρ (fun t => s t • m) p =
    firstPair ((ρ * T.cutoff p.2 : ℝ) • s p.1 • m (ρ * p.2)) :=
  (map_smul firstPair (ρ * T.cutoff p.2 : ℝ) (s p.1 • m (ρ * p.2))).symm

/-- A smooth function cut off in the tube. -/
theorem contDiff_cutoff_smul_pull {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : Y → W}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, W) ∞ f) : ContDiff ℝ ∞ fun p => T.cutoff p.2 • T.pull f p := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  rcases lt_or_ge ‖p.2‖ T.radius with h | h
  · have h1 := contMDiffAt_iff_contDiffAt.1 (hf.contMDiffAt.comp p (contMDiffAt h))
    refine ((T.contDiff_cutoff.contDiffAt.comp p contDiffAt_snd).smul h1).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt h] with p' hp'
    rw [T.pull_apply hp']
    rfl
  · refine (contDiffAt_const (c := (0 : W))).congr_of_eventuallyEq ?_
    have h1 : 2 * T.radius / 3 < ‖p.2‖ := by linarith [T.radius_pos]
    filter_upwards [(isOpen_lt continuous_const (by fun_prop : Continuous fun p : ℝ × ℂ =>
      ‖p.2‖)).mem_nhds h1] with p' hp'
    rw [T.cutoff_eq_zero (le_of_lt hp'), zero_smul]

variable (m) in
/-- The products in the definition of the part of a field along `m`. -/
private def partTerm (V : Y → SpinorPair) (p : ℝ × ℂ) : ℂ :=
  inner ℂ (m (ρ * p.2)) (T.cutoff p.2 • firstPart (T.pull V (T.period * p.1, p.2)))

private theorem partTerm_eq_zero {V : Y → SpinorPair} {t : ℝ} {z : ℂ} (h : T.radius ≤ ‖z‖) :
    T.partTerm ρ m V (t, z) = 0 := by
  rw [partTerm, T.cutoff_eq_zero (by linarith [T.radius_pos]), zero_smul, inner_zero_right]

theorem pull_add {W : Type*} [NormedAddCommGroup W] (f g : Y → W) :
    T.pull (f + g) = T.pull f + T.pull g :=
  Set.indicator_add' _ _ _

theorem pull_smul {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (r : ℝ) (f : Y → W) :
    T.pull (r • f) = r • T.pull f :=
  Set.indicator_const_smul _ r _

section Field

variable [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)

/-- The field `b m` in the tube, for a loop `b` in the plane. -/
def loopField (hm : ContDiff ℝ ∞ m) : loops →ₗ[ℝ] FrameFields he SpinorPair where
  toFun b := .mk he (T.extend (T.firstField ρ fun t => (b : ℝ → ℂ) (t / T.period) • m)) <| by
    have h := T.radius_pos
    refine T.contMDiff_extend he (d := 2 * T.radius / 3) ?_ (fun t z => ?_) (by linarith)
      fun p hp => ?_
    · have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => (b : ℝ → ℂ) (p.1 / T.period) :=
        (contDiff_loop b).comp (contDiff_fst.div_const _)
      have h2 : ContDiff ℝ ∞ fun p : ℝ × ℂ => m (ρ * p.2) :=
        hm.comp (contDiff_const.mul contDiff_snd)
      rw [funext (T.firstField_smul ρ _)]
      exact firstPair.contDiff.comp ((contDiff_const.mul (T.contDiff_cutoff.comp contDiff_snd)).smul
        (h1.smul h2))
    · rw [firstField_smul, firstField_smul, add_div, div_self T.period_pos.ne', periodic_loop b]
    · rw [firstField_smul, T.cutoff_eq_zero hp, mul_zero, zero_smul, map_zero]
  map_add' b c := FrameFields.ext' <| funext fun y => by
    rw [FrameFields.coe_add, Pi.add_apply, FrameFields.coe_mk, FrameFields.coe_mk,
      FrameFields.coe_mk]
    unfold extend
    split_ifs with h
    · simp only [firstField_smul, ← map_add, ← smul_add, ← add_smul]
      rfl
    · exact (add_zero 0).symm
  map_smul' r b := FrameFields.ext' <| funext fun y => by
    rw [FrameFields.coe_smul, Pi.smul_apply, FrameFields.coe_mk, FrameFields.coe_mk]
    unfold extend
    split_ifs with h
    · simp only [firstField_smul, ← map_smul]
      rw [RingHom.id_apply, smul_comm r, ← smul_assoc r]
      rfl
    · exact (smul_zero _).symm

variable {he} {hm : ContDiff ℝ ∞ m} {b : loops}

/-- The values of the field in the tube. -/
theorem loopField_apply (hp : ‖p.2‖ < T.radius) : T.loopField ρ he hm b (T p) =
    firstPair ((ρ * T.cutoff p.2 : ℝ) • (b : ℝ → ℂ) (p.1 / T.period) • m (ρ * p.2)) := by
  refine (T.extend_apply (fun t z => ?_) hp).trans (T.firstField_smul ρ _ p)
  rw [firstField_smul, firstField_smul, add_div, div_self T.period_pos.ne', periodic_loop b]

theorem loopField_eq_zero {y : Y} (hy : y ∉ T.image T.radius) : T.loopField ρ he hm b y = 0 :=
  T.extend_eq_zero hy

omit [T2Space Y] in
private theorem contDiff_partTerm (hm : ContDiff ℝ ∞ m) (V : FrameFields he SpinorPair) :
    ContDiff ℝ ∞ (T.partTerm ρ m V) := by
  have h1 := (T.contDiff_cutoff_smul_pull V.contMDiff).comp
    ((contDiff_const (c := T.period)).mul contDiff_fst |>.prodMk contDiff_snd)
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℂ => m (ρ * p.2) := hm.comp (contDiff_const.mul contDiff_snd)
  have h3 := h2.inner ℂ (contDiff_firstPart.comp h1)
  simp only [Function.comp_def, firstPart_smul] at h3
  exact h3

omit [T2Space Y] in
private theorem integrable_partTerm (hm : ContDiff ℝ ∞ m) (V : FrameFields he SpinorPair) (t : ℝ) :
    Integrable fun z => T.partTerm ρ m V (t, z) :=
  ((contDiff_partTerm T ρ hm V).continuous.comp (by fun_prop : Continuous fun z : ℂ =>
    (t, z))).integrable_of_hasCompactSupport (.intro (isCompact_closedBall 0 T.radius)
      fun z hz => partTerm_eq_zero T ρ (not_le.1 fun h => hz (mem_closedBall_zero_iff.2 h)).le)

variable (he) in
/-- The part of a field along `m` in the tube, the adjoint of `loopField`. -/
def loopPart (hm : ContDiff ℝ ∞ m) : FrameFields he SpinorPair →ₗ[ℝ] loops where
  toFun V := ⟨fun t => (T.period * ρ) • ∫ z, T.partTerm ρ m V (t, z), ContDiff.const_smul _ <|
      contDiffOn_univ.1 <| AngularForm.contDiffOn_integral (f := fun t z => T.partTerm ρ m V (t, z))
        (R := fun _ => T.radius) isOpen_univ (contDiff_partTerm T ρ hm V).contDiffOn
        continuousOn_const fun t _ z hz => (not_le.1 fun h => hz (partTerm_eq_zero T ρ h)).le,
    fun t => by simp only [partTerm, mul_add, mul_one, pull_add_period]⟩
  map_add' V W := Subtype.ext <| funext fun t => by
    rw [Submodule.coe_add, Pi.add_apply]
    dsimp only
    rw [← smul_add, ← integral_add (integrable_partTerm T ρ hm V t)
      (integrable_partTerm T ρ hm W t)]
    congr 2
    funext z
    rw [FrameFields.coe_add, partTerm, pull_add, Pi.add_apply, firstPart_add, smul_add,
      inner_add_right]
    rfl
  map_smul' r V := Subtype.ext <| funext fun t => by
    rw [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply]
    dsimp only
    rw [smul_comm r, ← integral_smul r]
    congr 2
    funext z
    rw [FrameFields.coe_smul, partTerm, pull_smul, Pi.smul_apply, firstPart_smul, smul_comm _ r,
      inner_smul_right_eq_smul]
    rfl

omit [T2Space Y] in
theorem loopPart_apply (V : FrameFields he SpinorPair) (t : ℝ) :
    (T.loopPart ρ he hm V : ℝ → ℂ) t = (T.period * ρ) • ∫ z, inner ℂ (m (ρ * z))
      (T.cutoff z • firstPart (T.pull V (T.period * t, z))) := rfl

variable [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The part along `m` is the adjoint of the field. -/
theorem inner_loopPart (V : FrameFields he SpinorPair) :
    ⟪T.loopPart ρ he hm V, b⟫ = ⟪V, T.loopField ρ he hm b⟫ := by
  have h1 := T.sq_mul_integral_eq he (f := fun y => ⟪V y, T.loopField ρ he hm b y⟫)
    (V.contMDiff.continuous.inner (T.loopField ρ he hm b).contMDiff.continuous) (fun y hy => by
      rw [T.loopField_eq_zero ρ hy, inner_zero_right]) 1
  rw [one_pow, one_mul] at h1
  rw [FrameFields.inner_def, h1, inner_eq_integral]
  have h2 := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) (fun t => ∫ z : ℂ,
    T.pull (fun y => ⟪V y, T.loopField ρ he hm b y⟫) (t, z / (1 : ℝ))) T.period
  rw [mul_zero, mul_one] at h2
  rw [← h2, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [loopPart_apply, real_inner_smul_left, smul_eq_mul, mul_assoc]
  congr 1
  rw [real_inner_comm]
  refine (congrArg (ρ * ·) (integral_inner (𝕜 := ℝ) (integrable_partTerm T ρ hm V t)
    ((b : ℝ → ℂ) t)).symm).trans ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [ofReal_one, div_one]
  by_cases h : ‖z‖ < T.radius
  · rw [T.pull_apply h, T.loopField_apply ρ h, partTerm, T.pull_apply h,
      mul_div_cancel_left₀ _ T.period_pos.ne']
    exact (mul_inner_eq _ _ _ _ _).trans (inner_firstPair _ _).symm
  · rw [partTerm_eq_zero T ρ (not_lt.1 h), inner_zero_right, mul_zero, pull,
      Set.indicator_of_notMem (s := {p : ℝ × ℂ | ‖p.2‖ < T.radius}) h]

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The part along `m` in lengths `ρ⁻¹`. -/
theorem loopPart_eq (hρ : 0 < ρ) (V : FrameFields he SpinorPair) (t : ℝ) :
    (T.loopPart ρ he hm V : ℝ → ℂ) t = (T.period / ρ) • ∫ z, inner ℂ (m z)
      (T.cutoff (z / ρ) • firstPart (T.pull V (T.period * t, z / ρ))) := by
  have h := integral_comp_div (fun z => inner ℂ (m (ρ * z))
    (T.cutoff z • firstPart (T.pull V (T.period * t, z)))) ρ
  simp only [mul_div_cancel₀ _ (ofReal_ne_zero.2 hρ.ne')] at h
  rw [h, smul_smul, loopPart_apply]
  congr 1
  field_simp

/-- A bound for the norm of a field in the tube. -/
theorem norm_sq_le_of_pull (hρ : 0 < ρ) {V : FrameFields he SpinorPair}
    (h0 : ∀ y ∉ T.image T.radius, V y = 0) {Ψ : ℂ → ℝ} (hΨ : Integrable fun z => Ψ z ^ 2)
    (h : ∀ t z, ‖z‖ < ρ * T.radius → ‖V (T (T.period * t, z / ρ))‖ ≤ ρ * ‖(b : ℝ → ℂ) t‖ * Ψ z) :
    ‖V‖ ^ 2 ≤ T.period * (∫ z, Ψ z ^ 2) * ‖b‖ ^ 2 := by
  have h1 := T.sq_mul_integral_eq he (f := fun y => ‖V y‖ ^ 2) (V.contMDiff.continuous.norm.pow 2)
    (fun y hy => by rw [h0 y hy, norm_zero, zero_pow two_ne_zero]) ρ
  have h2 := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) (fun t => ∫ z : ℂ,
    T.pull (fun y => ‖V y‖ ^ 2) (t, z / ρ)) T.period
  rw [mul_zero, mul_one, ← h1] at h2
  have h3 : ‖V‖ ^ 2 = ∫ y, ‖V y‖ ^ 2 ∂frameVolume e := by
    rw [← real_inner_self_eq_norm_sq, FrameFields.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  have h4 : ∀ t, ∫ z : ℂ, T.pull (fun y => ‖V y‖ ^ 2) (T.period * t, z / ρ) ≤
      ρ ^ 2 * (∫ z, Ψ z ^ 2) * ‖(b : ℝ → ℂ) t‖ ^ 2 := fun t => by
    rw [mul_right_comm, ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun z => Set.indicator_nonneg
      (fun _ _ => sq_nonneg _) _) (hΨ.const_mul _) (ae_of_all _ fun z => ?_)
    have hz : ‖z / (ρ : ℂ)‖ = ‖z‖ / ρ := by rw [norm_div, norm_real, Real.norm_of_nonneg hρ.le]
    by_cases h5 : ‖z‖ < ρ * T.radius
    · have h6 : ‖z / (ρ : ℂ)‖ < T.radius := by rwa [hz, div_lt_iff₀' hρ]
      dsimp only
      rw [T.pull_apply h6, ← mul_pow, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (h t z h5) 2
    · have h6 : ¬‖z / (ρ : ℂ)‖ < T.radius := by rwa [hz, div_lt_iff₀' hρ]
      dsimp only
      rw [pull, Set.indicator_of_notMem (s := {p : ℝ × ℂ | ‖p.2‖ < T.radius}) h6]
      positivity
  have h5 : ∫ t in (0 : ℝ)..1, ∫ z : ℂ, T.pull (fun y => ‖V y‖ ^ 2) (T.period * t, z / ρ) ≤
      ρ ^ 2 * (∫ z, Ψ z ^ 2) * ‖b‖ ^ 2 := by
    rw [EmbeddedContact.Ends.norm_sq_eq_integral, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    refine integral_mono_of_nonneg (ae_of_all _ fun t => integral_nonneg fun z =>
      Set.indicator_nonneg (fun _ _ => sq_nonneg _) _) ?_ (ae_of_all _ h4)
    exact (((contDiff_loop b).continuous.norm.pow 2).const_mul _).integrableOn_Ioc
  rw [h3, ← mul_le_mul_iff_right₀ (pow_pos hρ 2), ← h2, smul_eq_mul]
  refine (mul_le_mul_of_nonneg_left h5 T.period_pos.le).trans_eq (by ring)

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- An approximation of the part of a field in the tube along `m`. -/
theorem norm_loopPart_sub_le (hρ : 0 < ρ) {V : FrameFields he SpinorPair} {t c : ℝ} (hc : 0 ≤ c)
    {G : ℂ → EuclideanSpace ℂ (Fin 2)} {Ψ : ℂ → ℝ}
    (hG : Integrable fun z => inner ℂ (m z) (T.cutoff (z / ρ) • G z)) (hΨ0 : ∀ z, 0 ≤ Ψ z)
    (hΨ : Integrable fun z => ‖m z‖ * Ψ z) (h : ∀ z, ‖z‖ < ρ * T.radius →
      ‖firstPart (V (T (T.period * t, z / ρ))) - (ρ : ℂ) • G z‖ ≤ c * Ψ z) :
    ‖(T.loopPart ρ he hm V : ℝ → ℂ) t - T.period • ∫ z, inner ℂ (m z) (T.cutoff (z / ρ) • G z)‖ ≤
      T.period / ρ * (c * ∫ z, ‖m z‖ * Ψ z) := by
  have h1 : Integrable fun z : ℂ => inner ℂ (m z)
      (T.cutoff (z / ρ) • firstPart (T.pull V (T.period * t, z / ρ))) := by
    have := (integrable_partTerm T ρ hm V t).comp_smul (inv_ne_zero hρ.ne')
    refine this.congr (ae_of_all _ fun z => ?_)
    have h2 : ρ⁻¹ • z = z / ρ := by rw [real_smul, ofReal_inv, div_eq_inv_mul]
    simp only [partTerm, h2, mul_div_cancel₀ _ (ofReal_ne_zero.2 hρ.ne')]
  have h2 : T.period • ∫ z, inner ℂ (m z) (T.cutoff (z / ρ) • G z) =
      (T.period / ρ) • ∫ z, (ρ : ℂ) * inner ℂ (m z) (T.cutoff (z / ρ) • G z) := by
    rw [integral_const_mul, ← real_smul, smul_smul, div_mul_cancel₀ _ hρ.ne']
  rw [T.loopPart_eq ρ hρ, h2, ← smul_sub, ← integral_sub h1 (hG.const_mul _), norm_smul,
    Real.norm_of_nonneg (div_pos T.period_pos hρ).le, ← integral_const_mul c]
  refine mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le (hΨ.const_mul c)
    (ae_of_all _ fun z => ?_)) (div_pos T.period_pos hρ).le
  rw [← inner_smul_right, ← inner_sub_right, smul_comm (ρ : ℂ), ← smul_sub]
  have hz : ‖z / (ρ : ℂ)‖ = ‖z‖ / ρ := by rw [norm_div, norm_real, Real.norm_of_nonneg hρ.le]
  by_cases h3 : ‖z‖ < ρ * T.radius
  · rw [T.pull_apply (by rwa [hz, div_lt_iff₀' hρ])]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [norm_smul, Real.norm_of_nonneg (T.cutoff_mem_Icc _).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (T.cutoff_mem_Icc _).2).trans (h z h3)
  · rw [T.cutoff_eq_zero, zero_smul, inner_zero_right, norm_zero]
    · exact mul_nonneg hc (mul_nonneg (norm_nonneg _) (hΨ0 z))
    · rw [hz]
      have := (le_div_iff₀' hρ).2 (not_lt.1 h3)
      linarith [T.radius_pos]

end Field

end LinearTube

end SeibergWitten.VortexLine
