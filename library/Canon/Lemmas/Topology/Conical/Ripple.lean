import Canon.Lemmas.Topology.Conical.Maps
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Derivatives of conically smooth maps away from the cone-locus

Conical smoothness asks for derivatives along the cone-locus only.  Ripples that get finer towards
the cone-locus are conically smooth, though their derivatives have no limit there.  So the tangent
maps of a conically smooth isomorphism between the fibres of a bundle over a half-line need not be
continuous at the special fibre.

## Main results

* `Topology.Conical.exists_isSmoothOpenEmbedding_not_tendsto_fderiv`
-/

open Set Filter Topology
open scoped NNReal

noncomputable section

namespace Topology.Conical

open ConicalLevel

/-- The plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The height `r² sin (y / r²)` of a ripple. -/
def rippleHeight (y r : ℝ) : ℝ := r ^ 2 * Real.sin (y / r ^ 2)

/-- This height is at most `r²`. -/
theorem abs_rippleHeight_le (y r : ℝ) : |rippleHeight y r| ≤ r ^ 2 := by
  rw [rippleHeight, abs_mul, abs_of_nonneg (sq_nonneg r)]
  exact mul_le_of_le_one_right (sq_nonneg r) (Real.abs_sin_le_one _)

/-- This height is continuous. -/
theorem continuous_rippleHeight : Continuous fun q : ℝ × ℝ => rippleHeight q.1 q.2 := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  by_cases h : q.2 = 0
  · have h0 : rippleHeight q.1 q.2 = 0 := by simp [rippleHeight, h]
    rw [ContinuousAt, h0]
    refine squeeze_zero_norm (fun q => abs_rippleHeight_le q.1 q.2) ?_
    exact ((continuous_snd.pow 2).tendsto' q 0 (by simp [h]))
  · have h2 : q.2 ^ 2 ≠ 0 := pow_ne_zero 2 h
    unfold rippleHeight
    fun_prop (disch := assumption)

variable {X : Type}

/-- The ripple that moves the first coordinate by `s` times the height over the second one. -/
def ripple (s : ℝ) (z : Plane × OpenCone X) :
    Plane × OpenCone X :=
  (z.1 + (s * rippleHeight (z.1 1) (OpenCone.radius z.2)) • EuclideanSpace.single 0 1, z.2)

/-- The opposite ripple inverts a ripple. -/
theorem ripple_neg_ripple (s : ℝ) (z : Plane × OpenCone X) :
    ripple (-s) (ripple s z) = z :=
  Prod.ext (by simp [ripple]) rfl

variable [TopologicalSpace X]

/-- Ripples are continuous. -/
theorem continuous_ripple (s : ℝ) : Continuous (ripple (X := X) s) := by
  have h₁ : Continuous fun z : Plane × OpenCone X => z.1 1 := by fun_prop
  have h₂ : Continuous fun z : Plane × OpenCone X =>
      (OpenCone.radius z.2 : ℝ) :=
    NNReal.continuous_coe.comp (OpenCone.continuous_radius.comp continuous_snd)
  exact (continuous_fst.add ((continuous_const.mul (continuous_rippleHeight.comp
    (h₁.prodMk h₂))).smul continuous_const)).prodMk continuous_snd

/-- A ripple is `C^k` along the cone-locus for every `k`: its derivative is the identity. -/
theorem along_ripple [CompactSpace X] {k : ℕ} {U : Set (Plane × OpenCone X)}
    (s : ℝ) : ConicallyContDiffAlong k _ _ U (ripple s) := by
  cases k with
  | zero => exact (continuous_ripple s).continuousOn
  | succ k =>
    refine ⟨(continuous_ripple s).continuousOn, fun _ _ => rfl, fun x => x, ?_, fun x _ => ?_⟩
    · exact along_base (u := fun x => x) isOpen_univ contDiffOn_id fun _ _ => mem_univ _
    refine ⟨by simp [ripple, rippleHeight], ?_⟩
    let h (q : ℝ≥0 × ((Plane × Plane) × OpenCone X)) : ℝ :=
      (q.1 : ℝ)⁻¹ * (s * rippleHeight ((coneRay q).1 1) (q.1 * OpenCone.radius q.2.2))
    have h0 : Tendsto h (𝓝 (0, x)) (𝓝 0) := by
      have hr : Continuous fun q : ℝ≥0 × ((Plane × Plane) ×
          OpenCone X) => |s| * ((q.1 : ℝ) * (OpenCone.radius q.2.2 : ℝ) ^ 2) := by
        have := OpenCone.continuous_radius (X := X)
        fun_prop
      refine squeeze_zero_norm (fun q => ?_) (hr.tendsto' _ _ (by simp))
      have h1 := abs_rippleHeight_le ((coneRay q).1 1) (q.1 * OpenCone.radius q.2.2)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.2 q.1.coe_nonneg)]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (abs_nonneg s))
        (inv_nonneg.2 q.1.coe_nonneg)).trans (le_of_eq ?_)
      by_cases h2 : (q.1 : ℝ) = 0
      · simp [h2]
      · field_simp
    refine Tendsto.congr' (f₁ := fun q => (q.2.1.2 + h q • EuclideanSpace.single 0 1, q.2.2)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with q hq
      have h1 : (q.1 : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hq.1.ne'
      refine Prod.ext ?_ ?_
      · have h2 : rippleHeight (q.2.1.1 1) 0 = 0 := by simp [rippleHeight]
        simp only [coneQuotient, coneRay, ripple, OpenCone.radius_scale, OpenCone.radius_apex,
          NNReal.coe_mul, NNReal.coe_zero, h2, mul_zero, zero_smul, add_zero, h]
        rw [add_assoc, add_sub_cancel_left, smul_add, inv_smul_smul₀ h1, smul_smul]
      · simp only [coneQuotient, coneRay, ripple, OpenCone.scale_scale]
        rw [inv_mul_cancel₀ hq.1.ne', OpenCone.scale_one]
    · have h1 := ((continuous_snd.fst.snd.tendsto (0, x)).add (h0.smul_const
        (EuclideanSpace.single 0 1))).prodMk_nhds (continuous_snd.snd.tendsto (0, x))
      rw [zero_smul, add_zero] at h1
      exact h1.mono_left nhdsWithin_le_nhds

/-- A ripple is conically smooth. -/
theorem smoothOn_ripple {X : StratifiedSpace.{0}} [CompactSpace X.carrier]
    (a : ConicallySmoothStructure X) {U : Set (Plane × OpenCone X.carrier)}
    (s : ℝ) : conicallySmoothLevel.SmoothOn a a _ _ U (ripple s) := by
  let v n (p : Plane × ℝ × EuclideanSpace ℝ (Fin n)) : Plane × ℝ × EuclideanSpace ℝ (Fin n) :=
    (p.1 + (s * rippleHeight (p.1 1) (Real.exp p.2.1)) • EuclideanSpace.single 0 1, p.2.1, p.2.2)
  have hv : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (v n) := fun n => by
    have h0 (p : Plane × ℝ × EuclideanSpace ℝ (Fin n)) : Real.exp p.2.1 ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Real.exp_pos _).ne'
    have h1 : ContDiff ℝ (⊤ : ℕ∞) fun p : Plane × ℝ × EuclideanSpace ℝ (Fin n) => p.1 1 := by
      fun_prop
    have h2 : ContDiff ℝ (⊤ : ℕ∞) fun p : Plane × ℝ × EuclideanSpace ℝ (Fin n) =>
        Real.exp p.2.1 ^ 2 := by fun_prop
    exact (contDiff_fst.add ((contDiff_const.mul (h2.mul (h1.div h2 h0).sin)).smul
      contDiff_const)).prodMk (contDiff_snd.fst.prodMk contDiff_snd.snd)
  have hkey : ∀ (ψ : BasicChart ConicallySmoothStructure X) y,
      ψ.coneChart Plane (v ψ.dim y.1, y.2) = ripple s (ψ.coneChart Plane y) := fun ψ y =>
    Prod.ext (by simp [BasicChart.coneChart, v, ripple, (Real.exp_pos _).le]) rfl
  have hlift : ∀ ψ ∈ a.charts, ∀ W, conicallySmoothLevel.SmoothOn ψ.str ψ.str
      (Plane × ℝ × EuclideanSpace ℝ (Fin ψ.dim)) (Plane × ℝ × EuclideanSpace ℝ (Fin ψ.dim)) W
      fun y => (v ψ.dim y.1, y.2) := fun ψ hψ W => by
    have := (a.isConicallySmoothAtlas_charts.2.1.1 ψ hψ).1
    exact smoothOn_base ψ.str isOpen_univ (hv _).contDiffOn (mapsTo_univ _ _)
  rw [ConicalLevel.SmoothOn.eq_1]
  refine ⟨(continuous_ripple s).continuousOn, fun p _ _ => ⟨univ, isOpen_univ, mem_univ _, fun k =>
    along_ripple s⟩, fun ψ hψ => ?_, fun χ hχ h hh => ?_⟩
  · exact ((smoothOn_coneChart a hψ Plane univ).comp (hlift ψ hψ _) (mapsTo_univ _ _)).congr
      fun y _ => (hkey ψ y).symm
  · have hemb := isOpenEmbedding_coneChart χ (a.isOpenEmbedding_map hχ) Plane
    refine ConicalLevel.SmoothOn.of_source (hemb.toIsEmbedding.continuousOn_iff.2
      ((continuous_ripple s).continuousOn.congr hh)) (fun p hp => ?_) fun ψ hψ => ?_
    · exact χ.apex_notMem_range_coneChart _ hp.2
    · have hr : ∀ y ∈ ψ.coneChart Plane ⁻¹' (U ∩ ripple s ⁻¹' range (χ.coneChart Plane)),
          ψ.coneChart Plane (v ψ.dim y.1, y.2) ∈ range (χ.coneChart Plane) := fun y hy =>
        (hkey ψ y).symm ▸ hy.2
      refine ((smoothOn_coneCoordinates a hψ hχ Plane (coneCoordinates χ (ψ.coneChart Plane))
        {w | ψ.coneChart Plane w ∈ range (χ.coneChart Plane)}
        fun w hw => eqOn_coneCoordinates χ _ hw).comp (hlift ψ hψ _) hr).congr
        fun y hy => hemb.injective ?_
      exact (hh hy).trans ((hkey ψ y).symm.trans
        (eqOn_coneCoordinates χ (ψ.coneChart Plane) (hr y hy)).symm)

/-- Ripples are homeomorphisms. -/
def rippleHomeomorph (s : ℝ) : Plane × OpenCone X ≃ₜ Plane × OpenCone X where
  toFun := ripple s
  invFun := ripple (-s)
  left_inv := ripple_neg_ripple s
  right_inv z := by simpa using ripple_neg_ripple (-s) z
  continuous_toFun := continuous_ripple s
  continuous_invFun := continuous_ripple (-s)

omit [TopologicalSpace X] in
/-- The slope of a ripple over the point `r` of the cone. -/
theorem fderiv_ripple {r : ℝ≥0} (hr : r ≠ 0) (x : X) (p : Plane) :
    fderiv ℝ (fun p => (ripple 1 (p, OpenCone.mk r x)).1) p (EuclideanSpace.single 1 1) 0 =
      Real.cos (p 1 / r ^ 2) := by
  have h0 : (r : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (NNReal.coe_ne_zero.2 hr)
  have h1 : HasDerivAt (fun y => rippleHeight y r) (Real.cos (p 1 / r ^ 2)) (p 1) := by
    have h := ((hasDerivAt_id (p 1)).div_const ((r : ℝ) ^ 2)).sin.const_mul ((r : ℝ) ^ 2)
    exact h.congr_deriv (by field_simp; rfl)
  have h2 : HasFDerivAt (fun p : Plane => p + rippleHeight (p 1) r • EuclideanSpace.single 0 1) _
      p := (hasFDerivAt_id p).add ((h1.comp_hasFDerivAt p
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt).smul_const _)
  have h3 : (fun p => (ripple 1 (p, OpenCone.mk r x)).1) = fun p : Plane =>
      p + rippleHeight (p 1) r • EuclideanSpace.single 0 1 := funext fun p => by simp [ripple]
  rw [h3, h2.fderiv]
  simp

/-- **Conically smooth isomorphisms need not have continuous derivatives along the fibres.**  The
basic `ℝ² × C(X)` has conically smooth automorphisms over the cone `C(X)` whose derivatives in the
direction of the plane have no limit on the way to the apex. -/
theorem exists_isSmoothOpenEmbedding_not_tendsto_fderiv {X : StratifiedSpace.{0}}
    [CompactSpace X.carrier] (a : ConicallySmoothStructure X) (x : X.carrier) :
    ∃ f : Plane × OpenCone X.carrier → Plane × OpenCone X.carrier,
      conicallySmoothLevel.IsSmoothOpenEmbedding a a Plane Plane f ∧ Function.Surjective f ∧
        (∀ z, (f z).2 = z.2) ∧ ∃ p, ∀ L, ¬Tendsto
          (fun r => fderiv ℝ (fun p => (f (p, OpenCone.mk r x)).1) p) (𝓝[>] 0) (𝓝 L) := by
  refine ⟨ripple 1, ⟨(rippleHomeomorph 1).isOpenEmbedding, smoothOn_ripple a 1, fun h hh => ?_⟩,
    (rippleHomeomorph 1).surjective, fun _ => rfl, EuclideanSpace.single 1 1, fun L hL => ?_⟩
  · refine (smoothOn_ripple a (-1)).congr ?_
    rintro _ ⟨z, rfl⟩
    exact (hh z).trans (ripple_neg_ripple 1 z).symm
  have h1 : Tendsto (fun r : ℝ≥0 => Real.cos (1 / r ^ 2)) (𝓝[>] 0)
      (𝓝 (L (EuclideanSpace.single 1 1) 0)) := by
    have hc : Continuous fun L : Plane →L[ℝ] Plane => L (EuclideanSpace.single 1 1) 0 := by fun_prop
    refine ((hc.tendsto L).comp hL).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (fderiv_ripple (ne_of_gt hr) x _).trans (by simp)
  have h2 (θ : ℝ) (hθ : 0 < θ) : L (EuclideanSpace.single 1 1) 0 = Real.cos θ := by
    let r (n : ℕ) : ℝ≥0 := NNReal.sqrt (Real.toNNReal (θ + n * (2 * Real.pi)))⁻¹
    have hr (n : ℕ) : (0 : ℝ) < θ + n * (2 * Real.pi) := by positivity
    have h3 : Tendsto r atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h4 : Tendsto (fun n : ℕ => θ + n * (2 * Real.pi)) atTop atTop :=
          tendsto_atTop_add_const_left _ _
            (tendsto_natCast_atTop_atTop.atTop_mul_const Real.two_pi_pos)
        have h5 := NNReal.continuous_sqrt.tendsto 0 |>.comp
          (tendsto_inv_atTop_zero.comp (tendsto_real_toNNReal_atTop.comp h4))
        rwa [NNReal.sqrt_zero] at h5
      · exact NNReal.sqrt_pos.2 (inv_pos.2 (Real.toNNReal_pos.2 (hr n)))
    refine tendsto_nhds_unique (h1.comp h3) (tendsto_const_nhds.congr fun n => ?_)
    have h4 : ((r n : ℝ≥0) : ℝ) ^ 2 = (θ + n * (2 * Real.pi))⁻¹ := by
      rw [← NNReal.coe_pow, NNReal.sq_sqrt, NNReal.coe_inv, Real.coe_toNNReal _ (hr n).le]
    rw [Function.comp_apply, h4, one_div, inv_inv, Real.cos_add_nat_mul_two_pi]
  have h3 := (h2 _ Real.pi_pos).symm.trans (h2 _ Real.two_pi_pos)
  norm_num at h3

end Topology.Conical
