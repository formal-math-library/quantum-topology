/-
The oriented circle as a stratified manifold.
-/
import Canon.Geometry.Manifold.Stratified.Oriented.Cone
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The oriented circle

The circle, oriented as the boundary of the disc with the outward vector last in a frame, is a
stratified manifold with no stratum of dimension zero. Its charts are the negatives of the
angles.

* `OrientedStratified.Circle.strat`: this stratification.
* `OrientedStratified.Circle.isIsoAt_radial`: radially it extends to the oriented plane.
-/

open Set Filter Topology TopologicalSpace SignedModel
open scoped ContDiff Manifold

noncomputable section

namespace OrientedStratified.Circle

/-- A point of the plane as a complex number. -/
def toC (y : Fin 2 → ℝ) : ℂ := ⟨y 0, y 1⟩

/-- The plane as the complex numbers, in coordinates. -/
theorem toC_eq : toC = fun y => Complex.equivRealProdCLM.symm (y 0, y 1) := by
  funext y
  apply Complex.ext <;> simp [toC]

/-- The identification with the complex numbers is continuous. -/
theorem continuous_toC : Continuous toC := by
  rw [toC_eq]
  exact Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_apply 0).prodMk (continuous_apply 1))

/-- The identification with the complex numbers is smooth. -/
theorem contDiff_toC : ContDiff ℝ ∞ toC := by
  rw [toC_eq]
  exact Complex.equivRealProdCLM.symm.contDiff.comp
    ((contDiff_apply ℝ ℝ (0 : Fin 2)).prodMk (contDiff_apply ℝ ℝ (1 : Fin 2)))

/-- The identification with the complex numbers keeps norms. -/
theorem norm_toC (y : Euc 2) : ‖toC y.ofLp‖ = ‖y‖ := by
  rw [Complex.norm_def, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [toC, Complex.normSq_apply, sq]

/-- The point of the circle at the angle `-θ`. -/
def point (θ : ℝ) : UnitSphere 1 :=
  ⟨WithLp.toLp 2 ![Real.cos θ, -Real.sin θ], by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]⟩

/-- The point of an angle as a complex number. -/
theorem toC_point (θ : ℝ) :
    toC (point θ : Euc 2).ofLp = Real.cos (-θ) + Real.sin (-θ) * Complex.I := by
  apply Complex.ext <;> simp [toC, point, Complex.cos_ofReal_re, Complex.sin_ofReal_re]

/-- The point depends continuously on the angle. -/
theorem continuous_point : Continuous point := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  fin_cases i
  · exact Real.continuous_cos
  · exact Real.continuous_sin.neg

/-- The rotated complex coordinate. -/
def rot (a : ℝ) (y : Fin 2 → ℝ) : ℂ := toC y * (Real.cos a + Real.sin a * Complex.I)

/-- A rotation is continuous. -/
theorem continuous_rot (a : ℝ) : Continuous (rot a) :=
  continuous_toC.mul continuous_const

/-- A rotation adds its angle to that of a point. -/
theorem rot_point (a θ : ℝ) :
    rot a (point θ : Euc 2).ofLp = Real.cos (a - θ) + Real.sin (a - θ) * Complex.I := by
  rw [rot, toC_point]
  apply Complex.ext <;>
    simp [Real.cos_sub, Real.sin_sub, Complex.cos_ofReal_re, Complex.sin_ofReal_re] <;> ring

/-- A rotation keeps norms. -/
theorem norm_rot (a : ℝ) (y : Fin 2 → ℝ) : ‖rot a y‖ = ‖toC y‖ := by
  rw [rot, norm_mul]
  have h : ‖(Real.cos a + Real.sin a * Complex.I : ℂ)‖ = 1 := by
    rw [Complex.norm_def]
    simp [Complex.normSq_apply, Complex.cos_ofReal_re, Complex.sin_ofReal_re, ← sq]
  rw [h, mul_one]

/-- In the slit plane the argument is less than `π` in absolute value. -/
theorem arg_mem {w : ℂ} (hw : w ∈ Complex.slitPlane) : |w.arg| < Real.pi :=
  abs_lt.2 ⟨Complex.neg_pi_lt_arg w, (Complex.arg_le_pi w).lt_of_ne
    (Complex.slitPlane_arg_ne_pi hw)⟩

/-- A point of the circle is the point of its angle. -/
theorem eq_point (a : ℝ) (p : UnitSphere 1) : point (a - (rot a (p : Euc 2).ofLp).arg) = p := by
  set w := rot a (p : Euc 2).ofLp with hw
  have h1 : ‖toC (p : Euc 2).ofLp‖ = 1 := by
    rw [norm_toC]
    exact norm_eq_of_mem_sphere p
  have hn : ‖w‖ = 1 := by rw [hw, norm_rot, h1]
  have hw' : rot a (point (a - w.arg) : Euc 2).ofLp = w := by
    rw [rot_point, sub_sub_cancel]
    conv_rhs => rw [← Complex.norm_mul_cos_add_sin_mul_I w, hn]
    simp
  have hc : (Real.cos a + Real.sin a * Complex.I : ℂ) ≠ 0 := fun h => by
    have := Real.sin_sq_add_cos_sq a
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re] at hre him
    simp [hre, him] at this
  have := mul_right_cancel₀ hc (hw'.trans hw)
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i
  · exact congrArg Complex.re this
  · exact congrArg Complex.im this

/-- The chart of the circle by the angle near `a`. -/
def chart (a : ℝ) : OpenPartialHomeomorph (UnitSphere 1) (SignedModel (fullSpace 1)) where
  toFun p := (1, ⟨fun _ => a - (rot a (p : Euc 2).ofLp).arg, trivial⟩)
  invFun q := point (q.2.1 0)
  source := {p | rot a (p : Euc 2).ofLp ∈ Complex.slitPlane}
  target := {q | q.1 = 1 ∧ |a - q.2.1 0| < Real.pi}
  map_source' p hp := ⟨rfl, by
    show |a - (a - _)| < Real.pi
    rw [sub_sub_cancel]
    exact arg_mem hp⟩
  map_target' q hq := by
    show rot a (point (q.2.1 0) : Euc 2).ofLp ∈ Complex.slitPlane
    rw [rot_point, Complex.mem_slitPlane_iff_arg]
    obtain ⟨h1, h2⟩ := abs_lt.1 hq.2
    simp only [Complex.ofReal_cos, Complex.ofReal_sin]
    rw [Complex.arg_cos_add_sin_mul_I ⟨h1, h2.le⟩]
    refine ⟨h2.ne, fun h0 => ?_⟩
    simpa [← Complex.ofReal_sub] using congrArg (fun w : ℂ => ‖w‖) h0
  left_inv' p _ := eq_point a p
  right_inv' q hq := by
    obtain ⟨h1, h2⟩ := abs_lt.1 hq.2
    refine Prod.ext hq.1.symm (Subtype.ext (funext fun i => ?_))
    show a - (rot a (point (q.2.1 0) : Euc 2).ofLp).arg = q.2.1 i
    rw [rot_point, Subsingleton.elim i 0]
    simp only [Complex.ofReal_cos, Complex.ofReal_sin]
    rw [Complex.arg_cos_add_sin_mul_I ⟨h1, h2.le⟩, sub_sub_cancel]
  open_source := Complex.isOpen_slitPlane.preimage ((continuous_toC.comp
    ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)).mul continuous_const)
  open_target := ((isOpen_discrete {(1 : ℤˣ)}).preimage continuous_fst).inter
    (isOpen_lt ((continuous_const.sub ((continuous_apply 0).comp
      (continuous_subtype_val.comp continuous_snd))).abs) continuous_const)
  continuousOn_toFun := fun p hp => by
    refine ContinuousAt.continuousWithinAt ?_
    refine continuousAt_const.prodMk (IsInducing.subtypeVal.continuousAt_iff.2 ?_)
    refine continuousAt_pi.2 fun _ => continuousAt_const.sub ?_
    exact ContinuousAt.comp (x := p) (f := fun p : UnitSphere 1 => rot a (p : Euc 2).ofLp)
      (Complex.continuousAt_arg hp) ((continuous_rot a).comp
        ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)).continuousAt
  continuousOn_invFun := (continuous_point.comp
    ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd))).continuousOn

/-- The charts cover the circle. -/
theorem exists_mem_chart (p : UnitSphere 1) :
    ∃ e ∈ range chart, p ∈ e.source := by
  refine ⟨chart (-(toC (p : Euc 2).ofLp).arg), mem_range_self _, ?_⟩
  show rot _ (p : Euc 2).ofLp ∈ Complex.slitPlane
  set z := toC (p : Euc 2).ofLp with hz
  have hn : ‖z‖ = 1 := (norm_toC _).trans (norm_eq_of_mem_sphere p)
  have h : rot (-z.arg) (p : Euc 2).ofLp = 1 := by
    have h2 := Complex.norm_mul_cos_add_sin_mul_I z
    rw [hn, Complex.ofReal_one, one_mul] at h2
    rw [rot, ← hz]
    conv_lhs => arg 1; rw [← h2]
    apply Complex.ext <;>
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re] <;>
      nlinarith [Real.sin_sq_add_cos_sq z.arg]
  rw [h]
  simp

/-- Two angles of one point near given ones differ by a constant. -/
theorem isSmoothChangeAt_transition (a b : ℝ) {q : SignedModel (fullSpace 1)}
    (hq : q ∈ ((chart a).symm ≫ₕ chart b).source) :
    IsSmoothChangeAt 1 ((chart a).symm ≫ₕ chart b) q := by
  set e := (chart a).symm ≫ₕ chart b
  set c : ℝ := (e q).2.1 0 - q.2.1 0 with hc
  have hper : ∀ r ∈ e.source, ∃ k : ℤ, (e r).2.1 0 - r.2.1 0 = k * (2 * Real.pi) := by
    intro r hr
    have h : point ((e r).2.1 0) = point (r.2.1 0) := eq_point b (point (r.2.1 0))
    have h0 : Real.cos ((e r).2.1 0) = Real.cos (r.2.1 0) ∧
        Real.sin ((e r).2.1 0) = Real.sin (r.2.1 0) := by
      have hv := congrArg (fun p : UnitSphere 1 => (p : Euc 2).ofLp) h
      exact ⟨by simpa [point] using congrFun hv 0, by simpa [point] using congrFun hv 1⟩
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (Real.Angle.cos_sin_inj h0.1 h0.2)
    exact ⟨k, by linarith⟩
  refine ⟨?_, fun z => z + fun _ => c, ?_, (contDiff_id.add contDiff_const).contDiffAt, ?_⟩
  · simp [KeepsInterior, fullSpace]
  · have hcont : ContinuousAt (fun r => (e r).2.1 0 - r.2.1 0) q :=
      (((continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd)).continuousAt.comp
        (e.continuousAt hq)).sub ((continuous_apply 0).comp
          (continuous_subtype_val.comp continuous_snd)).continuousAt
    filter_upwards [e.open_source.mem_nhds hq, hcont.eventually
      (Metric.ball_mem_nhds _ Real.two_pi_pos)] with r hr hrc
    refine ⟨rfl, funext fun i => ?_⟩
    rw [Subsingleton.elim i 0]
    obtain ⟨k, hk⟩ := hper r hr
    obtain ⟨l, hl⟩ := hper q hq
    simp only [Metric.mem_ball, Real.dist_eq, hk, hl, ← sub_mul, abs_mul,
      abs_of_pos Real.two_pi_pos] at hrc
    have hkl : k = l := by
      have : |((k - l : ℤ) : ℝ)| < 1 := by
        push_cast
        nlinarith [Real.two_pi_pos]
      exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 (by exact_mod_cast this))
    subst hkl
    show (e r).2.1 0 = r.2.1 0 + c
    rw [hc, hl]
    linarith
  · have hfst : (e q).1 = 1 := rfl
    rw [fderiv_add_const, fderiv_fun_id, show q.1 = 1 from hq.1.1, hfst]
    simp [sign_one, ContinuousLinearMap.det]

/-- The changes of charts are smooth. -/
theorem compatible_chart : ∀ e ∈ range chart, ∀ e' ∈ range chart,
    e.symm ≫ₕ e' ∈ smoothGroupoid (fullSpace 1) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  refine ⟨fun q hq => isSmoothChangeAt_transition a b hq, fun q hq => ?_⟩
  have h := isSmoothChangeAt_transition b a (q := q)
  rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
    OpenPartialHomeomorph.symm_symm] at *
  exact h ⟨hq.1, hq.2⟩

/-- The oriented smooth structure of the circle. -/
def atlas : MaximalAtlas (smoothGroupoid (fullSpace 1)) (UnitSphere 1) :=
  MaximalAtlas.generate (range chart) exists_mem_chart compatible_chart

/-- The orientation of the circle. -/
def orientation : MaximalAtlas (degreeGroupoid (fullSpace 1)) (UnitSphere 1) :=
  MaximalAtlas.generate (range chart) exists_mem_chart
    fun e he e' he' => smoothGroupoid_le_degreeGroupoid (compatible_chart e he e' he')

/-- The filtration with no step below the top one. -/
def plainSkeleton : ℕ → Set (UnitSphere 1)
  | 0 => ∅
  | _ + 1 => univ

/-- The whole circle is the stratum of dimension one. -/
theorem stratumOf_plainSkeleton_one : stratumOf plainSkeleton 1 = univ :=
  eq_univ_of_forall fun _ => ⟨trivial, fun i hi => by rw [Nat.lt_one_iff.1 hi]; exact id⟩

/-- The circle with no stratum of dimension zero, oriented as the boundary of the disc. -/
def strat : Stratification fullSpace 1 (UnitSphere 1) where
  skeleton := plainSkeleton
  monotone := monotone_nat_of_le_succ fun _ => subset_univ _
  skeleton_top := rfl
  orientation := orientation
  strataAtlas
    | 0 => MaximalAtlas.generate ∅ (fun x => absurd x.2.1 id) fun _ h => absurd h id
    | 1 => atlas.comap Subtype.val
        ((stratumOf_plainSkeleton_one.symm ▸ isOpen_univ :
          IsOpen (stratumOf plainSkeleton 1)).isOpenEmbedding_subtypeVal.isLocalHomeomorph)
    | j + 2 => MaximalAtlas.generate ∅ (fun x => absurd trivial (x.2.2 1 (by omega)))
        fun _ h => absurd h id
  isModel := Or.inl rfl

/-- The map of the angle and the logarithm of the distance to the plane. -/
def polar (z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![Real.exp (z 1) * Real.cos (z 0), Real.exp (z 1) * -Real.sin (z 0)]

/-- Its inverse near the angle `a`. -/
def polarInv (a : ℝ) (w : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![a - (Complex.log (rot a w)).im, (Complex.log (rot a w)).re]

/-- Polar coordinates after a rotation. -/
theorem rot_polar (a : ℝ) (z : Fin 2 → ℝ) :
    rot a (polar z) = Real.exp (z 1) * (Real.cos (a - z 0) + Real.sin (a - z 0) * Complex.I) := by
  have h : toC (polar z) =
      Real.exp (z 1) * (Real.cos (-z 0) + Real.sin (-z 0) * Complex.I) := by
    apply Complex.ext <;> simp [toC, polar, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
      Complex.exp_ofReal_re]
  rw [rot, h, mul_assoc, ← rot_point a (z 0)]
  rw [rot, toC_point]

/-- Polar coordinates are smooth. -/
theorem contDiff_polar : ContDiff ℝ ∞ polar := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact (contDiff_apply ℝ ℝ (1 : Fin 2)).exp.mul (contDiff_apply ℝ ℝ (0 : Fin 2)).cos
  · exact (contDiff_apply ℝ ℝ (1 : Fin 2)).exp.mul (contDiff_apply ℝ ℝ (0 : Fin 2)).sin.neg

/-- Polar coordinates preserve orientation. -/
theorem det_fderiv_polar (z : Fin 2 → ℝ) : 0 < (fderiv ℝ polar z).det := by
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) 0 z
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) 1 z
  have ha := h1.exp.mul h0.cos
  have hb := h1.exp.mul h0.sin.neg
  have h : HasFDerivAt polar (ContinuousLinearMap.pi (φ := fun _ : Fin 2 => ℝ)
      (![Real.exp (z 1) • (-Real.sin (z 0) • ContinuousLinearMap.proj 0) +
          Real.cos (z 0) • Real.exp (z 1) • ContinuousLinearMap.proj 1,
        Real.exp (z 1) • -(Real.cos (z 0) • ContinuousLinearMap.proj 0) +
          (-Real.sin (z 0)) • Real.exp (z 1) • ContinuousLinearMap.proj 1] :
        Fin 2 → (Fin 2 → ℝ) →L[ℝ] ℝ)) z := by
    refine hasFDerivAt_pi'' fun i => ?_
    fin_cases i
    · exact ha
    · exact hb
  rw [h.fderiv, ContinuousLinearMap.det, ← LinearMap.det_toMatrix', Matrix.det_fin_two]
  simp [LinearMap.toMatrix'_apply]
  nlinarith [Real.sin_sq_add_cos_sq (z 0), mul_pos (Real.exp_pos (z 1)) (Real.exp_pos (z 1))]

/-- The inverse of polar coordinates is smooth off the slit. -/
theorem contDiffAt_polarInv {a : ℝ} {w : Fin 2 → ℝ} (h : rot a w ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ (polarInv a) w := by
  have hlog : ContDiffAt ℝ ∞ (fun w => Complex.log (rot a w)) w :=
    ((Complex.contDiffAt_log h).restrict_scalars ℝ).comp w
      (contDiff_toC.mul contDiff_const).contDiffAt
  refine contDiffAt_pi.2 fun i => ?_
  fin_cases i
  · exact contDiffAt_const.sub (Complex.imCLM.contDiff.contDiffAt.comp w hlog)
  · exact Complex.reCLM.contDiff.contDiffAt.comp w hlog

/-- The change from angle and logarithmic distance to the standard coordinates of the plane. -/
def polarChange (a : ℝ) :
    OpenPartialHomeomorph (SignedModel (fullSpace 2)) (SignedModel (fullSpace 2)) where
  toFun q := (q.1, ⟨polar q.2.1, trivial⟩)
  invFun q := (q.1, ⟨polarInv a q.2.1, trivial⟩)
  source := {q | |a - q.2.1 0| < Real.pi}
  target := {q | rot a q.2.1 ∈ Complex.slitPlane}
  map_source' q hq := by
    obtain ⟨h1, h2⟩ := abs_lt.1 (show |a - q.2.1 0| < Real.pi from hq)
    show rot a (polar q.2.1) ∈ Complex.slitPlane
    rw [rot_polar, Complex.mem_slitPlane_iff_arg, Complex.arg_real_mul _ (Real.exp_pos _)]
    simp only [Complex.ofReal_cos, Complex.ofReal_sin]
    rw [Complex.arg_cos_add_sin_mul_I ⟨h1, h2.le⟩]
    refine ⟨h2.ne, fun h0 => ?_⟩
    simpa [← Complex.ofReal_sub] using congrArg (fun w : ℂ => ‖w‖) h0
  map_target' q hq := by
    show |a - polarInv a q.2.1 0| < Real.pi
    simp only [polarInv, Matrix.cons_val_zero, sub_sub_cancel, Complex.log_im]
    exact arg_mem hq
  left_inv' q hq := by
    obtain ⟨h1, h2⟩ := abs_lt.1 (show |a - q.2.1 0| < Real.pi from hq)
    refine Prod.ext rfl (Subtype.ext ?_)
    show polarInv a (polar q.2.1) = q.2.1
    have harg : (rot a (polar q.2.1)).arg = a - q.2.1 0 := by
      rw [rot_polar, Complex.arg_real_mul _ (Real.exp_pos _)]
      simp only [Complex.ofReal_cos, Complex.ofReal_sin]
      exact Complex.arg_cos_add_sin_mul_I ⟨h1, h2.le⟩
    have hnorm : ‖rot a (polar q.2.1)‖ = Real.exp (q.2.1 1) := by
      rw [rot_polar, norm_mul]
      simp [← Complex.ofReal_sub, abs_of_pos (Real.exp_pos _)]
    funext i
    fin_cases i
    · simp [polarInv, Complex.log_im, harg]
    · simp [polarInv, Complex.log_re, hnorm]
  right_inv' q hq := by
    refine Prod.ext rfl (Subtype.ext ?_)
    show polar (polarInv a q.2.1) = q.2.1
    have hne : rot a q.2.1 ≠ 0 := Complex.slitPlane_ne_zero hq
    have h : rot a (polar (polarInv a q.2.1)) = rot a q.2.1 := by
      rw [rot_polar]
      simp only [polarInv, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.log_re,
        Complex.log_im, sub_sub_cancel, Real.exp_log (norm_pos_iff.2 hne)]
      simp only [Complex.ofReal_cos, Complex.ofReal_sin]
      exact Complex.norm_mul_cos_add_sin_mul_I _
    have hc : (Real.cos a + Real.sin a * Complex.I : ℂ) ≠ 0 := fun h0 => hne (by
      rw [rot, h0, mul_zero])
    have := mul_right_cancel₀ hc h
    funext i
    fin_cases i
    · exact congrArg Complex.re this
    · exact congrArg Complex.im this
  open_source := isOpen_lt ((continuous_const.sub ((continuous_apply 0).comp
    (continuous_subtype_val.comp continuous_snd))).abs) continuous_const
  open_target := Complex.isOpen_slitPlane.preimage ((continuous_toC.comp
    (continuous_subtype_val.comp continuous_snd)).mul continuous_const)
  continuousOn_toFun := (continuous_fst.prodMk ((contDiff_polar.continuous.comp
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _)).continuousOn
  continuousOn_invFun := fun q hq => ContinuousAt.continuousWithinAt (continuousAt_fst.prodMk
    (IsInducing.subtypeVal.continuousAt_iff.2 (ContinuousAt.comp (x := q)
      (f := fun q : SignedModel (fullSpace 2) => q.2.1) (contDiffAt_polarInv hq).continuousAt
      (continuous_subtype_val.comp continuous_snd).continuousAt)))

/-- The Euclidean chart lies in the atlas of the plane. -/
theorem eucChart_mem : eucChart 2 ∈ (eucAtlas 2 (degreeGroupoid (fullSpace 2))).charts := by
  unfold eucAtlas singleChartAtlas
  exact MaximalAtlas.subset_generate _ _ rfl

/-- The change to polar coordinates is smooth. -/
theorem polarChange_mem (a : ℝ) : polarChange a ∈ smoothGroupoid (fullSpace 2) := by
  have hext : ∀ (g : (Fin 2 → ℝ) → Fin 2 → ℝ) (p : SignedModel (fullSpace 2)),
      IsExtendedBy (fun q : SignedModel (fullSpace 2) => (q.1,
        (⟨g q.2.1, trivial⟩ : fullSpace 2))) p g := fun g p => by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      ((isOpen_discrete {p.1}).mem_nhds rfl)] with q hq
    exact ⟨hq, rfl⟩
  refine ⟨fun p _ => ⟨by simp [KeepsInterior, fullSpace], polar, hext polar p,
    contDiff_polar.contDiffAt, ?_⟩, fun p hp => ⟨by simp [KeepsInterior, fullSpace], polarInv a,
    hext (polarInv a) p, contDiffAt_polarInv hp, ?_⟩⟩
  · show 0 < sign (1 * (p.1 * p.1)) * _
    rw [one_mul, Int.units_mul_self, sign_one, one_mul]
    exact det_fderiv_polar _
  · show 0 < sign (1 * (p.1 * p.1)) * _
    rw [one_mul, Int.units_mul_self, sign_one, one_mul]
    have hinv := (polarChange a).map_target hp
    have hev : polar ∘ polarInv a =ᶠ[𝓝 p.2.1] id := by
      filter_upwards [(Complex.isOpen_slitPlane.preimage
        (continuous_toC.mul continuous_const)).mem_nhds hp] with w hw
      exact congrArg (fun q : SignedModel (fullSpace 2) => q.2.1)
        ((polarChange a).right_inv (show ((1 : ℤˣ), (⟨w, trivial⟩ : fullSpace 2)) ∈ _ from hw))
    have hd := (contDiff_polar.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp p.2.1
      ((contDiffAt_polarInv hp).differentiableAt (by simp)).hasFDerivAt
    have heq := hd.unique ((hasFDerivAt_id (𝕜 := ℝ) p.2.1).congr_of_eventuallyEq hev)
    have hdet : (fderiv ℝ polar (polarInv a p.2.1)).det * (fderiv ℝ (polarInv a) p.2.1).det = 1 :=
      (LinearMap.det_comp _ _).symm.trans
        ((congrArg ContinuousLinearMap.det heq).trans LinearMap.det_id)
    exact (pos_iff_pos_of_mul_pos (hdet ▸ one_pos)).1 (det_fderiv_polar _)

/-- The radial map from the product with the line to the plane is an oriented isomorphism. -/
theorem isIsoAt_radial (p : UnitSphere 1 × (univ : Set ℝ)) :
    strat.prodLine.orientation.IsIsoAt (eucAtlas 2 _)
      (fun q => Real.exp q.2.1 • (q.1 : Euc 2)) p := by
  obtain ⟨_, ⟨a, rfl⟩, hpa⟩ := exists_mem_chart p.1
  let E := MaximalAtlas.prodChart (univ : Set ℝ) (chart a)
  have hc : chart a ∈ orientation.charts := by
    unfold orientation
    exact MaximalAtlas.subset_generate _ _ (mem_range_self a)
  have hE : E ∈ strat.prodLine.orientation.charts :=
    MaximalAtlas.prodChart_mem_prod (G' := degreeGroupoid (lastIn 1 univ)) orientation
      (fun _ => liftPartial_mem_degreeGroupoid univ) hc
  have hv : ∀ q : UnitSphere 1 × (univ : Set ℝ), (E q).1 = 1 ∧
      (E q).2.1 0 = a - (rot a (q.1 : Euc 2).ofLp).arg ∧ (E q).2.1 1 = q.2.1 := fun q =>
    ⟨rfl, rfl, rfl⟩
  refine ⟨E ≫ₕ polarChange a, MaximalAtlas.trans_mem _ hE
    (smoothGroupoid_le_degreeGroupoid (polarChange_mem a)), eucChart 2,
    eucChart_mem, ⟨⟨⟨hpa, trivial⟩, trivial⟩, ?_⟩,
    fun _ _ => mem_univ _, fun q hq => ?_⟩
  · show |a - (E p).2.1 0| < Real.pi
    rw [(hv p).2.1, sub_sub_cancel]
    exact arg_mem hpa
  · obtain ⟨h1, h2, h3⟩ := hv q
    refine Prod.ext h1.symm (Subtype.ext ?_)
    show (EuclideanSpace.equiv (Fin 2) ℝ) (Real.exp q.2.1 • (q.1 : Euc 2)) = polar (E q).2.1
    have h := congrArg (fun u : UnitSphere 1 => (u : Euc 2).ofLp) (eq_point a q.1)
    simp only [point] at h
    funext i
    have hi := congrFun h i
    fin_cases i
    · simp [polar, h2, h3] at hi ⊢
      rw [← hi]
    · simp [polar, h2, h3] at hi ⊢
      rw [← hi]
      ring

end OrientedStratified.Circle

end
