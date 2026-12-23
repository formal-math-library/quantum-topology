/-
The connection form on the circle bundle of a Hermitian line bundle with connection.
-/
import Canon.Lemmas.Manifold.CircleLattice.Angle
import Canon.Lemmas.Manifold.FibreDuality.Transfer
import Canon.Lemmas.Manifold.HermitianLineConnection.UnitBundle
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.OneFormBracket

/-!
# The connection form of the circle bundle

Let `B` be a Hermitian line bundle whose frames `e_i` have the connection forms `θ_i`.  On the
bundle of its unit vectors `exp (√-1 φ) e_i` the one-forms `θ_i + dφ` agree.  They are the
connection form of the circle bundle, with the curvature of `B`.

* `Manifold.HermitianLineConnection.unitForm`: the connection form.
* `Manifold.HermitianLineConnection.extDeriv_unitForm`: its exterior derivative.
-/

open Bundle Set
open scoped Manifold ContDiff Topology ComplexConjugate

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
/-- The derivative of a function to the circle is given by its angular form. -/
theorem mfderiv_eq_angularForm {F : M → ℂ} {x : M} (hF : MDifferentiableAt I 𝓘(ℝ, ℂ) F x)
    (h1 : ∀ᶠ y in 𝓝 x, ‖F y‖ = 1) (v : TangentSpace I x) :
    (id (mfderiv I 𝓘(ℝ, ℂ) F x v) : ℂ) =
      Complex.I * ((2 * Real.pi) * angularForm I F x ![v] : ℝ) * F x := by
  obtain ⟨d, hd⟩ : ∃ d : E →L[ℝ] ℂ, HasMFDerivAt I 𝓘(ℝ, ℂ) F x d := ⟨_, hF.hasMFDerivAt⟩
  have hc := Complex.conjCLE.toContinuousLinearMap.hasMFDerivAt.comp x hd
  have h2 : (fun y => F y * conj (F y)) =ᶠ[𝓝 x] fun _ => 1 := h1.mono fun y hy => by
    change F y * conj (F y) = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hy, one_pow, Complex.ofReal_one]
  have h3 := congrArg (fun T : E →L[ℝ] ℂ => T v)
    ((hd.mul hc).mfderiv.symm.trans (h2.mfderiv_eq.trans mfderiv_const))
  have h4 : F x * conj (d v) + conj (F x) * d v = 0 := h3
  have h5 : F x * conj (F x) = 1 := h2.self_of_nhds
  have h6 : angularForm I F x ![v] = (2 * Real.pi)⁻¹ * (conj (F x) * d v).im := by
    rw [angularForm, hd.mfderiv]
    rfl
  rw [hd.mfderiv, h6, mul_inv_cancel_left₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]
  have h7 : (conj (F x) * d v).re = 0 := by
    have h8 := congrArg Complex.re h4
    simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.zero_re]
      at h8 ⊢
    linarith
  have h9 : conj (F x) * d v = ((conj (F x) * d v).im : ℝ) * Complex.I :=
    Complex.ext (by simp [h7]) (by simp)
  change d v = _
  linear_combination (-(d v)) * h5 + F x * h9

omit [IsManifold I ∞ M] in
/-- The pull-back of a one-form. -/
private theorem pullback_vec_one {E' H' N : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    (f : M → N) (α : (y : N) → TangentSpace J y [⋀^Fin 1]→L[ℝ] ℝ) (x : M) (v : TangentSpace I x) :
    pullback I J f α x ![v] = α (f x) ![mfderiv I J f x v] :=
  congrArg (α (f x)) (funext fun k => by fin_cases k; rfl)

namespace HermitianLineConnection

/-- The form `dφ` of the angle `φ` on the circle. -/
def circleForm : (c : Circle) → TangentSpace (𝓡 1) c [⋀^Fin 1]→L[ℝ] ℝ :=
  (2 * Real.pi) • angularForm (𝓡 1) fun c : Circle => (c : ℂ)

/-- It is smooth. -/
theorem isSmoothForm_circleForm : IsSmoothForm (𝓡 1) circleForm :=
  (CircleLattice.smooth_closed_angularForm contMDiff_circle_coe Circle.norm_coe).1.const_smul _

/-- It is closed. -/
theorem extDeriv_circleForm : extDeriv (𝓡 1) circleForm = 0 := by
  rw [circleForm, extDeriv_smul, (CircleLattice.smooth_closed_angularForm contMDiff_circle_coe
    Circle.norm_coe).2, smul_zero]

variable {B : HermitianLineConnection I M} {i j : B.Index} {p : B.UnitBundle}

variable (i) in
/-- The connection form of the circle bundle in a frame: the form of the frame and the
differential of the angle. -/
def frameForm : (p : B.UnitBundle) → TangentSpace (I.prod (𝓡 1)) p [⋀^Fin 1]→L[ℝ] ℝ :=
  pullback (I.prod (𝓡 1)) I (TotalSpace.proj : B.UnitBundle → M) (B.form i) +
    pullback (I.prod (𝓡 1)) (𝓡 1) (unitCoordinate (B := B) i) circleForm

/-- The points near a point over a domain lie over it. -/
theorem eventually_mem_domain (hi : p.proj ∈ B.domain i) :
    ∀ᶠ q : B.UnitBundle in 𝓝 p, q.proj ∈ B.domain i :=
  contMDiff_proj_unitBundle.continuous.continuousAt.eventually ((B.isOpen_domain i).mem_nhds hi)

/-- The first summand is smooth. -/
private theorem contDiffWithinAt_pullback_form (hi : p.proj ∈ B.domain i) :
    ContDiffWithinAt ℝ ∞ (formInChartB (I.prod (𝓡 1)) p (pullback (I.prod (𝓡 1)) I
      (TotalSpace.proj : B.UnitBundle → M) (B.form i))) (range (I.prod (𝓡 1)))
        (extChartAt (I.prod (𝓡 1)) p p) :=
  contDiffWithinAt_formInChart_pullback (Filter.Eventually.of_forall fun q =>
    contMDiff_proj_unitBundle q) (B.contDiffWithinAt_form hi)

/-- The second summand is smooth. -/
private theorem contDiffWithinAt_pullback_circleForm (hi : p.proj ∈ B.domain i) :
    ContDiffWithinAt ℝ ∞ (formInChartB (I.prod (𝓡 1)) p (pullback (I.prod (𝓡 1)) (𝓡 1)
      (unitCoordinate (B := B) i) circleForm)) (range (I.prod (𝓡 1)))
        (extChartAt (I.prod (𝓡 1)) p p) :=
  contDiffWithinAt_formInChart_pullback ((eventually_mem_domain hi).mono fun _ hq =>
    contMDiffAt_unitCoordinate hq) (isSmoothForm_circleForm.contDiffWithinAt _)

/-- The connection form in a frame is smooth over the domain. -/
theorem contDiffWithinAt_frameForm (hi : p.proj ∈ B.domain i) :
    ContDiffWithinAt ℝ ∞ (formInChartB (I.prod (𝓡 1)) p (frameForm i)) (range (I.prod (𝓡 1)))
      (extChartAt (I.prod (𝓡 1)) p p) := by
  rw [frameForm, formInChart_add]
  exact (contDiffWithinAt_pullback_form hi).add (contDiffWithinAt_pullback_circleForm hi)

/-- The exterior derivative of the connection form in a frame. -/
theorem extDeriv_frameForm (hi : p.proj ∈ B.domain i) :
    extDeriv (I.prod (𝓡 1)) (frameForm i) p = pullback (I.prod (𝓡 1)) I
      (TotalSpace.proj : B.UnitBundle → M) (extDeriv I (B.form i)) p := by
  rw [frameForm, extDeriv_add_apply
      ((contDiffWithinAt_pullback_form hi).differentiableWithinAt (by simp))
      ((contDiffWithinAt_pullback_circleForm hi).differentiableWithinAt (by simp)),
    extDeriv_pullback_apply (Filter.Eventually.of_forall fun q => contMDiff_proj_unitBundle q)
      ((B.contDiffWithinAt_form hi).differentiableWithinAt (by simp)),
    extDeriv_pullback_apply ((eventually_mem_domain hi).mono fun _ hq =>
        contMDiffAt_unitCoordinate hq)
      ((isSmoothForm_circleForm.contDiffWithinAt _).differentiableWithinAt (by simp)),
    extDeriv_circleForm]
  exact add_zero _

/-- The coordinates are differentiable as complex functions. -/
theorem mdifferentiableAt_unitCoordinate (hi : p.proj ∈ B.domain i) : MDifferentiableAt
    (I.prod (𝓡 1)) 𝓘(ℝ, ℂ) (fun q : B.UnitBundle => (unitCoordinate i q : ℂ)) p :=
  ((contMDiff_circle_coe (n := ∞)).contMDiffAt.comp p
    (contMDiffAt_unitCoordinate hi)).mdifferentiableAt (by simp)

/-- The derivative of the coordinate in a frame. -/
theorem mfderiv_unitCoordinate (hi : p.proj ∈ B.domain i) (v : TangentSpace (I.prod (𝓡 1)) p) :
    (id (mfderiv (I.prod (𝓡 1)) 𝓘(ℝ, ℂ) (fun q => (unitCoordinate i q : ℂ)) p v) : ℂ) =
      Complex.I * (frameForm i p ![v] - B.form i p.proj
        ![mfderiv (I.prod (𝓡 1)) I (TotalSpace.proj : B.UnitBundle → M) p v] : ℝ) *
          unitCoordinate i p := by
  have hU := (contMDiffAt_unitCoordinate hi).mdifferentiableAt (n := ∞) (by simp)
  have hc : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun c : Circle => (c : ℂ)) (unitCoordinate i p) :=
    (contMDiff_circle_coe (n := ∞)).mdifferentiableAt (by simp)
  have h1 := mfderiv_eq_angularForm (hc.comp p hU)
    (Filter.Eventually.of_forall fun q => Circle.norm_coe (unitCoordinate i q)) v
  refine h1.trans (congrArg (fun r : ℝ => Complex.I * (r : ℂ) * unitCoordinate i p) ?_)
  have h2 := congrArg (fun α => (2 * Real.pi) * α ![v]) (pullback_angularForm_apply hc hU)
  refine h2.symm.trans ?_
  have h3 := congrArg₂ (· + ·)
    (pullback_vec_one (TotalSpace.proj : B.UnitBundle → M) (B.form i) p v)
    (pullback_vec_one (unitCoordinate i) circleForm p v)
  exact (congrArg ((2 * Real.pi) * ·) (pullback_vec_one (unitCoordinate i) _ p v)).trans
    (eq_sub_of_add_eq' h3.symm)

/-- The coordinates in two frames, as complex numbers. -/
theorem coe_unitCoordinate_eq (hi : p.proj ∈ B.domain i) (hj : p.proj ∈ B.domain j) :
    (unitCoordinate j p : ℂ) = B.transition i j p.proj * unitCoordinate i p := by
  rw [unitCoordinate_eq hi hj, Circle.coe_mul, coe_unitTransition hi hj]

/-- The connection forms in two frames agree. -/
theorem frameForm_eq (hi : p.proj ∈ B.domain i) (hj : p.proj ∈ B.domain j) :
    frameForm i p = frameForm j p := by
  have ht : MDifferentiableAt I 𝓘(ℝ, ℂ) (B.transition i j) p.proj :=
    ((B.contMDiffOn_transition j i).contMDiffAt (((B.isOpen_domain j).inter
      (B.isOpen_domain i)).mem_nhds ⟨hj, hi⟩)).mdifferentiableAt (by simp)
  have hπ := (contMDiff_proj_unitBundle (B := B)).mdifferentiableAt (x := p) (by simp)
  have hu := mdifferentiableAt_unitCoordinate hi
  have h1 : (fun q : B.UnitBundle => (unitCoordinate j q : ℂ)) =ᶠ[𝓝 p]
      fun q => B.transition i j q.proj * unitCoordinate i q := by
    filter_upwards [eventually_mem_domain hi, eventually_mem_domain hj] with q
    using coe_unitCoordinate_eq
  refine ContinuousAlternatingMap.ext fun w => ?_
  obtain ⟨v, rfl⟩ : ∃ v, w = ![v] := ⟨w 0, funext fun k => by fin_cases k; rfl⟩
  have h2 : (id (mfderiv (I.prod (𝓡 1)) 𝓘(ℝ, ℂ) (fun q => (unitCoordinate j q : ℂ)) p v) : ℂ) =
      B.transition i j p.proj * (id (mfderiv (I.prod (𝓡 1)) 𝓘(ℝ, ℂ)
        (fun q => (unitCoordinate i q : ℂ)) p v) : ℂ) + unitCoordinate i p *
          mvfderiv I (B.transition i j) p.proj
            (mfderiv (I.prod (𝓡 1)) I (TotalSpace.proj : B.UnitBundle → M) p v) :=
    congrArg (fun T : E × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℂ => T v)
      (h1.mfderiv_eq.trans ((ht.hasMFDerivAt.comp p hπ.hasMFDerivAt).mul hu.hasMFDerivAt).mfderiv)
  rw [mfderiv_unitCoordinate hi, mfderiv_unitCoordinate hj, mvfderiv_transition hi hj,
    linearForm_apply, linearForm_apply, coe_unitCoordinate_eq hi hj] at h2
  have h3 : B.transition i j p.proj ≠ 0 := fun h => by simpa [h] using norm_transition hi hj
  have h4 : Complex.I * B.transition i j p.proj * unitCoordinate i p ≠ 0 :=
    mul_ne_zero (mul_ne_zero Complex.I_ne_zero h3) (Circle.coe_ne_zero _)
  refine Complex.ofReal_injective (mul_left_cancel₀ h4 ?_)
  push_cast at h2
  linear_combination -h2

variable (B) in
/-- The connection form of the circle bundle. -/
def unitForm (p : B.UnitBundle) : TangentSpace (I.prod (𝓡 1)) p [⋀^Fin 1]→L[ℝ] ℝ :=
  frameForm (B.core.indexAt p.proj) p

/-- Over each domain it is the form of the frame. -/
theorem unitForm_eq (hi : p.proj ∈ B.domain i) : B.unitForm p = frameForm i p :=
  frameForm_eq (B.core.mem_baseSet_at p.proj) hi

/-- The connection form is smooth. -/
theorem isSmoothForm_unitForm : IsSmoothForm (I.prod (𝓡 1)) B.unitForm :=
  isSmoothForm_of_forall_contDiffWithinAt fun p => by
    have hi : p.proj ∈ B.domain (B.core.indexAt p.proj) := B.core.mem_baseSet_at p.proj
    have hev := formInChart_eventuallyEq_of_eventuallyEq p
      (mem_extChartAt_target (I := I.prod (𝓡 1)) p) (η := B.unitForm) (η' := frameForm _)
      (by rw [extChartAt_to_inv]; exact (eventually_mem_domain hi).mono fun q => unitForm_eq)
    exact (contDiffWithinAt_frameForm hi).congr_of_eventuallyEq hev
      (hev.self_of_nhdsWithin (mem_range_self _))

/-- **The curvature of the circle bundle.** -/
theorem extDeriv_unitForm {w : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hw : B.HasCurvature w) (p : B.UnitBundle) :
    extDeriv (I.prod (𝓡 1)) B.unitForm p = -((2 * Real.pi) • pullback (I.prod (𝓡 1)) I
      (TotalSpace.proj : B.UnitBundle → M) w p) := by
  have hi : p.proj ∈ B.domain (B.core.indexAt p.proj) := B.core.mem_baseSet_at p.proj
  rw [extDeriv_congr_of_eqOn ((B.isOpen_domain _).preimage contMDiff_proj_unitBundle.continuous)
    (fun q hq => unitForm_eq hq) hi, extDeriv_frameForm hi]
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [pullback_apply, hw _ _ hi]
  rfl

/-- The connection form along a map to the circle bundle, from the coordinate in a frame. -/
theorem mfderiv_unitCoordinate_comp {F K N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [TopologicalSpace N] [ChartedSpace K N]
    {f : N → B.UnitBundle} {y : N} (hf : MDifferentiableAt J (I.prod (𝓡 1)) f y)
    (hi : (f y).proj ∈ B.domain i) (v : TangentSpace J y) :
    (id (mfderiv J 𝓘(ℝ, ℂ) (fun z => (unitCoordinate i (f z) : ℂ)) y v) : ℂ) =
      Complex.I * (B.unitForm (f y) ![mfderiv J (I.prod (𝓡 1)) f y v] -
        B.form i (f y).proj ![mfderiv J I (fun z => (f z).proj) y v] : ℝ) *
          unitCoordinate i (f y) := by
  have hu := mdifferentiableAt_unitCoordinate hi
  have h1 : (mfderiv J 𝓘(ℝ, ℂ) (fun z => (unitCoordinate i (f z) : ℂ)) y v : ℂ) =
      (mfderiv (I.prod (𝓡 1)) 𝓘(ℝ, ℂ) (fun q => (unitCoordinate i q : ℂ)) (f y)
        (mfderiv J (I.prod (𝓡 1)) f y v) : ℂ) :=
    congrArg (fun T : F →L[ℝ] ℂ => T v) (hu.hasMFDerivAt.comp y hf.hasMFDerivAt).mfderiv
  have h2 : (mfderiv J I (fun z => (f z).proj) y v : E) = (mfderiv (I.prod (𝓡 1)) I
      (TotalSpace.proj : B.UnitBundle → M) (f y) (mfderiv J (I.prod (𝓡 1)) f y v) : E) :=
    congrArg (fun T : F →L[ℝ] E => T v) (((contMDiff_proj_unitBundle (B := B)).mdifferentiableAt
      (x := f y) (by simp)).hasMFDerivAt.comp y hf.hasMFDerivAt).mfderiv
  have h3 := mfderiv_unitCoordinate hi (mfderiv J (I.prod (𝓡 1)) f y v)
  rw [← unitForm_eq hi] at h3
  refine Eq.trans h1 (h3.trans ?_)
  exact congrArg (fun w : E => Complex.I * (B.unitForm (f y) ![mfderiv J (I.prod (𝓡 1)) f y v] -
    B.form i (f y).proj ![w] : ℝ) * unitCoordinate i (f y)) h2.symm

/-- The connection form of the generator of the rotations. -/
theorem unitForm_rotation (p : B.UnitBundle) : (B.unitForm (Circle.exp 0 • p)
    ![mfderiv 𝓘(ℝ) (I.prod (𝓡 1)) (fun t : ℝ => Circle.exp t • p) 0 (1 : ℝ)] : ℝ) = 1 := by
  let γ (t : ℝ) : B.UnitBundle := Circle.exp t • p
  have hi : (γ 0).proj ∈ B.domain (B.core.indexAt p.proj) := B.core.mem_baseSet_at p.proj
  have hγ : MDifferentiableAt 𝓘(ℝ) (I.prod (𝓡 1)) γ 0 :=
    ((contMDiff_rotation (B := B)).contMDiffAt.comp (0 : ℝ)
      (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)
  set i := B.core.indexAt p.proj
  have h1 := mfderiv_unitCoordinate_comp hγ hi (1 : ℝ)
  have h2 : HasDerivAt (fun t => (unitCoordinate i (γ t) : ℂ))
      (Complex.I * unitCoordinate i (γ 0)) 0 := by
    have h3 : (fun t => (unitCoordinate i (γ t) : ℂ)) =
        fun t : ℝ => Complex.exp (t * Complex.I) * unitCoordinate i p := funext fun t => by
      rw [unitCoordinate_smul, Circle.coe_mul, Circle.coe_exp]
    have h4 := ((Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const Complex.I).cexp.mul_const
      (unitCoordinate i p : ℂ)
    rw [h3]
    refine h4.congr_deriv ?_
    rw [unitCoordinate_smul, Circle.coe_mul, Circle.coe_exp]
    simp
  have h3 : (mfderiv 𝓘(ℝ) I (fun t => (γ t).proj) 0 (1 : ℝ) : E) = 0 :=
    congrArg (fun T : ℝ →L[ℝ] E => T 1) (mfderiv_const (c := p.proj))
  have h4 : (B.form i (γ 0).proj ![mfderiv 𝓘(ℝ) I (fun t => (γ t).proj) 0 (1 : ℝ)] : ℝ) = 0 :=
    (congrArg (fun w : E => B.form i (γ 0).proj ![w]) h3).trans
      ((B.form i (γ 0).proj).map_coord_zero 0 rfl)
  have h5 : (id (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun t => (unitCoordinate i (γ t) : ℂ)) 0 (1 : ℝ)) : ℂ) =
      Complex.I * unitCoordinate i (γ 0) := by
    rw [mfderiv_eq_fderiv]
    exact h2.deriv
  rw [h5, h4, sub_zero] at h1
  have h6 : Complex.I * (unitCoordinate i (γ 0) : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Circle.coe_ne_zero _)
  refine Complex.ofReal_injective (mul_left_cancel₀ h6 ?_)
  rw [Complex.ofReal_one]
  linear_combination -h1

/-- The rotation by an element of the circle is smooth. -/
theorem contMDiff_circle_smul (c : Circle) :
    ContMDiff (I.prod (𝓡 1)) (I.prod (𝓡 1)) ∞ fun p : B.UnitBundle => c • p := by
  have h := (contMDiff_rotation (B := B)).comp
    (contMDiff_const (c := Complex.arg c) |>.prodMk contMDiff_id)
  rwa [show (fun p : B.UnitBundle => c • p) = _ from funext fun p => by
    rw [← Circle.exp_arg c]]

/-- The connection form is invariant. -/
theorem unitForm_smul (c : Circle) (p : B.UnitBundle) (v : TangentSpace (I.prod (𝓡 1)) p) :
    B.unitForm (c • p) ![mfderiv (I.prod (𝓡 1)) (I.prod (𝓡 1)) (fun q => c • q) p v] =
      B.unitForm p ![v] := by
  have hi : p.proj ∈ B.domain (B.core.indexAt p.proj) := B.core.mem_baseSet_at p.proj
  set i := B.core.indexAt p.proj
  have h1 : (id (mfderiv (I.prod (𝓡 1)) 𝓘(ℝ, ℂ)
      (fun q : B.UnitBundle => (unitCoordinate i (c • q) : ℂ)) p v) : ℂ) = Complex.I *
      (B.unitForm (c • p) ![mfderiv (I.prod (𝓡 1)) (I.prod (𝓡 1)) (fun q => c • q) p v] -
        B.form i p.proj ![mfderiv (I.prod (𝓡 1)) I (TotalSpace.proj : B.UnitBundle → M) p v] : ℝ) *
          unitCoordinate i (c • p) := mfderiv_unitCoordinate_comp
    ((contMDiff_circle_smul c).mdifferentiableAt (by simp)) hi v
  have h2 := mfderiv_unitCoordinate hi v
  rw [← unitForm_eq hi] at h2
  have hu := mdifferentiableAt_unitCoordinate hi
  have h3 : (id (mfderiv (I.prod (𝓡 1)) 𝓘(ℝ, ℂ)
      (fun q : B.UnitBundle => (unitCoordinate i (c • q) : ℂ)) p v) : ℂ) =
      c * (id (mfderiv (I.prod (𝓡 1)) 𝓘(ℝ, ℂ) (fun q => (unitCoordinate i q : ℂ)) p v) : ℂ) := by
    have h4 := (ContinuousLinearMap.mul ℝ ℂ (c : ℂ)).hasMFDerivAt.comp p hu.hasMFDerivAt
    exact congrArg (fun T : E × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℂ => T v)
      (h4.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q =>
        congrArg Circle.coeHom (unitCoordinate_smul c q))).mfderiv
  rw [h3, h2, unitCoordinate_smul, Circle.coe_mul] at h1
  have h6 : Complex.I * c * (unitCoordinate i p : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Circle.coe_ne_zero _)) (Circle.coe_ne_zero _)
  refine Complex.ofReal_injective (mul_left_cancel₀ h6 ?_)
  push_cast at h1
  linear_combination -h1

end HermitianLineConnection

end Manifold
