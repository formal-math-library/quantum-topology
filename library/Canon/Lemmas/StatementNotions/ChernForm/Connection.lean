/-
The Chern connection of a Hermitian metric on a line bundle over a complex scheme.
-/
import Canon.Geometry.Manifold.HermitianLineConnection
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Lemmas.StatementNotions.ChernForm.ComplexStructure
import Canon.Lemmas.StatementNotions.ChernForm.Metric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The Chern connection

Let `N` be a line bundle with a Hermitian metric over the smooth points `M` of a complex scheme.
The unit frames `s / |s|` of the local generators `s` of `N`, with the connection forms
`-(1/2) d log |s|² ∘ J`, make a Hermitian line bundle with unitary connection, and `i/2π` times its
curvature is the Chern form.

## Main results

* `StatementNotions.HasChernForm.exists_connection`: the Chern form is `i/2π` times the curvature of
  a Hermitian line bundle with connection, whose unit frames are those of the generators of `N`.
-/

open AlgebraicGeometry CategoryTheory Scheme.Modules Scheme.ValuedPoints Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace StatementNotions

/-- The derivative of `log |z|²`. -/
theorem exists_hasFDerivAt_log_norm_sq {z : ℂ} (hz : z ≠ 0) :
    ∃ L : ℂ →L[ℝ] ℝ, HasFDerivAt (fun z : ℂ => Real.log (‖z‖ ^ 2)) L z ∧
      ∀ v, L v = 2 * (v / z).re := by
  refine ⟨_, (hasStrictFDerivAt_norm_sq z).hasFDerivAt.log (by simpa using hz), fun v => ?_⟩
  simp [Complex.div_re, Complex.inner, Complex.sq_norm]
  field_simp

/-- The derivative of `z / |z|`. -/
theorem exists_hasFDerivAt_div_norm {z : ℂ} (hz : z ≠ 0) :
    ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (fun z : ℂ => z / ‖z‖) L z ∧
      ∀ v, L v = Complex.I * ((v / z).im : ℝ) * (z / ‖z‖) := by
  obtain ⟨L, hL, hv⟩ := exists_hasFDerivAt_log_norm_sq hz
  have e {w : ℂ} (hw : w ≠ 0) : Real.exp (-(1 / 2) * Real.log (‖w‖ ^ 2)) = ‖w‖⁻¹ := by
    rw [Real.log_pow, show -(1 / 2) * ((2 : ℕ) * Real.log ‖w‖) = -Real.log ‖w‖ by push_cast; ring,
      Real.exp_neg, Real.exp_log (norm_pos_iff.2 hw)]
  have h := (hasFDerivAt_id z).mul
    (Complex.ofRealCLM.hasFDerivAt.comp z (hL.const_mul (-(1 / 2))).exp)
  refine ⟨_, h.congr_of_eventuallyEq ?_, fun v => ?_⟩
  · filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    show w / ‖w‖ = w * ((Real.exp (-(1 / 2) * Real.log (‖w‖ ^ 2)) : ℝ) : ℂ)
    rw [e hw, Complex.ofReal_inv, div_eq_mul_inv]
  · obtain ⟨c, rfl⟩ : ∃ c, v = z * c := ⟨v / z, (mul_div_cancel₀ _ hz).symm⟩
    show z * ((Real.exp (-(1 / 2) * Real.log (‖z‖ ^ 2)) * (-(1 / 2) * L (z * c)) : ℝ) : ℂ) +
      ((Real.exp (-(1 / 2) * Real.log (‖z‖ ^ 2)) : ℝ) : ℂ) * (z * c) = _
    rw [e hz, hv, mul_div_cancel_left₀ _ hz]
    push_cast
    linear_combination (-(z / ‖z‖)) * Complex.re_add_im c

/-- The inner product of two numbers of norm one is their quotient. -/
theorem inner_div_norm {a b : ℂ} (ha : a ≠ 0) :
    inner ℂ (a / ‖a‖) (b * a / ‖b * a‖) = b / ‖b‖ := by
  have ha' : (‖a‖ : ℂ) ≠ 0 := by simpa using ha
  obtain rfl | hb := eq_or_ne b 0
  · simp
  have hb' : (‖b‖ : ℂ) ≠ 0 := by simpa using hb
  rw [RCLike.inner_apply, map_div₀, Complex.conj_ofReal, norm_mul, Complex.ofReal_mul]
  field_simp
  exact Complex.mul_conj' a

section Ratio

variable {X : Over (Spec (CommRingCat.of ℂ))} {N : X.left.Modules} {U W W' : X.left.Opens}
  {s : Γ(N, W)} {t : Γ(N, W')}

/-- The quotient `t / s` of a section by a generator, a regular function where both are defined. -/
def ratio (hs : IsGenerator N s) (t : Γ(N, W')) : Γ(X.left, W ⊓ W') :=
  ((hs _ inf_le_left).surjective (N.res inf_le_right t)).choose

/-- The quotient times the generator is the section. -/
theorem ratio_smul (hs : IsGenerator N s) (t : Γ(N, W')) :
    ratio hs t • N.res inf_le_left s = N.res inf_le_right t :=
  ((hs _ inf_le_left).surjective (N.res inf_le_right t)).choose_spec

/-- The quotients of three sections. -/
theorem evalOrZero_ratio_mul {e : Γ(N, U)} (he : IsGenerator N e) (hs : IsGenerator N s)
    (t : Γ(N, W')) {p : analyticPoints X} (hU : ⊤ ≤ p.1 ⁻¹ᵁ U) (hW : ⊤ ≤ p.1 ⁻¹ᵁ W)
    (hW' : ⊤ ≤ p.1 ⁻¹ᵁ W') :
    evalOrZero (ratio he t) p = evalOrZero (ratio hs t) p * evalOrZero (ratio he s) p := by
  let V := U ⊓ (W ⊓ W')
  have h₁ : V ≤ U ⊓ W' := le_inf inf_le_left (inf_le_right.trans inf_le_right)
  have h₂ : V ≤ W ⊓ W' := inf_le_right
  have h₃ : V ≤ U ⊓ W := le_inf inf_le_left (inf_le_right.trans inf_le_left)
  have hV : ⊤ ≤ p.1 ⁻¹ᵁ V := fun x hx => ⟨hU hx, hW hx, hW' hx⟩
  have key : X.left.presheaf.map (homOfLE h₁).op (ratio he t) =
      X.left.presheaf.map (homOfLE h₂).op (ratio hs t) *
        X.left.presheaf.map (homOfLE h₃).op (ratio he s) := by
    refine (he V inf_le_left).injective ?_
    have e₁ := congrArg (N.res h₁) (ratio_smul he t)
    have e₂ := congrArg (N.res h₂) (ratio_smul hs t)
    have e₃ := congrArg (N.res h₃) (ratio_smul he s)
    simp only [res_smul, res_res] at e₁ e₂ e₃
    show _ • _ = _ • _
    rw [mul_smul, e₃, e₂, e₁]
  rw [← evalOrZero_res h₁ _ hV, key, evalOrZero_mul _ _ hV, evalOrZero_res h₂ _ hV,
    evalOrZero_res h₃ _ hV]

end Ratio

section Metric

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  {X : Over (Spec (CommRingCat.of ℂ))} {j : M → analyticPoints X}
  {J : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x} {N : X.left.Modules}
  {h : ∀ {W : X.left.Opens}, Γ(N, W) → M → ℝ}

/-- The one-form `du ∘ J` of a smooth function `u` is smooth. -/
theorem IsComplexStructure.contDiffWithinAt_comp [IsManifold I ∞ M] [FiniteDimensional ℝ E]
    (hJ : IsComplexStructure I j J) {u : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U) {x : M} (hx : x ∈ U) :
    ContDiffWithinAt ℝ ∞ (Manifold.formInChartB I x fun y => ContinuousAlternatingMap.ofSubsingleton
      ℝ (TangentSpace I y) ℝ (0 : Fin 1) ((mfderiv I 𝓘(ℝ, ℝ) u y).comp (J y))) (range I)
      (extChartAt I x x) := by
  have hD : ContDiffWithinAt ℝ ∞ (fderivWithin ℝ (u ∘ (extChartAt I x).symm) (range I)) (range I)
      (extChartAt I x x) :=
    (contMDiffAt_iff.1 (hu.contMDiffAt (hU.mem_nhds hx))).2.fderivWithin_right I.uniqueDiffOn
      (by simp) (mem_range_self _)
  have hc : ContinuousWithinAt (extChartAt I x).symm (range I) (extChartAt I x x) :=
    (continuousOn_extChartAt_symm x _ (mem_extChartAt_target x)).mono_of_mem_nhdsWithin
      (extChartAt_target_mem_nhdsWithin x)
  have heq : (Manifold.formInChartB I x fun y => ContinuousAlternatingMap.ofSubsingleton
      ℝ (TangentSpace I y) ℝ (0 : Fin 1) ((mfderiv I 𝓘(ℝ, ℝ) u y).comp (J y)))
      =ᶠ[𝓝[range I] extChartAt I x x] fun z => ContinuousAlternatingMap.ofSubsingletonLIE
        (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)
        ((fderivWithin ℝ (u ∘ (extChartAt I x).symm) (range I) z).comp (inChart J x z)) := by
    filter_upwards [extChartAt_target_mem_nhdsWithin x,
      hc.eventually (hU.mem_nhds (by rwa [extChartAt_to_inv]))] with z hz hy
    ext v
    refine Eq.trans (congrArg (mfderiv I 𝓘(ℝ, ℝ) u ((extChartAt I x).symm z)) ?_)
      (fderivWithin_comp_extChartAt_symm hz
        ((hu.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)) _).symm
    exact (tangentCoordChange_tangentCoordChange ((extChartAt I x).map_target hz) _).symm
  refine ContDiffWithinAt.congr_of_eventuallyEq ?_ heq (heq.self_of_nhdsWithin (mem_range_self _))
  exact (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
    (0 : Fin 1)).contDiff.comp_contDiffWithinAt (hD.clm_comp (hJ.contDiffWithinAt_inChart x))

/-- The lengths of a generator and of another section differ by the quotient. -/
theorem IsHermitianMetric.apply_eq (hh : IsHermitianMetric I j N h) {W W' : X.left.Opens}
    {s : Γ(N, W)} (hs : IsGenerator N s) (t : Γ(N, W')) {x : M} (hx : x ∈ pointsOver j W)
    (hx' : x ∈ pointsOver j W') :
    h t x = ‖evalOrZero (ratio hs t) (j x)‖ ^ 2 * h s x := by
  have hV : x ∈ pointsOver j (W ⊓ W') := fun y hy => ⟨hx hy, hx' hy⟩
  have e₁ := hh.1 inf_le_left s (ratio hs t) x hV
  have e₂ := hh.1 inf_le_right t 1 x hV
  have e₃ : regularFunction j (1 : Γ(X.left, W ⊓ W')) x = 1 :=
    (evalOrZero_of_mem _ hV).trans (map_one _)
  rw [one_smul, e₃, norm_one, one_pow, one_mul] at e₂
  exact (e₂.symm.trans (congrArg (h · x) (ratio_smul hs t).symm)).trans e₁

/-- The quotient of two generators has no zeros. -/
theorem IsHermitianMetric.ratio_ne_zero (hh : IsHermitianMetric I j N h) {W W' : X.left.Opens}
    {s : Γ(N, W)} (hs : IsGenerator N s) {t : Γ(N, W')} (ht : IsGenerator N t) {x : M}
    (hx : x ∈ pointsOver j W) (hx' : x ∈ pointsOver j W') :
    evalOrZero (ratio hs t) (j x) ≠ 0 := fun h0 => by
  have := (hh.2 t ht).2 x hx'
  simp [hh.apply_eq hs t hx hx', h0] at this

/-- The logarithm of the square of the length of a generator is smooth. -/
theorem IsHermitianMetric.contMDiffOn_log (hh : IsHermitianMetric I j N h) {W : X.left.Opens}
    {s : Γ(N, W)} (hs : IsGenerator N s) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => Real.log (h s y)) (pointsOver j W) := fun x hx =>
  (Real.contDiffAt_log.2 ((hh.2 s hs).2 x hx).ne').contMDiffAt.comp_contMDiffWithinAt x
    ((hh.2 s hs).1 x hx)

/-- The local generators of a line bundle. -/
abbrev LocalGenerator (N : X.left.Modules) : Type :=
  {s : Σ W : X.left.Opens, Γ(N, W) // IsGenerator N s.2}

omit [TopologicalSpace M] in
variable (j) in
/-- Near every point the line bundle has a generator. -/
theorem exists_localGenerator (hN : N.IsInvertible) (x : M) :
    ∃ e : LocalGenerator N, x ∈ pointsOver j e.1.1 := by
  obtain ⟨W, hW, s, hs⟩ := hN.exists_isGenerator ((j x).1 default)
  refine ⟨⟨⟨W, s⟩, hs⟩, fun y _ => ?_⟩
  rwa [Subsingleton.elim y default]

variable (J) (h) in
/-- The form `-(1/2) d log |s|² ∘ J`. -/
def chernConnectionForm {W : X.left.Opens} (s : Γ(N, W)) :
    (y : M) → TangentSpace I y [⋀^Fin 1]→L[ℝ] ℝ :=
  (-(1 / 2) : ℝ) • fun y => ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) ℝ
    (0 : Fin 1) ((mfderiv I 𝓘(ℝ, ℝ) (fun z => Real.log (h s z)) y).comp (J y))

/-- The transition functions and the connection forms satisfy the law of a connection. -/
theorem mfderiv_ratio_div_norm [IsManifold I ∞ M] (hJ : IsComplexStructure I j J)
    (hh : IsHermitianMetric I j N h) {W W' : X.left.Opens} {s : Γ(N, W)} (hs : IsGenerator N s)
    {t : Γ(N, W')} (ht : IsGenerator N t) {x : M} (hx : x ∈ pointsOver j W)
    (hx' : x ∈ pointsOver j W') (v : TangentSpace I x) :
    (mfderiv I 𝓘(ℝ, ℂ) (fun y => evalOrZero (ratio hs t) (j y) /
        (‖evalOrZero (ratio hs t) (j y)‖ : ℂ)) x v : ℂ) =
      Complex.I * ((chernConnectionForm J h t x ![v] - chernConnectionForm J h s x ![v] : ℝ) : ℂ) *
        (evalOrZero (ratio hs t) (j x) / (‖evalOrZero (ratio hs t) (j x)‖ : ℂ)) := by
  have hV : x ∈ pointsOver j (W ⊓ W') := fun y hy => ⟨hx hy, hx' hy⟩
  have h0 := hh.ratio_ne_zero hs ht hx hx'
  have hf := ((hJ.contMDiffAt (ratio hs t) hV).mdifferentiableAt (by simp)).hasMFDerivAt
  obtain ⟨L, hL, hLv⟩ := exists_hasFDerivAt_div_norm h0
  obtain ⟨K, hK, hKv⟩ := exists_hasFDerivAt_log_norm_sq h0
  have hlog {W : X.left.Opens} {s : Γ(N, W)} (hs : IsGenerator N s) (hx : x ∈ pointsOver j W) :=
    (((hh.contMDiffOn_log hs).contMDiffAt ((hJ.isOpen_pointsOver W).mem_nhds hx)).mdifferentiableAt
      (by simp)).hasMFDerivAt
  have hadd := ((hK.hasMFDerivAt.comp x hf).add (hlog hs hx)).congr_of_eventuallyEq
    (f₁ := fun y => Real.log (h t y)) (by
      filter_upwards [(hJ.isOpen_pointsOver _).mem_nhds hV] with y hy
      have hy₁ : y ∈ pointsOver j W := fun z hz => (hy hz).1
      have hy₂ : y ∈ pointsOver j W' := fun z hz => (hy hz).2
      refine (congrArg Real.log (hh.apply_eq hs t hy₁ hy₂)).trans (Real.log_mul ?_ ?_)
      · simpa using hh.ratio_ne_zero hs ht hy₁ hy₂
      · exact ((hh.2 s hs).2 y hy₁).ne')
  refine (congrArg (fun T : E →L[ℝ] ℂ => T v) (hL.hasMFDerivAt.comp x hf).mfderiv).trans
    ((hLv _).trans ?_)
  let D {W : X.left.Opens} (s : Γ(N, W)) : E →L[ℝ] ℝ :=
    mfderiv I 𝓘(ℝ, ℝ) (fun y => Real.log (h s y)) x
  have hD {W : X.left.Opens} (s : Γ(N, W)) :
      chernConnectionForm J h s x ![v] = -(1 / 2) * D s (J x v) := rfl
  have e : D t (J x v) = K (mvfderiv I (regularFunction j (ratio hs t)) x (J x v)) + D s (J x v) :=
    congrArg (fun T : E →L[ℝ] ℝ => T (J x v)) hadd.mfderiv
  have e' : chernConnectionForm J h t x ![v] - chernConnectionForm J h s x ![v] =
      (mvfderiv I (regularFunction j (ratio hs t)) x v / evalOrZero (ratio hs t) (j x)).im := by
    rw [hD, hD, e, (hJ.2.1 _).2 x hV, hKv, mul_div_assoc, Complex.I_mul_re]
    ring
  rw [e']
  rfl

/-- The unit frame `s / |s|` of a section, as a number: its quotient with that of a fixed generator
near the point. -/
def unitFrame (j : M → analyticPoints X) (hN : N.IsInvertible) {W : X.left.Opens} (s : Γ(N, W))
    (x : M) : ℂ :=
  let r := evalOrZero (ratio (exists_localGenerator j hN x).choose.2 s) (j x)
  r / ‖r‖

/-- The transition functions of the unit frames. -/
theorem inner_unitFrame (hN : N.IsInvertible) (hh : IsHermitianMetric I j N h)
    {W W' : X.left.Opens} {s : Γ(N, W)} (hs : IsGenerator N s) (t : Γ(N, W')) {x : M}
    (hx : x ∈ pointsOver j W) (hx' : x ∈ pointsOver j W') :
    inner ℂ (unitFrame j hN s x) (unitFrame j hN t x) = evalOrZero (ratio hs t) (j x) /
      (‖evalOrZero (ratio hs t) (j x)‖ : ℂ) := by
  have h0 := (exists_localGenerator j hN x).choose_spec
  simp only [unitFrame]
  rw [evalOrZero_ratio_mul (exists_localGenerator j hN x).choose.2 hs t h0 hx hx']
  exact inner_div_norm (hh.ratio_ne_zero _ hs h0 hx)

/-- **The Chern connection** of a Hermitian metric on a line bundle: the unit frames `s / |s|` of
the local generators `s`, with the forms `-(1/2) d log |s|² ∘ J`. -/
def chernConnection [IsManifold I ∞ M] [FiniteDimensional ℝ E] (hJ : IsComplexStructure I j J)
    (hN : N.IsInvertible) (hh : IsHermitianMetric I j N h) :
    Manifold.HermitianLineConnection I M where
  Line _ := ℂ
  finrank_line _ := Module.finrank_self ℂ
  Index := LocalGenerator N
  domain s := pointsOver j s.1.1
  isOpen_domain s := hJ.isOpen_pointsOver s.1.1
  exists_mem_domain := exists_localGenerator j hN
  frame s := unitFrame j hN s.1.2
  norm_frame s x hx := by
    have := hh.ratio_ne_zero (exists_localGenerator j hN x).choose.2 s.2
      (exists_localGenerator j hN x).choose_spec hx
    simp [unitFrame, this]
  contMDiffOn_transition s t := by
    refine ContMDiffOn.congr (fun x hx => ?_) fun x hx => inner_unitFrame hN hh s.2 t.1.2 hx.1 hx.2
    have h0 := hh.ratio_ne_zero s.2 t.2 hx.1 hx.2
    have h0' : (‖evalOrZero (ratio s.2 t.1.2) (j x)‖ : ℂ) ≠ 0 := by simpa using h0
    have hn : ContDiffAt ℝ ∞ (fun z : ℂ => (‖z‖ : ℂ)) (evalOrZero (ratio s.2 t.1.2) (j x)) :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp _ (contDiffAt_norm ℝ h0)
    have hu : ContDiffAt ℝ ∞ (fun z : ℂ => z / ‖z‖) (evalOrZero (ratio s.2 t.1.2) (j x)) :=
      (contDiffAt_fun_id.mul (hn.inv h0')).congr_of_eventuallyEq
        (.of_forall fun z => div_eq_mul_inv _ _)
    have hV : x ∈ pointsOver j (s.1.1 ⊓ t.1.1) := fun y hy => ⟨hx.1 hy, hx.2 hy⟩
    exact (hu.contMDiffAt.comp x (hJ.contMDiffAt _ hV)).contMDiffWithinAt
  form s := chernConnectionForm J h s.1.2
  contDiffOn_form s x₀ z hz := by
    refine (Manifold.contDiffWithinAt_formInChart x₀ hz.1 ?_).mono
      (inter_subset_left.trans (extChartAt_target_subset_range x₀))
    rw [chernConnectionForm, Manifold.formInChart_smul]
    exact (hJ.contDiffWithinAt_comp (hJ.isOpen_pointsOver s.1.1) (hh.contMDiffOn_log s.2)
      hz.2).const_smul (-(1 / 2) : ℝ)
  mfderiv_transition s t x hx v := by
    have hev := eventuallyEq_of_mem (((hJ.isOpen_pointsOver s.1.1).inter
      (hJ.isOpen_pointsOver t.1.1)).mem_nhds hx)
      fun y hy => inner_unitFrame hN hh s.2 t.1.2 hy.1 hy.2
    rw [inner_unitFrame hN hh s.2 t.1.2 hx.1 hx.2]
    exact (congrArg (fun T : E →L[ℝ] ℂ => T v) hev.mfderiv_eq).trans
      (mfderiv_ratio_div_norm hJ hh s.2 t.2 hx.1 hx.2 v)

/-- The curvature of the Chern connection is the Chern form, up to the factor `i/2π`. -/
theorem hasCurvature_chernConnection [IsManifold I ∞ M] [FiniteDimensional ℝ E]
    {w : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (hJ : IsComplexStructure I j J)
    (hN : N.IsInvertible) (hh : IsHermitianMetric I j N h)
    (hw : ∀ {W : X.left.Opens} (s : Γ(N, W)), IsGenerator N s → ∀ x ∈ pointsOver j W,
      w x = (4 * Real.pi)⁻¹ • Manifold.extDeriv I (fun y =>
        ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) ℝ (0 : Fin 1)
          ((mvfderiv I (fun z => Real.log (h s z)) y).comp (J y))) x) :
    (chernConnection hJ hN hh).HasCurvature w := fun (s : LocalGenerator N) x hx => by
  have e (η : E [⋀^Fin 2]→L[ℝ] ℝ) :
      (-(1 / 2) : ℝ) • η = -((2 * Real.pi) • (4 * Real.pi)⁻¹ • η) := by
    refine ContinuousAlternatingMap.ext fun u => ?_
    show -(1 / 2) * η u = -(2 * Real.pi * ((4 * Real.pi)⁻¹ * η u))
    field_simp
    ring
  rw [hw s.1.2 s.2 x hx]
  exact (congrFun (Manifold.extDeriv_smul _ _) x).trans (e _)

/-- The unit frames of `s` and `f s` differ by `f / |f|`. -/
theorem inner_unitFrame_smul (hN : N.IsInvertible) (hh : IsHermitianMetric I j N h)
    {W : X.left.Opens} {s : Γ(N, W)} (hs : IsGenerator N s) (f : Γ(X.left, W)) {x : M}
    (hx : x ∈ pointsOver j W) : inner ℂ (unitFrame j hN s x) (unitFrame j hN (f • s) x) =
      evalOrZero f (j x) / (‖evalOrZero f (j x)‖ : ℂ) := by
  have e : ratio hs (f • s) = X.left.presheaf.map (homOfLE inf_le_left).op f :=
    (hs _ inf_le_left).injective ((ratio_smul hs _).trans (res_smul _ _ _))
  have hV : x ∈ pointsOver j (W ⊓ W) := fun y hy => ⟨hx hy, hx hy⟩
  rw [inner_unitFrame hN hh hs (f • s) hx hx, e, evalOrZero_res _ _ hV]

/-- **The Chern form is a curvature.**  If `w` is the Chern form of a Hermitian metric on `N`, then
`w` is `i/2π` times the curvature of a Hermitian line bundle with connection.  It has a unit frame
for each local generator of `N`, and the frames of `s` and `f s` differ by `f / |f|`. -/
theorem HasChernForm.exists_connection [IsManifold I ∞ M] [FiniteDimensional ℝ E]
    {w : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (hw : HasChernForm I j N w) :
    ∃ (B : Manifold.HermitianLineConnection I M)
      (σ : ∀ {W : X.left.Opens} (s : Γ(N, W)), IsGenerator N s → B.Index), B.HasCurvature w ∧
        ∀ {W : X.left.Opens} (s : Γ(N, W)) (hs : IsGenerator N s) (f : Γ(X.left, W))
          (hf : IsGenerator N (f • s)), ∀ x ∈ pointsOver j W, x ∈ B.domain (σ s hs) ∧
            inner ℂ (B.frame (σ s hs) x) (B.frame (σ (f • s) hf) x) =
              evalOrZero f (j x) / (‖evalOrZero f (j x)‖ : ℂ) := by
  obtain ⟨hN, J, hJ, h, hh, hw⟩ := hw
  exact ⟨chernConnection hJ hN hh, fun s hs => (⟨⟨_, s⟩, hs⟩ : LocalGenerator N),
    hasCurvature_chernConnection hJ hN hh hw,
    fun s hs f hf x hx => ⟨hx, inner_unitFrame_smul hN hh hs f hx⟩⟩

end Metric

end StatementNotions
