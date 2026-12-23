/-
Square roots of gauge transformations which move a term little.
-/
import Canon.Lemmas.MonopoleFloer.Push.PhaseTurns
import Canon.Lemmas.MonopoleFloer.Signs.PlacedTerms
import Canon.Lemmas.SeibergWitten.VortexSurface.WindowPhase

/-!
# Square roots of gauge transformations

If the perturbation is a one-form, then the terms of order zero of the extended Hessians at two
pairs are near each other if and only if the pairs are.  So a gauge transformation which moves the
term of an irreducible pair little has a small logarithm, and half of it gives a square root.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.norm_limitTerm_sub_le`: terms of pairs near each other.
* `FurtherProofs.MonopoleKnot.SliceDatum.norm_toSection_sub_le`: pairs whose terms are near each
  other.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_mul_self_eq`: **square roots**.
-/

open scoped ComplexConjugate ContDiff Manifold Quaternion RealInnerProductSpace
open Manifold MeasureTheory MonopoleFloer SeibergWitten Set UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

section Gauge

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [ConnectedSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- **Gauge transformations which move an irreducible pair little** have small logarithms. -/
private theorem exists_eq_exp (hu0 : ∀ y, u y ≠ 0) {x : MonopoleFloer.Field Y} (hx0 : x.2 ≠ 0) :
    ∃ T > 0, ∀ {a : ℝ}, T * a ≤ 1 → ∀ g ∈ gaugeGroup Y,
      (∀ y, (∀ k, |(gaugeField he u g x - x).1 y k| ≤ 2 * a) ∧
        ‖(gaugeField he u g x - x).2 y‖ ≤ a) →
      ∃ θ : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ ∧
        ∀ y, g y = Complex.exp (θ y * Complex.I) ∧ |θ y| ≤ T * a := by
  obtain ⟨L, hL⟩ := VortexSurface.exists_norm_sub_le_of_norm_frameDeriv_le (V := ℂ) he
  obtain ⟨y₀, hy₀⟩ := Function.ne_iff.1 hx0
  have hm : 0 < ‖x.2 y₀‖ := norm_pos_iff.2 hy₀
  refine ⟨2 * (|L| + ‖x.2 y₀‖⁻¹), by positivity, fun {a} ha g hg h => ?_⟩
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (h y₀).2
  have h1 (y : Y) (k : Fin 3) : ‖frameDeriv e k g y‖ ≤ a := by
    have h2 := (h y).1 k
    set b := (conj (g y) * frameDeriv e k g y).im with hb
    have h3 : (gaugeField he u g x - x).1 y k = -(2 * b) := by
      rw [hb, ← inv_eq_conj hg]
      exact (sub_right_comm _ _ _).trans (sub_eq_neg_self.2 (sub_self _))
    rw [h3, abs_neg, abs_mul, abs_two] at h2
    rw [eq_I_mul_im_mul (hg.2 y) (re_conj_mul_frameDeriv hg.1 hg.2 k y), norm_mul, norm_mul,
      hg.2, Complex.norm_I, Complex.norm_real, one_mul, mul_one, Real.norm_eq_abs]
    linarith
  have h2 : ‖g y₀ - 1‖ ≤ ‖x.2 y₀‖⁻¹ * a := by
    have h3 := (h y₀).2
    have h4 : (gaugeField he u g x - x).2 y₀ =
        spinorSMul (direction he u y₀) (g y₀ - 1) (x.2 y₀) := by
      rw [Cylinder.spinorSMul_sub_left]
      simp [spinorSMul, gaugeField]
    rw [h4, Cylinder.norm_spinorSMul_eq (direction_sq_add_sq_add_sq he u (hu0 y₀))] at h3
    rwa [inv_mul_eq_div, le_div_iff₀ hm]
  have h3 (y : Y) : 2 * ‖g y - 1‖ ≤ 2 * (|L| + ‖x.2 y₀‖⁻¹) * a := by
    have h3 := norm_sub_le_norm_sub_add_norm_sub (g y) (g y₀) 1
    have h4 := mul_le_mul_of_nonneg_right (le_abs_self L) ha0
    linarith [hL g a hg.1 h1 y y₀]
  refine ⟨fun y => (g y).arg, fun y => ?_, fun y => ⟨?_, ?_⟩⟩
  · have h4 : g y ∈ Complex.slitPlane := by
      simpa using Complex.mem_slitPlane_of_norm_lt_one
        (show ‖g y - 1‖ < 1 by linarith [h3 y, norm_nonneg (g y - 1)])
    have h5 : ContDiffAt ℝ ∞ Complex.arg (g y) :=
      (Complex.imCLM.contDiff.contDiffAt.comp _ ((Complex.contDiffAt_log h4).restrict_scalars
        ℝ)).congr_of_eventuallyEq (.of_forall fun w => (Complex.log_im w).symm)
    exact h5.contMDiffAt.comp y (hg.1 y)
  · have h4 := Complex.norm_mul_exp_arg_mul_I (g y)
    rw [hg.2, Complex.ofReal_one, one_mul] at h4
    exact h4.symm
  · have h4 := Complex.angle_le_mul_norm_sub (hg.2 y) norm_one
    rw [Complex.angle_one_right (norm_ne_zero_iff.1 (by simp [hg.2 y]))] at h4
    refine h4.trans ((mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans (h3 y))
    linarith [Real.pi_le_four]

end Gauge

namespace SliceDatum

open InstantonKnot

attribute [local instance] normedSections innerSections

variable {D : SliceDatum}

/-- The norm of the product with a spinor. -/
private theorem norm_pairProduct {u v : PairSpace} (hv : v.fst = 0) :
    ‖pairProduct u v‖ = ‖u‖ * ‖v.snd‖ := by
  have h1 (p : ℍ[ℝ]) : ‖phase Complex.I p‖ = ‖p‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [sq, sq, ← Quaternion.normSq_eq_norm_mul_self, ← Quaternion.normSq_eq_norm_mul_self,
      Quaternion.normSq_def', Quaternion.normSq_def']
    simp [phase] <;> ring
  have h2 : ‖spinorPairing u.snd v.snd‖ = ‖u.snd‖ * ‖v.snd‖ := by
    rw [spinorPairing_apply, LinearIsometryEquiv.norm_map, norm_mul, h1, norm_star]
  have h3 : pairProduct u v =
      WithLp.toLp 2 (spinorPairing u.snd v.snd, clifford u.fst (phase Complex.I v.snd)) := by
    rw [pairProduct_apply, hv]
    simp
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [h3, WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2 u, add_mul, add_comm]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  rw [h2, norm_clifford, h1, mul_pow, mul_pow, add_comm]

/-- The extended Hessians at two pairs differ by a product, if the perturbation is a one-form. -/
private theorem hessian_sub_apply {c : D.Slice → Fin 3 → ℝ} (hD : D.perturbation = fun _ => (c, 0))
    {x x' : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x) (hx' : IsSmoothField x')
    {w : Extended D.Slice} (hw : IsSmoothExtended w) (y : D.Slice) :
    (D.hessian hx' (.mk D.pairs (D.toSection w) (D.isSmooth_toSection hw)) -
      D.hessian hx (.mk D.pairs (D.toSection w) (D.isSmooth_toSection hw)) :
        SmoothSection D.pairs) y = slicePair (pairProduct
          (slicePair.symm (D.toSection (0, x' - x) y)) (slicePair.symm (D.toSection w y))) := by
  have h1 (z : MonopoleFloer.Field D.Slice) :
      D.toSection (0, fieldDerivative D.perturbation ![w.2] z) y = 0 := by
    rw [hD, fieldDerivative_const_succ]
    have h2 := congrFun (D.toSection_smul 0 0) y
    rwa [zero_smul, zero_smul] at h2
  have h2 : D.toSection (0, x' - x) y = D.toSection (0, x') y - D.toSection (0, x) y := by
    have h3 := congrFun (D.toSection_add (0, x' - x) (0, x)) y
    rw [Prod.mk_add_mk, add_zero, sub_add_cancel] at h3
    exact eq_sub_of_add_eq h3.symm
  rw [SmoothSection.coe_sub, Pi.sub_apply, hessian_eq hx' hw, hessian_eq hx hw, h1, h1, add_zero,
    add_zero, add_sub_add_left_eq_sub, h2, map_sub, map_sub, LinearMap.sub_apply, map_sub]

/-- The terms of two pairs, applied to a section. -/
private theorem limitTerm_sub_coe {x x' : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x)
    (hx' : IsSmoothField x') (v : SmoothSection D.pairs) :
    (D.limitTerm hx' - D.limitTerm hx) v =
      ((D.hessian hx' v - D.hessian hx v : SmoothSection D.pairs) :
        Completion (SmoothSection D.pairs)) := by
  rw [sub_apply, limitTerm_coe, limitTerm_coe, ← Completion.coe_sub, sub_sub_sub_cancel_right]

variable {c : D.Slice → Fin 3 → ℝ} (hD : D.perturbation = fun _ => (c, 0))
  {x x' : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x) (hx' : IsSmoothField x')
include hD

/-- **The terms of two pairs are near each other** if the pairs are. -/
theorem norm_limitTerm_sub_le {r : ℝ} (h : ∀ y, ‖D.toSection (0, x' - x) y‖ ≤ r) :
    ‖D.limitTerm hx' - D.limitTerm hx‖ ≤ ‖pairProduct.toContinuousBilinearMap‖ * r := by
  have hr : 0 ≤ r := (norm_nonneg _).trans (h (Classical.arbitrary _))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  refine Completion.induction_on v (isClosed_le (by fun_prop) (by fun_prop)) fun v => ?_
  rw [limitTerm_sub_coe, Completion.norm_coe, Completion.norm_coe]
  refine SmoothSection.norm_le_mul fun y => ?_
  obtain ⟨f, rfl⟩ := D.sectionEquiv.surjective v
  refine (congrArg norm (hessian_sub_apply hD hx hx' (isSmoothExtended_symm f.contMDiff)
    y)).trans_le ?_
  rw [slicePair.norm_map]
  have h1 := pairProduct.toContinuousBilinearMap.le_opNorm₂
    (slicePair.symm (D.toSection (0, x' - x) y))
    (slicePair.symm (D.toSection (extendedSection.symm f) y))
  rw [slicePair.symm.norm_map, slicePair.symm.norm_map] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact mul_le_mul_of_nonneg_left (h y) (norm_nonneg _)

/-- **Two pairs are near each other** if their terms are. -/
theorem norm_toSection_sub_le (y : D.Slice) :
    ‖D.toSection (0, x' - x) y‖ ≤ ‖D.limitTerm hx' - D.limitTerm hx‖ := by
  set r := ‖D.limitTerm hx' - D.limitTerm hx‖
  by_contra! h
  have h1 : Continuous fun z => ‖D.toSection (0, x' - x) z‖ :=
    (D.isSmooth_toSection ⟨contMDiff_const, hx'.1.sub hx.1, hx'.2.sub hx.2⟩).continuous_norm
  obtain ⟨f, hf0, hf1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) (𝓡 3)
    (isClosed_le h1 continuous_const) (isClosed_singleton (x := y))
    (disjoint_singleton_right.2 (not_le.2 h))
  let w : Extended D.Slice := (0, 0, fun z => f z • 1)
  have hw : IsSmoothExtended w :=
    ⟨contMDiff_const, contMDiff_const, f.contMDiff.smul contMDiff_const⟩
  let v : SmoothSection D.pairs := .mk D.pairs (D.toSection w) (D.isSmooth_toSection hw)
  have h2 (z : D.Slice) : (slicePair.symm (D.toSection w z)).fst = 0 := by
    have h3 : (D.toSection w z).fst = 0 := by
      refine WithLp.ofLp_injective 2 (Prod.ext rfl ?_)
      ext i
      exact zero_div 2
    exact (congrArg (consForm 3 ℝ) h3).trans (map_zero _)
  have h3 (z : D.Slice) : ‖(slicePair.symm (D.toSection w z)).snd‖ = |f z| := by
    refine (norm_toSpinor (Φ := fun z => f z • 1) ..).trans ?_
    rw [norm_smul, norm_one, mul_one, Real.norm_eq_abs]
  have h4 (z : D.Slice) : ‖v z‖ = |f z| := by
    have h5 := WithLp.prod_norm_sq_eq_of_L2 (slicePair.symm (D.toSection w z))
    rw [h2, h3, norm_zero, zero_pow two_ne_zero, zero_add, slicePair.symm.norm_map] at h5
    exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).1 h5
  have h5 (z : D.Slice) : ‖(D.hessian hx' v - D.hessian hx v : SmoothSection D.pairs) z‖ =
      ‖D.toSection (0, x' - x) z‖ * |f z| := by
    rw [hessian_sub_apply hD hx hx' hw, slicePair.norm_map, norm_pairProduct (h2 z), h3,
      slicePair.symm.norm_map]
  have h6 (u : SmoothSection D.pairs) : ‖u‖ ^ 2 = ∫ z, ‖u z‖ ^ 2 ∂D.metric.volume := by
    simp only [← real_inner_self_eq_norm_sq, SmoothSection.inner_def]
  have h7 := (D.limitTerm hx' - D.limitTerm hx).le_opNorm v
  rw [limitTerm_sub_coe, Completion.norm_coe, Completion.norm_coe] at h7
  have h8 := pow_le_pow_left₀ (norm_nonneg _) h7 2
  rw [mul_pow, h6, h6, ← integral_const_mul] at h8
  simp only [h5, h4, mul_pow, sq_abs] at h8
  have h9 {g : D.Slice → ℝ} (hg : Continuous g) : Integrable g D.metric.volume :=
    hg.integrable_of_hasCompactSupport (.of_compactSpace g)
  have hf : Continuous f := f.contMDiff.continuous
  have h10 : 0 < ∫ z, (‖D.toSection (0, x' - x) z‖ ^ 2 * f z ^ 2 - r ^ 2 * f z ^ 2)
      ∂D.metric.volume := by
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := y) (by fun_prop)
      (.of_compactSpace _) (fun z => ?_) ?_
    · rw [← sub_mul]
      rcases le_or_gt ‖D.toSection (0, x' - x) z‖ r with hz | hz
      · simp [hf0 hz]
      · exact mul_nonneg (sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _) hz.le 2)) (sq_nonneg _)
    · rw [hf1 rfl, Pi.one_apply, one_pow, mul_one, mul_one]
      exact (sub_pos.2 (pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero)).ne'
  rw [integral_sub (h9 (by fun_prop)) (h9 (by fun_prop))] at h10
  linarith

omit hD in
/-- The norm of a pair as a section. -/
private theorem norm_toSection_pair (z : MonopoleFloer.Field D.Slice) (y : D.Slice) :
    (∀ k, |z.1 y k| ≤ 2 * ‖D.toSection (0, z) y‖) ∧ ‖z.2 y‖ ≤ ‖D.toSection (0, z) y‖ ∧
      ∀ a b : ℝ, (∀ k, |z.1 y k| ≤ a) → ‖z.2 y‖ ≤ b → ‖D.toSection (0, z) y‖ ≤ a + b := by
  have h1 : ‖D.toSection (0, z) y‖ ^ 2 = ∑ k, (z.1 y k / 2) ^ 2 + ‖z.2 y‖ ^ 2 := by
    rw [toSection, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2]
    simp [norm_toSpinor, div_pow]
  refine ⟨fun k => ?_, ?_, fun a b ha hb => ?_⟩
  · have h2 := Finset.single_le_sum (f := fun k => (z.1 y k / 2) ^ 2) (fun k _ => sq_nonneg _)
      (Finset.mem_univ k)
    have h3 := abs_le_of_sq_le_sq (a := z.1 y k / 2) (b := ‖D.toSection (0, z) y‖)
      (by linarith [sq_nonneg ‖z.2 y‖]) (norm_nonneg _)
    rw [abs_le] at h3 ⊢
    constructor <;> linarith
  · refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => sq_nonneg (z.1 y k / 2)]
  · have ha0 : 0 ≤ a := (abs_nonneg _).trans (ha 0)
    have hb0 : 0 ≤ b := (norm_nonneg _).trans hb
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    have h2 (k : Fin 3) : z.1 y k ^ 2 ≤ a ^ 2 := sq_le_sq' (abs_le.1 (ha k)).1 (abs_le.1 (ha k)).2
    have h3 := pow_le_pow_left₀ (norm_nonneg _) hb 2
    rw [h1, Fin.sum_univ_three]
    nlinarith [h2 0, h2 1, h2 2, mul_nonneg ha0 hb0]

/-- **Square roots.** If a gauge transformation moves the term of an irreducible pair little, then
it has a square root which does so, too. -/
theorem exists_mul_self_eq (hx0 : x.2 ≠ 0) {δ : ℝ} (hδ : 0 < δ) : ∃ r > 0, ∀ g : D.turns,
    ‖turnTerm g (D.limitTerm hx) - D.limitTerm hx‖ ≤ r → ∃ k : D.turns, k * k = g ∧
      ‖turnTerm k (D.limitTerm hx) - D.limitTerm hx‖ ≤ δ := by
  obtain ⟨T, hT, h1⟩ := exists_eq_exp (he := D.isLocalFrameOn) D.field_ne_zero hx0
  obtain ⟨X, hX⟩ := isCompact_univ.exists_bound_of_continuousOn hx.2.continuous.continuousOn
  have hX0 : 0 ≤ X := (norm_nonneg _).trans (hX (Classical.arbitrary _) trivial)
  set P := ‖pairProduct.toContinuousBilinearMap‖
  have hP : 0 ≤ P := norm_nonneg _
  have h2 (g : D.turns) : IsSmoothField
      (gaugeField D.isLocalFrameOn D.field (fun y => (g.1 y : ℂ)) x) :=
    isSmoothField_gaugeField (contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field
      D.field_ne_zero) (coe_mem_gaugeGroup g) hx
  have h3 (g : D.turns) : turnTerm g (D.limitTerm hx) = D.limitTerm (h2 g) :=
    (carriesTerm_turnTerm g _).eq (carriesTerm_limitTerm g hx (h2 g))
  refine ⟨min T⁻¹ (δ / (P * (1 + T * X) + 1)), by positivity, fun g hg => ?_⟩
  set r := min T⁻¹ (δ / (P * (1 + T * X) + 1))
  rw [h3] at hg
  have h4 (y : D.Slice) := (norm_toSection_sub_le hD hx (h2 g) y).trans hg
  have h5 (y : D.Slice) := norm_toSection_pair
    (gaugeField D.isLocalFrameOn D.field (fun y => (g.1 y : ℂ)) x - x) y
  have hr : T * r ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (min_le_left T⁻¹ (δ / (P * (1 + T * X) + 1))) hT.le
    rwa [mul_inv_cancel₀ hT.ne'] at this
  obtain ⟨θ, hθ, h6⟩ := h1 (a := r) hr _ (coe_mem_gaugeGroup g) fun y =>
    ⟨fun k => ((h5 y).1 k).trans (by linarith [h4 y]), (h5 y).2.1.trans (h4 y)⟩
  have hθ' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => 2⁻¹ * θ y := contMDiff_const.mul hθ
  refine ⟨expTurn hθ', ?_, ?_⟩
  · refine Subtype.ext (funext fun y => Circle.ext ?_)
    change ((Circle.exp (2⁻¹ * θ y) * Circle.exp (2⁻¹ * θ y) : Circle) : ℂ) = _
    rw [← Circle.exp_add, (h6 y).1, Circle.coe_exp, ← two_mul, mul_inv_cancel_left₀ two_ne_zero]
  · rw [h3]
    refine (norm_limitTerm_sub_le hD hx (h2 _) (r := (1 + T * X) * r) fun y => ?_).trans ?_
    · have h7 {h : D.turns} {f : D.Slice → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
          (h0 : ∀ y, (h.1 y : ℂ) = Complex.exp (f y * Complex.I)) :=
        VortexSurface.gaugeField_mul_exp (he := D.isLocalFrameOn) D.field_ne_zero
          (g := fun _ => 1) ⟨contMDiff_const, fun _ => norm_one⟩ hf
          (fun y => (h0 y).trans (one_mul _).symm) x y
      have h8 := h7 hθ fun y => (h6 y).1
      have h9 := h7 (h := expTurn hθ') hθ' fun y => Circle.coe_exp _
      rw [gaugeField_one] at h8 h9
      refine ((norm_toSection_pair _ y).2.2 r (T * r * X) (fun k => ?_) ?_).trans_eq (by ring)
      · have h10 := ((h5 y).1 k).trans (mul_le_mul_of_nonneg_left (h4 y) zero_le_two)
        change |_ - x.1 y k| ≤ _ at h10 ⊢
        rw [h8.1 k, sub_sub_cancel_left, abs_neg, abs_mul, abs_two] at h10
        have h11 : frameDeriv D.frame k (fun y => 2⁻¹ * θ y) y = 2⁻¹ * frameDeriv D.frame k θ y :=
          frameDeriv_const_smul k 2⁻¹ (hθ.mdifferentiableAt (by simp))
        rw [h9.1 k, h11, mul_inv_cancel_left₀ two_ne_zero, sub_sub_cancel_left, abs_neg]
        linarith
      · change ‖_ - x.2 y‖ ≤ _
        have h10 : x.2 y = spinorSMul (direction D.isLocalFrameOn D.field y) 1 (x.2 y) := by
          simp [spinorSMul]
        have h11 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2⁻¹ * θ y)
        rw [mul_comm Complex.I, norm_mul, norm_inv, Real.norm_two, Real.norm_eq_abs] at h11
        rw [h9.2]
        nth_rw 2 [h10]
        rw [← Cylinder.spinorSMul_sub_left, Cylinder.norm_spinorSMul_eq
          (direction_sq_add_sq_add_sq D.isLocalFrameOn D.field (D.field_ne_zero y))]
        exact mul_le_mul (by linarith [(h6 y).2, abs_nonneg (θ y)]) (hX y trivial) (norm_nonneg _)
          (by positivity)
    · have h10 := (le_div_iff₀ (by positivity)).1 (min_le_right T⁻¹ (δ / (P * (1 + T * X) + 1)))
      have h11 : 0 ≤ r := by positivity
      linarith

end SliceDatum

end FurtherProofs.MonopoleKnot
