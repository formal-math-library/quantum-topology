/-
The boundary values of the turned Gauss map.
-/
import Canon.Lemmas.Published5.PropagatorFamily.ConstantFaces
import Canon.Lemmas.Published5.PropagatorFamily.TurnedGaussMap

/-!
# Boundary values of the turned Gauss map

On the diagonal the turned Gauss map extends smoothly, with the direction read in the turned frames
as value.  On the other faces it is the Gauss map at all times.

## Main results

* `Published5.extendsAs_turnedForm_diagonal`: the value on the diagonal.
* `Published5.extendsAs_turnedForm_firstInfinity` and its four companions: the values at infinity.
-/

open Set Filter Module Manifold Manifold.PropagatorSanity Manifold3.KKT
open scoped ContDiff Topology

noncomputable section

namespace Published5

open PropagatorWitnesses (end₃ inv₃)
attribute [local instance] PropagatorWitnesses.chartedSpace PropagatorWitnesses.isManifold

/-- Three-space. -/
private abbrev E : Type := EuclideanSpace ℝ (Fin 3)

/-- The pull-backs of the solid angle by a map and by its restriction to a subspace, up to a
positive factor, agree on the subspace. -/
theorem pullSolid_face {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {D G : P → E}
    {π : P →L[ℝ] P} {c : P → ℝ} {q : P} (hπ : π q = q) (hD : DifferentiableAt ℝ D q)
    (hc : DifferentiableAt ℝ c q) (hpos : 0 < c q) (hG : G =ᶠ[𝓝 q] fun x => c x • D (π x))
    {a b : P} (ha : π a = a) (hb : π b = b) : pullSolid D q ![a, b] = pullSolid G q ![a, b] := by
  have h₁ : HasFDerivAt (fun x => D (π x)) ((fderiv ℝ D q).comp π) q := by
    have h : HasFDerivAt D (fderiv ℝ D q) (π q) := by
      rw [hπ]
      exact hD.hasFDerivAt
    exact h.comp q π.hasFDerivAt
  have h₂ : pullSolid G q = pullSolid (fun x => D (π x)) q := by
    rw [← pullSolid_smul h₁.differentiableAt hc hpos, pullSolid, hG.fderiv_eq, hG.self_of_nhds]
    rfl
  rw [h₂, pullSolid, pullSolid, h₁.fderiv, hπ]
  refine congrArg (solidAngleForm (D q)) (funext fun i => ?_)
  fin_cases i
  · exact congrArg (fderiv ℝ D q) ha.symm
  · exact congrArg (fderiv ℝ D q) hb.symm

/-- The value of the turned Gauss map on the diagonal, in a chart in which the difference of the
places is a positive multiple of a smooth map `d`. -/
theorem extendsAs_turnedForm_of_chart {x₀ : S} {d : E × ℝ × E → E} {c : E × ℝ × E → ℝ} {c₀ : E → ℝ}
    {dom : Set (E × ℝ × E)} (hd : ContDiff ℝ ∞ d)
    (hdom : ∀ q ∈ dom, (polarMap q).1 ∈ (extChartAt (𝓡 3) x₀).target ∧
      (polarMap q).2 ∈ (extChartAt (𝓡 3) x₀).target ∧
        (extChartAt (𝓡 3) x₀).symm (polarMap q).1 ≠ OnePoint.infty ∧
          (extChartAt (𝓡 3) x₀).symm (polarMap q).2 ≠ OnePoint.infty)
    (h0 : ∀ q ∈ dom, d q ≠ 0)
    (hin : ∀ q ∈ dom, 0 < q.2.1 → 0 < c q ∧ DifferentiableAt ℝ c q ∧
      ∀ᶠ x in 𝓝 q, spot ((extChartAt (𝓡 3) x₀).symm (polarMap x).2) -
        spot ((extChartAt (𝓡 3) x₀).symm (polarMap x).1) = c x • d x)
    (hface : ∀ q ∈ dom, q.2.1 = 0 → 0 < c₀ q.1 ∧ DifferentiableAt ℝ c₀ q.1 ∧
      ∀ᶠ z in 𝓝 q.1, ∀ u, framedDirection x₀ sphereFrame (z, u) = c₀ z • d (z, 0, u)) :
    ExtendsAs turnedForm (diagonalMap x₀) dom diagonalDepth
      (pullSolid fun q => framedDirection x₀ (turnedFrame q.1) (q.2.1, q.2.2.2)) := by
  let f : E → ℝ := fun z => hill ((extChartAt (𝓡 3) x₀).symm z)
  let D : ℝ × E × ℝ × E → E := fun q =>
    turn (q.1 * (f (polarMap q.2).1 * f (polarMap q.2).2)) (d q.2)
  have hf : ∀ z ∈ (extChartAt (𝓡 3) x₀).target, ContDiffAt ℝ ∞ f z := fun z hz =>
    contMDiffAt_iff_contDiffAt.1 ((contMDiff_hill _).comp z
      ((contMDiffOn_extChartAt_symm x₀).contMDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hz)))
  have hp : ContDiff ℝ ∞ (polarMap : E × ℝ × E → E × E) := by
    unfold polarMap
    fun_prop
  have hD : ∀ q : ℝ × E × ℝ × E, q.2 ∈ dom → ContDiffAt ℝ ∞ D q := fun q hq => by
    have hp' : ContDiff ℝ ∞ fun q : ℝ × E × ℝ × E => polarMap q.2 := hp.comp contDiff_snd
    have h₁ := (hf _ (hdom _ hq).1).comp q (contDiff_fst.comp hp').contDiffAt
    have h₂ := (hf _ (hdom _ hq).2.1).comp q (contDiff_snd.comp hp').contDiffAt
    exact (contDiff_turn.contDiffAt.comp q (contDiffAt_fst.mul (h₁.mul h₂))).clm_apply
      (hd.comp contDiff_snd).contDiffAt
  refine (extendsAs_turnedForm (D := D) (c := fun q => c q.2)
    (fun q hq => ⟨hD q hq, turn_ne_zero _ (h0 _ hq)⟩) fun q hq hpos => ?_).congr_value
      fun _ q hq h00 a b ha hb => ?_
  · obtain ⟨hc, hcd, heq⟩ := hin q.2 hq (hpos 0)
    have hs : ∀ {z : E}, z ∈ (extChartAt (𝓡 3) x₀).target →
        MDifferentiableAt (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x₀).symm z := fun hz =>
      ((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds hz)).mdifferentiableAt (by simp)
    have hp₁ := mdifferentiableAt_iff_differentiableAt.2 ((hp.fst.differentiable (by simp)) q.2)
    have hp₂ := mdifferentiableAt_iff_differentiableAt.2 ((hp.snd.differentiable (by simp)) q.2)
    refine ⟨hc, hcd.comp q differentiableAt_snd, ((hs (hdom _ hq).1).comp q.2 hp₁).prodMk
      ((hs (hdom _ hq).2.1).comp q.2 hp₂), (hdom _ hq).2.2.1, (hdom _ hq).2.2.2, ?_⟩
    filter_upwards [continuousAt_snd.eventually heq] with x hx
    exact (congrArg (turn _) hx).trans (map_smul _ _ _)
  · obtain ⟨hc, hcd, heq⟩ := hface q.2 hq h00
    let π : ℝ × E × ℝ × E →L[ℝ] ℝ × E × ℝ × E :=
      (ContinuousLinearMap.id ℝ ℝ).prodMap ((ContinuousLinearMap.id ℝ E).prodMap
        ((0 : ℝ →L[ℝ] ℝ).prodMap (ContinuousLinearMap.id ℝ E)))
    have hπ : ∀ v : ℝ × E × ℝ × E, v.2.2.1 = 0 → π v = v := fun v hv =>
      Prod.ext rfl (Prod.ext rfl (Prod.ext hv.symm rfl))
    refine pullSolid_face (π := π) (c := fun x => c₀ x.2.1) (hπ q h00)
      ((hD q hq).differentiableAt (by simp))
      (hcd.comp q (differentiableAt_fst.comp q differentiableAt_snd)) hc ?_ (hπ a ha) (hπ b hb)
    filter_upwards [(continuousAt_fst.comp continuousAt_snd).eventually heq] with x hx
    have h₁ : polarMap (π x).2 = (x.2.1, x.2.1) :=
      Prod.ext rfl ((congrArg (x.2.1 + ·) (zero_smul ℝ x.2.2.2)).trans (add_zero x.2.1))
    refine (turnedFrame_symm_apply _ _ _).trans (Eq.trans ?_ (map_smul _ _ _))
    show _ = turn (x.1 * (f (polarMap (π x).2).1 * f (polarMap (π x).2).2)) _
    rw [h₁]
    exact congrArg (turn _) (hx x.2.2.2)

/-- The value of the turned Gauss map on the diagonal is read in the turned frames. -/
theorem extendsAs_turnedForm_diagonal (x₀ : S) : ExtendsAs turnedForm (diagonalMap x₀)
    (diagonalDomain end₃ x₀) diagonalDepth
    (pullSolid fun q => framedDirection x₀ (turnedFrame q.1) (q.2.1, q.2.2.2)) := by
  have hdom : ∀ q ∈ diagonalDomain end₃ x₀,
      (polarMap q).1 ∈ (extChartAt (𝓡 3) x₀).target ∧
      (polarMap q).2 ∈ (extChartAt (𝓡 3) x₀).target ∧
        (extChartAt (𝓡 3) x₀).symm (polarMap q).1 ≠ OnePoint.infty ∧
          (extChartAt (𝓡 3) x₀).symm (polarMap q).2 ≠ OnePoint.infty := fun q hq =>
    ⟨hq.1.1, hq.1.2.1, fun h => hq.2.1 (h.trans PropagatorWitnesses.end₃_zero.symm),
      fun h => hq.2.2 (h.trans PropagatorWitnesses.end₃_zero.symm)⟩
  induction x₀ using OnePoint.rec with
  | infty =>
    have hz : ∀ {z : E}, (extChartAt (𝓡 3) (OnePoint.infty : S)).symm z ≠ end₃ 0 → z ≠ 0 :=
      fun h h' => h (congrArg end₃ h')
    have hplace : ∀ {z : E}, z ≠ 0 →
        spot ((extChartAt (𝓡 3) (OnePoint.infty : S)).symm z) = invert z := fun h =>
      congrArg spot ((extChartAt_symm_infty _).trans (PropagatorWitnesses.end₃_apply h))
    refine extendsAs_turnedForm_of_chart (d := fun q => infinityDirection q.2.1 q.1 q.2.2)
      (c := fun q => q.2.1 / (‖q.1‖ ^ 2 * ‖q.1 + q.2.1 • q.2.2‖ ^ 2))
      (c₀ := fun z => (‖z‖ ^ 2 * ‖z‖ ^ 2)⁻¹) ?_ hdom (fun q hq => ?_) (fun q hq hpos => ?_)
        fun q hq _ => ?_
    · exact contDiff_infinityDirection.comp (g := fun q : ℝ × E × E =>
        infinityDirection q.1 q.2.1 q.2.2) (f := fun q : E × ℝ × E => (q.2.1, q.1, q.2.2))
          (by fun_prop)
    · exact infinityDirection_ne_zero hq.1.2.2.1 (hz hq.2.1) hq.1.2.2.2 (hz hq.2.2)
    · have h₁ : q.1 ≠ 0 := hz hq.2.1
      have h₂ : q.1 + q.2.1 • q.2.2 ≠ 0 := hz hq.2.2
      refine ⟨by positivity, ?_, ?_⟩
      · simp only [div_eq_mul_inv]
        exact (differentiableAt_fst.comp _ differentiableAt_snd).mul (DifferentiableAt.inv
          ((DifferentiableAt.norm_sq ℝ (by fun_prop)).mul (DifferentiableAt.norm_sq ℝ
            (by fun_prop))) (by positivity))
      · have hc : ContinuousAt (fun q : E × ℝ × E => q.1 + q.2.1 • q.2.2) q := by fun_prop
        filter_upwards [continuousAt_fst.eventually_ne h₁, hc.eventually_ne h₂] with x hx₁ hx₂
        exact (congrArg₂ (· - ·) (hplace hx₂) (hplace hx₁)).trans (invert_add_sub_invert hx₁ hx₂)
    · have h₁ : q.1 ≠ 0 := hz hq.2.1
      refine ⟨by positivity, DifferentiableAt.inv ((DifferentiableAt.norm_sq ℝ
        differentiableAt_id).mul (DifferentiableAt.norm_sq ℝ differentiableAt_id)) (by positivity),
        ?_⟩
      filter_upwards [eventually_ne_nhds h₁] with z hz' u
      have h : framedDirection (OnePoint.infty : S) sphereFrame (z, u) = fderiv ℝ invert z u := by
        simp only [framedDirection, extChartAt_symm_infty]
        rw [PropagatorWitnesses.end₃_apply hz', PropagatorWitnesses.tangentCoordChange_of_infty
          (mt PropagatorWitnesses.inv₃_eq_zero.1 hz'), PropagatorWitnesses.inv₃_inv₃]
        rfl
      have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz'
      rw [h, fderiv_invert hz']
      simp only [infinityDirection, zero_mul, add_zero]
      match_scalars <;> field_simp
  | coe a =>
    refine extendsAs_turnedForm_of_chart (d := fun q => q.2.2) (c := fun q => q.2.1)
      (c₀ := fun _ => 1) (by fun_prop) hdom (fun q hq => hq.1.2.2.2) (fun q hq hpos =>
        ⟨hpos, by fun_prop, Eventually.of_forall fun x => ?_⟩) fun q hq _ =>
          ⟨one_pos, by fun_prop, Eventually.of_forall fun z u => ?_⟩
    · exact add_sub_cancel_left _ _
    · refine Eq.trans ?_ (one_smul ℝ u).symm
      exact DFunLike.congr_fun (PropagatorWitnesses.tangentCoordChange_coe a z z) u

/-- The value of the turned Gauss map where the first point tends to infinity. -/
theorem extendsAs_turnedForm_firstInfinity (x₀ : S) : ExtendsAs turnedForm (firstMap end₃ x₀)
    (firstDomain end₃ 1 x₀) (firstDepth _) (pullSolid fun q => -q.2.2.1) :=
  (extendsAs_firstInfinity (isFamily_constantFamily sphereForm_isPropagator) x₀).congr_form
    fun _ _ hq hpos => turnedForm_of_far ⟨_, mem_ball_zero_iff.2 hq.2.2.1, rfl⟩
      (mt PropagatorWitnesses.end₃_eq_infty.1 (smul_ne_zero (hpos 0).ne' hq.2.1))
      fun h => hq.2.2.2.2.1 (h.trans PropagatorWitnesses.end₃_zero.symm)

/-- The turned Gauss map changes sign under the exchange of two finite points. -/
theorem turnedForm_exchange (t : ℝ) (x y : S) (_ : x ≠ y) (hx : x ≠ end₃ 0) (hy : y ≠ end₃ 0)
    (s s' : ℝ) (a b a' b' : E) : turnedForm (t, y, x) ![(s, b, a), (s', b', a')] =
      -turnedForm (t, x, y) ![(s, a, b), (s', a', b')] :=
  turnedForm_swap (PropagatorWitnesses.end₃_zero ▸ hx) (PropagatorWitnesses.end₃_zero ▸ hy)
    s s' a b a' b'

/-- The value of the turned Gauss map where the second point tends to infinity. -/
theorem extendsAs_turnedForm_secondInfinity (x₀ : S) : ExtendsAs turnedForm
    (Prod.swap ∘ firstMap end₃ x₀) (firstDomain end₃ 1 x₀) (firstDepth _)
    (pullSolid fun q => q.2.2.1) :=
  (extendsAs_turnedForm_firstInfinity x₀).exchange_pullSolid (fun _ => (neg_neg _).symm)
    (isPolarMap_first sphereFrame_isStandardAtInfinity x₀) turnedForm_exchange

/-- The value of the turned Gauss map where both points tend to infinity. -/
theorem extendsAs_turnedForm_infinity : ExtendsAs turnedForm (infinityMap end₃) (infinityDomain 1)
    (twoDepths _) (pullSolid fun q => infinityDirection q.2.2.1 q.2.2.2.1 q.2.2.2.2) :=
  (extendsAs_infinity (isFamily_constantFamily sphereForm_isPropagator)).congr_form
    fun _ _ hq hpos => turnedForm_of_far ⟨_, mem_ball_zero_iff.2 hq.2.2.2.2.2.1, rfl⟩
      (mt PropagatorWitnesses.end₃_eq_infty.1 (smul_ne_zero (hpos 0).ne' hq.2.2.1))
      (mt PropagatorWitnesses.end₃_eq_infty.1 (smul_ne_zero (hpos 0).ne' hq.2.2.2.2.1))

/-- The value of the turned Gauss map where both points tend to infinity, the first one faster. -/
theorem extendsAs_turnedForm_fasterInfinity : ExtendsAs turnedForm (fasterMap end₃) (fasterDomain 1)
    (twoDepths _) (pullSolid fun q => fasterInfinityDirection q.2.2.1 q.2.2.2.1 q.2.2.2.2) :=
  (extendsAs_fasterInfinity (isFamily_constantFamily sphereForm_isPropagator)).congr_form
    fun _ _ hq hpos => turnedForm_of_far ⟨_, mem_ball_zero_iff.2 hq.2.2.2.2.2.1, rfl⟩
      (mt PropagatorWitnesses.end₃_eq_infty.1 (smul_ne_zero (mul_pos (hpos 0) (hpos 1)).ne'
        hq.2.2.1))
      (mt PropagatorWitnesses.end₃_eq_infty.1 (smul_ne_zero (hpos 0).ne' hq.2.2.2.1))

/-- The value of the turned Gauss map where both points tend to infinity, the second one faster. -/
theorem extendsAs_turnedForm_secondFaster : ExtendsAs turnedForm (Prod.swap ∘ fasterMap end₃)
    (fasterDomain 1) (twoDepths _)
    (pullSolid fun q => -fasterInfinityDirection q.2.2.1 q.2.2.2.1 q.2.2.2.2) :=
  extendsAs_turnedForm_fasterInfinity.exchange_pullSolid (fun _ => rfl)
    (isPolarMap_faster sphereFrame_isStandardAtInfinity) turnedForm_exchange

end Published5
