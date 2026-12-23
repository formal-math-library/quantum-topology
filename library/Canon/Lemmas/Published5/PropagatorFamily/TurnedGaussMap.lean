/-
The turned Gauss map of the three-sphere.
-/
import Canon.Lemmas.Manifold.Propagator.EndCoordinates
import Canon.Lemmas.Published5.PropagatorFamily.ConstantFamily
import Canon.Lemmas.Published5.PropagatorFamily.TurnedFrames

/-!
# The turned Gauss map

The direction from `x` to `y`, turned about the third axis by the angle `t ψ(x) ψ(y)`, is a smooth
map of the time and the two points.  The pull-back of the solid angle by it is a form on the
product of the line with the configuration space of the three-sphere.  At the diagonal the direction
is that read in the turned frames, and near infinity it is not turned.

## Main definitions

* `Published5.turnedGap`: the turned direction.
* `Published5.turnedForm`: the pull-back of the solid angle.
-/

open Set Filter Module Manifold Manifold.PropagatorSanity Manifold3.KKT
open scoped ContDiff Topology

noncomputable section

namespace Published5

open PropagatorWitnesses (end₃ inv₃)
attribute [local instance] PropagatorWitnesses.chartedSpace PropagatorWitnesses.isManifold

/-- Three-space. -/
private abbrev E : Type := EuclideanSpace ℝ (Fin 3)

/-- The point of space that a point of the three-sphere is, other than that at infinity. -/
def spot (p : S) : E := p.elim 0 id

/-- It depends smoothly on the point. -/
theorem contMDiffAt_spot (x : E) : ContMDiffAt (𝓡 3) (𝓡 3) ∞ spot (x : S) := by
  refine (contMDiffAt_extChartAt (I := 𝓡 3) (x := (x : S))).congr_of_eventuallyEq ?_
  filter_upwards [OnePoint.isOpen_range_coe.mem_nhds (mem_range_self x)] with q hq
  obtain ⟨y, rfl⟩ := hq
  exact (PropagatorWitnesses.chartX_coe y).symm

/-- The direction from the first point to the second, turned about the third axis. -/
def turnedGap (q : ℝ × S × S) : E :=
  turn (q.1 * (hill q.2.1 * hill q.2.2)) (spot q.2.2 - spot q.2.1)

/-- The pairs of distinct points other than infinity, at all times. -/
def finiteTriples : Set (ℝ × S × S) :=
  {q | q.2.1 ≠ q.2.2 ∧ q.2.1 ≠ OnePoint.infty ∧ q.2.2 ≠ OnePoint.infty}

/-- They form an open set. -/
theorem isOpen_finiteTriples : IsOpen finiteTriples :=
  (isOpen_pairs (OnePoint.infty : S)).preimage continuous_snd

/-- The turned direction is smooth at the pairs of points other than infinity. -/
theorem contMDiffAt_turnedGap {q : ℝ × S × S} (h₁ : q.2.1 ≠ OnePoint.infty)
    (h₂ : q.2.2 ≠ OnePoint.infty) : ContMDiffAt familyModel (𝓡 3) ∞ turnedGap q := by
  obtain ⟨t, p, p'⟩ := q
  induction p using OnePoint.rec with
  | infty => exact absurd rfl h₁
  | coe x =>
  induction p' using OnePoint.rec with
  | infty => exact absurd rfl h₂
  | coe y =>
    have hturn : ContDiff ℝ ∞ fun w : ℝ × E => turn w.1 w.2 :=
      (contDiff_turn.comp contDiff_fst).clm_apply contDiff_snd
    have h₁ : ContMDiff familyModel (𝓡 3) ∞ fun q : ℝ × S × S => q.2.1 :=
      contMDiff_fst.comp contMDiff_snd
    have h₂ : ContMDiff familyModel (𝓡 3) ∞ fun q : ℝ × S × S => q.2.2 :=
      contMDiff_snd.comp contMDiff_snd
    have hx : ContMDiffAt familyModel (𝓡 3) ∞ (fun q : ℝ × S × S => spot q.2.1)
        (t, (x : S), (y : S)) :=
      ContMDiffAt.comp (g := spot) (t, (x : S), (y : S)) (contMDiffAt_spot x) (h₁ _)
    have hy : ContMDiffAt familyModel (𝓡 3) ∞ (fun q : ℝ × S × S => spot q.2.2)
        (t, (x : S), (y : S)) :=
      ContMDiffAt.comp (g := spot) (t, (x : S), (y : S)) (contMDiffAt_spot y) (h₂ _)
    have hv : ContMDiffAt familyModel 𝓘(ℝ, E) ∞ (fun q : ℝ × S × S => spot q.2.2 - spot q.2.1)
        (t, (x : S), (y : S)) := hy.sub hx
    have hθ : ContMDiff familyModel 𝓘(ℝ, ℝ) ∞
        fun q : ℝ × S × S => q.1 * (hill q.2.1 * hill q.2.2) :=
      contMDiff_fst.mul ((contMDiff_hill.comp h₁).mul (contMDiff_hill.comp h₂))
    exact ContDiffAt.comp_contMDiffAt (g := fun w : ℝ × E => turn w.1 w.2)
      (f := fun q : ℝ × S × S => (q.1 * (hill q.2.1 * hill q.2.2), spot q.2.2 - spot q.2.1))
      hturn.contDiffAt ((hθ _).prodMk_space hv)

/-- The turned direction does not vanish at distinct points. -/
theorem turnedGap_ne_zero {q : ℝ × S × S} (hq : q ∈ finiteTriples) : turnedGap q ≠ 0 := by
  obtain ⟨t, p, p'⟩ := q
  obtain ⟨hne, h₁, h₂⟩ := hq
  induction p using OnePoint.rec with
  | infty => exact absurd rfl h₁
  | coe x =>
  induction p' using OnePoint.rec with
  | infty => exact absurd rfl h₂
  | coe y => exact turn_ne_zero _ (sub_ne_zero.2 fun h => hne (congrArg OnePoint.some h.symm))

/-- The pull-back of the solid angle by the turned direction. -/
def turnedForm : (q : ℝ × S × S) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ :=
  pullback familyModel (𝓡 3) turnedGap solidAngleForm

/-- Its values. -/
theorem turnedForm_apply (q : ℝ × S × S) (v w : ℝ × E × E) : turnedForm q ![v, w] =
    solidAngleForm (turnedGap q) ![(mfderiv familyModel (𝓡 3) turnedGap q v : E),
      (mfderiv familyModel (𝓡 3) turnedGap q w : E)] :=
  congrArg (solidAngleForm (turnedGap q)) (funext fun i => by fin_cases i <;> rfl)

/-- It is smooth. -/
theorem isSmoothFormOn_turnedForm : IsSmoothFormOn familyModel finiteTriples turnedForm :=
  isSmoothFormOn_solidAngle.pullback isOpen_finiteTriples
    (fun _ hq => contMDiffAt_turnedGap hq.2.1 hq.2.2) fun _ hq => turnedGap_ne_zero hq

/-- It is closed. -/
theorem extDeriv_turnedForm {q : ℝ × S × S} (hq : q ∈ finiteTriples) :
    Manifold.extDeriv familyModel turnedForm q = 0 := by
  rw [turnedForm, isSmoothFormOn_solidAngle.extDeriv_pullback isOpen_finiteTriples
    (fun _ hq => contMDiffAt_turnedGap hq.2.1 hq.2.2) (fun _ hy => turnedGap_ne_zero hy) hq]
  have h0 : Manifold.extDeriv (𝓡 3) solidAngleForm (turnedGap q) = 0 := by
    rw [show Manifold.extDeriv (𝓡 3) solidAngleForm = _root_.extDeriv solidAngleForm from
      extDeriv_self _]
    exact SolidAngle.extDeriv_eq_zero _ (turnedGap_ne_zero hq)
  ext v
  rw [Manifold.pullback_apply, h0]
  rfl

/-- Its derivative is the identity. -/
theorem hasMFDerivAt_spot (x : E) :
    HasMFDerivAt (𝓡 3) (𝓡 3) spot (x : S) (ContinuousLinearMap.id ℝ E) := by
  have hd := ((contMDiffAt_spot x).mdifferentiableAt (by simp)).hasMFDerivAt
  have h := hd.comp x (PropagatorWitnesses.hasMFDerivAt_coe x)
  exact (h.mfderiv.symm.trans (mfderiv_id (I := 𝓡 3) (x := x)) :
    (mfderiv (𝓡 3) (𝓡 3) spot (x : S) : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E) ▸ hd

/-- The derivative of the difference of two points of space. -/
theorem hasMFDerivAt_spot_sub (t : ℝ) (x y : E) :
    HasMFDerivAt familyModel (𝓡 3) (fun q : ℝ × S × S => spot q.2.2 - spot q.2.1)
      (t, (x : S), (y : S)) ((ContinuousLinearMap.snd ℝ E E - ContinuousLinearMap.fst ℝ E E).comp
        (ContinuousLinearMap.snd ℝ ℝ (E × E))) := by
  have h₂ := hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := (𝓡 3).prod (𝓡 3)) (t, (x : S), (y : S))
  have hx := HasMFDerivAt.comp (g := spot) (t, (x : S), (y : S)) (hasMFDerivAt_spot x)
    ((hasMFDerivAt_fst (I := 𝓡 3) (I' := 𝓡 3) ((x : S), (y : S))).comp (t, (x : S), (y : S)) h₂)
  have hy := HasMFDerivAt.comp (g := spot) (t, (x : S), (y : S)) (hasMFDerivAt_spot y)
    ((hasMFDerivAt_snd (I := 𝓡 3) (I' := 𝓡 3) ((x : S), (y : S))).comp (t, (x : S), (y : S)) h₂)
  exact hy.sub hx

/-- The form changes sign under the exchange of the points. -/
theorem turnedForm_swap {t : ℝ} {p p' : S} (h : p ≠ OnePoint.infty) (h' : p' ≠ OnePoint.infty)
    (s s' : ℝ) (a b a' b' : E) : turnedForm (t, p', p) ![(s, b, a), (s', b', a')] =
      -turnedForm (t, p, p') ![(s, a, b), (s', a', b')] := by
  have h₂ := hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := (𝓡 3).prod (𝓡 3)) (t, p, p')
  have hσ := (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := (𝓡 3).prod (𝓡 3)) (t, p, p')).prodMk
    (((hasMFDerivAt_snd (I := 𝓡 3) (I' := 𝓡 3) (p, p')).comp (t, p, p') h₂).prodMk
      ((hasMFDerivAt_fst (I := 𝓡 3) (I' := 𝓡 3) (p, p')).comp (t, p, p') h₂))
  have hD := ((contMDiffAt_turnedGap (q := (t, p', p)) h' h).mdifferentiableAt
    (by simp)).hasMFDerivAt
  have hneg : (fun q : ℝ × S × S => turnedGap (q.1, q.2.2, q.2.1)) = fun q => -turnedGap q := by
    funext q
    rw [turnedGap, turnedGap, ← map_neg, neg_sub, mul_comm (hill q.2.2)]
  have hd : ∀ (s : ℝ) (a b : E),
      (mfderiv familyModel (𝓡 3) turnedGap (t, p', p) (s, b, a) : E) =
        -(mfderiv familyModel (𝓡 3) turnedGap (t, p, p') (s, a, b) : E) := fun s a b => by
    have h1 : HasMFDerivAt familyModel (𝓡 3) (fun q : ℝ × S × S => turnedGap (q.1, q.2.2, q.2.1))
        (t, p, p') _ := HasMFDerivAt.comp (g := turnedGap)
          (f := fun q : ℝ × S × S => (q.1, q.2.2, q.2.1)) (t, p, p') hD hσ
    have h3 := (((contMDiffAt_turnedGap (q := (t, p, p')) h h').mdifferentiableAt
      (by simp)).hasMFDerivAt.neg).mfderiv
    rw [hneg] at h1
    exact congrArg (fun L : ℝ × E × E →L[ℝ] E => L (s, a, b)) (h1.mfderiv.symm.trans h3)
  have h0 : turnedGap (t, p', p) = -turnedGap (t, p, p') := congrFun hneg (t, p, p')
  refine (turnedForm_apply _ _ _).trans (Eq.trans (Eq.trans ?_ (SolidAngle.apply_neg _ _ _))
    (congrArg Neg.neg (turnedForm_apply _ _ _).symm))
  exact congrArg₂ (fun (z : E) (v : Fin 2 → E) => solidAngleForm z v) h0
    (funext fun i => by fin_cases i <;> exact hd _ _ _)

/-- Where the first point is near infinity the form is Gauss's form at all times. -/
theorem turnedForm_of_far {t : ℝ} {p p' : S} (hp : p ∈ end₃ '' Metric.ball 0 1)
    (h : p ≠ OnePoint.infty) (h' : p' ≠ OnePoint.infty) :
    turnedForm (t, p, p') = constantFamily sphereForm (t, p, p') := by
  have hev : turnedGap =ᶠ[𝓝 (t, p, p')] fun q => spot q.2.2 - spot q.2.1 := by
    have ho : IsOpen (end₃ '' Metric.ball 0 1) :=
      isEndParametrisation_end₃.isOpen_image Metric.isOpen_ball subset_rfl
    filter_upwards [(ho.preimage (continuous_fst.comp continuous_snd)).mem_nhds hp] with q hq
    obtain ⟨w, hw, hwq⟩ := hq
    have h0 : hill q.2.1 = 0 := (congrArg hill hwq).symm.trans (hill_end₃ (mem_ball_zero_iff.1 hw))
    rw [turnedGap, h0, zero_mul, mul_zero, turn_zero]
    rfl
  induction p using OnePoint.rec with
  | infty => exact absurd rfl h
  | coe x =>
  induction p' using OnePoint.rec with
  | infty => exact absurd rfl h'
  | coe y =>
    refine ContinuousAlternatingMap.ext_fin_two (E := ℝ × E × E) fun v w => ?_
    refine Eq.trans ?_ (constantFamily_apply _ v w).symm
    have hd : ∀ v : ℝ × E × E,
        (mfderiv familyModel (𝓡 3) turnedGap (t, (x : S), (y : S)) v : E) = v.2.2 - v.2.1 :=
      fun v => by
        rw [hev.mfderiv_eq, (hasMFDerivAt_spot_sub t x y).mfderiv]
        rfl
    have hd' : ∀ u : E × E, fderiv ℝ displacement (x, y) u = u.2 - u.1 := fun u =>
      congrArg (fun L : E × E →L[ℝ] E => L u)
        (ContinuousLinearMap.snd ℝ E E - ContinuousLinearMap.fst ℝ E E).fderiv
    have hl : turnedForm (t, (x : S), (y : S)) ![v, w] =
        solidAngleForm (y - x) ![v.2.2 - v.2.1, w.2.2 - w.2.1] :=
      (congrArg (fun z : E => solidAngleForm z fun i =>
        (mfderiv familyModel (𝓡 3) turnedGap (t, (x : S), (y : S)) (![v, w] i) : E))
          hev.self_of_nhds).trans
            (congrArg (solidAngleForm (y - x)) (funext fun i => by fin_cases i <;> exact hd _))
    have hr : sphereForm ((x : S), (y : S)) ![v.2, w.2] =
        solidAngleForm (y - x) ![v.2.2 - v.2.1, w.2.2 - w.2.1] :=
      congrArg (solidAngleForm (y - x)) (funext fun i => by fin_cases i <;> exact hd' _)
    exact hl.trans hr.symm

/-- A boundary value from an explicit smooth map to the directions. -/
theorem extendsAs_turnedForm {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ}
    {Q : P → S × S} {dom : Set P} {depth : Fin k → P →L[ℝ] ℝ} {D : ℝ × P → E} {c : ℝ × P → ℝ}
    (hD : ∀ q : ℝ × P, q.2 ∈ dom → ContDiffAt ℝ ∞ D q ∧ D q ≠ 0)
    (hin : ∀ q : ℝ × P, q.2 ∈ dom → (∀ i, 0 < depth i q.2) →
      0 < c q ∧ DifferentiableAt ℝ c q ∧ MDifferentiableAt 𝓘(ℝ, P) ((𝓡 3).prod (𝓡 3)) Q q.2 ∧
        (Q q.2).1 ≠ OnePoint.infty ∧ (Q q.2).2 ≠ OnePoint.infty ∧
          ∀ᶠ x in 𝓝 q, turnedGap (x.1, Q x.2) = c x • D x) :
    ExtendsAs turnedForm Q dom depth (pullSolid D) := by
  refine ⟨pullSolid D, fun q hq => (contDiffAt_pullSolid (hD q hq.2).1
    (hD q hq.2).2).contDiffWithinAt, fun q hq hpos => ?_, fun _ _ _ _ _ _ _ _ => rfl⟩
  obtain ⟨hc, hcd, hQ, h₁, h₂, heq⟩ := hin q hq hpos
  rw [← pullSolid_smul ((hD q hq).1.differentiableAt (by simp)) hcd hc]
  have hQ' : MDifferentiableAt 𝓘(ℝ, ℝ × P) familyModel (fun x : ℝ × P => (x.1, Q x.2)) q :=
    mdifferentiableAt_iff_differentiableAt.2 differentiableAt_fst |>.prodMk
      (hQ.comp q (mdifferentiableAt_iff_differentiableAt.2 differentiableAt_snd))
  have hcomp := ((contMDiffAt_turnedGap (q := (q.1, Q q.2)) h₁ h₂).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp q hQ'.hasMFDerivAt
  have hd : fderiv ℝ (fun x => c x • D x) q =
      (mfderiv familyModel (𝓡 3) turnedGap (q.1, Q q.2)).comp
        (mfderiv 𝓘(ℝ, ℝ × P) familyModel (fun x : ℝ × P => (x.1, Q x.2)) q) := by
    rw [← Filter.EventuallyEq.fderiv_eq heq]
    exact mfderiv_eq_fderiv.symm.trans hcomp.mfderiv
  show (solidAngleForm (c q • D q)).compContinuousLinearMap (fderiv ℝ (fun x => c x • D x) q) = _
  rw [hd, ← heq.self_of_nhds]
  rfl

end Published5
