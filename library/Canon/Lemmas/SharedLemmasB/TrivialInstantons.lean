/-
The instanton theory of admissible bundles leaves out the trivial bundle.
-/
import Canon.InstantonFloer.Admissible.Orientation
import Canon.InstantonFloer.Closed.Complex
import Canon.Lemmas.GaugeAnalysis.CritFinite.GradientCovariance
import Canon.Lemmas.GaugeAnalysis.Irreducible.Frames
import Canon.Lemmas.GaugeAnalysis.SphereAdmissible
import Canon.Lemmas.GaugeAnalysis.SphereGeneric
import Canon.Lemmas.GaugeAnalysis.WebLoopWeight
import Canon.Lemmas.GaugeAnalysis.WebSpinHolonomy
import Canon.Lemmas.Supplements.InstantonWeb.GoodOver
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.SmoothLift

/-!
# The trivial bundle and the admissible bundles

Two kinds of orientation data belong to the instanton homology of a closed 3-manifold.  Those of
`InstantonFloer.Closed` are for the trivial bundle and orient the irreducible critical connections.
Those of `InstantonFloer.Admissible` are for a bundle with `w₂` dual to a curve `w`, where every
critical connection is a generator and has to be non-degenerate.  The two have no case in common.
If `w` is empty, then the trivial connection is critical for every perturbation, since constant
rotations fix it and hence its gradient, and the constant sections lie in the kernel of its
extended Hessian.  So the second theory has no data over a non-empty manifold with the empty curve.

## Main results

* `TrivialInstantons.gradient_trivial`: no perturbation moves the trivial connection.
* `TrivialInstantons.not_isGoodUpTo_trivial`: no perturbation is good.
* `TrivialInstantons.exists_closed_and_isEmpty_admissible`: the three-sphere has data of the first
  kind and none of the second.
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonWeb GaugeAnalysis
open FarTopology.Excision

set_option maxSynthPendingDepth 3

noncomputable section

namespace SharedLemmasB.TrivialInstantons

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

/-- Without singular points every point of a chart is free. -/
theorem isFree_of_mem_domain (A : BifoldAtlas n I M (∅ : Set M)) {i : A.Index} {x : Coord n}
    (hx : x ∈ A.domain i) : IsFree (A.axes i) x :=
  not_not.1 fun h => (A.chart_mem_iff i x hx).2 h

/-- The identity is a rotation. -/
theorem isRotation_one : IsRotation 1 :=
  ⟨by rw [star_one, one_mul], by simp [ContinuousLinearMap.det]⟩

/-- The trivial bundle over a manifold, framed over every chart. -/
def trivialFrames (A : BifoldAtlas n I M (∅ : Set M)) : BifoldBundle A where
  transition _ _ _ _ := 1
  isRotation _ _ _ _ _ _ _ := isRotation_one
  transition_self _ _ _ := rfl
  transition_comp _ _ _ _ _ _ _ _ _ _ _ := one_mul 1
  exists_extension _ _ _ _ _ := ⟨fun _ => 1, contDiffOn_const, fun _ _ _ => rfl⟩
  nontrivial_action _ _ hx _ hs h1 h := absurd (isFree_of_mem_domain A hx _ hs h) h1

variable {A : BifoldAtlas n I M (∅ : Set M)}

/-- The trivial connection. -/
theorem isConnection_trivial : (trivialFrames A).IsConnection 0 :=
  ⟨fun _ _ => contDiffOn_const, fun _ _ _ => rfl, fun _ _ _ => by simp,
    fun _ _ _ _ _ _ _ _ _ => by simp [trivialFrames, pderiv]⟩

/-- The lift of the trivial bundle to `SU(2)` with the frames of the charts. -/
def trivialLift (A : BifoldAtlas n I M (∅ : Set M)) :
    SpinLift (trivialFrames A) ((univ : Set M) \ (∅ ∪ ∅)) where
  pieces := range fun i => (i, A.domain i)
  isOpen_piece := by
    rintro _ ⟨i, rfl⟩
    exact ⟨A.isOpen_domain i, fun x hx => ⟨⟨hx, isFree_of_mem_domain A hx⟩, by simp⟩⟩
  exists_piece m _ := by
    obtain ⟨i, x, hx, h⟩ := A.exists_chart m
    exact ⟨_, ⟨i, rfl⟩, x, hx, h⟩
  lift _ _ _ _ := 1
  liftsRotation _ _ _ _ _ _ _ _ _ := FlatModel.liftsRotation_one
  lift_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ := one_mul 1
  continuousOn_lift _ _ _ _ _ _ _ := continuousOn_const

/-- The trivial connection with its marking by the empty curve. -/
def trivialMarked (A : BifoldAtlas n I M (∅ : Set M)) : MarkedConnection A univ ∅ where
  bundle := trivialFrames A
  form := 0
  isConnection := isConnection_trivial
  spin := trivialLift A
  isMarking := ⟨rfl, fun _ hm => hm.1.1.elim⟩

/-- A constant rotation is an automorphism of the trivial bundle. -/
theorem isBundleIso_const {R : End3} (hR : IsRotation R) :
    (trivialFrames A).IsBundleIso (trivialFrames A) fun _ _ => R :=
  ⟨fun _ => contDiffOn_const, fun _ _ _ => hR, fun _ _ _ _ _ _ _ =>
    (one_mul R).trans (mul_one R).symm⟩

/-- A constant rotation extends to the lift. -/
theorem isCompatible_const {q : ℍ[ℝ]} {R : End3} (h : LiftsRotation q R) (T : Set M) :
    (trivialLift A).IsCompatible (trivialLift A) T fun _ _ => R :=
  ⟨fun _ _ _ _ => q, fun _ _ _ _ _ _ _ _ _ _ => (one_mul R).symm ▸ h,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => (mul_one q).trans (one_mul q).symm,
    fun _ _ _ _ _ _ _ => continuousOn_const⟩

/-- A skew map that commutes with all rotations is zero. -/
theorem eq_zero_of_forall_conj {a : End3} (ha : star a = -a)
    (h : ∀ (q : ℍ[ℝ]) (R : End3), LiftsRotation q R → a = R * a * star R) : a = 0 := by
  refine spinValue_eq_zero ha (eq_zero_of_commute rfl fun v => ?_)
  by_cases hv : imQuaternion v = 0
  · rw [hv, mul_zero, zero_mul]
  have hn : ‖imQuaternion v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  set q : ℍ[ℝ] := ‖imQuaternion v‖⁻¹ • imQuaternion v with hq
  have h1 : ‖q‖ = 1 := by rw [hq, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  have hl := ParallelFrame.liftsRotation_conjTurn h1
  have e : spinValue a = q * spinValue a * star q := by
    conv_lhs => rw [h _ _ hl]
    exact spinValue_conj hl ha
  have hc : spinValue a * q = q * spinValue a := by
    conv_lhs => rw [e]
    rw [mul_assoc, (ParallelFrame.unit_mul_star h1).2, mul_one]
  rw [hq, mul_smul_comm, smul_mul_assoc] at hc
  exact smul_right_injective _ (inv_ne_zero hn) hc

variable [IsManifold I ∞ M] [T2Space M]

/-- **No perturbation moves the trivial connection**: constant rotations fix it, so they fix the
gradient there. -/
theorem gradient_trivial (g : BifoldMetric A) (π : Perturbation A univ ∅) :
    π.gradient g (trivialLift A) 0 = 0 := by
  have hs : ∀ i x μ, star (π.gradient g (trivialLift A) 0 i x μ) =
      -π.gradient g (trivialLift A) 0 i x μ := fun i x μ => by
    unfold Perturbation.gradient
    split_ifs with h
    · exact h.choose_spec.1.1.2.2.1 i x μ
    · simp
  funext i x μ
  refine eq_zero_of_forall_conj (hs i x μ) fun q R hq => ?_
  have hR := FurtherProofs.InstantonKnot.Official.isRotation_of_lifts hq
  have e := gradient_eq_conjForm π g (L := trivialLift A) (L' := trivialLift A)
    (isBundleIso_const hR) (B := 0) (B' := 0) (fun _ _ _ _ => by simp [pderiv])
    isConnection_trivial isConnection_trivial (isCompatible_const hq _)
  exact congrFun (congrFun (congrFun e i) x) μ

section Three

variable {A : BifoldAtlas 3 I M (∅ : Set M)} (g : BifoldMetric A) (π : Perturbation A univ ∅)

/-- The trivial connection is a critical point of every perturbation. -/
theorem trivial_mem_criticalSet : (0 : FrameOneForm A) ∈ criticalForms g π (trivialLift A) := by
  refine ⟨isConnection_trivial, fun i x _ => ?_⟩
  rw [vectorField, gradient_trivial, add_zero]
  funext μ
  simp [starTwo, curvature, pderiv]

open Classical in
/-- The section of the trivial bundle with the constant value `a`. -/
def constantSection (A : BifoldAtlas 3 I M (∅ : Set M)) (a : End3) : FrameZeroForm A :=
  fun i x => if x ∈ A.domain i then a else 0

omit [IsManifold I ∞ M] [T2Space M] in
/-- Its value in a chart. -/
theorem constantSection_apply {a : End3} {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i) :
    constantSection A a i x = a :=
  if_pos hx

omit [IsManifold I ∞ M] [T2Space M] in
/-- A skew constant is a section of the adjoint bundle. -/
theorem isZeroForm_constantSection {a : End3} (ha : star a = -a) :
    (trivialFrames A).IsZeroForm (constantSection A a) := by
  refine ⟨fun i => contDiffOn_const.congr fun x hx => constantSection_apply hx,
    fun i x hx => if_neg hx, fun i x => ?_, fun i j V ψ hψ r hr _ => ?_⟩
  · unfold constantSection
    split_ifs
    · exact ha
    · simp
  · rw [constantSection_apply (hψ.2.2.1 hr), constantSection_apply (hψ.2.1 hr)]
    exact (mul_one a).trans (one_mul a).symm

omit [IsManifold I ∞ M] [T2Space M] in
/-- **The trivial connection is degenerate**: the constant sections are in the kernel of its
extended Hessian. -/
theorem not_isNondegenerate_trivial [Nonempty M] :
    ¬ IsNondegenerate g π (trivialLift A) (0 : FrameOneForm A) := by
  intro h
  obtain ⟨i, x, hx, -⟩ := A.exists_chart (Classical.arbitrary M)
  have h0 := h (constantSection A (soBasis 0), 0) (isZeroForm_constantSection (star_soBasis 0))
    ⟨fun _ _ => contDiffOn_const, fun _ _ _ => rfl, fun _ _ _ => by simp,
      fun _ _ _ _ _ _ _ _ _ => by simp⟩ fun j y hy => ⟨?_, funext fun μ => ?_⟩
  · have e : constantSection A (soBasis 0) i x = 0 :=
      congrFun (congrFun (congrArg Prod.fst h0) i) x
    rw [constantSection_apply hx] at e
    have := congrArg (fun a : End3 => a (EuclideanSpace.single 1 1) 2) e
    simp [soBasis] at this
  · have e : ∀ ν, raised g (0 : FrameOneForm A) j ν = fun _ => 0 := fun ν =>
      funext fun z => by simp [raised]
    simp [extendedHessian, covAdjoint, pderiv, e]
  · have e : pderiv μ (constantSection A (soBasis 0) j) y = 0 := by
      have : constantSection A (soBasis 0) j =ᶠ[nhds y] fun _ => soBasis 0 :=
        Filter.eventually_of_mem ((A.isOpen_domain j).mem_nhds hy) fun z hz =>
          constantSection_apply hz
      rw [pderiv, this.fderiv_eq]
      simp
    simp [extendedHessian, starTwo, covCurl, covDeriv, Perturbation.gradientDeriv, e]
    simp [pderiv]

/-- **No perturbation is good for the trivial bundle.** -/
theorem not_isGoodUpTo_trivial [Nonempty M] (k : ℤ) : ¬ IsGoodUpTo g π k := fun h =>
  not_isNondegenerate_trivial g π
    (Supplements.isGoodOver h (trivialMarked A) (trivial_mem_criticalSet g π)).1

end Three

/-- The instanton theory of admissible bundles has no data over a non-empty manifold with the
empty curve, whose bundle is trivial. -/
theorem isEmpty_floerData {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
    [IsManifold J ∞ M] [Nonempty M] (o : Manifold.Orientation J M) :
    IsEmpty (InstantonFloer.Admissible.FloerData o (∅ : Set M)) :=
  ⟨fun a => not_isGoodUpTo_trivial a.metric a.perturbation 5 a.isGood⟩

open InstantonFloer.Closed in
/-- **The two theories have no case in common**: over the three-sphere there are orientation data
for the trivial bundle with a generic perturbation, and there are no data of the theory of
admissible bundles with the empty curve. -/
theorem exists_closed_and_isEmpty_admissible :
    (∃ π : sphereFamily.Element, IsGeneric sphereFamily π ∧
      Nonempty (OrientationData sphereFamily π)) ∧
    IsEmpty (InstantonFloer.Admissible.FloerData (Manifold.sphereOrientation 3) ∅) :=
  ⟨⟨sphereFamily.zero, (GaugeAnalysis.isAdmissible_sphereFamily _).2,
    haveI := isEmpty_irreducibleCriticalClass_sphere sphereFamily.zero
    ⟨⟨isEmptyElim, isEmptyElim⟩⟩⟩,
    haveI : Nonempty Manifold.RoundThree :=
      (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
    isEmpty_floerData (M := Manifold.RoundThree) _⟩

end SharedLemmasB.TrivialInstantons

end
