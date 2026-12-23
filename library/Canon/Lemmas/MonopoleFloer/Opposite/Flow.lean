/-
The monopole equations over a three-manifold and over the same manifold with the opposite
orientation.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.OppositeFrame
import Canon.MonopoleFloer.CriticalPoint

/-!
# Monopoles and the opposite orientation

Negate the frame and the field of a spin-c structure.  The one-form of a pair then has the opposite
components, and the spinor stays the same.  This carries the Chern-Simons-Dirac functional to its
negative, and so it turns the gradient, on configurations and on the blow-up, and its derivative
into their negatives.  Gauge transformations stay what they are.

## Main definitions

* `MonopoleFloer.oppositeField`, `MonopoleFloer.oppositePoint`, `MonopoleFloer.oppositeTangent`: the
  same pairs, points of the blow-up and variations in the opposite frame.
* `MonopoleFloer.AreOpposite e e' u u' q q'`: frames, fields and perturbations which are opposite to
  each other.

## Main results

* `MonopoleFloer.AreOpposite.gradient`, `MonopoleFloer.AreOpposite.blownGradient`,
  `MonopoleFloer.AreOpposite.hessian`: the flow is reversed.
* `MonopoleFloer.AreOpposite.gauge`: gauge transforms.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory SeibergWitten
open FurtherProofs.PropertyP (frameDeriv_neg_frame structureFunction_neg_frame
  frameVolume_neg_frame)

noncomputable section

namespace MonopoleFloer

section Turn

variable {Y : Type*}

/-- The pair read in the opposite frame: its one-form has the opposite components. -/
def oppositeField (x : Field Y) : Field Y := (-x.1, x.2)

/-- The variation read in the opposite frame. -/
def oppositeTangent (v : Tangent Y) : Tangent Y := (-v.1, v.2)

/-- The point of the blow-up read in the opposite frame. -/
def oppositePoint (c : BlownUp Y) : BlownUp Y := ⟨-c.form, c.radius, c.spinor⟩

/-- Reading a pair in the opposite frame twice changes nothing. -/
@[simp]
theorem oppositeField_oppositeField (x : Field Y) : oppositeField (oppositeField x) = x :=
  Prod.ext (neg_neg _) rfl

/-- Reading a variation in the opposite frame twice changes nothing. -/
@[simp]
theorem oppositeTangent_oppositeTangent (v : Tangent Y) :
    oppositeTangent (oppositeTangent v) = v :=
  Prod.ext (neg_neg _) rfl

/-- Reading a point in the opposite frame twice changes nothing. -/
@[simp]
theorem oppositePoint_oppositePoint (c : BlownUp Y) : oppositePoint (oppositePoint c) = c :=
  BlownUp.ext (neg_neg _) rfl rfl

/-- The pair below a point of the blow-up. -/
theorem blowDown_oppositePoint (c : BlownUp Y) :
    (oppositePoint c).blowDown = oppositeField c.blowDown :=
  rfl

/-- Moved points. -/
theorem oppositePoint_move (c : BlownUp Y) (s : ℝ) (v : Tangent Y) :
    (oppositePoint c).move s (oppositeTangent v) = oppositePoint (c.move s v) := by
  refine BlownUp.ext ?_ rfl rfl
  show -c.form + s • -v.1 = -(c.form + s • v.1)
  rw [smul_neg, neg_add]

end Turn

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- The frames `e` and `e'`, the fields `u` and `u'` and the perturbations `q` and `q'` are
*opposite* to each other. -/
structure AreOpposite (e e' : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x)
    (u u' : (x : Y) → TangentSpace (𝓡 3) x) (q q' : Field Y → Field Y) : Prop where
  /-- The frames are opposite. -/
  frame : e' = fun i x => -e i x
  /-- The fields are opposite. -/
  field : u' = fun x => -u x
  /-- The perturbations are the gradients of opposite functions. -/
  perturbation (x : Field Y) : q' (oppositeField x) = -oppositeField (q x)

variable {e e' : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {u u' : (x : Y) → TangentSpace (𝓡 3) x} {q q' : Field Y → Field Y}

/-- The infinitesimal action of the opposite function. -/
theorem gaugeDirection_neg [IsManifold (𝓡 3) ∞ Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (c : BlownUp Y) (f : Y → ℝ) :
    gaugeDirection he u c (-f) = -gaugeDirection he u c f := by
  have h1 (k : Fin 3) (y : Y) : frameDeriv e k (-f) y = -frameDeriv e k f y := by
    rw [frameDeriv, mfderiv_neg]
    rfl
  refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext neg_zero.symm (funext fun y => ?_))
  · simp only [gaugeDirection, h1, mul_neg]
    rfl
  · exact neg_smul _ _

namespace AreOpposite

/-- The relation is symmetric. -/
theorem symm (h : AreOpposite e e' u u' q q') : AreOpposite e' e u' u q' q where
  frame := by simp [h.frame]
  field := by simp [h.field]
  perturbation x := by
    have h1 := h.perturbation (oppositeField x)
    rw [oppositeField_oppositeField] at h1
    rw [h1]
    refine Prod.ext ?_ ?_ <;> simp [oppositeField]

variable [IsManifold (𝓡 3) ∞ Y] (h : AreOpposite e e' u u' q q')
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
include h

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Derivatives along the frames. -/
theorem frameDeriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (i : Fin 3) (f : Y → V)
    (x : Y) : Manifold.frameDeriv e' i f x = -Manifold.frameDeriv e i f x := by
  rw [h.frame]
  exact frameDeriv_neg_frame i f x

/-- The components of a vector. -/
theorem coeff (k : Fin 3) (x : Y) (v : TangentSpace (𝓡 3) x) :
    he'.coeff k x v = -he.coeff k x v := by
  obtain rfl := h.frame
  have h1 := he'.coeff_sum_eq (fun y => (show TangentSpace (𝓡 3) y from v)) (mem_univ x)
  have h2 : v = ∑ i, (-(he'.coeff i x v)) • e i x := by
    conv_lhs => rw [h1]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_neg, neg_smul]
  have h3 : he.coeff k x v = -(he'.coeff k x v) := by
    conv_lhs => rw [h2]
    exact he.coeff_sum_smul (mem_univ x) _ k
  rw [h3, neg_neg]

/-- The fields have the same direction. -/
theorem direction : SeibergWitten.direction he' u' = SeibergWitten.direction he u := by
  funext x
  simp only [SeibergWitten.direction, h.coeff he he', h.field, map_neg, neg_neg]

/-- The structure functions of the frames. -/
theorem structureFunction (i j k : Fin 3) (x : Y) :
    Manifold.structureFunction he' i j k x = -Manifold.structureFunction he i j k x := by
  obtain rfl := h.frame
  exact structureFunction_neg_frame he he' i j k x

/-- The covariant derivatives of a spinor. -/
theorem spinorDeriv (x : Y) (a : Fin 3 → ℝ) (ψ : ℍ[ℝ]) (dψ : Fin 3 → ℍ[ℝ]) (i : Fin 3) :
    SeibergWitten.spinorDeriv he' u' x (-a) ψ (-dψ) i =
      -SeibergWitten.spinorDeriv he u x a ψ dψ i := by
  have h0 (i j k : Fin 3) :
      frameLeviCivitaCoeff he' i j k x = -frameLeviCivitaCoeff he i j k x := by
    simp only [frameLeviCivitaCoeff, h.structureFunction he he']
    ring
  have h1 : spinCoeff he' i x = -spinCoeff he i x :=
    Quaternion.ext _ _ neg_zero.symm (h0 _ _ _) (h0 _ _ _) (h0 _ _ _)
  simp only [SeibergWitten.spinorDeriv, h1, h.direction he he', h.frameDeriv, Pi.neg_apply,
    neg_mul, mul_neg, smul_neg, neg_div, neg_smul]
  abel

/-- The Dirac operators. -/
theorem diracOperator (a : Y → Fin 3 → ℝ) (ψ : Y → ℍ[ℝ]) :
    MonopoleFloer.diracOperator he' u' (-a) ψ = -MonopoleFloer.diracOperator he u a ψ := by
  funext x
  have h1 : (fun i => Manifold.frameDeriv e' i ψ x) = -fun i => Manifold.frameDeriv e i ψ x :=
    funext fun i => h.frameDeriv i ψ x
  simp only [MonopoleFloer.diracOperator, dirac, h1, Pi.neg_apply, h.spinorDeriv he he', clifford,
    mul_neg, Finset.sum_neg_distrib]

/-- The curvature. -/
theorem starCurvature (a : Y → Fin 3 → ℝ) :
    MonopoleFloer.starCurvature he' u' (-a) = MonopoleFloer.starCurvature he u a := by
  have h1 (i j : Fin 3) (x : Y) : Manifold.frameDeriv e' i (fun y => (-a) y j) x =
      Manifold.frameDeriv e i (fun y => a y j) x := by
    rw [h.frameDeriv, Manifold.frameDeriv,
      show (fun y => (-a) y j) = -fun y => a y j from rfl, mfderiv_neg]
    exact neg_neg _
  have h2 (x : Y) : (fun i j => Manifold.frameDeriv e' i (fun y => (-a) y j) x) =
      fun i j => Manifold.frameDeriv e i (fun y => a y j) x :=
    funext fun i => funext fun j => h1 i j x
  funext x k
  rw [MonopoleFloer.starCurvature, h2]
  simp only [MonopoleFloer.starCurvature, curvature, h.structureFunction he he',
    h.direction he he', Pi.neg_apply, neg_mul_neg, h.frameDeriv]
  simp

/-- **The gradient** of the functional is that of the opposite functional. -/
theorem gradient (x : Field Y) :
    MonopoleFloer.gradient he' u' q' (oppositeField x) =
      -oppositeField (MonopoleFloer.gradient he u q x) := by
  have h1 := h.starCurvature he he' x.1
  have h2 := h.diracOperator he he' x.1 x.2
  have h3 := h.perturbation x
  refine Prod.ext (funext fun y => funext fun k => ?_) (funext fun y => ?_)
  · simp only [MonopoleFloer.gradient, oppositeField, h1, h.direction he he'] at h3 ⊢
    rw [h3]
    simp
  · simp only [MonopoleFloer.gradient, oppositeField, h2] at h3 ⊢
    rw [h3]
    simp [add_comm]

/-- Gauge transforms of pairs. -/
theorem gaugeField (g : Y → ℂ) (x : Field Y) :
    MonopoleFloer.gaugeField he' u' g (oppositeField x) =
      oppositeField (MonopoleFloer.gaugeField he u g x) := by
  refine Prod.ext (funext fun y => funext fun k => ?_) (funext fun y => ?_)
  · simp only [MonopoleFloer.gaugeField, oppositeField, h.frameDeriv, Pi.neg_apply, mul_neg,
      Complex.neg_im]
    ring
  · simp only [MonopoleFloer.gaugeField, oppositeField, h.direction he he']

/-- **Gauge transforms** of points of the blow-up. -/
theorem gauge (g : Y → ℂ) (c : BlownUp Y) :
    (oppositePoint c).gauge he' u' g = oppositePoint (c.gauge he u g) := by
  have h1 := h.gaugeField he he' g (c.form, c.spinor)
  have h2 : (oppositePoint c).gauge he' u' g =
    ⟨(MonopoleFloer.gaugeField he' u' g (oppositeField (c.form, c.spinor))).1, c.radius,
      (MonopoleFloer.gaugeField he' u' g (oppositeField (c.form, c.spinor))).2⟩ := rfl
  rw [h2, h1]
  rfl

/-- Infinitesimal gauge transformations. -/
theorem gaugeDirection (c : BlownUp Y) (f : Y → ℝ) :
    MonopoleFloer.gaugeDirection he' u' (oppositePoint c) f =
      oppositeTangent (MonopoleFloer.gaugeDirection he u c f) := by
  have h1 : (fun y k => -2 * Manifold.frameDeriv e' k f y) =
      -fun y k => -2 * Manifold.frameDeriv e k f y := by
    funext y k
    rw [h.frameDeriv, mul_neg]
    rfl
  simp only [MonopoleFloer.gaugeDirection, oppositeTangent, h1, h.direction he he', oppositePoint]

/-- Variations which are tangent to the gauge orbit. -/
theorem isOrbitTangent {c : BlownUp Y} {v : Tangent Y} (hv : IsOrbitTangent he u c v) :
    IsOrbitTangent he' u' (oppositePoint c) (oppositeTangent v) := by
  obtain ⟨f, hf, rfl⟩ := hv
  exact ⟨f, hf, (h.gaugeDirection he he' c f).symm⟩

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The perturbation on the blow-up. -/
theorem blownPerturbation (c : BlownUp Y) :
    MonopoleFloer.blownPerturbation q' (oppositePoint c) =
      -MonopoleFloer.blownPerturbation q c := by
  have h1 (x : Field Y) : (q' (oppositeField x)).2 = -(q x).2 :=
    congrArg Prod.snd (h.perturbation x)
  funext y
  by_cases hr : c.radius = 0
  · have h2 : MonopoleFloer.blownPerturbation q' (oppositePoint c) y =
        deriv (fun s : ℝ => (q' (oppositeField (c.form, s • c.spinor))).2 y) 0 :=
      if_neg (not_not.2 hr)
    rw [h2, Pi.neg_apply, MonopoleFloer.blownPerturbation, if_neg (not_not.2 hr), ← deriv.fun_neg]
    exact congrArg (fun f : ℝ → ℍ[ℝ] => deriv f 0) (funext fun s => congrFun (h1 _) y)
  · have h2 : MonopoleFloer.blownPerturbation q' (oppositePoint c) y =
        c.radius⁻¹ • (q' (oppositeField c.blowDown)).2 y := if_pos hr
    rw [h2, h1, Pi.neg_apply, Pi.neg_apply, smul_neg, MonopoleFloer.blownPerturbation, if_pos hr]

/-- The perturbed Dirac operators. -/
theorem spinorGradient (c : BlownUp Y) :
    MonopoleFloer.spinorGradient he' u' q' (oppositePoint c) =
      -MonopoleFloer.spinorGradient he u q c := by
  have h1 := h.diracOperator he he' c.form c.spinor
  funext y
  simp only [MonopoleFloer.spinorGradient, h.blownPerturbation, Pi.neg_apply, neg_add]
  exact congrArg (· + _) (congrFun h1 y)

variable [MeasurableSpace Y] [BorelSpace Y]

include he in
/-- Configurations. -/
theorem isConfiguration {c : BlownUp Y} (hc : IsConfiguration e c) :
    IsConfiguration e' (oppositePoint c) := by
  obtain rfl := h.frame
  refine ⟨⟨hc.1.1.neg, hc.1.2⟩, hc.2.1, ?_⟩
  rw [frameVolume_neg_frame he]
  exact hc.2.2

include he in
/-- Variations which are tangent to the blow-up. -/
theorem isTangent {c : BlownUp Y} {v : Tangent Y} (hv : IsTangent e c v) :
    IsTangent e' (oppositePoint c) (oppositeTangent v) := by
  obtain rfl := h.frame
  refine ⟨⟨hv.1.1.neg, hv.1.2⟩, ?_⟩
  rw [frameVolume_neg_frame he]
  exact hv.2

/-- The eigenvalues. -/
theorem rate (c : BlownUp Y) :
    MonopoleFloer.rate he' u' q' (oppositePoint c) = -MonopoleFloer.rate he u q c := by
  have hV : frameVolume e' = frameVolume e := by
    obtain rfl := h.frame
    exact frameVolume_neg_frame he
  simp only [MonopoleFloer.rate, h.spinorGradient he he', Pi.neg_apply, inner_neg_right,
    integral_neg, hV]
  rfl

/-- **The gradient on the blow-up.** -/
theorem blownGradient (c : BlownUp Y) :
    MonopoleFloer.blownGradient he' u' q' (oppositePoint c) =
      -oppositeTangent (MonopoleFloer.blownGradient he u q c) := by
  have h1 := congrArg Prod.fst (h.gradient he he' c.blowDown)
  refine Prod.ext h1 (Prod.ext ?_ (funext fun y => ?_))
  · simp only [MonopoleFloer.blownGradient, h.rate he he']
    exact neg_mul _ _
  · simp only [MonopoleFloer.blownGradient, h.rate he he', h.spinorGradient he he', Pi.neg_apply,
      neg_smul]
    exact (neg_sub' _ _).symm

/-- **The derivative of the gradient on the blow-up.** -/
theorem hessian (c : BlownUp Y) (v : Tangent Y) :
    MonopoleFloer.hessian he' u' q' (oppositePoint c) (oppositeTangent v) =
      -oppositeTangent (MonopoleFloer.hessian he u q c v) := by
  have h1 (s : ℝ) : MonopoleFloer.blownGradient he' u' q'
      ((oppositePoint c).move s (oppositeTangent v)) =
        -oppositeTangent (MonopoleFloer.blownGradient he u q (c.move s v)) := by
    rw [oppositePoint_move, h.blownGradient he he']
  refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext ?_ (funext fun y => ?_))
  · simp only [MonopoleFloer.hessian, h1]
    simp [oppositeTangent]
  · simp only [MonopoleFloer.hessian, h1]
    simp [oppositeTangent]
  · simp only [MonopoleFloer.hessian, h1]
    simp [oppositeTangent]

/-- **Critical points.** -/
theorem isCriticalPoint {c : BlownUp Y} (hc : IsCriticalPoint he u q c) :
    IsCriticalPoint he' u' q' (oppositePoint c) := by
  refine ⟨h.isConfiguration he hc.1, ?_⟩
  rw [h.blownGradient he he', hc.2]
  simp [oppositeTangent]

/-- **Non-degenerate critical points.** -/
theorem isNondegenerate {c : BlownUp Y} (hc : IsNondegenerate he u q c) :
    IsNondegenerate he' u' q' (oppositePoint c) := by
  refine ⟨h.isCriticalPoint he he' hc.1, fun v hv hw => ?_⟩
  have h1 := h.symm.isTangent he' hv
  obtain ⟨f, hf, h2⟩ := h.symm.isOrbitTangent he' he hw
  have h3 := h.symm.hessian he' he (oppositePoint c) v
  rw [oppositePoint_oppositePoint] at h1 h2 h3
  have h4 := hc.2 _ h1 ⟨-f, hf.neg, by rw [h3, h2, gaugeDirection_neg]⟩
  rw [← oppositeTangent_oppositeTangent v]
  exact h.isOrbitTangent he he' h4

end AreOpposite

end MonopoleFloer
