/-
The blow-up and the critical points on the reversed manifold.
-/
import Canon.Lemmas.MonopoleFloer.Reversal.Frame
import Canon.MonopoleFloer.CriticalPoint

/-!
# Critical points on the reversed manifold

On the blow-up the opposite frame, field and functional change the sign of the vector field and of
its derivative.  So the critical points are the same, up to the sign of their one-forms, and the
boundary stable and unstable ones change places.

## Main definition

* `MonopoleFloer.mirrorClass he u q`: the classes of critical points correspond.

## Main results

* `MonopoleFloer.blownGradient_mirror`, `MonopoleFloer.hessian_mirror`: the vector field and its
  derivative.
* `MonopoleFloer.isNondegenerate_mirror`: non-degenerate critical points.
* `MonopoleFloer.mirrorClass_mem_irreducibleClasses`, `MonopoleFloer.mirrorClass_mem_stableClasses`,
  `MonopoleFloer.mirrorClass_mem_unstableClasses`: the three kinds.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace MonopoleFloer

/-- Two changes of the sign of a one-form cancel. -/
theorem mirror_involutive {Y V : Type*} :
    Function.Involutive (mirror : (Y → Fin 3 → ℝ) × V → (Y → Fin 3 → ℝ) × V) :=
  mirror_mirror

/-- Two changes of the sign of the one-form of a point of the blow-up cancel. -/
theorem BlownUp.mirror_involutive {Y : Type*} :
    Function.Involutive (BlownUp.mirror : BlownUp Y → BlownUp Y) :=
  BlownUp.mirror_mirror

/-- Moves of a point of the blow-up with the opposite one-form. -/
theorem BlownUp.move_mirror {Y : Type*} (c : BlownUp Y) (s : ℝ) (v : Tangent Y) :
    c.mirror.move s (MonopoleFloer.mirror v) = (c.move s v).mirror :=
  BlownUp.ext (show -c.form + s • -v.1 = -(c.form + s • v.1) by rw [smul_neg, neg_add]) rfl rfl

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Smooth pairs of a one-form and a spinor. -/
theorem isSmoothField_mirror (x : Field Y) :
    IsSmoothField (mirror x) ↔ IsSmoothField x :=
  and_congr_left' ⟨fun h => neg_neg x.1 ▸ h.neg, fun h => h.neg⟩

variable {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x) (q : Field Y → Field Y)

/-- The gauge action on the blow-up. -/
theorem gauge_mirror (g : Y → ℂ) (c : BlownUp Y) :
    c.mirror.gauge he.neg (-u) g = (c.gauge he u g).mirror := by
  have h : gaugeField he.neg (-u) g (c.mirror.form, c.mirror.spinor) =
    mirror (gaugeField he u g (c.form, c.spinor)) := gaugeField_mirror he u g (c.form, c.spinor)
  rw [BlownUp.gauge, h]
  rfl

/-- The infinitesimal gauge action. -/
theorem gaugeDirection_mirror (c : BlownUp Y) (f : Y → ℝ) :
    gaugeDirection he.neg (-u) c.mirror f = mirror (gaugeDirection he u c f) := by
  have h : (fun y k => -2 * frameDeriv (-e) k f y) = -fun y k => -2 * frameDeriv e k f y := by
    funext y k
    rw [frameDeriv_neg, Pi.neg_apply, mul_neg, Pi.neg_apply, Pi.neg_apply]
  rw [gaugeDirection, direction_neg he, h]
  rfl

/-- Flat connections. -/
theorem hasFlatConnection_neg : HasFlatConnection he.neg (-u) ↔ HasFlatConnection he u := by
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨-a, ha.neg, by rw [← starCurvature_neg he, neg_neg, h]⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨-a, ha.neg, by rw [starCurvature_neg he, h]⟩

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] in
/-- The spinor part of the perturbation. -/
theorem blownPerturbation_mirror (c : BlownUp Y) :
    blownPerturbation (reverse q) c.mirror = -blownPerturbation q c := by
  funext y
  have h (s : ℝ) : (reverse q (c.mirror.form, s • c.mirror.spinor)).2 y =
      -(q (c.form, s • c.spinor)).2 y := by
    rw [reverse, show mirror (c.mirror.form, s • c.mirror.spinor) = (c.form, s • c.spinor) from
      mirror_involutive (c.form, s • c.spinor)]
    rfl
  rw [blownPerturbation, Pi.neg_apply, blownPerturbation, show c.mirror.radius = c.radius from rfl]
  split_ifs
  · rw [← smul_neg]
    exact congrArg (c.radius⁻¹ • ·) (h c.radius)
  · rw [← deriv.fun_neg]
    exact congrArg (deriv · 0) (funext h)

/-- The perturbed Dirac operator changes its sign. -/
theorem spinorGradient_mirror (c : BlownUp Y) :
    spinorGradient he.neg (-u) (reverse q) c.mirror = -spinorGradient he u q c := by
  funext y
  have h : diracOperator he.neg (-u) c.mirror.form c.mirror.spinor y =
      -diracOperator he u c.form c.spinor y := congrFun (diracOperator_neg he u c.form c.spinor) y
  rw [spinorGradient, blownPerturbation_mirror, h, Pi.neg_apply, Pi.neg_apply, spinorGradient,
    neg_add]

variable [MeasurableSpace Y] [BorelSpace Y]

include he in
/-- Points of the blow-up. -/
theorem isConfiguration_mirror (c : BlownUp Y) :
    IsConfiguration (-e) c.mirror ↔ IsConfiguration e c := by
  unfold IsConfiguration
  rw [frameVolume_neg he]
  exact and_congr_left' (isSmoothField_mirror (c.form, c.spinor))

/-- The rate changes its sign. -/
theorem rate_mirror (c : BlownUp Y) :
    rate he.neg (-u) (reverse q) c.mirror = -rate he u q c := by
  rw [rate, frameVolume_neg he, spinorGradient_mirror he, rate, ← integral_neg]
  exact integral_congr_ae (.of_forall fun y => inner_neg_right (c.spinor y) _)

/-- **The vector field on the blow-up** changes its sign. -/
theorem blownGradient_mirror (c : BlownUp Y) :
    blownGradient he.neg (-u) (reverse q) c.mirror = -mirror (blownGradient he u q c) := by
  have h₁ : (gradient he.neg (-u) (reverse q) c.mirror.blowDown).1 =
      - -(gradient he u q c.blowDown).1 := congrArg Prod.fst (gradient_mirror he u q c.blowDown)
  have h₂ : (fun y => -spinorGradient he u q c y - -rate he u q c • c.spinor y) =
      -fun y => spinorGradient he u q c y - rate he u q c • c.spinor y := by
    funext y
    rw [Pi.neg_apply, neg_smul, neg_sub_neg, neg_sub]
  rw [blownGradient, h₁, rate_mirror he, spinorGradient_mirror he, neg_mul]
  exact congrArg (fun η => (- -(gradient he u q c.blowDown).1, -(rate he u q c * c.radius), η)) h₂

/-- **The derivative of the vector field** changes its sign. -/
theorem hessian_mirror (c : BlownUp Y) (v : Tangent Y) :
    hessian he.neg (-u) (reverse q) c.mirror (mirror v) = -mirror (hessian he u q c v) := by
  obtain ⟨b, hb⟩ : ∃ b : ℝ → Tangent Y, ∀ s, blownGradient he u q (c.move s v) = b s :=
    ⟨_, fun _ => rfl⟩
  simp only [hessian, BlownUp.move_mirror, blownGradient_mirror he, hb]
  refine Prod.ext ?_ (Prod.ext (deriv.fun_neg ..) (funext fun y => deriv.fun_neg ..))
  simp [mirror]

include he in
/-- Variations tangent to the blow-up. -/
theorem isTangent_mirror (c : BlownUp Y) (v : Tangent Y) :
    IsTangent (-e) c.mirror (mirror v) ↔ IsTangent e c v := by
  unfold IsTangent
  rw [frameVolume_neg he]
  exact and_congr_left' (isSmoothField_mirror (v.1, v.2.2))

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- Variations tangent to gauge orbits. -/
theorem isOrbitTangent_mirror (c : BlownUp Y) (v : Tangent Y) :
    IsOrbitTangent he.neg (-u) c.mirror (mirror v) ↔ IsOrbitTangent he u c v := by
  unfold IsOrbitTangent
  simp only [gaugeDirection_mirror he, mirror_involutive.injective.eq_iff]

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- The opposite of a variation tangent to a gauge orbit. -/
theorem IsOrbitTangent.neg {c : BlownUp Y} {v : Tangent Y} (h : IsOrbitTangent he u c v) :
    IsOrbitTangent he u c (-v) := by
  obtain ⟨f, hf, rfl⟩ := h
  refine ⟨-f, hf.neg, Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext neg_zero ?_)⟩
  · have h : frameDeriv e k (-f) y = -frameDeriv e k f y :=
      congrArg (· (e k y)) (mfderiv_neg (I := 𝓡 3) (f := f) (x := y))
    simp [gaugeDirection, h]
  · funext y
    simp [gaugeDirection]

/-- Critical points. -/
theorem isCriticalPoint_mirror (c : BlownUp Y) :
    IsCriticalPoint he.neg (-u) (reverse q) c.mirror ↔ IsCriticalPoint he u q c := by
  unfold IsCriticalPoint
  rw [isConfiguration_mirror he, blownGradient_mirror he, neg_eq_zero]
  exact and_congr_right' (mirror_involutive.injective.eq_iff' <| Prod.ext neg_zero rfl)

/-- **Non-degenerate critical points.** -/
theorem isNondegenerate_mirror (c : BlownUp Y) :
    IsNondegenerate he.neg (-u) (reverse q) c.mirror ↔ IsNondegenerate he u q c := by
  unfold IsNondegenerate
  rw [isCriticalPoint_mirror he]
  refine and_congr_right' (mirror_involutive.surjective.forall.trans (forall_congr' fun v => ?_))
  rw [isTangent_mirror he, hessian_mirror he, isOrbitTangent_mirror he]
  refine forall_congr' fun _ => imp_congr ?_ Iff.rfl
  rw [← isOrbitTangent_mirror he]
  exact ⟨fun h => neg_neg (mirror (hessian he u q c v)) ▸ h.neg, IsOrbitTangent.neg _ _⟩

/-- The classes of critical points on a manifold and on the reversed manifold correspond. -/
def mirrorClass : CriticalClass he u q ≃ CriticalClass he.neg (-u) (reverse q) :=
  Quot.congr
    (BlownUp.mirror_involutive.toPerm.subtypeEquiv fun c => (isCriticalPoint_mirror he u q c).symm)
    fun c c' => exists_congr fun g => and_congr_right' <| by
      rw [← BlownUp.mirror_involutive.injective.eq_iff, ← gauge_mirror]
      rfl

variable {he u q} {a : CriticalClass he u q}

/-- The points of corresponding classes. -/
theorem isRepresentedBy_mirrorClass {c : BlownUp Y} :
    (mirrorClass he u q a).IsRepresentedBy he.neg (-u) (reverse q) c.mirror ↔
      a.IsRepresentedBy he u q c := by
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨(isCriticalPoint_mirror he u q c).1 h, (mirrorClass he u q).injective h'⟩
  · rintro ⟨h, rfl⟩
    exact ⟨(isCriticalPoint_mirror he u q c).2 h, rfl⟩

/-- Irreducible classes. -/
theorem mirrorClass_mem_irreducibleClasses :
    mirrorClass he u q a ∈ irreducibleClasses he.neg (-u) (reverse q) ↔
      a ∈ irreducibleClasses he u q :=
  BlownUp.mirror_involutive.surjective.exists.trans <| exists_congr fun _ =>
    and_congr_left' isRepresentedBy_mirrorClass

/-- Boundary stable classes of the reversed manifold. -/
theorem mirrorClass_mem_stableClasses :
    mirrorClass he u q a ∈ stableClasses he.neg (-u) (reverse q) ↔
      a ∈ unstableClasses he u q :=
  BlownUp.mirror_involutive.surjective.exists.trans <| exists_congr fun _ =>
    and_congr isRepresentedBy_mirrorClass <| and_congr_right' <| by
      rw [rate_mirror he, neg_pos]

/-- Boundary unstable classes of the reversed manifold. -/
theorem mirrorClass_mem_unstableClasses :
    mirrorClass he u q a ∈ unstableClasses he.neg (-u) (reverse q) ↔
      a ∈ stableClasses he u q :=
  BlownUp.mirror_involutive.surjective.exists.trans <| exists_congr fun _ =>
    and_congr isRepresentedBy_mirrorClass <| and_congr_right' <| by
      rw [rate_mirror he, neg_lt_zero]

end MonopoleFloer
