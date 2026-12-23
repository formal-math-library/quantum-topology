/-
Variations by infinitesimal gauge transformations which depend on the time.
-/
import Canon.Lemmas.MonopoleFloer.Signs.GaugeBound
import Canon.Lemmas.MonopoleFloer.Signs.PathOperator

/-!
# Infinitesimal gauge transformations in the operator along a trajectory

A function `F` on the cylinder gives the path `(F', -S F)` of a function and a pair, `S F` the
infinitesimal gauge transformation along the trajectory.  The operator that orients the trajectory
carries it to the gauge equation of `F` and to no variation.

## Main results

* `MonopoleFloer.gaugeVariation`: the path.
* `MonopoleFloer.toTangent_add_gaugeVariation`: its variations.
* `MonopoleFloer.pathOperator_gaugeVariation`: the operator on the path.
* `MonopoleFloer.pathOperator_function`: the operator on a path of functions.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)
open FurtherProofs.MonopoleKnot
open FurtherProofs.PropertyP (frameDeriv_cylinderFrame_succ frameDeriv_cylinderFrame_zero
  frameDivergence_cylinderFrame)
open SeibergWitten (direction spinorSMul)

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x) (γ : ℝ → BlownUp Y)

/-- The path `(F', -S F)`, `S F` the infinitesimal gauge transformation `F` along `γ`. -/
def gaugeVariation (F : ℝ → Y → ℝ) : ExtendedPath Y := fun t =>
  (fun y => deriv (fun s => F s y) t, -orbitDirection he u ((γ t).form, (γ t).spinor) (F t))

/-- The density of the spinor along a path. -/
def density (x : ℝ × Y) : ℝ := ‖(γ x.1).spinor x.2‖ ^ 2

variable {he u γ} {F : ℝ → Y → ℝ}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The density is smooth. -/
theorem contMDiff_density (hγ : IsSmoothTangentPath (coordinates γ)) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ (density γ) :=
  (contDiff_norm_sq ℝ).contMDiff.comp hγ.1.2

include hu hu0 in
/-- The path is smooth. -/
theorem isSmoothFamily_gaugeVariation (hγ : IsSmoothTangentPath (coordinates γ))
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => F p.1 p.2) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × Y => (gaugeVariation he u γ F p.1).1 p.2) ∧
      IsSmoothFamily fun t => (gaugeVariation he u γ F t).2 := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  have h := isSmoothFamily_orbitDirection (SeibergWitten.contMDiff_direction e.isFrame u hu hu0)
    (z := fun t => ((γ t).form, (γ t).spinor)) hγ.1 hF
  exact ⟨FarTopology.InstantonClosed.contMDiff_timeDeriv hF, h.1.neg, h.2.neg⟩

/-- The path is linear in the function. -/
theorem gaugeVariation_add_smul {G : ℝ → Y → ℝ}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => F p.1 p.2)
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => G p.1 p.2) (c : ℝ) :
    gaugeVariation he u γ (F + c • G) = gaugeVariation he u γ F + c • gaugeVariation he u γ G := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  refine funext fun t => Prod.ext (funext fun y => ?_) ?_
  · exact ((FarTopology.InstantonClosed.hasDerivAt_timePartial hF t y).add
      ((FarTopology.InstantonClosed.hasDerivAt_timePartial hG t y).const_mul c)).deriv
  · refine (congrArg Neg.neg (orbitDirection_add_smul
      (FarTopology.InstantonClosed.contMDiff_slice hF t)
      (FarTopology.InstantonClosed.contMDiff_slice hG t) c)).trans ((neg_add _ _).trans ?_)
    exact congrArg (_ + ·) (smul_neg _ _).symm

include hu0 in
/-- The size of the path. -/
theorem norm_sq_gaugeVariation
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => F p.1 p.2) (x : ℝ × Y) :
    ‖extendedSection (gaugeVariation he u γ F x.1) x.2‖ ^ 2 =
      ∑ i, frameDeriv (cylinderFrame e) i (fun x => F x.1 x.2) x ^ 2 +
        density γ x * F x.1 x.2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_extendedSection, Fin.sum_univ_succ (n := 3),
    frameDeriv_cylinderFrame_zero (hF.mdifferentiable (by simp) x)]
  have h1 (i : Fin 3) : frameDeriv (cylinderFrame e) i.succ (fun x => F x.1 x.2) x =
      frameDeriv e i (F x.1) x.2 :=
    frameDeriv_cylinderFrame_succ (hF.mdifferentiable (by simp) x) i
  have h2 : (gaugeVariation he u γ F x.1).2.2 x.2 =
      -(F x.1 x.2 • spinorSMul (direction he u x.2) Complex.I ((γ x.1).spinor x.2)) := rfl
  have h3 (k : Fin 3) :
      (gaugeVariation he u γ F x.1).2.1 x.2 k = 2 * frameDeriv e k (F x.1) x.2 := by
    simp [gaugeVariation, orbitDirection]
  rw [h2, inner_neg_neg, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    SeibergWitten.norm_spinorSMul (SeibergWitten.direction_sq_add_sq_add_sq he u (hu0 x.2))
      Complex.norm_I, Finset.mul_sum]
  have h4 : ∑ k, 1 / 4 * ((gaugeVariation he u γ F x.1).2.1 x.2 k *
      (gaugeVariation he u γ F x.1).2.1 x.2 k) =
        ∑ i : Fin 3, frameDeriv (cylinderFrame e) i.succ (fun x => F x.1 x.2) x ^ 2 :=
    Finset.sum_congr rfl fun k _ => by rw [h3, h1]; ring
  rw [h4]
  simp only [gaugeVariation, density]
  ring

variable [MeasurableSpace Y] [BorelSpace Y]

/-- The pair zero holds no variation. -/
theorem toTangent_zero (c : BlownUp Y) : toTangent e c 0 = 0 := by
  have h : ∫ y, ⟪c.spinor y, (0 : Field Y).2 y⟫ ∂frameVolume e = 0 := by simp
  exact Prod.ext rfl (Prod.ext h (funext fun y => by simp [toTangent]))

/-- **The variation** held by the sum of a pair and the path. -/
theorem toTangent_add_gaugeVariation (w : Field Y) (F : ℝ → Y → ℝ) (t : ℝ) :
    toTangent e (γ t) (w + (gaugeVariation he u γ F t).2) =
      toTangent e (γ t) w - gaugeDirection (e := e) he u (γ t) (F t) := by
  have h (y : Y) : ⟪(γ t).spinor y, (w + (gaugeVariation he u γ F t).2).2 y⟫ =
      ⟪(γ t).spinor y, w.2 y⟫ := by
    have h1 : (w + (gaugeVariation he u γ F t).2).2 y =
      w.2 y - F t y • spinorSMul (direction he u y) Complex.I ((γ t).spinor y) :=
        (sub_eq_add_neg _ _).symm
    rw [h1, inner_sub_right, real_inner_smul_right, inner_spinorSMul_I, mul_zero, sub_zero]
  simp only [toTangent, h]
  refine Prod.ext (sub_eq_add_neg _ _).symm (Prod.ext (sub_zero _).symm (funext fun y => ?_))
  exact (add_sub_right_comm (w.2 y) _ _).trans (sub_eq_add_neg _ _).symm

include hu0 in
/-- **The gauge fixing** of an infinitesimal gauge transformation. -/
theorem gaugeFixing_orbitDirection (c : BlownUp Y) {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f)
    (y : Y) : gaugeFixing he u c (-orbitDirection he u (c.form, c.spinor) f) y =
      ∑ i, (frameDeriv e i (frameDeriv e i f) y + frameDivergence he i y * frameDeriv e i f y) -
        c.radius ^ 2 * ‖c.spinor y‖ ^ 2 * f y -
          ‖c.spinor y‖ ^ 2 * ∫ z, ‖c.spinor z‖ ^ 2 * f z ∂frameVolume e := by
  have h (z : Y) : ⟪spinorSMul (direction he u z) Complex.I (c.spinor z),
      (-orbitDirection he u (c.form, c.spinor) f).2 z⟫ = -(‖c.spinor z‖ ^ 2 * f z) := by
    have h1 : (-orbitDirection he u (c.form, c.spinor) f).2 z =
      -(f z • spinorSMul (direction he u z) Complex.I (c.spinor z)) := rfl
    rw [h1, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      SeibergWitten.norm_spinorSMul (SeibergWitten.direction_sq_add_sq_add_sq he u (hu0 z))
        Complex.norm_I, mul_comm]
  have h2 (i : Fin 3) :
      frameDeriv e i (fun z => (-orbitDirection he u (c.form, c.spinor) f).1 z i) y =
        2 * frameDeriv e i (frameDeriv e i f) y := by
    have h3 : (fun z => (-orbitDirection he u (c.form, c.spinor) f).1 z i) =
        fun z => ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (frameDeriv e i f z) := by
      funext z
      simp [orbitDirection]
    rw [h3]
    exact frameDeriv_clm_apply e i ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) ((contMDiff_frameDeriv
      (contMDiff_totalSpace_of_isLocalFrameOn he i) hf).mdifferentiable (by simp) y)
  have h3 (i : Fin 3) : (-orbitDirection he u (c.form, c.spinor) f).1 y i =
      2 * frameDeriv e i f y := by simp [orbitDirection]
  simp only [gaugeFixing, h, h2, h3, integral_neg, Finset.mul_sum]
  have h4 : ∑ i, 1 / 2 * (2 * frameDeriv e i (frameDeriv e i f) y +
      frameDivergence he i y * (2 * frameDeriv e i f y)) =
        ∑ i, (frameDeriv e i (frameDeriv e i f) y + frameDivergence he i y * frameDeriv e i f y) :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [h4]
  ring

variable [CompactSpace Y] [T2Space Y] {q : Field Y → Field Y} (hq : IsTame he u q)
  (hγ : IsSmoothTangentPath (coordinates γ))
  (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => F p.1 p.2)

include hu hu0 hq hγ hF in
/-- **The operator** on the path is the gauge equation. -/
theorem pathOperator_gaugeVariation (hc : ∀ t, IsConfiguration e (γ t))
    (hf : ∀ t, tangentTimeDeriv (coordinates γ) t = -blownGradient he u q (γ t)) (t : ℝ) :
    pathOperator he u q γ (fun _ => 0) (gaugeVariation he u γ F) t =
      (fun y => -gaugeOperator he (fun x => (γ x.1).radius ^ 2 * density γ x) (density γ)
        (fun x => F x.1 x.2) (t, y), 0) := by
  have hw := isSmoothFamily_gaugeVariation (he := he) hu hu0 hγ hF
  have hF' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => -F p.1 p.2 := hF.neg
  have hn (c : BlownUp Y) (f : Y → ℝ) : -gaugeDirection (e := e) he u c f =
      gaugeDirection (e := e) he u c fun y => -f y := by
    refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext neg_zero (funext fun y => ?_))
    · have h : frameDeriv e k (-f) y = -frameDeriv e k f y := by
        unfold frameDeriv
        rw [mfderiv_neg]
        rfl
      exact (mul_neg _ _).symm.trans (congrArg (-2 * ·) h.symm)
    · exact (neg_smul _ _).symm
  have h1 := linearisedFlow_gaugeDirection_family (he := he) (F := fun t y => -F t y)
    hu hu0 hq hγ hf hF' t
  have h2 : (fun y => deriv (fun s => -F s y) t) = fun y => -(gaugeVariation he u γ F t).1 y :=
    funext fun y => deriv.fun_neg
  have h3 (t : ℝ) : toTangent e (γ t) (gaugeVariation he u γ F t).2 =
      -gaugeDirection (e := e) he u (γ t) (F t) := by
    have h4 := toTangent_add_gaugeVariation (he := he) (u := u) (γ := γ) 0 F t
    rwa [zero_add, toTangent_zero, zero_sub] at h4
  rw [pathOperator_apply he hγ hc hw.2 hf t]
  simp only [h3, hn]
  rw [h1, h2, ← hn, neg_add_cancel]
  refine Prod.ext (funext fun y => ?_) ?_
  · refine (congrArg (_ + ·) (gaugeFixing_orbitDirection hu0 (γ t)
      (FarTopology.InstantonClosed.contMDiff_slice hF t) y)).trans ?_
    have h3 := contMDiff_frameDeriv_cylinderFrame he hF
    have h4 (x : ℝ × Y) : frameDeriv (cylinderFrame e) 0 (fun x => F x.1 x.2) x =
        deriv (fun s => F s x.2) x.1 :=
      frameDeriv_cylinderFrame_zero (hF.mdifferentiable (by simp) x)
    have h5 (i : Fin 3) (x : ℝ × Y) : frameDeriv (cylinderFrame e) i.succ (fun x => F x.1 x.2) x =
        frameDeriv e i (F x.1) x.2 :=
      frameDeriv_cylinderFrame_succ (hF.mdifferentiable (by simp) x) i
    have h6 : cylinderLaplacian he (fun x => F x.1 x.2) (t, y) =
        deriv (fun s => deriv (fun r => F r y) s) t +
          ∑ i, (frameDeriv e i (frameDeriv e i (F t)) y +
            frameDivergence he i y * frameDeriv e i (F t) y) := by
      have h7 : frameDivergence (isLocalFrameOn_cylinderFrame he) 0 (t, y) = 0 :=
        frameDivergence_cylinderFrame he 0 (t, y)
      have h8 (i : Fin 3) : frameDivergence (isLocalFrameOn_cylinderFrame he) i.succ (t, y) =
          frameDivergence he i y := frameDivergence_cylinderFrame he i.succ (t, y)
      rw [cylinderLaplacian, Fin.sum_univ_succ (n := 3), h7, zero_mul, add_zero,
        frameDeriv_cylinderFrame_zero ((h3 0).mdifferentiable (by simp) _)]
      simp only [h4, h8, h5, frameDeriv_cylinderFrame_succ ((h3 _).mdifferentiable (by simp) _)]
    simp only [gaugeOperator, h6, density]
    simp only [gaugeVariation]
    ring
  · simp
    rfl

include hu hu0 hq hγ in
/-- **The operator** on a path of functions. -/
theorem pathOperator_function (hc : ∀ t, IsConfiguration e (γ t))
    (hf : ∀ t, tangentTimeDeriv (coordinates γ) t = -blownGradient he u q (γ t)) (t : ℝ) :
    pathOperator he u q γ (fun _ => 0) (fun t => (F t, 0)) t =
      ((gaugeVariation he u γ F t).1, -(gaugeVariation he u γ F t).2) := by
  have h1 (t : ℝ) : gaugeDirection (e := e) he u (γ t) (fun _ => 0) = 0 :=
    Prod.ext (funext fun y => funext fun k => by simp [gaugeDirection, frameDeriv_fun_const])
      (Prod.ext rfl (funext fun y => by simp [gaugeDirection]))
  have h2 := linearisedFlow_gaugeDirection_family (he := he) (F := fun _ _ => 0) hu hu0 hq hγ hf
    contMDiff_const t
  simp only [deriv_const, h1] at h2
  have h3 (y : Y) : gaugeFixing he u (γ t) 0 y = 0 := by
    simp [gaugeFixing, frameDeriv_fun_const]
  rw [pathOperator_apply (w := fun t => (F t, 0)) he hγ hc ⟨contMDiff_const, contMDiff_const⟩ hf t]
  simp only [toTangent_zero, h2, h3, zero_add, add_zero, gaugeVariation, neg_neg]
  exact Prod.ext rfl (Prod.ext rfl (funext fun y => by simp [gaugeDirection, orbitDirection]))

end MonopoleFloer
