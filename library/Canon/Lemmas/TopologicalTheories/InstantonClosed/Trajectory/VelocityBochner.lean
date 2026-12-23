import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.SliceLaplacian
import Canon.Lemmas.TopologicalTheories.InstantonFloer.FlowEnergy
import Canon.Lemmas.TopologicalTheories.InstantonFloer.GradientDerivSmooth
import Canon.Lemmas.TopologicalTheories.InstantonFloer.VelocityEquation
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The Bochner inequality for the velocity of a flow line

Let `A` be a path of connections, `v` its velocity, with `d_A* v = 0` and `∂v = * d_A v + w`, as
along a flow line, where `w` is the derivative of the gradient applied to `v`.  Then the squared
norm of `v` is subharmonic on the cylinder up to a divergence: the terms in which `w` is
differentiated are written as the divergence of an expression bilinear in `v` and `w`, so only
the size of `w` enters.  Any part less than one of the squared covariant derivative of `v` can be
kept on the small side.

## Main definitions

* `FarTopology.InstantonClosed.velocityDensity`: the pointwise squared norm of a form.
* `FarTopology.InstantonClosed.gradientDensity`: the squared norm of the covariant derivative of
  a moving form.
* `FarTopology.InstantonClosed.IsFrameBounded`: bounds on the coefficients of a frame.
* `FarTopology.InstantonClosed.fluxTime`, `FarTopology.InstantonClosed.fluxSpace`: the bilinear
  expressions under the divergence.
* `FarTopology.InstantonClosed.velocityResidual`: the defect of the linearised equation, defined
  for every path; where the flow equation holds it is the derivative of the gradient.

## Main results

* `FarTopology.InstantonClosed.exists_secondOrder_bochner_le`: the inequality at one time.
* `FarTopology.InstantonClosed.exists_bochner_le`: the inequality for a path.
* `FarTopology.InstantonClosed.exists_gradient_bochner_velocity_le`: the pointwise inequality
  where the flow equation holds.
* `FarTopology.InstantonClosed.exists_bochner_velocity_le`: the inequality along a flow line.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

section Path

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- The pointwise squared norm of a form. -/
def velocityDensity (v : Form M) (x : M) : ℝ :=
  ∑ a, ‖v a x‖ ^ 2

/-- The squared norm of the covariant derivative on the cylinder of a moving form `v` with
derivative in time `v'`. -/
def gradientDensity (A v v' : Form M) (x : M) : ℝ :=
  velocityDensity v' x + ∑ a, ∑ b, ‖covDeriv e A (v a) b x‖ ^ 2

/-- The time component of the expression under the divergence. -/
def fluxTime (v w : Form M) (x : M) : ℝ :=
  ∑ a, ⟪v a x, w a x⟫

/-- The components along the frame of the expression under the divergence. -/
def fluxSpace (v w : Form M) (b : Fin 3) (x : M) : ℝ :=
  ⟪v (b + 2) x, w (b + 1) x⟫ - ⟪v (b + 1) x, w (b + 2) x⟫

/-- The sum over the three directions, started at any of them. -/
theorem sum_fin_three_shift {β : Type*} [AddCommMonoid β] (g : Fin 3 → β) (a : Fin 3) :
    ∑ b, g b = g a + g (a + 1) + g (a + 2) := by
  fin_cases a <;> simp [Fin.sum_univ_three] <;> abel

/-- The rotation of a form in terms of covariant derivatives. -/
theorem starCovCurl_eq_covDeriv (A v : Form M) (a : Fin 3) (x : M) :
    starCovCurl e A v a x = covDeriv e A (v (a + 2)) (a + 1) x -
      covDeriv e A (v (a + 1)) (a + 2) x -
        ∑ k, Manifold.structureFunction e.isFrame (a + 1) (a + 2) k x • v k x := by
  simp only [starCovCurl, covDeriv]
  abel

/-- The vanishing of the adjoint in terms of covariant derivatives. -/
theorem sum_covDeriv_eq_zero {A v : Form M} (h : covAdjoint e A v = 0) (x : M) :
    ∑ a, (covDeriv e A (v a) a x + Manifold.frameDivergence e.isFrame a x • v a x) = 0 := by
  have := congrFun h x
  simp only [covAdjoint, Pi.zero_apply, neg_eq_zero] at this
  rw [← this]
  exact Finset.sum_congr rfl fun a _ => by simp only [covDeriv]; abel

/-- The covariant derivative of a sum of smooth functions. -/
theorem covDeriv_fun_add (A : Form M) {f g : M → ℍ[ℝ]}
    {x : M} (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) f x)
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) g x) (b : Fin 3) :
    covDeriv e A (fun y => f y + g y) b x = covDeriv e A f b x + covDeriv e A g b x := by
  simp only [covDeriv, Ring.lie_def, e.deriv_fun_add b hf hg]
  noncomm_ring

/-- The covariant derivative of a difference of smooth functions. -/
theorem covDeriv_fun_sub (A : Form M) {f g : M → ℍ[ℝ]}
    {x : M} (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) f x)
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) g x) (b : Fin 3) :
    covDeriv e A (fun y => f y - g y) b x = covDeriv e A f b x - covDeriv e A g b x := by
  have hn : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun y => -g y) x := hg.neg
  have h : e.deriv b (fun y => f y + -g y) x = e.deriv b f x + -e.deriv b g x := by
    rw [e.deriv_fun_add b hf hn]
    exact congrArg _ (Manifold.frameDeriv_clm_apply e.toFun b
      (-ContinuousLinearMap.id ℝ ℍ[ℝ]) hg)
  simp only [covDeriv, Ring.lie_def, ← sub_eq_add_neg] at h ⊢
  rw [h]
  noncomm_ring

/-- The covariant derivative of a combination of the components of a form with function
coefficients. -/
theorem covDeriv_sum_smul (A : Form M) {φ : Fin 3 → M → ℝ} {v : Form M} {x : M}
    (hφ : ∀ k, MDifferentiableAt (𝓡 3) 𝓘(ℝ) (φ k) x)
    (hv : ∀ k, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (v k) x) (b : Fin 3) :
    covDeriv e A (fun y => ∑ k, φ k y • v k y) b x =
      ∑ k, (Manifold.frameDeriv e.toFun b (φ k) x • v k x + φ k x • covDeriv e A (v k) b x) := by
  have hm : ∀ k, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun y => φ k y • v k y) x :=
    fun k => (hφ k).smul (hv k)
  have hs : ∀ k, e.deriv b (fun y => φ k y • v k y) x =
      φ k x • e.deriv b (v k) x + Manifold.frameDeriv e.toFun b (φ k) x • v k x :=
    fun k => Manifold.frameDeriv_fun_smul e.toFun b (hφ k) (hv k)
  have h01 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun y => φ 0 y • v 0 y + φ 1 y • v 1 y) x :=
    (hm 0).add (hm 1)
  have hd : e.deriv b (fun y => φ 0 y • v 0 y + φ 1 y • v 1 y + φ 2 y • v 2 y) x =
      e.deriv b (fun y => φ 0 y • v 0 y) x + e.deriv b (fun y => φ 1 y • v 1 y) x +
        e.deriv b (fun y => φ 2 y • v 2 y) x := by
    rw [e.deriv_fun_add b h01 (hm 2), e.deriv_fun_add b (hm 0) (hm 1)]
  simp only [covDeriv, Fin.sum_univ_three, hd, hs]
  simp only [Ring.lie_def, mul_add, add_mul, smul_add, smul_sub, mul_smul_comm, smul_mul_assoc]
  abel

/-- The commutator entries along the frame are the components of the curvature. -/
theorem curvatureEntry_shift (A : Form M) (a : Fin 3) (x : M) :
    curvatureEntry e A (a + 1) a x = -starCurvature e A (a + 2) x ∧
      curvatureEntry e A (a + 2) a x = starCurvature e A (a + 1) x := by
  obtain ⟨h1, h2, h3, h4⟩ : a + 2 + 1 = a ∧ a + 2 + 2 = a + 1 ∧ a + 1 + 1 = a + 2 ∧
      a + 1 + 2 = a := by
    revert a
    decide
  have hs : ∀ k, Manifold.structureFunction e.isFrame (a + 1) a k x =
      -Manifold.structureFunction e.isFrame a (a + 1) k x := fun k => by
    simp only [Manifold.structureFunction]
    rw [VectorField.mlieBracket_swap_apply, map_neg]
  simp only [curvatureEntry, starCurvature, h1, h2, h3, h4, hs, Ring.lie_def, neg_smul,
    Finset.sum_neg_distrib, and_true]
  abel

/-- The rotation is additive on forms differentiable at the point. -/
theorem starCovCurl_add_apply (A : Form M) {f g : Form M} {x : M}
    (hf : ∀ j, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (f j) x)
    (hg : ∀ j, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (g j) x) (a : Fin 3) :
    starCovCurl e A (f + g) a x = starCovCurl e A f a x + starCovCurl e A g a x := by
  have h : ∀ i j, covDeriv e A ((f + g) j) i x = covDeriv e A (f j) i x + covDeriv e A (g j) i x :=
    fun i j => covDeriv_fun_add e A (hf j) (hg j) i
  simp only [starCovCurl_eq_covDeriv, h]
  simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  abel

/-- The structure functions and the divergences of the frame are bounded by `C₀` with their first
derivatives along the frame. -/
def IsFrameBounded (C₀ : ℝ) : Prop :=
  ∀ i j k l x,
    |Manifold.structureFunction e.isFrame i j k x| ≤ C₀ ∧
      |Manifold.frameDeriv e.toFun l (Manifold.structureFunction e.isFrame i j k) x| ≤ C₀ ∧
      |Manifold.frameDivergence e.isFrame i x| ≤ C₀ ∧
      |Manifold.frameDeriv e.toFun l (Manifold.frameDivergence e.isFrame i) x| ≤ C₀

/-- The structure functions and the divergences are bounded with their first derivatives. -/
theorem exists_frame_bound [CompactSpace M] : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ IsFrameBounded e C₀ := by
  have hc := fun i j k => Manifold.contMDiff_structureFunction e.isFrame i j k
  have hdiv : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (Manifold.frameDivergence e.isFrame i) := fun i => by
    have : Manifold.frameDivergence e.isFrame i = fun x =>
        ∑ j, Manifold.structureFunction e.isFrame j i j x := rfl
    rw [this]
    exact contMDiff_finsetSum fun j _ => hc j i j
  have hb : ∀ f : M → ℝ, Continuous f → ∃ C, ∀ x, |f x| ≤ C := fun f hf =>
    (isCompact_univ.exists_bound_of_continuousOn hf.continuousOn).imp fun C hC x => hC x trivial
  choose C₁ h₁ using fun p : Fin 3 × Fin 3 × Fin 3 => hb _ (hc p.1 p.2.1 p.2.2).continuous
  choose C₂ h₂ using fun p : Fin 3 × Fin 3 × Fin 3 × Fin 3 => hb _
    (Manifold.contMDiff_frameDeriv (e.contMDiff_toFun p.1) (hc p.2.1 p.2.2.1 p.2.2.2)).continuous
  choose C₃ h₃ using fun i => hb _ (hdiv i).continuous
  choose C₄ h₄ using fun p : Fin 3 × Fin 3 => hb _
    (Manifold.contMDiff_frameDeriv (e.contMDiff_toFun p.1) (hdiv p.2)).continuous
  refine ⟨(∑ p, |C₁ p|) + (∑ p, |C₂ p|) + (∑ p, |C₃ p|) + ∑ p, |C₄ p|, by positivity,
    fun i j k l x => ?_⟩
  have s₁ := Finset.single_le_sum (f := fun p => |C₁ p|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ (i, j, k))
  have s₂ := Finset.single_le_sum (f := fun p => |C₂ p|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ (l, i, j, k))
  have s₃ := Finset.single_le_sum (f := fun p => |C₃ p|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ i)
  have s₄ := Finset.single_le_sum (f := fun p => |C₄ p|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ (l, i))
  have n₁ : 0 ≤ ∑ p, |C₁ p| := by positivity
  have n₂ : 0 ≤ ∑ p, |C₂ p| := by positivity
  have n₃ : 0 ≤ ∑ p, |C₃ p| := by positivity
  have n₄ : 0 ≤ ∑ p, |C₄ p| := by positivity
  refine ⟨(h₁ (i, j, k) x).trans ?_, (h₂ (l, i, j, k) x).trans ?_, (h₃ i x).trans ?_,
    (h₄ (l, i) x).trans ?_⟩
  all_goals linarith [le_abs_self (C₁ (i, j, k)), le_abs_self (C₂ (l, i, j, k)),
    le_abs_self (C₃ i), le_abs_self (C₄ (l, i))]

/-- **The rough Laplacian of a coclosed form.** The double rotation differs from minus the sum of
second covariant derivatives by terms of first order with bounded coefficients and the
curvature. -/
theorem norm_doubleCurl_add_le {C₀ : ℝ} (hC : IsFrameBounded e C₀) {A v : Form M}
    (hA : IsConnection A) (hv : IsConnection v) (hdiv : covAdjoint e A v = 0) (a : Fin 3) (x : M) :
    ‖starCovCurl e A (starCovCurl e A v) a x +
        ∑ b, covDeriv e A (covDeriv e A (v a) b) b x‖ ≤
      (8 * C₀ + 3 * C₀ ^ 2 + 4) * ((∑ b, ∑ k, ‖covDeriv e A (v k) b x‖) +
        (1 + ∑ k, ‖starCurvature e A k x‖) * ∑ k, ‖v k x‖) := by
  have hC₀ : 0 ≤ C₀ := (abs_nonneg _).trans (hC 0 0 0 0 x).1
  set D : Fin 3 → Fin 3 → ℍ[ℝ] := fun b k => covDeriv e A (v k) b x with hD
  set G := ∑ b, ∑ k, ‖D b k‖ with hG
  set N := ∑ k, ‖v k x‖ with hN
  set Φ := ∑ k, ‖starCurvature e A k x‖ with hΦ
  have hvs : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (v k) := fun k => (hv k).1
  have hvd : ∀ k, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (v k) x :=
    fun k => (hvs k x).mdifferentiableAt (by simp)
  have hDs : ∀ b k, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (covDeriv e A (v k) b) x :=
    fun b k => (contMDiff_covDeriv e hA (hvs k) b x).mdifferentiableAt (by simp)
  have hcd : ∀ i j k, MDifferentiableAt (𝓡 3) 𝓘(ℝ) (Manifold.structureFunction e.isFrame i j k) x :=
    fun i j k => (Manifold.contMDiff_structureFunction e.isFrame i j k x).mdifferentiableAt
      (by simp)
  -- the first curl, differentiated
  have hcurl : ∀ i b, covDeriv e A (starCovCurl e A v i) b x =
      covDeriv e A (covDeriv e A (v (i + 2)) (i + 1)) b x -
        covDeriv e A (covDeriv e A (v (i + 1)) (i + 2)) b x -
          ∑ k, (Manifold.frameDeriv e.toFun b
              (Manifold.structureFunction e.isFrame (i + 1) (i + 2) k) x • v k x +
            Manifold.structureFunction e.isFrame (i + 1) (i + 2) k x • D b k) := fun i b => by
    have hsub : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun y => covDeriv e A (v (i + 2)) (i + 1) y -
        covDeriv e A (v (i + 1)) (i + 2) y) x := (hDs _ _).sub (hDs _ _)
    have hsum : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ])
        (fun y => ∑ k, Manifold.structureFunction e.isFrame (i + 1) (i + 2) k y • v k y) x := by
      simp only [Fin.sum_univ_three]
      exact (((hcd _ _ 0).smul (hvd 0)).add ((hcd _ _ 1).smul (hvd 1))).add
        ((hcd _ _ 2).smul (hvd 2))
    rw [show starCovCurl e A v i = fun y => covDeriv e A (v (i + 2)) (i + 1) y -
        covDeriv e A (v (i + 1)) (i + 2) y -
          ∑ k, Manifold.structureFunction e.isFrame (i + 1) (i + 2) k y • v k y from
      funext fun y => starCovCurl_eq_covDeriv e A v i y,
      covDeriv_fun_sub e A hsub hsum, covDeriv_fun_sub e A (hDs _ _) (hDs _ _),
      covDeriv_sum_smul e A (fun k => hcd _ _ k) hvd]
  -- the derivative of the constraint
  have hdd : ∀ i, MDifferentiableAt (𝓡 3) 𝓘(ℝ) (Manifold.frameDivergence e.isFrame i) x :=
    fun i => by
    change MDifferentiableAt (𝓡 3) 𝓘(ℝ)
      (fun y => ∑ j, Manifold.structureFunction e.isFrame j i j y) x
    simp only [Fin.sum_univ_three]
    exact ((hcd 0 i 0).add (hcd 1 i 1)).add (hcd 2 i 2)
  have hcon : covDeriv e A (covDeriv e A (v a) a) a x +
      covDeriv e A (covDeriv e A (v (a + 1)) (a + 1)) a x +
        covDeriv e A (covDeriv e A (v (a + 2)) (a + 2)) a x =
      -∑ k, (Manifold.frameDeriv e.toFun a (Manifold.frameDivergence e.isFrame k) x • v k x +
        Manifold.frameDivergence e.isFrame k x • D a k) := by
    have hs : (fun y => ∑ k, Manifold.frameDivergence e.isFrame k y • v k y) = fun y =>
        ((0 : ℍ[ℝ]) - (covDeriv e A (v a) a y + covDeriv e A (v (a + 1)) (a + 1) y)) -
          covDeriv e A (v (a + 2)) (a + 2) y := funext fun y => by
      have h := sum_covDeriv_eq_zero e hdiv y
      rw [Finset.sum_add_distrib, sum_fin_three_shift (fun b => covDeriv e A (v b) b y) a] at h
      rw [eq_neg_of_add_eq_zero_right h]
      abel
    have h := covDeriv_sum_smul e A hdd hvd a
    have h12 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun y => covDeriv e A (v a) a y +
        covDeriv e A (v (a + 1)) (a + 1) y) x := (hDs _ _).add (hDs _ _)
    have h012 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun y => (0 : ℍ[ℝ]) -
        (covDeriv e A (v a) a y + covDeriv e A (v (a + 1)) (a + 1) y)) x :=
      mdifferentiableAt_const.sub h12
    rw [hs, covDeriv_fun_sub e A h012 (hDs _ _),
      covDeriv_fun_sub e A mdifferentiableAt_const h12] at h
    have h0 : covDeriv e A (fun _ => (0 : ℍ[ℝ])) a x = 0 := by
      simp [covDeriv, OrientedFrame.deriv, Manifold.frameDeriv_fun_const, Ring.lie_def]
    rw [h0, covDeriv_fun_add e A (hDs _ _) (hDs _ _)] at h
    rw [← h]
    abel
  -- the two commutators
  have h10 := covDeriv_covDeriv_sub e hA (hvs (a + 1)) (a + 1) a x
  have h20 := covDeriv_covDeriv_sub e hA (hvs (a + 2)) (a + 2) a x
  rw [(curvatureEntry_shift e A a x).1] at h10
  rw [(curvatureEntry_shift e A a x).2] at h20
  set T₁ := ∑ k, (Manifold.frameDeriv e.toFun (a + 1)
      (Manifold.structureFunction e.isFrame a (a + 1) k) x • v k x +
    Manifold.structureFunction e.isFrame a (a + 1) k x • D (a + 1) k)
  set T₂ := ∑ k, (Manifold.frameDeriv e.toFun (a + 2)
      (Manifold.structureFunction e.isFrame (a + 2) a k) x • v k x +
    Manifold.structureFunction e.isFrame (a + 2) a k x • D (a + 2) k)
  set T₀ := ∑ k, (Manifold.frameDeriv e.toFun a (Manifold.frameDivergence e.isFrame k) x • v k x +
    Manifold.frameDivergence e.isFrame k x • D a k)
  set Q₁ := ∑ k, Manifold.structureFunction e.isFrame (a + 1) a k x •
    covDeriv e A (v (a + 1)) k x + ⁅-starCurvature e A (a + 2) x, v (a + 1) x⁆
  set Q₂ := ∑ k, Manifold.structureFunction e.isFrame (a + 2) a k x •
    covDeriv e A (v (a + 2)) k x + ⁅starCurvature e A (a + 1) x, v (a + 2) x⁆
  set T₃ := ∑ k, Manifold.structureFunction e.isFrame (a + 1) (a + 2) k x •
    starCovCurl e A v k x
  have hid : starCovCurl e A (starCovCurl e A v) a x +
      ∑ b, covDeriv e A (covDeriv e A (v a) b) b x = Q₁ + Q₂ - T₀ - T₁ + T₂ - T₃ := by
    rw [starCovCurl_eq_covDeriv, hcurl, hcurl,
      sum_fin_three_shift (fun b => covDeriv e A (covDeriv e A (v a) b) b x) a]
    simp only [add_assoc a 2 1, add_assoc a 2 2, add_assoc a 1 1, add_assoc a 1 2,
      show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl,
      show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl, add_zero]
    linear_combination (norm := abel) h10 + h20 + hcon
  -- the sizes
  have hDle : ∀ b k, ‖D b k‖ ≤ G := fun b k => (Finset.single_le_sum (f := fun k => ‖D b k‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ k)).trans (Finset.single_le_sum
      (f := fun b => ∑ k, ‖D b k‖) (fun b _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.mem_univ b))
  have hDb : ∀ b, ∑ k, ‖D b k‖ ≤ G := fun b => Finset.single_le_sum
    (f := fun b => ∑ k, ‖D b k‖) (fun b _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (Finset.mem_univ b)
  have hDk : ∀ k, ∑ b, ‖D b k‖ ≤ G := fun k => Finset.sum_le_sum fun b _ =>
    Finset.single_le_sum (f := fun k => ‖D b k‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ k)
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hDle 0 0)
  have hN0 : 0 ≤ N := by positivity
  have hΦ0 : 0 ≤ Φ := by positivity
  have hvle : ∀ k, ‖v k x‖ ≤ N := fun k => Finset.single_le_sum (f := fun k => ‖v k x‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ k)
  have hFle : ∀ k, ‖starCurvature e A k x‖ ≤ Φ := fun k => Finset.single_le_sum
    (f := fun k => ‖starCurvature e A k x‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ k)
  have hT : ∀ (c c' : Fin 3 → ℝ) (b : Fin 3), (∀ k, |c k| ≤ C₀) → (∀ k, |c' k| ≤ C₀) →
      ‖∑ k, (c k • v k x + c' k • D b k)‖ ≤ C₀ * (N + G) := fun c c' b hc hc' => by
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => (norm_add_le _ _).trans
      (add_le_add ((norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right (hc k) (norm_nonneg _)))
        ((norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right (hc' k) (norm_nonneg _)))))).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_add]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hDb b) hC₀)
  have hQ : ∀ (c : Fin 3 → ℝ) (F : ℍ[ℝ]) (i : Fin 3), (∀ k, |c k| ≤ C₀) → ‖F‖ ≤ Φ →
      ‖∑ k, c k • covDeriv e A (v i) k x + ⁅F, v i x⁆‖ ≤ C₀ * G + 2 * (Φ * N) :=
    fun c F i hc hF => by
    refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_lie_le _ _).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul hF (hvle i) (norm_nonneg _) hΦ0) zero_le_two)))
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => (norm_smul_le _ _).trans
      (mul_le_mul_of_nonneg_right (hc k) (norm_nonneg (D k i))))).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hDk i) hC₀
  have hw : ∀ k, ‖starCovCurl e A v k x‖ ≤ 2 * G + C₀ * N := fun k => by
    rw [starCovCurl_eq_covDeriv, two_mul]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add (hDle _ _) (hDle _ _))) ((norm_sum_le _ _).trans
        ((Finset.sum_le_sum fun l _ => (norm_smul_le _ _).trans
          (mul_le_mul_of_nonneg_right ((hC _ _ l 0 x).1) (norm_nonneg _))).trans_eq ?_)))
    rw [← Finset.mul_sum]
  have hT₃ : ‖T₃‖ ≤ 3 * (C₀ * (2 * G + C₀ * N)) := by
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => (norm_smul_le _ _).trans
      (mul_le_mul ((hC _ _ k 0 x).1) (hw k) (norm_nonneg _) hC₀))).trans_eq ?_
    simp
  have hq₁ : ‖Q₁‖ ≤ C₀ * G + 2 * (Φ * N) :=
    hQ _ _ _ (fun k => (hC _ _ k 0 x).1) (by rw [norm_neg]; exact hFle _)
  have hq₂ : ‖Q₂‖ ≤ C₀ * G + 2 * (Φ * N) := hQ _ _ _ (fun k => (hC _ _ k 0 x).1) (hFle _)
  have ht₀ : ‖T₀‖ ≤ C₀ * (N + G) :=
    hT _ _ _ (fun k => (hC k 0 0 a x).2.2.2) (fun k => (hC k 0 0 a x).2.2.1)
  have ht₁ : ‖T₁‖ ≤ C₀ * (N + G) :=
    hT _ _ _ (fun k => (hC _ _ k _ x).2.1) (fun k => (hC _ _ k 0 x).1)
  have ht₂ : ‖T₂‖ ≤ C₀ * (N + G) :=
    hT _ _ _ (fun k => (hC _ _ k _ x).2.1) (fun k => (hC _ _ k 0 x).1)
  rw [hid]
  have := norm_sub_le (Q₁ + Q₂ - T₀ - T₁ + T₂) T₃
  have := norm_add_le (Q₁ + Q₂ - T₀ - T₁) T₂
  have := norm_sub_le (Q₁ + Q₂ - T₀) T₁
  have := norm_sub_le (Q₁ + Q₂) T₀
  have := norm_add_le Q₁ Q₂
  nlinarith [mul_nonneg hC₀ hG0, mul_nonneg (sq_nonneg C₀) hG0, mul_nonneg hC₀ hN0,
    mul_nonneg (sq_nonneg C₀) hN0, mul_nonneg hΦ0 hN0, mul_nonneg hC₀ (mul_nonneg hΦ0 hN0),
    mul_nonneg (sq_nonneg C₀) (mul_nonneg hΦ0 hN0)]

/-- The Laplacian of the squared norm of a form. -/
theorem frameLaplacian_velocityDensity {A v : Form M} (hA : IsConnection A)
    (hv : IsConnection v) (x : M) :
    frameLaplacian e (velocityDensity v) x / 2 =
      ∑ a, ∑ b, (‖covDeriv e A (v a) b x‖ ^ 2 +
        ⟪v a x, covDeriv e A (covDeriv e A (v a) b) b x⟫ +
        Manifold.frameDivergence e.isFrame b x * ⟪v a x, covDeriv e A (v a) b x⟫) := by
  have hvs : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (v k) := fun k => (hv k).1
  set g : Fin 3 → M → ℝ := fun a y => ⟪v a y, v a y⟫ with hg
  have hgs : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (g a) := fun a =>
    Manifold.contMDiff_bilin (innerSL ℝ : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℝ) (hvs a) (hvs a)
  have hadd : ∀ {p q : M → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ p → ContMDiff (𝓡 3) 𝓘(ℝ) ∞ q →
      frameLaplacian e (fun y => p y + q y) x =
        frameLaplacian e p x + frameLaplacian e q x := fun {p q} hp hq => by
    have h1 : ∀ b, Manifold.frameDeriv e.toFun b (fun y => p y + q y) = fun y =>
        Manifold.frameDeriv e.toFun b p y + Manifold.frameDeriv e.toFun b q y :=
      fun b => funext fun y => Manifold.frameDeriv_fun_add e.toFun b
        ((hp y).mdifferentiableAt (by simp)) ((hq y).mdifferentiableAt (by simp))
    simp only [frameLaplacian, h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Manifold.frameDeriv_fun_add e.toFun b
      ((Manifold.contMDiff_frameDeriv (e.contMDiff_toFun b) hp x).mdifferentiableAt (by simp))
      ((Manifold.contMDiff_frameDeriv (e.contMDiff_toFun b) hq x).mdifferentiableAt (by simp))]
    ring
  have h0 : velocityDensity v = fun y => g 0 y + g 1 y + g 2 y := funext fun y => by
    simp only [velocityDensity, Fin.sum_univ_three, hg, real_inner_self_eq_norm_sq]
  have h01 : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => g 0 y + g 1 y := (hgs 0).add (hgs 1)
  rw [h0, hadd h01 (hgs 2), hadd (hgs 0) (hgs 1), Fin.sum_univ_three,
    ← frameLaplacian_inner_self e hA (hvs 0), ← frameLaplacian_inner_self e hA (hvs 1),
    ← frameLaplacian_inner_self e hA (hvs 2)]
  ring

/-- The rotation against a form is a divergence up to terms without derivatives of the latter. -/
theorem inner_starCovCurl_sub_frameDiv {A v w : Form M} (hA : IsConnection A)
    (hv : IsConnection v) (hw : IsConnection w) (x : M) :
    ∑ a, ⟪v a x, starCovCurl e A w a x⟫ - frameDiv e (fluxSpace v w) x =
      -∑ b, (⟪covDeriv e A (v (b + 2)) b x, w (b + 1) x⟫ -
          ⟪covDeriv e A (v (b + 1)) b x, w (b + 2) x⟫ +
        Manifold.frameDivergence e.isFrame b x *
          (⟪v (b + 2) x, w (b + 1) x⟫ - ⟪v (b + 1) x, w (b + 2) x⟫) +
        ∑ k, Manifold.structureFunction e.isFrame (b + 1) (b + 2) k x * ⟪v b x, w k x⟫) := by
  have hvs : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (v k) := fun k => (hv k).1
  have hvd : ∀ k, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (v k) x :=
    fun k => (hvs k x).mdifferentiableAt (by simp)
  have hwd : ∀ k, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (w k) x :=
    fun k => ((hw k).1 x).mdifferentiableAt (by simp)
  have hq : ∀ b, Manifold.frameDeriv e.toFun b (fluxSpace v w b) x =
      ⟪covDeriv e A (v (b + 2)) b x, w (b + 1) x⟫ + ⟪v (b + 2) x, covDeriv e A (w (b + 1)) b x⟫ -
        (⟪covDeriv e A (v (b + 1)) b x, w (b + 2) x⟫ +
          ⟪v (b + 1) x, covDeriv e A (w (b + 2)) b x⟫) := fun b => by
    have hi : ∀ i j, MDifferentiableAt (𝓡 3) 𝓘(ℝ) (fun y => ⟪v i y, w j y⟫) x := fun i j =>
      ((Manifold.contMDiff_bilin (innerSL ℝ : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℝ) (hvs i) (hw j).1)
        x).mdifferentiableAt (by simp)
    have hn : MDifferentiableAt (𝓡 3) 𝓘(ℝ) (fun y => -⟪v (b + 1) y, w (b + 2) y⟫) x :=
      (hi _ _).neg
    have hneg : Manifold.frameDeriv e.toFun b (fun y => -⟪v (b + 1) y, w (b + 2) y⟫) x =
        -Manifold.frameDeriv e.toFun b (fun y => ⟪v (b + 1) y, w (b + 2) y⟫) x :=
      Manifold.frameDeriv_clm_apply e.toFun b (-ContinuousLinearMap.id ℝ ℝ) (hi _ _)
    have h0 : fluxSpace v w b = fun y =>
        ⟪v (b + 2) y, w (b + 1) y⟫ + -⟪v (b + 1) y, w (b + 2) y⟫ :=
      funext fun y => by simp [fluxSpace, sub_eq_add_neg]
    rw [h0, Manifold.frameDeriv_fun_add e.toFun b (hi _ _) hn, hneg,
      frameDeriv_inner e b ((hA b).2 x) (hvd _) (hwd _),
      frameDeriv_inner e b ((hA b).2 x) (hvd _) (hwd _)]
    ring
  simp only [frameDiv, hq, fluxSpace, starCovCurl_eq_covDeriv, inner_sub_right, inner_add_right,
    real_inner_smul_right, Fin.sum_univ_three, show (0 : Fin 3) + 1 = 1 from rfl,
    show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
    show (2 : Fin 3) + 2 = 1 from rfl]
  ring

/-- **The inequality on one slice.** -/
theorem exists_slice_le {δ : ℝ} (hδ : 0 < δ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (e : OrientedFrame o) (A v w : Form M), IsFrameBounded e C₀ → IsConnection A →
      IsConnection v → IsConnection w →
      covAdjoint e A v = 0 → ∀ x,
        (1 - δ) * (∑ a, ∑ b, ‖covDeriv e A (v a) b x‖ ^ 2) + frameDiv e (fluxSpace v w) x -
            C * ((1 + ∑ k, ‖starCurvature e A k x‖) * velocityDensity v x +
              velocityDensity w x) ≤
          frameLaplacian e (velocityDensity v) x / 2 +
            ∑ a, ⟪v a x, starCovCurl e A (starCovCurl e A v) a x + starCovCurl e A w a x⟫ := by
  obtain ⟨C₁, hC₁, hC₁e⟩ : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ C₁ = 8 * C₀ + 3 * C₀ ^ 2 + 4 :=
    ⟨_, by positivity, rfl⟩
  refine ⟨3 * C₁ + 27 / (2 * δ) * (C₁ + 3 * C₀) ^ 2 + 486 / δ + 27 * C₀, by positivity,
    fun e A v w hC hA hv hw hdiv x => ?_⟩
  have hvs : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (v k) := fun k => (hv k).1
  have hvd : ∀ k, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (v k) x :=
    fun k => (hvs k x).mdifferentiableAt (by simp)
  have hwd : ∀ k, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (w k) x :=
    fun k => ((hw k).1 x).mdifferentiableAt (by simp)
  have hlap := frameLaplacian_velocityDensity e hA hv x
  have hflux := inner_starCovCurl_sub_frameDiv e hA hv hw x
  set D : Fin 3 → Fin 3 → ℍ[ℝ] := fun b k => covDeriv e A (v k) b x
  set G := ∑ b, ∑ k, ‖D b k‖ with hG
  set Q := ∑ b, ∑ k, ‖D b k‖ ^ 2 with hQ
  set N := ∑ k, ‖v k x‖ with hN
  set W := ∑ k, ‖w k x‖ with hW
  set Φ := ∑ k, ‖starCurvature e A k x‖
  have hG2 : G ^ 2 ≤ 9 * Q := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 3 × Fin 3)))
      (f := fun p => ‖D p.1 p.2‖)
    simpa [G, Q, Fintype.sum_prod_type] using this
  have hN2 : N ^ 2 ≤ 3 * velocityDensity v x := by
    simpa [N, velocityDensity] using
      sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 3))) (f := fun k => ‖v k x‖)
  have hW2 : W ^ 2 ≤ 3 * velocityDensity w x := by
    simpa [W, velocityDensity] using
      sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 3))) (f := fun k => ‖w k x‖)
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hΦ0 : 0 ≤ Φ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hDle : ∀ b k, ‖D b k‖ ≤ G := fun b k => (Finset.single_le_sum (f := fun k => ‖D b k‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ k)).trans (Finset.single_le_sum
      (f := fun b => ∑ k, ‖D b k‖) (fun b _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.mem_univ b))
  have hvle : ∀ k, ‖v k x‖ ≤ N := fun k => Finset.single_le_sum (f := fun k => ‖v k x‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ k)
  have hwle : ∀ k, ‖w k x‖ ≤ W := fun k => Finset.single_le_sum (f := fun k => ‖w k x‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ k)
  have hin : ∀ {p q : ℍ[ℝ]} {P R : ℝ}, ‖p‖ ≤ P → ‖q‖ ≤ R → |⟪p, q⟫| ≤ P * R := fun hp hq =>
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul hp hq (norm_nonneg _) ((norm_nonneg _).trans hp))
  have hQe : ∑ a, ∑ b, ‖covDeriv e A (v a) b x‖ ^ 2 = Q := Finset.sum_comm
  rw [hQe]
  have h₁ : Q - N * (C₁ * (G + (1 + Φ) * N)) - 3 * C₀ * (N * G) ≤
      frameLaplacian e (velocityDensity v) x / 2 +
        ∑ a, ⟪v a x, starCovCurl e A (starCovCurl e A v) a x⟫ := by
    have hRe : |∑ a, ⟪v a x, starCovCurl e A (starCovCurl e A v) a x +
        ∑ b, covDeriv e A (covDeriv e A (v a) b) b x⟫| ≤ N * (C₁ * (G + (1 + Φ) * N)) := by
      refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
          (hC₁e ▸ norm_doubleCurl_add_le e hC hA hv hdiv a x) (norm_nonneg _)))).trans_eq ?_
      rw [← Finset.sum_mul]
    have hZ : |∑ a, ∑ b, Manifold.frameDivergence e.isFrame b x * ⟪v a x, D b a⟫| ≤
        3 * C₀ * (N * G) := by
      refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (g := fun _ =>
          C₀ * (‖v a x‖ * G)) fun b _ => ?_))).trans_eq ?_
      · rw [abs_mul]
        exact mul_le_mul (hC b 0 0 0 x).2.2.1 (hin le_rfl (hDle b a)) (abs_nonneg _) hC₀
      · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, N,
          Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
    simp only [inner_add_right, inner_sum, Finset.sum_add_distrib] at hRe
    simp only [Finset.sum_add_distrib, hQe] at hlap
    rw [hlap]
    linarith [(abs_le.1 hRe).1, (abs_le.1 hZ).1]
  have h₂ : frameDiv e (fluxSpace v w) x - (6 * (G * W) + 15 * C₀ * (N * W)) ≤
      ∑ a, ⟪v a x, starCovCurl e A w a x⟫ := by
    have : |∑ b, (⟪D b (b + 2), w (b + 1) x⟫ - ⟪D b (b + 1), w (b + 2) x⟫ +
        Manifold.frameDivergence e.isFrame b x *
          (⟪v (b + 2) x, w (b + 1) x⟫ - ⟪v (b + 1) x, w (b + 2) x⟫) +
        ∑ k, Manifold.structureFunction e.isFrame (b + 1) (b + 2) k x * ⟪v b x, w k x⟫)| ≤
        6 * (G * W) + 15 * C₀ * (N * W) := by
      refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (g := fun _ =>
        2 * (G * W) + 5 * C₀ * (N * W)) fun b _ => ?_)).trans_eq (by simp; ring)
      have hk : |∑ k, Manifold.structureFunction e.isFrame (b + 1) (b + 2) k x *
          ⟪v b x, w k x⟫| ≤ 3 * C₀ * (N * W) := by
        refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (g := fun _ =>
          C₀ * (N * W)) fun k _ => ?_)).trans_eq (by simp; ring)
        rw [abs_mul]
        exact mul_le_mul (hC _ _ _ 0 x).1 (hin (hvle b) (hwle k)) (abs_nonneg _) hC₀
      have hd : |Manifold.frameDivergence e.isFrame b x *
          (⟪v (b + 2) x, w (b + 1) x⟫ - ⟪v (b + 1) x, w (b + 2) x⟫)| ≤ 2 * C₀ * (N * W) := by
        rw [abs_mul, mul_comm (2 : ℝ) C₀, mul_assoc]
        refine mul_le_mul (hC b 0 0 0 x).2.2.1 ((abs_sub _ _).trans ?_) (abs_nonneg _) hC₀
        linarith [hin (hvle (b + 2)) (hwle (b + 1)), hin (hvle (b + 1)) (hwle (b + 2))]
      refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
        (add_le_add ((abs_sub _ _).trans (add_le_add (hin (hDle b (b + 2)) (hwle (b + 1)))
          (hin (hDle b (b + 1)) (hwle (b + 2))))) hd)) hk).trans_eq ?_)
      ring
    linarith [(abs_le.1 this).2]
  simp only [inner_add_right, Finset.sum_add_distrib]
  have hG2' := mul_le_mul_of_nonneg_left hG2 (sq_nonneg δ)
  have a₁ : (C₁ + 3 * C₀) * (N * G) ≤
      δ * Q / 2 + 9 / (2 * δ) * (C₁ + 3 * C₀) ^ 2 * N ^ 2 := by
    rw [← mul_le_mul_iff_of_pos_left hδ]
    field_simp
    nlinarith [sq_nonneg (δ * G - 9 * (C₁ + 3 * C₀) * N)]
  have a₂ : 6 * (G * W) ≤ δ * Q / 2 + 162 / δ * W ^ 2 := by
    rw [← mul_le_mul_iff_of_pos_left hδ]
    field_simp
    nlinarith [sq_nonneg (δ * G - 54 * W)]
  have a₃ : C₀ * (N * W) ≤ C₀ * (N ^ 2 + W ^ 2) / 2 := by
    nlinarith [mul_nonneg hC₀ (sq_nonneg (N - W))]
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hu0 : 0 ≤ velocityDensity v x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hw0 : 0 ≤ velocityDensity w x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set u := velocityDensity v x
  set z := velocityDensity w x
  have hc : 0 ≤ 9 / (2 * δ) * (C₁ + 3 * C₀) ^ 2 := by positivity
  have hd : 0 ≤ 162 / δ := by positivity
  rw [show 27 / (2 * δ) * (C₁ + 3 * C₀) ^ 2 = 3 * (9 / (2 * δ) * (C₁ + 3 * C₀) ^ 2) by ring,
    show (486 : ℝ) / δ = 3 * (162 / δ) by ring]
  set c := 9 / (2 * δ) * (C₁ + 3 * C₀) ^ 2
  set d := 162 / δ
  linarith [mul_le_mul_of_nonneg_left hN2 (mul_nonneg hC₁ (add_nonneg zero_le_one hΦ0)),
    mul_le_mul_of_nonneg_left hN2 hc, mul_le_mul_of_nonneg_left hW2 hd,
    mul_le_mul_of_nonneg_left hN2 hC₀, mul_le_mul_of_nonneg_left hW2 hC₀,
    mul_nonneg hΦ0 hu0, mul_nonneg (mul_nonneg hC₀ hΦ0) hu0, mul_nonneg hC₀ hu0,
    mul_nonneg (mul_nonneg hc hΦ0) hu0, mul_nonneg (mul_nonneg hd hΦ0) hu0, mul_nonneg hd hu0,
    mul_nonneg hC₁ hw0, mul_nonneg hc hw0, mul_nonneg hC₀ hw0]

/-- The derivative in time of the rotation of a moving form by a moving connection. -/
theorem hasDerivAt_starCovCurl {A B : ℝ → Form M} (hA : IsSmoothPath A) (hB : IsSmoothPath B)
    (t : ℝ) (a : Fin 3) (x : M) :
    HasDerivAt (fun s => starCovCurl e (A s) (B s) a x)
      (starCovCurl e (A t) (formVelocity B t) a x +
        (⁅formVelocity A t (a + 1) x, B t (a + 2) x⁆ -
          ⁅formVelocity A t (a + 2) x, B t (a + 1) x⁆)) t := by
  have hd : ∀ i j, HasDerivAt (fun s => e.deriv i (B s j) x)
      (e.deriv i (formVelocity B t j) x) t := fun i j => hasDerivAt_deriv_family e (hB j) i t x
  have hv : ∀ j, HasDerivAt (fun s => B s j x) (formVelocity B t j x) t :=
    fun j => hasDerivAt_formVelocity hB t j x
  have ha : ∀ j, HasDerivAt (fun s => A s j x) (formVelocity A t j x) t :=
    fun j => hasDerivAt_formVelocity hA t j x
  have h := ((((hd (a + 1) (a + 2)).sub (hd (a + 2) (a + 1))).sub
    (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) fun k _ =>
      (hv k).const_smul (Manifold.structureFunction e.isFrame (a + 1) (a + 2) k x))).add
      (((ha (a + 1)).fun_mul (hv (a + 2))).sub ((hv (a + 2)).fun_mul (ha (a + 1))))).sub
      (((ha (a + 2)).fun_mul (hv (a + 1))).sub ((hv (a + 1)).fun_mul (ha (a + 2))))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
  · simp only [starCovCurl, Ring.lie_def]
    abel
  · simp [starCovCurl, Ring.lie_def]

/-- A sum of inner products against weighted squares. -/
theorem abs_sum_inner_le_weighted {η : ℝ} (hη : 0 < η) (p q : Fin 3 → ℍ[ℝ]) :
    |∑ a, ⟪p a, q a⟫| ≤ η * ∑ a, ‖p a‖ ^ 2 + (4 * η)⁻¹ * ∑ a, ‖q a‖ ^ 2 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
    (abs_real_inner_le_norm _ _).trans ?_)
  rw [← mul_le_mul_iff_of_pos_left hη]
  field_simp
  nlinarith [sq_nonneg (2 * η * ‖p a‖ - ‖q a‖)]

/-- The arithmetic of the second order inequality: `X` is the second derivative against the form,
`S` the squared derivative in time and `L` half the Laplacian. -/
theorem secondOrder_arith {δ C C₀ Φ N G Q u z S X Y M Kp Ku L V D : ℝ} (hδ : 0 < δ)
    (hC₀ : 0 ≤ C₀) (hΦ : 0 ≤ Φ) (hN : 0 ≤ N) (hu : 0 ≤ u) (hz : 0 ≤ z) (hN2 : N ^ 2 ≤ 3 * u)
    (hG2 : G ^ 2 ≤ 9 * Q) (hX : Y - N * (C₀ * (G + (1 + Φ + N) * N)) ≤ X)
    (hM : M ≤ δ / 2 * S + (4 * (δ / 2))⁻¹ * z) (hKp : Kp ≤ C₀ * (u + z))
    (hKu : -(δ / 2 * S + (4 * (δ / 2))⁻¹ * (C₀ ^ 2 * u)) ≤ Ku)
    (hsl : (1 - δ / 2) * Q + D - C * ((1 + Φ) * u + z) ≤ L + Y - V) (hC : 0 ≤ C) :
    (1 - δ) * (S + Q) + (V + M + Kp) + D -
        (C + 27 * C₀ ^ 2 / (2 * δ) + 4 * C₀ + C₀ ^ 2 / (2 * δ) + 1 / (2 * δ)) *
          ((1 + Φ + N) * u + z) ≤
      X + S + Ku + L := by
  have hG : C₀ * (N * G) ≤ δ / 2 * Q + 9 / (2 * δ) * C₀ ^ 2 * N ^ 2 := by
    rw [← mul_le_mul_iff_of_pos_left hδ]
    field_simp
    nlinarith [sq_nonneg (δ * G - 9 * C₀ * N), mul_le_mul_of_nonneg_left hG2 (sq_nonneg δ)]
  set c₁ := 9 / (2 * δ) * C₀ ^ 2 with hc₁
  rw [show 27 * C₀ ^ 2 / (2 * δ) = 3 * c₁ by rw [hc₁]; ring,
    show C₀ ^ 2 / (2 * δ) = (4 * (δ / 2))⁻¹ * C₀ ^ 2 by ring,
    show 1 / (2 * δ) = (4 * (δ / 2))⁻¹ by ring]
  set c₃ := (4 * (δ / 2))⁻¹
  have h₁ : 0 ≤ c₁ := by positivity
  have h₃ : 0 ≤ c₃ := by positivity
  set E := (1 + Φ + N) * u + z
  have hΦu := mul_nonneg hΦ hu
  have hNu := mul_nonneg hN hu
  have hE1 : u ≤ E := by simp only [E, add_mul, one_mul]; linarith
  have hE2 : z ≤ E := by simp only [E, add_mul, one_mul]; linarith
  have hE3 : (1 + Φ + N) * N ^ 2 ≤ 3 * E := by
    have := mul_le_mul_of_nonneg_left hN2 (show 0 ≤ 1 + Φ + N by linarith)
    simp only [E]
    linarith
  have hE4 : u + z ≤ E := by simp only [E, add_mul, one_mul]; linarith
  have hE5 : (1 + Φ) * u + z ≤ E := by simp only [E, add_mul, one_mul]; linarith
  linarith [mul_le_mul_of_nonneg_left hN2 h₁, mul_le_mul_of_nonneg_left hE1 h₁,
    mul_le_mul_of_nonneg_left hE1 (mul_nonneg h₃ (sq_nonneg C₀)),
    mul_le_mul_of_nonneg_left hE2 h₃, mul_le_mul_of_nonneg_left hE3 hC₀,
    mul_le_mul_of_nonneg_left hE4 hC₀, mul_le_mul_of_nonneg_left hE5 hC]

/-- **The second order inequality at one time.** If the second derivative of a moving form `v`,
coclosed at the time, is the double rotation plus the rotation of `w` plus the derivative of `w`
up to terms with at most first derivatives of `v`, the squared norm of `v` satisfies the Bochner
inequality at the time.  The number `κ` is the logarithmic derivative of the volume. -/
theorem exists_secondOrder_bochner_le {δ : ℝ} (hδ : 0 < δ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (f : OrientedFrame o) (κ : ℝ) (A : Form M) (v w : ℝ → Form M) (t : ℝ) (x : M),
      IsFrameBounded f C₀ → |κ| ≤ C₀ → IsConnection A → IsSmoothPath v → IsSmoothPath w →
      IsConnection (v t) → IsConnection (w t) → covAdjoint f A (v t) = 0 →
      (∀ a, ‖formVelocity (formVelocity v) t a x - (starCovCurl f A (starCovCurl f A (v t)) a x +
          starCovCurl f A (w t) a x + formVelocity w t a x)‖ ≤
        C₀ * ((∑ b, ∑ k, ‖covDeriv f A (v t k) b x‖) +
          (1 + (∑ k, ‖starCurvature f A k x‖) + ∑ k, ‖v t k x‖) * ∑ k, ‖v t k x‖)) →
        (1 - δ) * gradientDensity f A (v t) (formVelocity v t) x +
          (deriv (fun s => fluxTime (v s) (w s) x) t + κ * fluxTime (v t) (w t) x) +
            frameDiv f (fluxSpace (v t) (w t)) x -
              C * ((1 + (∑ k, ‖starCurvature f A k x‖) + ∑ k, ‖v t k x‖) *
                velocityDensity (v t) x + velocityDensity (w t) x) ≤
          (deriv (deriv fun s => velocityDensity (v s) x) t +
            κ * deriv (fun s => velocityDensity (v s) x) t +
            frameLaplacian f (velocityDensity (v t)) x) / 2 := by
  obtain ⟨C, hC0, hC⟩ := exists_slice_le (o := o) (half_pos hδ) hC₀
  refine ⟨C + 27 * C₀ ^ 2 / (2 * δ) + 4 * C₀ + C₀ ^ 2 / (2 * δ) + 1 / (2 * δ),
    by positivity, fun f κ A v w t x hf hκ hA hv hw hvc hwc hdiv hrest => ?_⟩
  have hV : IsSmoothPath (formVelocity v) := isSmoothPath_formVelocity hv
  -- the first two derivatives of the density
  have hd1 : ∀ s, HasDerivAt (fun r => velocityDensity (v r) x)
      (∑ a, 2 * ⟪v s a x, formVelocity v s a x⟫) s := fun s =>
    HasDerivAt.fun_sum fun a _ => (hasDerivAt_formVelocity hv s a x).norm_sq
  have hd2 : HasDerivAt (fun s => ∑ a, 2 * ⟪v s a x, formVelocity v s a x⟫)
      (∑ a, 2 * (⟪v t a x, formVelocity (formVelocity v) t a x⟫ +
        ⟪formVelocity v t a x, formVelocity v t a x⟫)) t :=
    HasDerivAt.fun_sum fun a _ => (((hasDerivAt_formVelocity hv t a x).inner ℝ
      (hasDerivAt_formVelocity hV t a x))).const_mul 2
  have hu : deriv (deriv fun s => velocityDensity (v s) x) t =
      ∑ a, 2 * (⟪v t a x, formVelocity (formVelocity v) t a x⟫ +
        ⟪formVelocity v t a x, formVelocity v t a x⟫) := by
    rw [funext fun s => (hd1 s).deriv]
    exact hd2.deriv
  have hp : deriv (fun s => fluxTime (v s) (w s) x) t =
      ∑ a, (⟪v t a x, formVelocity w t a x⟫ + ⟪formVelocity v t a x, w t a x⟫) :=
    (HasDerivAt.fun_sum fun a _ => (hasDerivAt_formVelocity hv t a x).inner ℝ
      (hasDerivAt_formVelocity hw t a x)).deriv
  have hu' : deriv (fun s => velocityDensity (v s) x) t =
      2 * ∑ a, ⟪v t a x, formVelocity v t a x⟫ := by
    rw [(hd1 t).deriv, Finset.mul_sum]
  have hsl := hC f A (v t) (w t) hf hA hvc hwc hdiv x
  -- the lower terms
  set Φ := ∑ k, ‖starCurvature f A k x‖
  set N := ∑ k, ‖v t k x‖
  set G := ∑ b, ∑ k, ‖covDeriv f A (v t k) b x‖
  set Q := ∑ a, ∑ b, ‖covDeriv f A (v t a) b x‖ ^ 2
  set u := velocityDensity (v t) x
  set z := velocityDensity (w t) x
  have hN : 0 ≤ N := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hΦ : 0 ≤ Φ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hu0 : 0 ≤ u := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hz0 : 0 ≤ z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hN2 : N ^ 2 ≤ 3 * u := by
    simpa [N, u, velocityDensity] using
      sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 3))) (f := fun k => ‖v t k x‖)
  have hG2 : G ^ 2 ≤ 9 * Q := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 3 × Fin 3)))
      (f := fun p => ‖covDeriv f A (v t p.2) p.1 x‖)
    rw [show Q = ∑ b, ∑ a, ‖covDeriv f A (v t a) b x‖ ^ 2 from Finset.sum_comm]
    simpa [G, Fintype.sum_prod_type] using this
  set c := fun a => starCovCurl f A (starCovCurl f A (v t)) a x + starCovCurl f A (w t) a x +
    formVelocity w t a x
  have hrem : |∑ a, ⟪v t a x, formVelocity (formVelocity v) t a x - c a⟫| ≤
      N * (C₀ * (G + (1 + Φ + N) * N)) := by
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hrest a)
        (norm_nonneg _)))).trans_eq ?_
    rw [← Finset.sum_mul]
  have hκ2 : κ ^ 2 ≤ C₀ ^ 2 := sq_le_sq.2 (hκ.trans (le_abs_self C₀))
  have hKu : |∑ a, ⟪formVelocity v t a x, κ • v t a x⟫| ≤
      δ / 2 * velocityDensity (formVelocity v t) x + (4 * (δ / 2))⁻¹ * (C₀ ^ 2 * u) := by
    refine (abs_sum_inner_le_weighted (half_pos hδ) _ _).trans (add_le_add le_rfl ?_)
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hκ2 hu0) (by positivity)
  have hKp : κ * fluxTime (v t) (w t) x ≤ C₀ * (u + z) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul hκ ((abs_sum_inner_le_weighted one_pos _ _).trans ?_) (abs_nonneg _) hC₀
    simp only [u, z, velocityDensity, one_mul]
    linarith [show 0 ≤ ∑ a, ‖w t a x‖ ^ 2 from hz0]
  have hM := abs_sum_inner_le_weighted (half_pos hδ) (fun a => formVelocity v t a x)
    fun a => w t a x
  simp only [c, inner_sub_right, inner_add_right, Finset.sum_add_distrib,
    Finset.sum_sub_distrib] at hrem
  simp only [inner_add_right, Finset.sum_add_distrib] at hsl
  simp only [real_inner_smul_right, ← Finset.mul_sum,
    real_inner_comm (v t _ x) (formVelocity v t _ x)] at hKu
  have hsq : ∑ a, ⟪formVelocity v t a x, formVelocity v t a x⟫ =
      velocityDensity (formVelocity v t) x :=
    Finset.sum_congr rfl fun a _ => real_inner_self_eq_norm_sq _
  rw [hu, hp, hu', gradientDensity]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, hsq]
  refine (secondOrder_arith (Y := ∑ a, ⟪v t a x, starCovCurl f A (starCovCurl f A (v t)) a x⟫ +
      ∑ a, ⟪v t a x, starCovCurl f A (w t) a x⟫ + ∑ a, ⟪v t a x, formVelocity w t a x⟫)
    (X := ∑ a, ⟪v t a x, formVelocity (formVelocity v) t a x⟫)
    (M := ∑ a, ⟪formVelocity v t a x, w t a x⟫) (V := ∑ a, ⟪v t a x, formVelocity w t a x⟫)
    (Ku := κ * ∑ a, ⟪v t a x, formVelocity v t a x⟫)
    (L := frameLaplacian f (velocityDensity (v t)) x / 2)
    (S := velocityDensity (formVelocity v t) x)
    hδ hC₀ hΦ hN hu0 hz0 hN2 hG2 (by linarith [(abs_le.1 hrem).1]) ((le_abs_self _).trans hM) hKp
    (abs_le.1 hKu).1 (by linarith [hsl]) hC0).trans_eq ?_
  ring

/-- **The Bochner inequality.** Along a path of connections whose velocity `v` is coclosed and
solves `∂v = * d_A v + w`, the squared norm of `v` is subharmonic on the cylinder up to a
divergence and terms without derivatives. -/
theorem exists_bochner_le [CompactSpace M] {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (A w : ℝ → Form M), IsSmoothPath A → (∀ t, IsConnection (A t)) → IsSmoothPath w →
      (∀ t, IsConnection (w t)) →
      (∀ t, formVelocity (formVelocity A) t = starCovCurl e (A t) (formVelocity A t) + w t) →
      ∀ t, covAdjoint e (A t) (formVelocity A t) = 0 → ∀ x,
        (1 - δ) * gradientDensity e (A t) (formVelocity A t) (formVelocity (formVelocity A) t) x +
          deriv (fun s => fluxTime (formVelocity A s) (w s) x) t +
            frameDiv e (fluxSpace (formVelocity A t) (w t)) x -
              C * ((1 + (∑ k, ‖starCurvature e (A t) k x‖) + ∑ k, ‖formVelocity A t k x‖) *
                velocityDensity (formVelocity A t) x + velocityDensity (w t) x) ≤
          (deriv (deriv fun s => velocityDensity (formVelocity A s) x) t +
            frameLaplacian e (velocityDensity (formVelocity A t)) x) / 2 := by
  obtain ⟨C₀, hC₀, hF⟩ := exists_frame_bound e
  obtain ⟨C, hC0, hC⟩ := exists_secondOrder_bochner_le (o := o) hδ
    (C₀ := C₀ + 4) (by linarith)
  refine ⟨C, hC0, fun A w hA hA' hw hw' heq t hdiv x => ?_⟩
  set v := formVelocity A with hvdef
  have hv : IsSmoothPath v := isSmoothPath_formVelocity hA
  have hV : IsSmoothPath (formVelocity v) := isSmoothPath_formVelocity hv
  set N := ∑ k, ‖v t k x‖
  have hN : 0 ≤ N := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hvle : ∀ k, ‖v t k x‖ ≤ N := fun k => Finset.single_le_sum (f := fun k => ‖v t k x‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ k)
  have hb : ∀ i j, ‖⁅v t i x, v t j x⁆‖ ≤ 2 * (N * N) := fun i j => (norm_lie_le _ _).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul (hvle i) (hvle j) (norm_nonneg _) hN) zero_le_two)
  -- the equation differentiated once more
  have hvv : ∀ a, formVelocity (formVelocity v) t a x =
      starCovCurl e (A t) (starCovCurl e (A t) (v t)) a x + starCovCurl e (A t) (w t) a x +
        formVelocity w t a x +
          (⁅v t (a + 1) x, v t (a + 2) x⁆ - ⁅v t (a + 2) x, v t (a + 1) x⁆) := fun a => by
    have h := ((hasDerivAt_starCovCurl e hA hv t a x).fun_add
      (hasDerivAt_formVelocity hw t a x))
    have h' : deriv (fun s => formVelocity v s a x) t =
        starCovCurl e (A t) (formVelocity v t) a x +
          (⁅v t (a + 1) x, v t (a + 2) x⁆ - ⁅v t (a + 2) x, v t (a + 1) x⁆) +
            formVelocity w t a x := by
      rw [show (fun s => formVelocity v s a x) =
        fun s => starCovCurl e (A s) (v s) a x + w s a x from funext fun s => by
          rw [heq s]; rfl]
      exact h.deriv
    have hs : ∀ j, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (starCovCurl e (A t) (v t) j) x := by
      intro j
      have h0 : starCovCurl e (A t) (v t) j = fun y => formVelocity v t j y - w t j y :=
        funext fun y => by rw [heq t]; simp
      rw [h0]
      exact ((contMDiff_slice (hV j) t x).mdifferentiableAt (by simp)).sub
        (((hw' t j).1 x).mdifferentiableAt (by simp))
    have hwd : ∀ j, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (w t j) x :=
      fun j => ((hw' t j).1 x).mdifferentiableAt (by simp)
    refine h'.trans ?_
    rw [heq t, starCovCurl_add_apply e (A t) hs hwd]
    abel
  have h := hC e 0 (A t) v w t x
    (fun i j k l y => ⟨(hF i j k l y).1.trans (by linarith), (hF i j k l y).2.1.trans (by linarith),
      (hF i j k l y).2.2.1.trans (by linarith), (hF i j k l y).2.2.2.trans (by linarith)⟩)
    (by rw [abs_zero]; linarith) (hA' t) hv hw (isConnection_formVelocity hA hA' t) (hw' t) hdiv
    fun a => by
      rw [hvv a, add_sub_cancel_left]
      refine (norm_sub_le _ _).trans ?_
      have hG : 0 ≤ ∑ b, ∑ k, ‖covDeriv e (A t) (v t k) b x‖ :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
      have hΦ : 0 ≤ (1 + ∑ k, ‖starCurvature e (A t) k x‖) * N :=
        mul_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => norm_nonneg _)) hN
      nlinarith [hb (a + 1) (a + 2), hb (a + 2) (a + 1), mul_nonneg hC₀ (mul_nonneg hN hN),
        mul_nonneg hC₀ hG, mul_nonneg hC₀ hΦ]
  simpa only [zero_mul, add_zero] using h

end Path

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  (P : PerturbationFamily e) (π : P.Element)

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
variable (e) in
/-- What the velocity of a path fails by to solve the linearised equation without perturbation:
the velocity of `v` less that of the curvature. Where the flow equation holds it is the derivative
of the gradient at `v`. -/
def velocityResidual (A : ℝ → Form M) (t : ℝ) : Form M :=
  formVelocity (formVelocity A) t - formVelocity (fun s => starCurvature e (A s)) t

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
/-- The residual of a smooth path is a smooth path. -/
theorem isSmoothPath_velocityResidual {A : ℝ → Form M} (hA : IsSmoothPath A) :
    IsSmoothPath (velocityResidual e A) := fun a =>
  (isSmoothPath_formVelocity (isSmoothPath_formVelocity hA) a).sub
    (isSmoothPath_formVelocity (isSmoothPath_starCurvature e hA) a)

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
/-- The residual of a path of connections is imaginary. -/
theorem isConnection_velocityResidual {A : ℝ → Form M} (hA : IsSmoothPath A)
    (hA' : ∀ t, IsConnection (A t)) (t : ℝ) : IsConnection (velocityResidual e A t) := by
  have h1 := isConnection_formVelocity (isSmoothPath_formVelocity hA)
    (isConnection_formVelocity hA hA') t
  have h2 := isConnection_formVelocity (isSmoothPath_starCurvature e hA)
    (fun s => isConnection_starCurvature (hA' s)) t
  exact fun a => ⟨(h1 a).1.sub (h2 a).1, fun x => by
    simp [velocityResidual, (h1 a).2 x, (h2 a).2 x]⟩

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
/-- The velocity solves the linearised equation with the residual. -/
theorem formVelocity_formVelocity_eq_add_residual {A : ℝ → Form M} (hA : IsSmoothPath A) (t : ℝ) :
    formVelocity (formVelocity A) t =
      starCovCurl e (A t) (formVelocity A t) + velocityResidual e A t := by
  have h : formVelocity (fun s => starCurvature e (A s)) t =
      starCovCurl e (A t) (formVelocity A t) :=
    funext fun a => funext fun x => (hasDerivAt_starCurvature e hA t a x).deriv
  rw [velocityResidual, h]
  abel

variable {P π}

omit [T2Space M] in
/-- Where the flow equation holds the residual is the derivative of the gradient at the
velocity. -/
theorem velocityResidual_eq_gradientDeriv {A : ℝ → Form M} (hA : IsSmoothPath A)
    (hA' : ∀ t, IsConnection (A t)) {U : Set ℝ} (hU : IsOpen U)
    (hf : ∀ t ∈ U, formVelocity A t = vectorField P π (A t)) {t : ℝ} (ht : t ∈ U) :
    velocityResidual e A t = P.gradientDeriv π (A t) (formVelocity A t) := by
  have h : formVelocity (formVelocity A) t = starCovCurl e (A t) (formVelocity A t) +
      P.gradientDeriv π (A t) (formVelocity A t) := by
    funext a x
    show deriv (fun s => formVelocity A s a x) t = _
    rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hU.mem_nhds ht)
      fun s hs => congrFun (congrFun (hf s hs) a) x)]
    exact (hasDerivAt_vectorField_path (π := π) hA hA' t a x).deriv
  rw [formVelocity_formVelocity_eq_add_residual (e := e) hA t] at h
  exact add_left_cancel h

variable (P π)

/-- **The pointwise Bochner inequality where the flow equation holds**, keeping almost all of the
squared covariant derivative of the velocity. -/
theorem exists_gradient_bochner_velocity_le {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {A : ℝ → Form M}, IsSmoothPath A → (∀ t, IsConnection (A t)) →
      let v := formVelocity A
      let w := velocityResidual e A
      ∀ t, v t = vectorField P π (A t) → ∀ x,
        (1 - δ) * gradientDensity e (A t) (v t) (formVelocity v t) x +
          deriv (fun s => fluxTime (v s) (w s) x) t + frameDiv e (fluxSpace (v t) (w t)) x -
            C * ((1 + √(velocityDensity (v t) x)) * velocityDensity (v t) x +
              velocityDensity (w t) x) ≤
          (deriv (deriv fun s => velocityDensity (v s) x) t +
            frameLaplacian e (velocityDensity (v t)) x) / 2 := by
  obtain ⟨C, hC0, hC⟩ := exists_bochner_le e hδ
  obtain ⟨L, hL⟩ := P.exists_norm_gradient_le
  set D := |L * P.norm π|
  have hD : 0 ≤ D := abs_nonneg _
  refine ⟨C * (7 + 3 * D), by positivity, fun {A} hA hA' => ?_⟩
  intro v w t hf x
  have hvc : ∀ t, IsConnection (v t) := isConnection_formVelocity hA hA'
  refine le_trans ?_ (hC A w hA hA' (isSmoothPath_velocityResidual hA)
    (isConnection_velocityResidual hA hA') (formVelocity_formVelocity_eq_add_residual hA) t
    (show covAdjoint e (A t) (v t) = 0 by
      rw [hf]; exact covAdjoint_vectorField P π (hA' t)) x)
  set u := velocityDensity (v t) x
  have hu0 : 0 ≤ u := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hw0 : 0 ≤ velocityDensity (w t) x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hvR : ∀ a, ‖v t a x‖ ≤ √u := fun a => Real.le_sqrt_of_sq_le
    (Finset.single_le_sum (f := fun a => ‖v t a x‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ a))
  have hN : ∑ k, ‖v t k x‖ ≤ 3 * √u := by
    simpa using Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hvR k
  have hΦ : ∑ k, ‖starCurvature e (A t) k x‖ ≤ 3 * √u + 3 * D := by
    have hk : ∀ k, ‖starCurvature e (A t) k x‖ ≤ √u + D := fun k => by
      have he : starCurvature e (A t) k x = v t k x - P.gradient π (A t) k x := by
        rw [hf]
        simp [vectorField]
      rw [he]
      exact (norm_sub_le _ _).trans
        (add_le_add (hvR k) ((hL π (A t) (hA' t) k x).trans (le_abs_self _)))
    simpa [mul_add] using Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hk k
  have h2 : 0 ≤ √u * u := by positivity
  have hmain : (1 + (∑ k, ‖starCurvature e (A t) k x‖) + ∑ k, ‖v t k x‖) * u +
      velocityDensity (w t) x ≤ (7 + 3 * D) * ((1 + √u) * u + velocityDensity (w t) x) := by
    have h1 := mul_le_mul_of_nonneg_right
      (show (1 + (∑ k, ‖starCurvature e (A t) k x‖) + ∑ k, ‖v t k x‖) ≤
        1 + 3 * D + 6 * √u by linarith) hu0
    nlinarith [mul_nonneg hD h2, mul_nonneg hD hw0]
  linarith [mul_le_mul_of_nonneg_left hmain hC0]

/-- **The Bochner inequality near a time of a solution.** With `v` the velocity and `w` the
residual, which is then the derivative of the gradient applied to it, a bound `B` of the squared
norm of `v` on the slice bounds the flux and the defect there. The constant does not depend on
the solution. -/
theorem exists_bochner_velocity_le : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {A : ℝ → Form M}, IsSmoothPath A → (∀ t, IsConnection (A t)) →
      let v := formVelocity A
      let w := velocityResidual e A
      ∀ t, (∀ᶠ s in 𝓝 t, formVelocity A s = vectorField P π (A s)) →
        ∀ B, 0 ≤ B → (∀ y, velocityDensity (v t) y ≤ B) → ∀ x,
        |fluxTime (v t) (w t) x| ≤ C * B ∧ (∀ b, |fluxSpace (v t) (w t) b x| ≤ C * B) ∧
          deriv (fun s => fluxTime (v s) (w s) x) t + frameDiv e (fluxSpace (v t) (w t)) x -
              C * ((1 + √B) * B) ≤
            (deriv (deriv fun s => velocityDensity (v s) x) t +
              frameLaplacian e (velocityDensity (v t)) x) / 2 := by
  obtain ⟨C, hC0, hC⟩ := exists_gradient_bochner_velocity_le P π one_pos
  obtain ⟨K, hK0, hK⟩ := norm_gradientDeriv_le P π
  refine ⟨3 * K + 2 * K + C * (1 + 3 * K ^ 2), by positivity, fun {A} hA hA' => ?_⟩
  intro v w t hf B hB hvB x
  obtain ⟨U, hUf, hU, htU⟩ := eventually_nhds_iff.1 hf
  have hw : w t = P.gradientDeriv π (A t) (v t) :=
    velocityResidual_eq_gradientDeriv hA hA' hU hUf htU
  have hvc := isConnection_formVelocity hA hA'
  have hvR : ∀ a y, ‖v t a y‖ ≤ √B := fun a y => Real.le_sqrt_of_sq_le
    ((Finset.single_le_sum (f := fun a => ‖v t a y‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ a)).trans (hvB y))
  have hwR : ∀ a y, ‖w t a y‖ ≤ K * √B :=
    fun a y => by
      rw [hw]
      exact hK (A t) (v t) √B (hA' t) (hvc t) (Real.sqrt_nonneg B) hvR a y
  have hin : ∀ a b, |⟪v t a x, w t b x⟫| ≤ K * B := fun a b =>
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul (hvR a x) (hwR b x) (norm_nonneg _)
      (Real.sqrt_nonneg B))).trans_eq (by rw [mul_left_comm, Real.mul_self_sqrt hB])
  have hKB : 0 ≤ K * B := mul_nonneg hK0 hB
  have hCB : 0 ≤ C * (1 + 3 * K ^ 2) * B := by positivity
  refine ⟨?_, fun b => ?_, ?_⟩
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Fin.sum_univ_three]
    linarith [hin 0 0, hin 1 1, hin 2 2]
  · refine (abs_sub _ _).trans ?_
    linarith [hin (b + 2) (b + 1), hin (b + 1) (b + 2)]
  have hw2 : velocityDensity (w t) x ≤ 3 * (K ^ 2 * B) := by
    have hk : ∀ k, ‖w t k x‖ ^ 2 ≤ K ^ 2 * B := fun k =>
      (pow_le_pow_left₀ (norm_nonneg _) (hwR k x) 2).trans_eq (by rw [mul_pow, Real.sq_sqrt hB])
    simpa [velocityDensity] using Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hk k
  have hu0 : 0 ≤ velocityDensity (v t) x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : 0 ≤ √B * B := by positivity
  have hmain : (1 + √(velocityDensity (v t) x)) * velocityDensity (v t) x +
      velocityDensity (w t) x ≤ (1 + 3 * K ^ 2) * ((1 + √B) * B) := by
    have h1 := mul_le_mul (add_le_add (le_refl (1 : ℝ)) (Real.sqrt_le_sqrt (hvB x))) (hvB x) hu0
      (by positivity)
    nlinarith [mul_nonneg (sq_nonneg K) h2]
  have h3 : 0 ≤ K * ((1 + √B) * B) := by positivity
  linarith [mul_le_mul_of_nonneg_left hmain hC0, hC hA hA' t hf.self_of_nhds x]

end FarTopology.InstantonClosed
