import Canon.Lemmas.InstantonFloer.Closed.GaugeCalculus
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The Laplacian of a slice and covariant Leibniz rules

For the metric in which the frame is orthonormal the Laplacian of a function is the divergence of
its differential.  The bracket with an imaginary quaternion is skew, so the covariant derivative
along a field of the frame obeys the Leibniz rule for the pointwise inner product.

## Main definitions

* `FarTopology.InstantonClosed.frameLaplacian`: the Laplacian of a real function.
* `FarTopology.InstantonClosed.frameDiv`: the divergence of a vector field given in the frame.

## Main results

* `FarTopology.InstantonClosed.frameDeriv_inner`: the covariant Leibniz rule.
* `FarTopology.InstantonClosed.frameLaplacian_inner_self`: the Laplacian of a squared norm.
* `FarTopology.InstantonClosed.covDeriv_covDeriv_sub`: the commutator is the curvature.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- The Laplacian, the divergence of the differential, of a real function for the metric of the
frame: it is not positive at a maximum. -/
def frameLaplacian (f : M → ℝ) (x : M) : ℝ :=
  ∑ b, (Manifold.frameDeriv e.toFun b (Manifold.frameDeriv e.toFun b f) x +
    Manifold.frameDivergence e.isFrame b x * Manifold.frameDeriv e.toFun b f x)

/-- The divergence of the vector field with components `W` in the frame, for the volume of the
frame. -/
def frameDiv (W : Fin 3 → M → ℝ) (x : M) : ℝ :=
  ∑ b, (Manifold.frameDeriv e.toFun b (W b) x + Manifold.frameDivergence e.isFrame b x * W b x)

/-- The bracket with an imaginary quaternion is skew. -/
theorem inner_lie_add {A : ℍ[ℝ]} (hA : A.re = 0) (p q : ℍ[ℝ]) :
    ⟪⁅A, p⁆, q⟫ + ⟪p, ⁅A, q⁆⟫ = 0 := by
  simp [Quaternion.inner_def, Ring.lie_def, hA]
  ring

/-- The covariant derivative of a smooth function along a field of the frame is smooth. -/
theorem contMDiff_covDeriv {A : Form M} (hA : IsConnection A) {f : M → ℍ[ℝ]}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f) (b : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (covDeriv e A f b) := by
  have hm : ∀ {p q : M → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ p →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => p y * q y :=
    fun hp hq => (ContinuousLinearMap.mul ℝ ℍ[ℝ]).isBoundedBilinearMap.contDiff.comp_contMDiff
      (hp.prodMk_space hq)
  unfold covDeriv
  simp only [Ring.lie_def]
  exact (e.contMDiff_deriv b hf).add ((hm (hA b).1 hf).sub (hm hf (hA b).1))

/-- **The Leibniz rule for the inner product with covariant derivatives.** -/
theorem frameDeriv_inner {A : Form M} {f g : M → ℍ[ℝ]} {x : M} (b : Fin 3)
    (hA : (A b x).re = 0) (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) f x)
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) g x) :
    Manifold.frameDeriv e.toFun b (fun y => ⟪f y, g y⟫) x =
      ⟪covDeriv e A f b x, g x⟫ + ⟪f x, covDeriv e A g b x⟫ := by
  have h : Manifold.frameDeriv e.toFun b (fun y => ⟪f y, g y⟫) x =
      ⟪e.deriv b f x, g x⟫ + ⟪f x, e.deriv b g x⟫ :=
    Manifold.frameDeriv_fun_bilin e.toFun b
      (innerSL ℝ : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℝ) hf hg
  rw [h]
  simp only [covDeriv, inner_add_left, inner_add_right]
  linarith [inner_lie_add hA (f x) (g x)]

/-- **The Laplacian of a squared norm.** -/
theorem frameLaplacian_inner_self {A : Form M} (hA : IsConnection A) {f : M → ℍ[ℝ]}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f) (x : M) :
    frameLaplacian e (fun y => ⟪f y, f y⟫) x / 2 =
      ∑ b, (‖covDeriv e A f b x‖ ^ 2 + ⟪f x, covDeriv e A (covDeriv e A f b) b x⟫ +
        Manifold.frameDivergence e.isFrame b x * ⟪f x, covDeriv e A f b x⟫) := by
  have hd : ∀ y, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) f y :=
    fun y => (hf y).mdifferentiableAt (by simp)
  simp only [frameLaplacian, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hD := contMDiff_covDeriv e hA hf b
  have h1 : Manifold.frameDeriv e.toFun b (fun y => ⟪f y, f y⟫) =
      fun y => ⟪covDeriv e A f b y, f y⟫ + ⟪f y, covDeriv e A f b y⟫ :=
    funext fun y => frameDeriv_inner e b ((hA b).2 y) (hd y) (hd y)
  have hB : ∀ {g k : M → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ k →
        MDifferentiableAt (𝓡 3) 𝓘(ℝ) (fun y => ⟪g y, k y⟫) x := fun hg hk =>
    ((Manifold.contMDiff_bilin (innerSL ℝ : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℝ) hg hk) x).mdifferentiableAt
      (by simp)
  rw [h1, Manifold.frameDeriv_fun_add e.toFun b (hB hD hf) (hB hf hD),
    frameDeriv_inner e b ((hA b).2 x) ((hD x).mdifferentiableAt (by simp)) (hd x),
    frameDeriv_inner e b ((hA b).2 x) (hd x) ((hD x).mdifferentiableAt (by simp)),
    real_inner_self_eq_norm_sq]
  dsimp only
  rw [real_inner_comm (f x) (covDeriv e A f b x),
    real_inner_comm (f x) (covDeriv e A (covDeriv e A f b) b x)]
  ring

/-- The curvature on two fields of the frame. -/
def curvatureEntry (A : Form M) (b c : Fin 3) (x : M) : ℍ[ℝ] :=
  e.deriv b (A c) x - e.deriv c (A b) x -
    ∑ k, Manifold.structureFunction e.isFrame b c k x • A k x + ⁅A b x, A c x⁆

/-- **Two covariant derivatives commute up to the bracket and the curvature.** -/
theorem covDeriv_covDeriv_sub {A : Form M} (hA : IsConnection A) {f : M → ℍ[ℝ]}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f) (b c : Fin 3) (x : M) :
    covDeriv e A (covDeriv e A f c) b x - covDeriv e A (covDeriv e A f b) c x =
      ∑ k, Manifold.structureFunction e.isFrame b c k x • covDeriv e A f k x +
        ⁅curvatureEntry e A b c x, f x⁆ := by
  have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) f x := (hf x).mdifferentiableAt (by simp)
  have hAd : ∀ i, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (A i) x :=
    fun i => ((hA i).1 x).mdifferentiableAt (by simp)
  have hfd : ∀ i, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (e.deriv i f) x :=
    fun i => (e.contMDiff_deriv i hf x).mdifferentiableAt (by simp)
  have key : ∀ i j, e.deriv i (covDeriv e A f j) x =
      e.deriv i (e.deriv j f) x +
        (A j x * e.deriv i f x + e.deriv i (A j) x * f x -
          (f x * e.deriv i (A j) x + e.deriv i f x * A j x)) := by
    intro i j
    have h1 : covDeriv e A f j = fun y => e.deriv j f y + (A j y * f y + -(f y * A j y)) :=
      funext fun y => by simp [covDeriv, Ring.lie_def, sub_eq_add_neg]
    have hp : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun y => A j y * f y) x := (hAd j).mul hd
    have hq : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun y => f y * A j y) x := hd.mul (hAd j)
    have hn : e.deriv i (fun y => -(f y * A j y)) x = -e.deriv i (fun y => f y * A j y) x :=
      Manifold.frameDeriv_clm_apply e.toFun i (-ContinuousLinearMap.id ℝ ℍ[ℝ]) hq
    have hqn : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun y => -(f y * A j y)) x := hq.neg
    have hpq : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ])
        (fun y => A j y * f y + -(f y * A j y)) x := hp.add hqn
    rw [h1, e.deriv_fun_add i (hfd j) hpq, e.deriv_fun_add i hp hqn, hn, e.deriv_fun_mul i (hAd j) hd,
      e.deriv_fun_mul i hd (hAd j)]
    abel
  have hcomm : e.deriv b (e.deriv c f) x - e.deriv c (e.deriv b f) x =
      ∑ k, Manifold.structureFunction e.isFrame b c k x • e.deriv k f x :=
    Manifold.frameDeriv_frameDeriv_sub e.isFrame b c hf x
  have hb := congrArg (· + ⁅A b x, covDeriv e A f c x⁆) (key b c)
  have hc := congrArg (· + ⁅A c x, covDeriv e A f b x⁆) (key c b)
  have hsum : ∑ k, Manifold.structureFunction e.isFrame b c k x • covDeriv e A f k x =
      ∑ k, Manifold.structureFunction e.isFrame b c k x • e.deriv k f x +
        ((∑ k, Manifold.structureFunction e.isFrame b c k x • A k x) * f x -
          f x * ∑ k, Manifold.structureFunction e.isFrame b c k x • A k x) := by
    simp only [covDeriv, Ring.lie_def, smul_add, smul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  rw [show covDeriv e A (covDeriv e A f c) b x = _ from hb,
    show covDeriv e A (covDeriv e A f b) c x = _ from hc, hsum, ← hcomm]
  simp only [curvatureEntry, covDeriv, Ring.lie_def, mul_add, add_mul, mul_sub, sub_mul,
    mul_assoc]
  abel

end FarTopology.InstantonClosed
