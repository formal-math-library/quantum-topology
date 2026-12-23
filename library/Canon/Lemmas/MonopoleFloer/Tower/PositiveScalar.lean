/-
Monopoles on three-manifolds of positive scalar curvature.
-/
import Canon.Lemmas.MonopoleFloer.Reducible
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Neck.TopDegree
import Canon.Lemmas.SeibergWitten.TorusGaugeGroup

/-!
# Positive scalar curvature

By the Weitzenböck formula the spinor of a monopole vanishes on a closed three-manifold of positive
scalar curvature, and so do the harmonic spinors of flat connections.

## Main results

* `MonopoleFloer.spinor_eq_zero_of_quarterScalar_pos`: zeros of the gradient.
* `MonopoleFloer.eq_zero_of_quarterScalar_pos`: harmonic spinors.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory FurtherProofs.MonopoleKnot
open SeibergWitten (direction cliffordCLM imQ)

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hs : ∀ x, 0 < SeibergWitten.quarterScalar he x)

include hu hu0 hs

/-- A harmonic spinor vanishes if the scalar curvature is positive and the curvature of the
connection is not positive on it. -/
private theorem eq_zero_of_diracOperator_eq_zero {a : Y → Fin 3 → ℝ}
    (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) {φ : Y → ℍ[ℝ]}
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) (h : ∀ x, diracOperator he u a φ x = 0)
    (hF : ∀ x, ∑ k, starCurvature he u a x k *
      cliffordCLM k (φ x) (φ x * imQ (direction he u x)) ≤ 0) : φ = 0 := by
  have hdir := SeibergWitten.contMDiff_direction he u hu hu0
  obtain ⟨hc, hi⟩ := integral_weitzenbock hdir
    (fun x => SeibergWitten.direction_sq_add_sq_add_sq he u (hu0 x)) ha hφ
  have hle : ∀ x, SeibergWitten.quarterScalar he x * ‖φ x‖ ^ 2 ≤ -weitzenbock he u a φ x :=
    fun x => by
      have h1 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg ‖nabla he u a φ i x‖
      have h2 := hF x
      simp only [weitzenbock, h, norm_zero]
      linarith
  have h0 : ∀ x, 0 ≤ SeibergWitten.quarterScalar he x * ‖φ x‖ ^ 2 := fun x =>
    mul_nonneg (hs x).le (sq_nonneg _)
  funext x
  have hx := eq_zero_of_integral_le_zero he hc.neg (fun x => (h0 x).trans (hle x))
    (by rw [integral_neg', hi, neg_zero]) x
  have := le_antisymm ((hle x).trans hx.le) (h0 x)
  simpa [(hs x).ne'] using this

/-- **Zeros of the gradient have no spinor** if the scalar curvature is positive. -/
theorem spinor_eq_zero_of_quarterScalar_pos {x : Field Y} (hx : IsSmoothField x)
    (h : gradient he u 0 x = 0) : x.2 = 0 := by
  refine eq_zero_of_diracOperator_eq_zero hu hu0 hs hx.1 hx.2
    (fun y => by simpa [gradient] using congrFun (congrArg Prod.snd h) y) fun y =>
      Finset.sum_nonpos fun k _ => ?_
  have hk := congrFun (congrFun (congrArg Prod.fst h) y) k
  simp only [gradient, SeibergWitten.im_quadratic_eq_cliffordCLM, Pi.zero_apply, Prod.fst_zero,
    add_zero] at hk
  rw [show starCurvature he u x.1 y k =
    -cliffordCLM k (x.2 y) (x.2 y * imQ (direction he u y)) by linarith, neg_mul]
  exact neg_nonpos.2 (mul_self_nonneg _)

/-- **Flat connections have no harmonic spinors** if the scalar curvature is positive. -/
theorem eq_zero_of_quarterScalar_pos {a : Y → Fin 3 → ℝ}
    (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) (h0 : starCurvature he u a = 0) {φ : Y → ℍ[ℝ]}
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) (h : reducibleDirac he u 0 a φ = 0) : φ = 0 :=
  eq_zero_of_diracOperator_eq_zero hu hu0 hs ha hφ
    (fun x => by simpa [reducibleDirac] using congrFun h x) fun x => by simp [h0]

end MonopoleFloer
