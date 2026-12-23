/-
The covariant exterior derivatives of a connection in a frame, on forms of degree at most two.
-/
import Canon.Gauge.TwistedCohomology
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Poincare.FrameBridge
import Canon.Lemmas.Manifold.DifferentialForm.ApplyFields
import Canon.Lemmas.Manifold.DifferentialForm.WedgeLeibniz
import Canon.Lemmas.Manifold.DifferentialForm.WedgeSmooth
import Canon.Lemmas.Manifold.FrameStokes

/-!
# Covariant exterior derivatives in a frame

With quaternion components in a frame `e` the covariant derivative of a function is `covDeriv`,
that of a one-form is `starCovCurl` on the pairs `e (a + 1), e (a + 2)`, and the exterior
derivative of a two-form with values `f i` on these pairs is `∑ i, (e i (f i) + (div e i) f i)`
on `e 0, e 1, e 2`, so that the covariant one is minus `covAdjoint`.

## Main results

* `FarTopology.InstantonClosed.covariantExtDeriv_function_frame`,
  `FarTopology.InstantonClosed.covariantExtDeriv_oneForm_frame`,
  `FarTopology.InstantonClosed.covariantExtDeriv_twoForm_frame`: the three derivatives.
* `FarTopology.InstantonClosed.extDeriv_twoForm_frame`: the exterior derivative of a two-form.
-/

open scoped Manifold ContDiff Quaternion Matrix.Norms.L2Operator
open Set InstantonFloer.Closed
open Matrix (specialUnitaryGroup)
open Quaternion (toMatrix toMatrixCLM)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- **The exterior derivative of a two-form in a frame.** -/
theorem extDeriv_twoForm_frame {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] V}
    (hη : Manifold.IsSmoothForm (𝓡 3) η) (x : M) :
    Manifold.extDeriv (𝓡 3) η x ![e.toFun 0 x, e.toFun 1 x, e.toFun 2 x] =
      ∑ i, (Manifold.frameDeriv e.toFun i
          (fun y => η y ![e.toFun (i + 1) y, e.toFun (i + 2) y]) x +
        Manifold.frameDivergence e.isFrame i x • η x ![e.toFun (i + 1) x, e.toFun (i + 2) x]) := by
  set f : Fin 3 → M → V := fun i y => η y ![e.toFun (i + 1) y, e.toFun (i + 2) y] with hf
  have hfs : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ (f i) := fun i =>
    hη.contMDiff_apply_vectorFields (e.contMDiff_toFun (i + 1)) (e.contMDiff_toFun (i + 2))
  set u : Fin 3 → Fin 3 → M → V := fun i k => if k = i + 1 then f i else 0 with hu
  set w : Fin 3 → Fin 3 → M → ℝ := fun i k _ => if k = i + 2 then 1 else 0 with hw
  have hus : ∀ i k, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ (u i k) := fun i k => by
    simp only [hu]
    split_ifs
    exacts [hfs i, contMDiff_const]
  have hws : ∀ i k, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (w i k) := fun i k => contMDiff_const
  set α := fun i => Manifold.ofFrame e.isFrame (u i)
  set θ := fun i => Manifold.ofFrame e.isFrame (w i)
  have hα : ∀ i, Manifold.IsSmoothForm (𝓡 3) (α i) := fun i =>
    Manifold.isSmoothForm_ofFrame e.isFrame (hus i)
  have hθ : ∀ i, Manifold.IsSmoothForm (𝓡 3) (θ i) := fun i =>
    Manifold.isSmoothForm_ofFrame e.isFrame (hws i)
  set B : V →L[ℝ] ℝ →L[ℝ] V := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  set T := fun i => Manifold.wedgeOne (𝓡 3) B (α i) (θ i)
  have hT : ∀ i, Manifold.IsSmoothForm (𝓡 3) (T i) := fun i =>
    Manifold.IsSmoothForm.wedgeOne B (hα i) (hθ i)
  have hsum : η = T 0 + T 1 + T 2 := funext fun y => sub_eq_zero.1 <| by
    refine eq_zero_of_forall_frame_pair (e := e) _ fun a => ?_
    change η y _ - (T 0 y _ + T 1 y _ + T 2 y _) = 0
    simp only [T, Manifold.wedgeOne_apply_one, α, θ, Manifold.ofFrame_apply_frame]
    fin_cases a <;> simp [B, hu, hw, hf]
  conv_lhs => rw [hsum, Manifold.extDeriv_add ((hT 0).add (hT 1)) (hT 2),
    Manifold.extDeriv_add (hT 0) (hT 1)]
  simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply, T,
    Manifold.extDeriv_wedgeOne_apply_one B (hα _) (hθ _), α, θ, Manifold.ofFrame_apply_frame,
    Manifold.extDeriv_ofFrame_apply e.isFrame (hus _),
    Manifold.extDeriv_ofFrame_apply e.isFrame (hws _), Fin.sum_univ_three]
  have h00 : ∀ i, Manifold.structureFunction e.isFrame i i i x = 0 := fun i => by
    linarith [Manifold.structureFunction_swap e.isFrame i i i x]
  simp only [Manifold.frameDivergence, Fin.sum_univ_three, h00,
    Manifold.structureFunction_swap e.isFrame 1 0 1,
    Manifold.structureFunction_swap e.isFrame 2 0 2,
    Manifold.structureFunction_swap e.isFrame 2 1 2]
  have hz : ∀ k, Manifold.frameDeriv e.toFun k (0 : M → V) x = 0 := fun k =>
    Manifold.frameDeriv_fun_const _ _ _ _
  simp [B, hu, hw, hf, hz, Manifold.frameDeriv_fun_const, add_smul]
  module

variable {e} {A : Form M}

/-- The bracket with the matrix of a quaternion. -/
theorem commutator_toMatrix (p q : ℍ[ℝ]) :
    Gauge.commutator (Matrix (Fin 2) (Fin 2) ℂ) (toMatrix p) (toMatrix q) = toMatrix ⁅p, q⁆ := by
  simp [Gauge.commutator, Ring.lie_def, map_sub, map_mul]

/-- **The covariant derivative of a function.** -/
theorem covariantExtDeriv_function_frame (hA : IsConnection A) {γ : M → ℍ[ℝ]}
    (hγ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ γ) (a : Fin 3) (x : M) :
    (gaugeConnection e hA).covariantExtDeriv (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ
      (TangentSpace (𝓡 3) y) (Fin 0) (toMatrix (γ y))) x ![e.toFun a x] =
      toMatrix (covDeriv e A γ a x) := by
  have hm : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)
      (fun y => toMatrix (γ y)) x :=
    (toMatrixCLM.contDiff.comp_contMDiff hγ x).mdifferentiableAt (by simp)
  rw [Gauge.Connection.covariantExtDeriv, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    Manifold.wedgeOne_apply_zero, Manifold.extDeriv_constOfIsEmpty_apply _ x hm]
  rw [gaugeConnection_apply_frame, covDeriv, map_add]
  refine congrArg₂ (· + ·) (deriv_clm_comp e toMatrixCLM ((hγ x).mdifferentiableAt (by simp)) a) ?_
  exact commutator_toMatrix _ _

/-- **The covariant derivative of a one-form.** -/
theorem covariantExtDeriv_oneForm_frame (hA : IsConnection A) {b : Form M}
    (hb : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (b a)) (a : Fin 3) (x : M) :
    (gaugeConnection e hA).covariantExtDeriv
      (Manifold.ofFrame e.isFrame fun k y => toMatrix (b k y)) x
        ![e.toFun (a + 1) x, e.toFun (a + 2) x] = toMatrix (starCovCurl e A b a x) := by
  have hs : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞ fun y => toMatrix (b k y) :=
    fun k => toMatrixCLM.contDiff.comp_contMDiff (hb k)
  have hd : ∀ k l, Manifold.frameDeriv e.toFun k (fun y => toMatrix (b l y)) x =
      toMatrix (e.deriv k (b l) x) := fun k l =>
    deriv_clm_comp e toMatrixCLM ((hb l x).mdifferentiableAt (by simp)) k
  rw [Gauge.Connection.covariantExtDeriv, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    Manifold.wedgeOne_apply_one, Manifold.extDeriv_ofFrame_apply e.isFrame hs, hd, hd]
  simp only [gaugeConnection_apply_frame, Manifold.ofFrame_apply_frame, commutator_toMatrix,
    starCovCurl, map_add, map_sub, map_sum, map_smul]
  abel

/-- **The covariant derivative of a two-form** with the values of a one-form on the pairs. -/
theorem covariantExtDeriv_twoForm_frame (hA : IsConnection A) {b : Form M}
    (hb : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (b a))
    {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
    (hη : Manifold.IsSmoothForm (𝓡 3) η)
    (hval : ∀ a y, η y ![e.toFun (a + 1) y, e.toFun (a + 2) y] = toMatrix (b a y)) (x : M) :
    (gaugeConnection e hA).covariantExtDeriv η x ![e.toFun 0 x, e.toFun 1 x, e.toFun 2 x] =
      -toMatrix (covAdjoint e A b x) := by
  have hd : ∀ k, Manifold.frameDeriv e.toFun k
      (fun y => η y ![e.toFun (k + 1) y, e.toFun (k + 2) y]) x = toMatrix (e.deriv k (b k) x) :=
    fun k => by
      rw [funext (hval k)]
      exact deriv_clm_comp e toMatrixCLM ((hb k x).mdifferentiableAt (by simp)) k
  have h02 : η x ![e.toFun 0 x, e.toFun 2 x] = -η x ![e.toFun 2 x, e.toFun 0 x] := by
    have h := (η x).toAlternatingMap.map_swap ![e.toFun 2 x, e.toFun 0 x]
      (show (0 : Fin 2) ≠ 1 by decide)
    rw [show ![e.toFun 2 x, e.toFun 0 x] ∘ Equiv.swap (0 : Fin 2) 1 =
      ![e.toFun 0 x, e.toFun 2 x] from funext fun t => by fin_cases t <;> rfl] at h
    exact h
  rw [Gauge.Connection.covariantExtDeriv, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    Manifold.wedgeOne_apply_two, extDeriv_twoForm_frame e hη, h02]
  simp only [hd, gaugeConnection_apply_frame, covAdjoint, map_neg, neg_neg, map_add,
    map_smul, Fin.sum_univ_three]
  have e0 := hval 0 x
  have e1 := hval 1 x
  have e2 := hval 2 x
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at e0 e1 e2 ⊢
  rw [e0, e1, e2]
  simp only [commutator_toMatrix, sub_neg_eq_add]
  abel

end FarTopology.InstantonClosed

end
