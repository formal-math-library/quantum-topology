/-
Calculus with the Clifford matrices on the flat four-torus.
-/
import Canon.Lemmas.Manifold.SpincFour.FlatMatrix
import Canon.Manifold.LeviCivita

/-!
# Calculus on the flat torus

The Levi-Civita derivative of the flat torus differentiates components, Clifford matrices are
differentiated through their argument, and a Dirac sum is independent of the orthonormal basis.
-/

open Matrix Module Set Filter
open Complex (I)
open scoped Manifold ContDiff Matrix Topology

noncomputable section

namespace Manifold

namespace FlatTorus

variable {d : ℕ}

/-- On the flat torus the Levi-Civita derivative is the derivative of the components. -/
theorem leviCivita_metric (Y : (q : FlatTorus d) → TangentSpace (𝓡 d) q) (x : FlatTorus d)
    (hY : MDifferentiableAt (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (fun q => (Y q : EuclideanSpace ℝ (Fin d))) x)
    (v : EuclideanSpace ℝ (Fin d)) :
    (leviCivita (metric d) Y x v : EuclideanSpace ℝ (Fin d)) =
      mfderiv (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
        (fun q => (Y q : EuclideanSpace ℝ (Fin d))) x v := by
  set z := extChartAt (𝓡 d) x x with hz
  have ht : (extChartAt (𝓡 d) x).target ∈ 𝓝 z := extChartAt_target_mem_nhds x
  have hid : ∀ w ∈ (extChartAt (𝓡 d) x).target,
      tangentCoordChange (𝓡 d) x ((extChartAt (𝓡 d) x).symm w)
          ((extChartAt (𝓡 d) x).symm w) = ContinuousLinearMap.id ℝ _ ∧
        tangentCoordChange (𝓡 d) ((extChartAt (𝓡 d) x).symm w) x
          ((extChartAt (𝓡 d) x).symm w) = ContinuousLinearMap.id ℝ _ := fun w hw =>
    ⟨tangentCoordChange_eq_id ((extChartAt (𝓡 d) x).map_target hw) (mem_extChartAt_source _),
      tangentCoordChange_eq_id (mem_extChartAt_source _) ((extChartAt (𝓡 d) x).map_target hw)⟩
  have hF : leviCivita.chartField Y x =ᶠ[𝓝 z]
      fun w => (Y ((extChartAt (𝓡 d) x).symm w) : EuclideanSpace ℝ (Fin d)) := by
    filter_upwards [ht] with w hw
    rw [leviCivita.chartField, (hid w hw).2]
    rfl
  have hG : leviCivita.chartMetric (metric d) x =ᶠ[𝓝 z] fun _ => innerForm d := by
    filter_upwards [ht] with w hw
    rw [leviCivita.chartMetric, (hid w hw).1]
    rfl
  have hΓ : ∀ u : EuclideanSpace ℝ (Fin d),
      Riemannian.christoffel (leviCivita.chartMetric (metric d) x) z v u = 0 := by
    intro u
    rw [Riemannian.christoffel, Riemannian.christoffelLower, hG.fderiv_eq]
    simp
  show fderiv ℝ (leviCivita.chartField Y x) z v +
    Riemannian.christoffel (leviCivita.chartMetric (metric d) x) z v (Y x) = _
  erw [hΓ (Y x)]
  rw [add_zero, hF.fderiv_eq, hY.mfderiv]
  simp only [writtenInExtChartAt, modelWithCornersSelf_coe,
    range_id, fderivWithin_univ, hz]
  rfl

/-- The fibre coordinate of the tangent bundle of the torus is smooth. -/
theorem contMDiff_tangentBundle_snd :
    ContMDiff (𝓡 d).tangent 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞
      fun p : TangentBundle (𝓡 d) (FlatTorus d) => (p.2 : EuclideanSpace ℝ (Fin d)) := by
  intro p₀
  have h := (Bundle.contMDiffAt_totalSpace
    (f := (id : TangentBundle (𝓡 d) (FlatTorus d) → _)) (n := ∞) (IB := 𝓡 d)
    (IM := (𝓡 d).tangent) (x₀ := p₀)).1 contMDiffAt_id
  refine h.2.congr_of_eventuallyEq ?_
  filter_upwards [(FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin d))
      (TangentSpace (𝓡 d) : FlatTorus d → Type)).continuousAt
    (extChartAt_source_mem_nhds (I := 𝓡 d) p₀.1)] with p hp
  exact (congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) => L p.2)
    (tangentCoordChange_eq_id (x := p.1) (y := p₀.1) (mem_extChartAt_source p.1) hp)).symm

/-- A constant family of vectors is a smooth vector field on the torus. -/
theorem contMDiff_constField (w : EuclideanSpace ℝ (Fin d)) :
    ContMDiff (𝓡 d) (𝓡 d).tangent ∞
      fun q : FlatTorus d => (⟨q, w⟩ : TangentBundle (𝓡 d) (FlatTorus d)) := by
  intro x
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_id, (contMDiffAt_const (c := w)).congr_of_eventuallyEq ?_⟩
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 d) x] with q hq
  exact congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) => L w)
    (tangentCoordChange_eq_id (mem_extChartAt_source q) hq)

end FlatTorus

namespace SpincStructureFour

/-- The matrix `i θ(v) / 2` of the spin connection of the product structure. -/
def flatSpinForm (α : EuclideanSpace ℝ (Fin 4) [⋀^Fin 1]→L[ℝ] ℝ) :
    EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun v := (I / 2 * (α ![v] : ℂ)) • 1
  map_add' v w := by
    rw [← add_smul, show α ![v + w] = α ![v] + α ![w] from α.toMultilinearMap.cons_add ![] v w,
      Complex.ofReal_add, mul_add]
  map_smul' r v := by
    rw [show α ![r • v] = r * α ![v] from α.toMultilinearMap.cons_smul ![] r v,
      Complex.ofReal_mul, RingHom.id_apply, ← smul_assoc]
    congr 1
    rw [Complex.real_smul]
    ring

/-- The value of the flat spin connection. -/
theorem flatSpinForm_apply (α : EuclideanSpace ℝ (Fin 4) [⋀^Fin 1]→L[ℝ] ℝ)
    (v : EuclideanSpace ℝ (Fin 4)) : flatSpinForm α v = (I / 2 * (α ![v] : ℂ)) • 1 :=
  rfl

/-- The derivative of a Clifford matrix entry along a smooth field on the torus. -/
theorem mfderiv_flatMatrix_comp {Y : FlatTorus 4 → EuclideanSpace ℝ (Fin 4)} {x : FlatTorus 4}
    (hY : MDifferentiableAt (𝓡 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) Y x)
    (v : EuclideanSpace ℝ (Fin 4)) (a b : Fin 2) :
    (mfderiv (𝓡 4) 𝓘(ℝ, ℂ) (fun y => flatMatrix (Y y) a b) x v : ℂ) =
      flatMatrix (mfderiv (𝓡 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) Y x v) a b := by
  let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap ((Matrix.entryLinearMap ℝ ℂ a b).comp flatMatrix)
  rw [show (fun y => flatMatrix (Y y) a b) = L ∘ Y from rfl,
    mfderiv_comp x L.differentiableAt.mdifferentiableAt hY,
    L.hasFDerivAt.hasMFDerivAt.mfderiv]
  rfl

/-- The Dirac sum of a linear map does not depend on the orthonormal basis. -/
theorem sum_flatMatrix_mulVec_eq (b : Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
    (hb : ∀ k l, inner ℝ (b k) (b l) = if k = l then (1 : ℝ) else 0)
    (L : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] Fin 2 → ℂ) :
    ∑ k, flatMatrix (b k) *ᵥ L (b k) =
      ∑ k, flatMatrix (EuclideanSpace.single k 1) *ᵥ L (EuclideanSpace.single k 1) := by
  let e := b.toOrthonormalBasis (orthonormal_iff_ite.2 hb)
  let s := EuclideanSpace.basisFun (Fin 4) ℝ
  let B : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] Fin 2 → ℂ :=
    LinearMap.mk₂ ℝ (fun v w => flatMatrix v *ᵥ L w)
      (fun v v' w => by rw [map_add, add_mulVec]) (fun c v w => by rw [map_smul, smul_mulVec])
      (fun v w w' => by rw [map_add, mulVec_add]) (fun c v w => by rw [map_smul, mulVec_smul])
  have key : ∑ k, B (e k) (e k) = ∑ k, B (s k) (s k) := by
    have he : ∀ k, B (e k) (e k) = ∑ i, ∑ j, (inner ℝ (s i) (e k) * inner ℝ (e k) (s j)) •
        B (s i) (s j) := by
      intro k
      conv_lhs => rw [← s.sum_repr' (e k)]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
        smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_comm (s j) (e k), mul_comm]
    simp_rw [he]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, e.sum_inner_mul_inner, s.inner_eq_ite, ite_smul, one_smul,
      zero_smul]
    simp
  simpa [B, e, s] using key

end SpincStructureFour

end Manifold
