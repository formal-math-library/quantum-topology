/-
The constant field of the half line, and the split of fields on a product.
-/
import Canon.Manifold.HalfLine
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Fields on a product with the half line

## Main definitions

* `Manifold.halfLineInward`: the vector of length one that points into the half line.

## Main results

* `Manifold.contMDiff_halfLineInward_prod`: it is a smooth field on a product with the half line.
* `Manifold.contMDiff_snd_prod`: a field of the second factor is one on the product.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- The unit vector that points into the half line. -/
def halfLineInward : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1

theorem halfLineInward_apply : halfLineInward 0 = 1 := by simp [halfLineInward]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

/-- The constant field of the half line is smooth. -/
theorem contMDiff_halfLineInward :
    ContMDiff (𝓡∂ 1) (𝓡∂ 1).tangent ∞ fun x : EuclideanHalfSpace 1 =>
      (⟨x, halfLineInward⟩ : TangentBundle (𝓡∂ 1) (EuclideanHalfSpace 1)) :=
  fun x => by
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_id, ?_⟩
  refine (contMDiffAt_const (c := halfLineInward)).congr_of_eventuallyEq (.of_forall fun y => ?_)
  simp only [TangentBundle.trivializationAt_apply, chartAt_self_eq, mfld_simps]
  rw [fderivWithin_congr (f₁ := (𝓡∂ 1) ∘ (𝓡∂ 1).symm) (f := id)
      (fun z hz => (𝓡∂ 1).right_inv hz) ((𝓡∂ 1).right_inv (Set.mem_range_self y)),
    fderivWithin_id ((𝓡∂ 1).uniqueDiffOn _ (Set.mem_range_self y))]
  rfl

/-- The constant field of the half line is a smooth field on a product with it. -/
theorem contMDiff_halfLineInward_prod :
    ContMDiff ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J).tangent ∞ fun p : EuclideanHalfSpace 1 × N =>
      (⟨p, (halfLineInward, 0)⟩ : TangentBundle ((𝓡∂ 1).prod J) (EuclideanHalfSpace 1 × N)) :=
  contMDiff_equivTangentBundleProd_symm.comp ((contMDiff_halfLineInward.comp contMDiff_fst).prodMk
    ((Bundle.contMDiff_zeroSection ℝ (TangentSpace J)).comp contMDiff_snd))

/-- A smooth field of the second factor is a smooth field on the product with the half line. -/
theorem contMDiff_snd_prod {τ : ∀ y : N, TangentSpace J y}
    (hτ : ContMDiff J J.tangent ∞ fun y => (⟨y, τ y⟩ : TangentBundle J N)) :
    ContMDiff ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J).tangent ∞ fun p : EuclideanHalfSpace 1 × N =>
      (⟨p, (0, τ p.2)⟩ : TangentBundle ((𝓡∂ 1).prod J) (EuclideanHalfSpace 1 × N)) :=
  contMDiff_equivTangentBundleProd_symm.comp
    (((Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡∂ 1))).comp contMDiff_fst).prodMk
      (hτ.comp contMDiff_snd))

end Manifold
