/-
Smooth extensions of vector fields on the boundary.
-/
import Canon.Lemmas.Manifold.BoundaryExtension
import Canon.Lemmas.Manifold.HalfLineField
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Extensions of vector fields on the boundary

A smooth vector field on the boundary of a compact manifold with boundary is the restriction of a
smooth vector field on the manifold: it is carried along a collar and cut off.

## Main results

* `Manifold.exists_field_boundary_extension`: the extension.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Manifold

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]

/-- A smooth vector field on the boundary extends to a smooth vector field on the manifold. -/
theorem exists_field_boundary_extension :
    letI : ChartedSpace (EuclideanSpace ℝ (Fin m)) ((𝓡∂ (m + 1)).boundary M) :=
      BoundaryChart.boundaryChartedSpace (m + 1) M
    haveI : IsManifold (𝓡 m) ∞ ((𝓡∂ (m + 1)).boundary M) :=
      BoundaryChart.isManifold_boundary (m + 1) M
    ∀ τ : ∀ y : (𝓡∂ (m + 1)).boundary M, TangentSpace (𝓡 m) y,
      ContMDiff (𝓡 m) (𝓡 m).tangent ∞
        (fun y => (⟨y, τ y⟩ : TangentBundle (𝓡 m) ((𝓡∂ (m + 1)).boundary M))) →
      ∃ W : ∀ x : M, TangentSpace (𝓡∂ (m + 1)) x,
        ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)).tangent ∞
          (fun x => (⟨x, W x⟩ : TangentBundle (𝓡∂ (m + 1)) M)) ∧
        ∀ y : (𝓡∂ (m + 1)).boundary M,
          W y = mfderiv (𝓡 m) (𝓡∂ (m + 1)) (Subtype.val : (𝓡∂ (m + 1)).boundary M → M) y (τ y) := by
  intro τ hτ
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin m)) ((𝓡∂ (m + 1)).boundary M) :=
    BoundaryChart.boundaryChartedSpace (m + 1) M
  have hm : IsManifold (𝓡 m) ∞ ((𝓡∂ (m + 1)).boundary M) :=
    BoundaryChart.isManifold_boundary (m + 1) M
  have : CompactSpace ((𝓡∂ (m + 1)).boundary M) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ (m + 1)) (M := M) (n := ∞) (by simp)).isCompact
  obtain ⟨c, hloc, hopen, hc0, -⟩ := exists_collar_boundary_halfSpace (m := m) (M := M)
  let τ₂ : (𝓡∂ (m + 1)).boundary M → EuclideanSpace ℝ (Fin m) := τ
  let ρ : EuclideanHalfSpace 1 × (𝓡∂ (m + 1)).boundary M → ℝ := fun p =>
    1 - Real.smoothTransition (halfLineCoord p.1)
  have hρ : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) 𝓘(ℝ, ℝ) ∞ ρ :=
    (contMDiff_const.sub (Real.smoothTransition.contDiff.contMDiff.comp
      contMDiff_halfLineCoord)).comp contMDiff_fst
  let V : ∀ p : EuclideanHalfSpace 1 × (𝓡∂ (m + 1)).boundary M,
      TangentSpace ((𝓡∂ 1).prod (𝓡 m)) p := fun p => ρ p •
    ((show EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m) from (0, τ₂ p.2)) :
      TangentSpace ((𝓡∂ 1).prod (𝓡 m)) p)
  have hV : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m)).tangent ∞
      fun p => (⟨p, V p⟩ : TangentBundle ((𝓡∂ 1).prod (𝓡 m)) _) :=
    hρ.smul_section (contMDiff_snd_prod hτ)
  refine ⟨pushFieldZero c V, contMDiff_pushFieldZero hloc hopen.injective hV
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image continuous_halfLineMk |>.prod isCompact_univ)
    fun p hp => ?_, fun y => ?_⟩
  · have h : 1 ≤ halfLineCoord p.1 := (not_le.1 fun h => hp
      ⟨⟨_, ⟨halfLineCoord_nonneg _, h⟩, halfLineMk_coord _⟩, mem_univ _⟩).le
    simp only [V, ρ, Real.smoothTransition.one_of_one_le h, sub_self, zero_smul]
    rfl
  · have h0 : ρ (halfLineMk 0, y) = 1 := by
      simp [ρ, halfLineCoord_mk_of_nonneg le_rfl, Real.smoothTransition.zero]
    let D : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m) →L[ℝ]
        EuclideanSpace ℝ (Fin (m + 1)) :=
      mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) c (halfLineMk 0, y)
    have h1 : (pushFieldZero (I := 𝓡∂ (m + 1)) c V y : EuclideanSpace ℝ (Fin (m + 1))) =
        D (ρ (halfLineMk 0, y) • (0, τ₂ y)) :=
      (congrArg (fun x => (pushFieldZero (I := 𝓡∂ (m + 1)) c V x :
        EuclideanSpace ℝ (Fin (m + 1)))) (hc0 y).symm).trans
        (pushFieldZero_apply (I := 𝓡∂ (m + 1)) hopen.injective V (halfLineMk 0, y))
    have h2 := mfderiv_comp_apply (f := fun x : (𝓡∂ (m + 1)).boundary M => (halfLineMk 0, x)) y
      ((hloc.contMDiff _).mdifferentiableAt (by simp))
      ((mdifferentiableAt_const (c := halfLineMk 0)).prodMk (mdifferentiableAt_id (I := 𝓡 m)))
      (τ y)
    rw [mfderiv_prod_right] at h2
    refine h1.trans ?_
    rw [h0, one_smul]
    refine h2.symm.trans ?_
    exact congrArg (fun f : (𝓡∂ (m + 1)).boundary M → M =>
      (mfderiv (𝓡 m) (𝓡∂ (m + 1)) f y (τ y) : EuclideanSpace ℝ (Fin (m + 1)))) (funext hc0)

end Manifold
