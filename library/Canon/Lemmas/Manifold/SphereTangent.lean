/-
Tangent spaces of the unit sphere: bases with prescribed images, and the antipodal map.
-/
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tangent vectors of the unit sphere

Lemmas on the derivative `dι` of the inclusion `ι` of the unit sphere of
`EuclideanSpace ℝ (Fin (n + 1))` into the ambient space.
-/

open scoped Manifold Topology
open Module

namespace Manifold

/-- Every linearly independent family of `n` vectors orthogonal to a point `x` of the unit
sphere `Sⁿ` is the image, under the derivative of the inclusion of the sphere, of a basis of
the tangent space at `x`. -/
theorem exists_basis_tangentSpace_sphere (n : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (w : Fin n → EuclideanSpace ℝ (Fin (n + 1))) (hw : LinearIndependent ℝ w)
    (hwx : ∀ j, inner ℝ (x : EuclideanSpace ℝ (Fin (n + 1))) (w j) = 0) :
    ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (TangentSpace (𝓡 n) x),
      ∀ j : Fin n, mvfderiv (𝓡 n) (Subtype.val :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))) x
          (b (finCongr finrank_euclideanSpace_fin.symm j)) = w j := by
  classical
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  have : FiniteDimensional ℝ (TangentSpace (𝓡 n) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
  have hrange : (mvfderiv (𝓡 n) (Subtype.val :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))) x).range =
      (Submodule.span ℝ {(x : EuclideanSpace ℝ (Fin (n + 1)))})ᗮ :=
    range_mvfderiv_subtypeVal x
  have hmem : ∀ j, w j ∈ (mvfderiv (𝓡 n) (Subtype.val :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))) x).range := by
    intro j
    rw [hrange]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 (hwx j)
  choose u hu using hmem
  have huli : LinearIndependent ℝ fun i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))) =>
      u ((finCongr finrank_euclideanSpace_fin.symm).symm i) := by
    have h1 : LinearIndependent ℝ u := by
      refine LinearIndependent.of_comp (mvfderiv (𝓡 n) (Subtype.val :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
          EuclideanSpace ℝ (Fin (n + 1))) x).toLinearMap ?_
      have h2 : (mvfderiv (𝓡 n) (Subtype.val :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
            EuclideanSpace ℝ (Fin (n + 1))) x).toLinearMap ∘ u = w := funext hu
      rw [h2]
      exact hw
    exact h1.comp _ (finCongr finrank_euclideanSpace_fin.symm).symm.injective
  have hcard : Fintype.card (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) =
      finrank ℝ (TangentSpace (𝓡 n) x) := by
    rw [Fintype.card_fin]
    rfl
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' _ huli hcard, fun j => ?_⟩
  have h3 : basisOfLinearIndependentOfCardEqFinrank' _ huli hcard
      (finCongr finrank_euclideanSpace_fin.symm j) = u j := by
    simp [basisOfLinearIndependentOfCardEqFinrank']
  rw [h3]
  exact hu j

/-- At the point `e₀ = (1, 0, …, 0)` of the unit sphere `Sⁿ` there is a basis of the tangent
space whose image under the derivative of the inclusion is `e₁, …, eₙ`, in this order. -/
theorem exists_basis_mvfderiv_coe_sphere_eq_single (n : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (hx : (x : EuclideanSpace ℝ (Fin (n + 1))) = EuclideanSpace.single 0 1) :
    ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (TangentSpace (𝓡 n) x),
      ∀ j : Fin n, mvfderiv (𝓡 n) (Subtype.val :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))) x
          (b (finCongr finrank_euclideanSpace_fin.symm j)) = EuclideanSpace.single j.succ 1 := by
  refine exists_basis_tangentSpace_sphere n x (fun j => EuclideanSpace.single j.succ 1) ?_ ?_
  · have h := ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.linearIndependent).comp
      Fin.succ (Fin.succ_injective n)
    have h' : ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis : Fin (n + 1) →
        EuclideanSpace ℝ (Fin (n + 1))) ∘ Fin.succ = fun j : Fin n =>
          EuclideanSpace.single j.succ 1 := by
      funext j
      simp
    rw [h'] at h
    exact h
  · intro j
    rw [hx]
    simp [EuclideanSpace.inner_single_left, Fin.succ_ne_zero]

/-- The derivative of a continuous linear map composed with a differentiable map from a
manifold into a normed space is the linear map composed with the derivative. -/
theorem mvfderiv_clm_comp {E H M F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) {g : M → F} {x : M} (hg : MDifferentiableAt I 𝓘(ℝ, F) g x) :
    mvfderiv I (fun y => L (g y)) x = L.comp (mvfderiv I g x) := by
  have h1 : HasMFDerivAt I 𝓘(ℝ, G) (fun y => L (g y)) x
      ((L : F →L[ℝ] G).comp (mfderiv I 𝓘(ℝ, F) g x)) :=
    HasMFDerivAt.comp x L.hasFDerivAt.hasMFDerivAt hg.hasMFDerivAt
  ext v
  simp only [mvfderiv, h1.mfderiv]
  rfl

/-- Chain rule for the derivative of a map into a normed space composed with a map of
manifolds. -/
theorem mvfderiv_comp_mfderiv {E H M E' H' M' F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : M' → F} {f : M → M'} {x : M}
    (hg : MDifferentiableAt I' 𝓘(ℝ, F) g (f x)) (hf : MDifferentiableAt I I' f x) :
    mvfderiv I (g ∘ f) x = (mvfderiv I' g (f x)).comp (mfderiv I I' f x) := by
  ext v
  simp only [mvfderiv, mfderiv_comp x hg hf]
  rfl

/-- If a differentiable self-map `f` of the unit sphere is the restriction of a continuous
linear map `L` of the ambient space, then the derivative of the inclusion carries the
derivative of `f` to `L`: `dι (df v) = L (dι v)`. -/
theorem mvfderiv_coe_sphere_mfderiv_of_linear (n : ℕ)
    (L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (hf : ∀ y, (f y : EuclideanSpace ℝ (Fin (n + 1))) = L y)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (hfx : MDifferentiableAt (𝓡 n) (𝓡 n) f x) (v : TangentSpace (𝓡 n) x) :
    mvfderiv (𝓡 n) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        EuclideanSpace ℝ (Fin (n + 1))) (f x) (mfderiv (𝓡 n) (𝓡 n) f x v) =
      L (mvfderiv (𝓡 n) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        EuclideanSpace ℝ (Fin (n + 1))) x v) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  have hι : ∀ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      MDifferentiableAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (Subtype.val :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))) y :=
    fun y => (contMDiff_coe_sphere (m := 1) y).mdifferentiableAt one_ne_zero
  have h1 := mvfderiv_comp_mfderiv (hι (f x)) hfx
  have h2 : (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      EuclideanSpace ℝ (Fin (n + 1))) ∘ f =
      fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
        L (y : EuclideanSpace ℝ (Fin (n + 1))) :=
    funext hf
  rw [h2, mvfderiv_clm_comp L (hι x)] at h1
  exact (congrArg (fun T : TangentSpace (𝓡 n) x →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) => T v)
    h1).symm

end Manifold
