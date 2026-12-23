import Canon.Lemmas.MicrolocalSheaf.Estimates.Projection
import Canon.Lemmas.MicrolocalSheaf.Manifold.ConstantSheaf
import Canon.Lemmas.MicrolocalSheaf.Manifold.Diagonal

/-!
# The micro-support of the constant sheaf

A constant sheaf on a normed space is the inverse image of one on a point, so its micro-support
lies in the zero section. By charts the same holds on manifolds, and the micro-support of `k_Δ`
lies in the conormal bundle of the diagonal.

## Main results

* `MicrolocalSheaf.microSupport_constant_subset`.
* `MicrolocalSheaf.microSupport_diagonalConstantSheaf_subset_conormalBundle`.
-/

universe w u

open CategoryTheory TopologicalSpace Set
open TopCat.Sheaf.Microlocal
open scoped Manifold ContDiff

noncomputable section

namespace MicrolocalSheaf

variable (k : Type u) [Ring k]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]

/-- The micro-support of a constant sheaf on a product with a point lies in the zero section. -/
theorem microSupport_constant_subset_of_subsingleton {N V : Type u} [NormedAddCommGroup N]
    [NormedSpace ℝ N] [Subsingleton N] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (A : ModuleCat.{u} k) :
    microSupport 𝓘(ℝ, N × V) ((DerivedCategory.singleFunctor _ 0).obj
      (constantSheafObj k (TopCat.of (N × V)) A)) ⊆ {p | p.2 = 0} := by
  intro q hq
  let F : DPlus k (TopCat.of N) :=
    ⟨(DerivedCategory.singleFunctor _ 0).obj (constantSheafObj k (TopCat.of N) A), 0,
      (inferInstance : DerivedCategory.IsGE _ 0)⟩
  have h : q ∈ microSupport 𝓘(ℝ, N × V)
      (DerivedCategory.Plus.ι.obj ((inverseImagePlus k (fstProj N V)).obj F)) :=
    (microSupport_congr (I := 𝓘(ℝ, N × V))
      (derivedInverseImageConstantIso k (fstProj N V) A)).symm.subset hq
  obtain ⟨p, -, -, hp⟩ := microSupport_inverseImage_fst_subset h
  show (q.2 : N × V →L[ℝ] ℝ) = 0
  rw [hp]
  refine ContinuousLinearMap.ext fun v => ?_
  have key : ∀ η : N →L[ℝ] ℝ, η v.1 = 0 := fun η => by
    rw [Subsingleton.elim v.1 0, map_zero]
  exact key p.2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The micro-support of a constant sheaf of a manifold lies in the zero section. -/
theorem microSupport_constant_subset (A : ModuleCat.{u} k) :
    microSupport 𝓘(ℝ, E) ((DerivedCategory.singleFunctor _ 0).obj
      (constantSheafObj k (TopCat.of M) A)) ⊆ {p | p.2 = 0} :=
  microSupport_constant_subset_of_model k
    (ContinuousLinearEquiv.ofFinrankEq (by simp) :
      (EuclideanSpace ℝ (ULift.{u} (Fin 0)) ×
        EuclideanSpace ℝ (ULift.{u} (Fin (Module.finrank ℝ E)))) ≃L[ℝ] E)
    A (microSupport_constant_subset_of_subsingleton k A)

/-- The micro-support of `k_Δ` lies in the conormal bundle of the diagonal. -/
theorem microSupport_diagonalConstantSheaf_subset_conormalBundle [T2Space M] :
    microSupport (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (diagonalConstantSheaf k M) ⊆
      Manifold.conormalBundle (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) fun x : M => (x, x) := by
  have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (by simp)
  exact microSupport_diagonalConstantSheaf_subset k M
    (microSupport_constant_subset k (ModuleCat.of k k))

end MicrolocalSheaf
