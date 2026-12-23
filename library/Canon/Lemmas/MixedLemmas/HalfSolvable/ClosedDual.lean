/-
Dual cocycles on closed smooth manifolds, in the terms of topological manifolds.
-/
import Canon.Lemmas.Duality.OrientationToManifold
import Canon.Lemmas.FiniteGauge.CylinderAmplitude
import Canon.Lemmas.Manifold.HomologyIntersectionForm
import Canon.Lemmas.Manifold.HomologyIntersectionFormMap
import Canon.Lemmas.MixedLemmas.HalfSolvable.CoverOrientation

/-!
# Dual cocycles on closed smooth manifolds

A closed oriented smooth manifold of dimension `2k` is an oriented topological manifold, and a
fundamental cycle represents its orientation at every point.  Every class of `H_k` has a dual
cocycle, whose values on classes are those of the intersection form.

## Main results

* `MixedLemmas.exists_dual_of_isHomologyIntersectionForm`
-/

open AlgebraicTopology CategoryTheory Module Set Topology
open scoped Manifold

noncomputable section

namespace MixedLemmas

/-- The inclusion of the interior of a topological manifold. -/
abbrev interiorInclusion (n : ℕ) (M : Type) [TopologicalSpace M] :
    C(↥(TopManifold.manifoldInterior n M), M) :=
  ⟨Subtype.val, continuous_subtype_val⟩

section Charts

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [BoundarylessManifold I M] {n : ℕ}
  (hn : finrank ℝ E = n) (x : M)

include I hn

/-- A manifold without boundary has Euclidean charts. -/
theorem exists_euclidean_chart :
    ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ e.source := by
  obtain ⟨e, he⟩ := (Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph I x).1
    BoundarylessManifold.isInteriorPoint
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) := ContinuousLinearEquiv.ofFinrankEq (by simp [hn])
  exact ⟨e.trans L.toHomeomorph.toOpenPartialHomeomorph, ⟨he, mem_univ _⟩⟩

/-- Every point of a manifold without boundary is an interior point. -/
theorem mem_manifoldInterior : x ∈ TopManifold.manifoldInterior n M := by
  intro _
  rw [TopManifold.boundary_eq_empty_of_forall_exists_chart (exists_euclidean_chart I hn)]
  exact notMem_empty x

end Charts

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [BoundarylessManifold I M]

variable {k : ℕ} {o : Manifold.Orientation I M}
  {Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M))}

/-- **Dual cocycles on a closed manifold.** -/
theorem exists_dual_of_isHomologyIntersectionForm [T2Space M] (hk : 0 < k)
    (hQ : Manifold.IsHomologyIntersectionForm o Q) :
    ∃ o' : TopManifold.Orientation (k + k) M,
      (∀ z, Manifold.IsFundamentalCycle o
          (singularChainPush (k + k) (interiorInclusion (k + k) M) z) →
        ∀ p, relChainClass {p}ᶜ (k + k) z = (o'.toFun p).val) ∧
      ∃ μ : singularChain ↥(TopManifold.manifoldInterior (k + k) M) (k + k),
        Manifold.IsFundamentalCycle o
          (singularChainPush (k + k) (interiorInclusion (k + k) M) μ) ∧
        singularChainBoundary _ (k + k) μ = 0 ∧
        ∀ x, ∃ α : singularCocyclesB ℤ ↥(TopManifold.manifoldInterior (k + k) M) ℤ k,
          Manifold.IsHomologyIntersectionForm.IsCapClass μ α.1 x ∧
          ∀ y, singularCocycleEval ℤ k α y = Q
            ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).map
                (TopCat.ofHom (interiorInclusion (k + k) M))).hom x)
            ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).map
                (TopCat.ofHom (interiorInclusion (k + k) M))).hom y) := by
  obtain ⟨⟨μ, hμ, hsurj⟩, hval⟩ := hQ
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
  have hn : finrank ℝ E = d + 1 + (d + 1) := hμ.1
  let N := ↥(TopManifold.manifoldInterior (d + 1 + (d + 1)) M)
  let ι : C(N, M) := interiorInclusion (d + 1 + (d + 1)) M
  let j : C(M, N) := ⟨fun x => ⟨x, mem_manifoldInterior I hn x⟩, by fun_prop⟩
  let e : N ≃ₜ M := ⟨⟨ι, j, fun _ => rfl, fun _ => rfl⟩, ι.continuous, j.continuous⟩
  have hι : IsLocalHomeomorph ι := e.isLocalHomeomorph
  have hO := Manifold.isOrientation_isLocalCycleAt o hn (by omega)
    fun x => BoundarylessManifold.isInteriorPoint
  obtain ⟨o', ho'⟩ := HalfSolvable.exists_orientation_of_isOrientation (X := M) (d := d + 1 + d)
    (fun x => by
      obtain ⟨Φ, hΦ⟩ := exists_euclidean_chart I hn (e x)
      exact ⟨e.toOpenPartialHomeomorph.trans Φ, ⟨mem_univ _, hΦ⟩⟩) (hO.pullback hι)
  have hpush : singularChainPush _ ι (singularChainPush _ j μ) = μ := by
    rw [← singularChainPush_comp]
    exact singularChainPush_id _ μ
  have hmap : ∀ x, (((singularHomologyFunctor (ModuleCat.{0} ℤ) (d + 1)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom j)).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) (d + 1)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ι)).hom x) = x := fun x => by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← Functor.map_comp, ← TopCat.ofHom_comp]
    show (((singularHomologyFunctor (ModuleCat.{0} ℤ) (d + 1)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (𝟙 (TopCat.of N))).hom x = x
    rw [CategoryTheory.Functor.map_id]
    rfl
  refine ⟨o', fun z hz p => ho' z p (pullbackOrientation_of_push Subtype.val_injective
      (hz.2.2 _ BoundarylessManifold.isInteriorPoint)), singularChainPush _ j μ,
    hpush.symm ▸ hμ, ?_, fun x => ?_⟩
  · rw [singularChainBoundary_singularChainPush, hμ.boundary_eq_zero, map_zero]
  · obtain ⟨α, hα⟩ := hsurj ((((singularHomologyFunctor (ModuleCat.{0} ℤ) (d + 1)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ι)).hom x)
    refine ⟨singularCocycleMap ℤ ℤ (d + 1) ι ⟨α.1, α.2.2⟩, ?_, fun y => ?_⟩
    · have h1 : singularCochainMap ℤ ℤ (d + 1) j
          (singularCochainMap ℤ ℤ (d + 1) ι α.1) = α.1 := by
        rw [← LinearMap.comp_apply, ← singularCochainMap_comp]
        exact LinearMap.congr_fun (singularCochainMap_id ..) α.1
      have h2 := Manifold.IsHomologyIntersectionForm.IsCapClass.map j
        (α := singularCochainMap ℤ ℤ (d + 1) ι α.1) (h1.symm ▸ hα)
      rw [hmap] at h2
      exact h2
    · obtain ⟨β, hβ⟩ := hsurj ((((singularHomologyFunctor (ModuleCat.{0} ℤ) (d + 1)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ι)).hom y)
      rw [hval μ α β _ _ hμ hα hβ, hβ.eq_singularCocycleEval ⟨α.1, α.2.2⟩]
      exact singularCohomologyB.kronecker_map (R := ℤ) ι
        (Submodule.Quotient.mk (⟨α.1, α.2.2⟩ : singularCocyclesB ℤ M ℤ (d + 1))) y

end MixedLemmas
