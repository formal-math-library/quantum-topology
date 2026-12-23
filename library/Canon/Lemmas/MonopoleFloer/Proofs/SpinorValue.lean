/-
The value of the first Chern class of a spinor bundle on a surface.
-/
import Canon.Lemmas.Checks.SeibergWitten.Proofs.SpinorChernClass
import Canon.Lemmas.MonopoleFloer.Proofs.FibreValue
import Canon.MonopoleFloer.SuturedHomology

/-!
# The first Chern class of the spinor bundle on a surface

Let `S` be a spin-c structure of a closed oriented three-manifold: a Hermitian bundle of rank two
with a Clifford multiplication.  The integer that `MonopoleFloer.HasChernValue` assigns to its class
of vector fields and to a surface is the value of the first Chern class of this bundle on the
surface.

## Main results

* `MonopoleFloer.hasChernValue_eulerStructure_iff`: the statement above.
* `Sutured.SuturedManifold.Closure.eulerStructure_mem_spincStructures_iff`: the spin-c structures
  that enter the homology of a closure of genus `g` are those with value `2g - 2` on its surface.
-/

open AlgebraicTopology Bundle Checks.SeibergWitten Manifold MonopoleFloer SeibergWitten
open ComparisonTheorems.FramingNumber (IsChernClass)
open InstantonFloer.Admissible (FibreSurface)
open scoped ContDiff Manifold

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun y : Y => TangentSpace (𝓡 3) y)}

/-- **The value of the first Chern class on a surface.**  For the class of a spin-c structure `S`
and the map to the circle of a surface `R`, the number of `HasChernValue` is the value of the first
Chern class of the spinor bundle of `S` on the class of `R` in `H₂(Y; ℤ)`. -/
theorem MonopoleFloer.hasChernValue_eulerStructure_iff (S : SpincStructure g o)
    {R : FibreSurface (𝓡 3) Y} {k : ℤ} :
    HasChernValue o S.eulerStructure R.map k ↔
      ∃ c h, IsChernClass (EuclideanSpace ℂ (Fin 2)) S.Spinor 1 c ∧ IsFibreSurfaceClass o R h ∧
        singularCohomologyB.kronecker ℤ Y ℤ 2 c h = k := by
  obtain ⟨u, hu, hs, hS, h⟩ := S.exists_hasField
  simp only [S.isChernClass_iff hs hu.2.1 hS]
  rw [h]
  exact hasChernValue_iff hu hs

/-- **The spin-c structures of a closure.**  The structures that enter the homology of a closure of
genus `g` are those whose spinor bundle has a first Chern class with the value `2g - 2` on the
surface of the closure. -/
theorem Sutured.SuturedManifold.Closure.eulerStructure_mem_spincStructures_iff {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [CompactSpace M] [T2Space M] {oM : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold oM}
    {n : ℕ} (C : γ.Closure o n) (S : SpincStructure g o) :
    S.eulerStructure ∈ C.spincStructures ↔
      ∃ c h, IsChernClass (EuclideanSpace ℂ (Fin 2)) S.Spinor 1 c ∧
        IsFibreSurfaceClass o C.fibreSurface h ∧
          singularCohomologyB.kronecker ℤ Y ℤ 2 c h = 2 * C.genus - 2 := by
  have hg : C.fibreSurface.genus = C.genus := by
    rw [genus, ← C.carrier_fibreSurface]
    rfl
  rw [← hg]
  exact hasChernValue_eulerStructure_iff S
