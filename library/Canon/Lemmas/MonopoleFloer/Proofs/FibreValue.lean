/-
The value of the first Chern class of a spin-c structure on a surface.
-/
import Canon.Lemmas.FloerAnalysis.SpinPairing.Proofs.PositiveFrame
import Canon.Lemmas.HeegaardFloer.DomainClass.Proofs.ChernPairing
import Canon.Lemmas.MonopoleFloer.FibreValue
import Canon.Lemmas.FurtherNotions.DirectionClass.Generator
import Canon.Lemmas.FurtherProofs.MonopoleKnot.ChernValue
import Canon.Lemmas.SeibergWitten.PlaneField.FirstChernClass

/-!
# The value of the first Chern class on a surface

Let `R` be a closed oriented surface in a closed oriented three-manifold `Y`, the fibre of a map to
the circle, and let `s` be a spin-c structure of `Y`.  The number `⟨c₁(s), [R]⟩` by which Kronheimer
and Mrowka, *Knots, sutures, and excision*, select the structures of `HM(Y | R)` is the one of
`MonopoleFloer.HasChernValue`.

## Main results

* `MonopoleFloer.hasChernValue_iff`: the statement above.
-/

open AlgebraicTopology Manifold Module Set SeibergWitten
open InstantonFloer.Admissible (FibreSurface)
open FurtherNotions.DirectionClass
open scoped Manifold ContDiff

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {R : FibreSurface (𝓡 3) Y}

/-- **The value of the first Chern class on a surface.**  Let `s` be the spin-c structure of a
smooth vector field `u` without zeros.  Then `HasChernValue` holds for `s`, the map to the circle of
the surface `R` and the integer `k` exactly when `k` is the value of the first Chern class of `s`,
that of the planes complementary to `u`, on the class of `R` in `H₂(Y; ℤ)`. -/
theorem hasChernValue_iff {u : (x : Y) → TangentSpace (𝓡 3) x}
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    (hus : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) {k : ℤ} :
    HasChernValue o (.mk u hu) R.map k ↔ ∃ c h, IsFirstChernClass o u c ∧
      IsFibreSurfaceClass o R h ∧ singularCohomologyB.kronecker ℤ Y ℤ 2 c h = k := by
  obtain ⟨e, he, ho⟩ := FloerAnalysis.SpinPairing.exists_positive_frame o
  obtain ⟨μ, hμ⟩ := exists_isSphereGenerator
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq μ
  let n := directionMap he hus.continuous hu.2.1
  have hc {c} := isFirstChernClass_iff (c := c) he ho (n := n)
    (fun x => PlaneField.exists_eq_smul_direction he (hu.2.1 x)) hμ
  have key {h} (hh : IsFibreSurfaceClass o R h) : (singularCohomologyB.kronecker ℤ Y ℤ 2
      (singularCohomologyB.map ℤ ℤ 2 n (Submodule.Quotient.mk φ) -
        singularCohomologyB.map ℤ ℤ 2 (PlaneField.antipode.comp n) (Submodule.Quotient.mk φ)) h :
          ℝ) = 2 * IsTuraevClass.degree o he R.map u := by
    rw [hh.degree_eq he hus hu.2.1 hμ]
    obtain ⟨F, _, _, _, _, _, oF, ι, z, -, -, -, -, -, hz, rfl⟩ := hh
    have h0 : singularChainBoundary Y 2 (singularChainPush 2 ι z) = 0 := by
      rw [singularChainBoundary_singularChainPush, hz.boundary_eq_zero, map_zero]
    have h1 := (kronecker_mk_cycleClass_symm
      (singularCocycleMap ℤ ℤ 2 (PlaneField.antipode.comp n) φ) _ h0).trans
        ((HeegaardFloer.linearCombination_singularCochainMap_neg n
          (mem_singularCocycles.1 φ.2) h0).trans (congrArg Neg.neg
            (kronecker_mk_cycleClass_symm (singularCocycleMap ℤ ℤ 2 n φ) _ h0).symm))
    rw [map_sub]
    refine (congrArg (fun a : ℤ => ((_ - a : ℤ) : ℝ)) h1).trans ?_
    rw [sub_neg_eq_add, Int.cast_add, two_mul]
    rfl
  constructor
  · intro h
    obtain ⟨y, hy⟩ := exists_isFibreSurfaceClass o R
    refine ⟨_, y, hc.2 rfl, hy, Int.cast_injective (α := ℝ) ?_⟩
    rw [key hy, FurtherProofs.MonopoleKnot.hasChernValue_eq_degree h he ho hu rfl hus]
  · rintro ⟨c, y, hcu, hy, rfl⟩
    obtain rfl := hc.1 hcu
    exact ⟨e, he, u, hu, ho, rfl, hus, R.2.2.1, R.2.2.2.1, key hy⟩

end MonopoleFloer
