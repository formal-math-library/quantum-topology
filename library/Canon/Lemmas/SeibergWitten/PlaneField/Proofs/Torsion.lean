/-
Torsion first Chern classes of the spin-c structures of three-manifolds.
-/
import Canon.Lemmas.InstantonFloer.Closed.Proofs.FrameExists
import Canon.Lemmas.MonopoleFloer.Proofs.TorsionClass
import Canon.Lemmas.MonopoleFloer.TorsionDegree
import Canon.Lemmas.FurtherNotions.DirectionClass.Generator
import Canon.Lemmas.SeibergWitten.PlaneField.FirstChernClass

/-!
# Torsion first Chern classes

Let `s` be the spin-c structure of a vector field `u` without zeros on a closed oriented
three-manifold.  Its first Chern class, in the second integral cohomology, is that of the planes
complementary to `u`.

## Main results

* `SeibergWitten.IsFirstChernClass.isOfFinAddOrder_iff_hasFlatConnection`: this class is torsion if
  and only if the determinant line of `s` has a flat connection.
* `SeibergWitten.IsFirstChernClass.isOfFinAddOrder_iff_hasTorsionChernClass`: it is torsion if and
  only if its values on all surfaces are zero.
-/

open AlgebraicTopology Manifold Set
open scoped ContDiff

namespace SeibergWitten

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] {o : Manifold.Orientation (𝓡 3) Y}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {c : singularCohomologyB ℤ Y ℤ 2}

/-- **The first Chern class is torsion** if and only if there is a flat connection. -/
theorem IsFirstChernClass.isOfFinAddOrder_iff_hasFlatConnection (hc : IsFirstChernClass o u c)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) (hu0 : ∀ x, u x ≠ 0)
    {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) :
    IsOfFinAddOrder c ↔ MonopoleFloer.HasFlatConnection he u := by
  obtain ⟨μ, hμ⟩ := FurtherNotions.DirectionClass.exists_isSphereGenerator
  have hn (x : Y) := PlaneField.exists_eq_smul_direction he (hu0 x)
  rw [MonopoleFloer.hasFlatConnection_iff_isOfFinAddOrder he o ho hu hu0
    (n := FurtherNotions.DirectionClass.directionMap he hu.continuous hu0) hn hμ]
  cases isEmpty_or_nonempty Y
  · have h (d : singularCohomologyB ℤ Y ℤ 2) : c = d := by
      obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ d
      have hfg : f = g := Subtype.ext (funext fun s =>
        isEmptyElim (SingularSimplex.toMap s (stdSimplex.vertex 0)))
      rw [hfg]
    exact iff_of_eq (congrArg _ (h _))
  · rw [(isFirstChernClass_iff he ho
      (n := FurtherNotions.DirectionClass.directionMap he hu.continuous hu0) hn hμ).1 hc]
    rfl

/-- **The first Chern class is torsion** if and only if its values on all surfaces are zero. -/
theorem IsFirstChernClass.isOfFinAddOrder_iff_hasTorsionChernClass (hc : IsFirstChernClass o u c)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))
    (hr : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u) :
    IsOfFinAddOrder c ↔ FloerAnalysis.HasTorsionChernClass o (.mk u hr) := by
  obtain ⟨e⟩ := InstantonFloer.Closed.nonempty_orientedFrame_of_compactSpace o
  rw [hc.isOfFinAddOrder_iff_hasFlatConnection hu hr.2.1 e.isFrame e.positive,
    MonopoleFloer.hasFlatConnection_iff_degree_eq_zero e.isFrame e.positive hu hr.2.1,
    MonopoleFloer.hasTorsionChernClass_mk_iff e.isFrame e.positive hu hr]

end SeibergWitten
