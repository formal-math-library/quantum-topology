/-
Seifert fibred manifolds covered by the plane times the circle are irreducible.
-/
import Canon.Lemmas.Manifold3.IrreducibleQuotientCovering
import Canon.Lemmas.NormalSurfaces.SeifertClass.Cover

/-!
# Irreducibility from the cover of the subgroup of the fibre

Spheres in the plane times the circle bound balls, by Alexander's theorem in its universal cover.
So a Seifert fibred manifold with a cover by the plane times the circle, that is, with infinite
orbifold group, is irreducible.

## Main results

* `Manifold3.isIrreducible_complex_prod_circle`: the plane times the circle is irreducible.
* `NormalSurfaces.SeifertClass.FibreCover.isIrreducible`: so is the manifold under a fibre cover.
-/

open Topology Metric Set

namespace Manifold3

/-- The covering of the plane times the circle by `(ℝ × ℝ) × ℝ`, as a quotient by translations. -/
theorem isAddQuotientCoveringMap_plane_prod_circle :
    IsAddQuotientCoveringMap (Prod.map id Circle.exp : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × Circle)
      ((⊥ : AddSubgroup (ℝ × ℝ)).prod (AddSubgroup.zmultiples (2 * Real.pi))) :=
  (isAddQuotientCoveringMap_id_bot (ℝ × ℝ)).prodMap Circle.isAddQuotientCoveringMap_exp

/-- The plane times the circle is irreducible. -/
theorem isIrreducible_complex_prod_circle : IsIrreducible (ℂ × Circle) := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  refine fun c hc => forall_bicollar_exists_ball_of_homeomorph
    (Complex.equivRealProdCLM.toHomeomorph.symm.prodCongr (Homeomorph.refl Circle))
    (fun c' hc' => exists_ball_of_bicollar_of_isAddQuotientCoveringMap
      isAddQuotientCoveringMap_plane_prod_circle
      (forall_bicollar_exists_ball_of_homeomorph euclideanHomeomorphProd
        fun _ h => Schoenflies.exists_ball_of_bicollar hrank h) hc') c hc

end Manifold3

namespace NormalSurfaces.SeifertClass

/-- A Hausdorff space with a cover of the subgroup of the fibre by the plane times the circle is
irreducible. -/
theorem FibreCover.isIrreducible {M : Type*} [TopologicalSpace M] [T2Space M]
    {S : Manifold3.SeifertFibration M} {G : Type*} [Group G] (P : FibreCover S G) :
    Manifold3.IsIrreducible M :=
  letI := P.action
  Manifold3.IsIrreducible.of_isQuotientCoveringMap P.isQuotientCoveringMap
    Manifold3.isIrreducible_complex_prod_circle

end NormalSurfaces.SeifertClass
