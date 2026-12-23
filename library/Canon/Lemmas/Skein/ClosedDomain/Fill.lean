/-
The filling map on the classes of the curves of the punctured surface.
-/
import Canon.Lemmas.Surface.NormalCurve.SubSystem
import Canon.Lemmas.Surface.NormalCurveDisc
import Canon.Lemmas.Skein.FiniteGeneration.Reduction
import Canon.Lemmas.Skein.MulticurveBasis

/-!
# The filling map on classes of curves

Let `U` be an open subset of an oriented surface `S`, for instance `S` without finitely many
punctures.  The inclusion induces a homomorphism `Skein.SkeinAlgebra.inclOpens` from the skein
algebra of `U` to the skein algebra of `S`.  It sends the class of a finite disjoint union of
smooth simple closed curves of `U`, framed vertically, to the class of the same subset of `S`.

## Main results

* `Skein.SkeinAlgebra.inclOpens_curveClass_of_isCurveSystem`: the statement for the union of
  the curves of a curve system of `U`.
* `Skein.SkeinAlgebra.inclOpens_curveClass_of_isNormalCurve`: the statement for a subset of `U`
  in normal position with respect to an ideal triangulation of `U`.
-/

open scoped Manifold ContDiff
open TopologicalSpace Set

noncomputable section

namespace Skein

open Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {F E : Type*}

/-- The homomorphism induced by the inclusion of an open subset sends the class of the union of
the curves of a curve system of the open subset to the class of the same subset of the
surface. -/
theorem SkeinAlgebra.inclOpens_curveClass_of_isCurveSystem
    (o : Manifold.Orientation (𝓡∂ 2) S) (R : Type*) [CommRing R] (A : Rˣ) {U : Opens S} {n : ℕ}
    {γ : Fin n → ℝ → U} (hγ : IsCurveSystem γ) :
    SkeinAlgebra.inclOpens o R A U (curveClass (o.restrictOpens U) R A (⋃ i, range (γ i))) =
      curveClass o R A (Subtype.val '' ⋃ i, range (γ i)) := by
  have hγS : IsCurveSystem fun i t => (γ i t : S) := hγ.coe_opens
  obtain ⟨L, hL, -⟩ := exists_framedLink_isFramingOf_prod_Icc
    (fun i => hγ.isSmoothSimpleClosedCurve i) hγ.pairwise_disjoint_range
  obtain ⟨L', hL', -⟩ := exists_framedLink_isFramingOf_prod_Icc
    (fun i => hγS.isSmoothSimpleClosedCurve i) hγS.pairwise_disjoint_range
  rw [image_val_iUnion_range, curveClass_eq_mk_of_coe_eq (o.restrictOpens U) R A hL,
    curveClass_eq_mk_of_coe_eq o R A hL']
  refine SkeinModule.map_prodMap_id_mk_of_coe_eq contMDiff_subtype_val Subtype.val_injective
    (o.restrictOpens_preserves U) ?_
  rw [hL, hL', ← image_val_iUnion_range]
  ext ⟨x, s⟩
  simp only [mem_prod, mem_image, Prod.map_apply, id_eq, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hs⟩
    exact ⟨y, s, ⟨hy, hs⟩, rfl, rfl⟩
  · rintro ⟨y, s', ⟨hy, hs⟩, rfl, rfl⟩
    exact ⟨⟨y, hy, rfl⟩, hs⟩

/-- **The filling map on normal curves.**  The homomorphism induced by the inclusion of an open
subset `U` of the surface `S` sends the class of a subset of `U` in normal position with respect
to an ideal triangulation of `U` to the class of the same subset of `S`. -/
theorem SkeinAlgebra.inclOpens_curveClass_of_isNormalCurve
    (o : Manifold.Orientation (𝓡∂ 2) S) (R : Type*) [CommRing R] (A : Rˣ) {U : Opens S}
    {lam : IdealTriangulation U F E} {C : Set U} {k : E → ℤ} (hC : lam.IsNormalCurve C k) :
    SkeinAlgebra.inclOpens o R A U (curveClass (o.restrictOpens U) R A C) =
      curveClass o R A (Subtype.val '' C) := by
  obtain ⟨n, γ, hγ, rfl, -⟩ := hC
  exact SkeinAlgebra.inclOpens_curveClass_of_isCurveSystem o R A hγ.toIsCurveSystem

end Skein
