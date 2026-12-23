import Canon.Lemmas.AlgebraicGeometry.RepresentableLocal.AffineSpaceSmooth
import Canon.Lemmas.LanglandsStatement.Satake.FrameChartPoints
import Canon.Lemmas.SatakeTheory.CompactDeRham.Cell

/-!
# Compactly supported cohomology of affine subspaces

In an open piece of a smooth proper variety that is an affine space of dimension `n`, the subspace
where `m` of the coordinates vanish is a cell of codimension `m`, so in the structure module it has
compactly supported cohomology in degree `n - 2 m` only, one-dimensional.

## Main results

* `SatakeTheory.isCellChart_image`
* `SatakeTheory.rank_compactDeRham_subspace`
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement

noncomputable section

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt sectionsAlgebra

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {Z : Set X.left} {n m : ℕ}
  (i : Spec (.of (MvPolynomial (Fin n) k)) ⟶ X.left) [IsOpenImmersion i]
  (hi : i ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin n) k))))
  (e : Fin m ↪ Fin n) (h : Z = i '' {z | ∀ a, MvPolynomial.X (e a) ∈ z.asIdeal})

include hi h

/-- A coordinate subspace of an affine space in a scheme is a cell. -/
theorem isCellChart_image : IsCellChart X Z m := by
  refine ⟨_, isAffineOpen_opensRange i, n, .ofMvPolynomial (chartSectionsAlgEquiv i hi),
    CoordinateSystem.bijective_aeval_ofMvPolynomial _, e, h.trans (Set.ext fun x => ?_)⟩
  have key : ∀ z a, i z ∈ X.left.basicOpen ((CoordinateSystem.ofMvPolynomial
      (chartSectionsAlgEquiv i hi)).coord (e a)) ↔ MvPolynomial.X (e a) ∉ z.asIdeal :=
    fun z a => by
      rw [CoordinateSystem.ofMvPolynomial_coord, chartSectionsAlgEquiv_apply,
        mem_basicOpen_chartSections_iff]
  simp only [Set.mem_sdiff, Set.mem_iUnion, not_exists]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, rfl⟩, fun a => by rw [SetLike.mem_coe, key]; exact not_not.2 (hz a)⟩
  · rintro ⟨⟨z, rfl⟩, hz⟩
    exact ⟨z, fun a => not_not.1 ((key z a).not.1 (hz a)), rfl⟩

/-- It lies in the part of the dimension of the affine space. -/
theorem image_subset_dimensionLocus : Z ⊆ dimensionLocus X n := by
  have hs : SmoothOfRelativeDimension n (i ≫ X.hom) := by
    rw [hi, HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n), CommRingCat.hom_ofHom]
    refine RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap _).2 ?_)
    simpa using Algebra.isStandardSmoothOfRelativeDimension_mvPolynomial k (Fin n)
  have hU : i.opensRange ≤ dimensionLocus X n :=
    le_sSup (show SmoothOfRelativeDimension n (i.opensRange.ι ≫ X.hom) from by
      rw [← i.isoOpensRange_inv_comp, Category.assoc]
      simpa using smoothOfRelativeDimension_comp (n := 0) (m := n) i.isoOpensRange.inv (i ≫ X.hom))
  exact h.subset.trans ((Set.image_subset_range _ _).trans hU)

/-- **The compactly supported cohomology of an affine subspace** of codimension `m` in an affine
space of dimension `n` is a line in degree `n - 2 m` and zero in all others. -/
theorem rank_compactDeRham_subspace [CharZero k] [IsAlgClosed k] [Smooth X.hom] [IsProper X.hom]
    (hZ : IsLocallyClosed Z) (j : ℤ) :
    Module.rank k ((compactDeRham X hZ j).obj (structureModule X)) =
      if j = n - 2 * m then 1 else 0 := by
  obtain ⟨h₁, h₂⟩ := (isCellChart_image i hi e h).finrank_compactDeRham hZ
    (image_subset_dimensionLocus i hi e h) j
  rw [← Module.finrank_eq_rank, h₂]
  split_ifs <;> simp

end SatakeTheory

end
