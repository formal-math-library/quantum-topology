import Canon.Lemmas.ClassicalLanglands.CurveBridge.LineDegree
import Canon.Lemmas.ClassicalLanglands.CurveBridge.MapOrder
import Canon.Lemmas.SatakeTheory.TorusTorsors.SectionDivisor

/-!
# The degrees of the lines of a torsor of a split torus

## Main results

* `LanglandsStatement.sectionDegree_eq_finsum_curvePoint`: the degree of a rational section as a sum
  over the points of the curve.
* `LanglandsStatement.sectionDegree_sectionFrame`: the degrees of the frames of a rational section.
* `LanglandsStatement.eq_zero_of_sum_neg`: lines of negative degree have no sections.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace AlgebraicGeometry.SplitTorus
open AlgebraicGeometry.Scheme.Modules AlgebraicSet ClassicalLanglands CurveBridge

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [IsIntegral X.left] [IsLocallyNoetherian X.left]

/-- The degree of a rational section as a sum over the points of the curve. -/
theorem sectionDegree_eq_finsum_curvePoint (L : X.left.Modules) {U : X.left.Opens} (s : Γ(L, U)) :
    L.sectionDegree X.hom s =
      ∑ᶠ p : testScheme (.of k k) ⟶ X, L.orderAt s (p.left (IsLocalRing.closedPoint k)) := by
  let _ := functionFieldAlgebra X.hom
  rw [sectionDegree_eq_finsum_place,
    ← finsum_comp_equiv ((curvePointEquiv X).trans (placeEquiv X.hom))]
  refine finsum_congr fun p ↦ ?_
  rw [Equiv.trans_apply, Equiv.symm_apply_apply, coe_curvePointEquiv]

variable {M : Type u} [AddCommGroup M] [Module.Free ℤ M] {F : SchemeTorsor (scheme k M) X}
  {U : X.left.Opens} [Nonempty U] {σ : openOver U ⟶ F.tot} {hσ : σ ≫ F.proj = openι U}
  {D : (testScheme (.of k k) ⟶ X) →₀ (M →+ ℤ)} {χ : M}
  (hD : ∀ p, (F.associatedBundle (FDComod.character k χ)).orderAt (sectionFrame F hσ χ)
    (p.left (IsLocalRing.closedPoint k)) = D p χ)
include hD

omit [Module.Free ℤ M] [Nonempty U] in
/-- The degree of the line of a character is the value of the divisor of a rational section. -/
theorem sectionDegree_sectionFrame :
    (F.associatedBundle (FDComod.character k χ)).sectionDegree X.hom (sectionFrame F hσ χ) =
      D.sum fun _ l ↦ l χ := by
  rw [sectionDegree_eq_finsum_curvePoint, finsum_congr hD]
  refine finsum_eq_sum_of_support_subset _ fun p hp ↦ ?_
  rw [Finset.mem_coe, Finsupp.mem_support_iff]
  exact fun h0 ↦ hp (DFunLike.congr_fun h0 χ)

/-- **Lines of negative degree have no sections.** -/
theorem eq_zero_of_sum_neg (h : D.sum (fun _ l ↦ l χ) < 0)
    (t : Γ(F.associatedBundle (FDComod.character k χ), ⊤)) : t = 0 := by
  by_contra ht
  have hL := hasLineFrames_associatedBundle F χ
  rw [← sectionDegree_sectionFrame hD, sectionDegree_eq_sectionDegree X.hom hL
    (isTrivializingSection_ne_zero (isTrivializingSection_sectionFrame F hσ χ)) ht,
    sectionDegree_eq_finsum_curvePoint] at h
  exact h.not_ge (finsum_nonneg fun p ↦ orderAt_nonneg hL ht trivial)

end LanglandsStatement
