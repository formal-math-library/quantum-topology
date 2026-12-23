import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.Functions
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.RepresentationSections
import Canon.Lemmas.MainEquivalence.ParabolicComodules.FixedVectors
import Canon.Lemmas.MainEquivalence.ParabolicComodules.Proofs.ExteriorCharacters
import Canon.Lemmas.SatakeTheory.Unique.Proofs.CentralPullback

/-!
# Sections on a quotient from fixed vectors

Let `v` be a vector of a representation of an affine group `G` that a subgroup `P` fixes.  If it is
not zero, it gives a section of the sheaf of the representation on the quotient of the affine hull
of `G / P` that is not zero.  This applies to vectors that `P` multiplies by a power of a character,
on the quotient for the graph of the character.

## Main results

* `MainEquivalence.IsAffineQuotient.exists_section_of_fixedVector`
* `MainEquivalence.IsAffineQuotient.exists_section_of_graphHom`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  HopfAlgebra LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory SatakeTheory.CoarseFunctor
  SatakeTheory.DerivedFoundations
open scoped TensorProduct

namespace MainEquivalence

variable {k A B : Type u} [Field k] [CharZero k] [CommRing A] [HopfAlgebra k A] [CommRing B]
  [HopfAlgebra k B] [Algebra.FiniteType k B] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {π : B →ₐc[k] A} {Y Z : Prestack k}
  {θ : classifyingPoints k B ⟶ Y.obj}

attribute [local instance] preadditiveColours

/-- Vectors that a subgroup fixes give sections on the quotient. -/
theorem IsAffineQuotient.exists_section_of_fixedVector (hθ : IsClassifyingStack k B θ)
    {ζ : (ClassicalPrestack.quotient (affineAction (invariantCoaction π))).animatedPoints ⟶ Z.obj}
    {f : Z ⟶ Y} (hf : IsAffineQuotient θ (invariantCoaction π) ζ f) {V : FDComod.{u, u} k B} {v : V}
    (hv₀ : v ≠ 0) (hv : (π : B →ₐ[k] A).toLinearMap.lTensor V (V.coact v) = v ⊗ₜ 1)
    {O : ColoursQCoh hm Y} (hO : IsRepresentationClass θ (degreeZero V) (toSkeleton O)) :
    ∃ κ : 𝟙_ _ ⟶ (pullbackColourMap hm f).obj O, κ ≠ 0 := by
  obtain ⟨c, hc, -⟩ := exists_isRepresentationClass hθ
  obtain ⟨F, hF⟩ := exists_sheafClass_eq (c (inDegreeZero (functionComodule (invariantCoaction π))))
  obtain ⟨D, q, ψ, hψ⟩ := exists_hom_functionComodule hv₀ hv
  exact exists_section_ne_zero hθ (hF ▸ hc _) (hf.exists_functions hθ (hF ▸ hc _)) q hψ hO

/-- **Vectors that a subgroup multiplies by a power of a character** give sections on the quotient
for the graph of the character. -/
theorem IsAffineQuotient.exists_section_of_graphHom {H : Type u} [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] {π : H →ₐc[k] A} {g : GroupLike k A} {BG BL : Prestack k}
    {η : classifyingPoints k H ⟶ BG.obj} {ηL : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ BL.obj}
    (hη : IsClassifyingStack k H η) (hηL : IsClassifyingStack k _ ηL)
    {ζ : (ClassicalPrestack.quotient (affineAction (invariantCoaction
      (graphHom π g)))).animatedPoints ⟶ Z.obj} {f : Z ⟶ prod BG BL}
    (hf : IsAffineQuotient (productClassifyingMap η ηL) (invariantCoaction (graphHom π g)) ζ f)
    {n : ℕ} {V : FDComod.{u, u} k H} {v : V} (hv₀ : v ≠ 0)
    (hv : (π : H →ₐ[k] A).toLinearMap.lTensor V (V.coact v) = v ⊗ₜ ((g ^ n : GroupLike k A) : A))
    {O : ColoursQCoh hm (prod BG BL)} (hO : IsRepresentationClass (productClassifyingMap η ηL)
      (degreeZero (FDComod.externalTensor V (characterComodule (AddMonoidAlgebra.single (n : ℤ)
        (1 : k)) (AddMonoidAlgebra.isGroupLikeElem_single_one _)))) (toSkeleton O)) :
    ∃ κ : 𝟙_ _ ⟶ (pullbackColourMap hm f).obj O, κ ≠ 0 := by
  have : Algebra.FiniteType k (H ⊗[k] AddMonoidAlgebra k ℤ) :=
    .trans (S := H) inferInstance inferInstance
  let U := FDComod.externalTensor V (characterComodule (AddMonoidAlgebra.single (n : ℤ) (1 : k))
    (AddMonoidAlgebra.isGroupLikeElem_single_one _))
  exact hf.exists_section_of_fixedVector (isClassifyingStack_productClassifyingMap hη hηL) (V := U)
    (v := v ⊗ₜ[k] (1 : k)) (fun h => hv₀ (by simpa using congrArg (TensorProduct.rid k V) h))
    (lTensor_graphHom_coact _ (by rw [zpow_natCast]; exact hv)) hO

end MainEquivalence

end
