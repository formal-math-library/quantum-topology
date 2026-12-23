import Canon.Lemmas.LanglandsTheory.CartanPosition.Section
import Canon.MainEquivalence.DiscFrame

/-!
# Bundles over algebraically closed fields have frames on discs

Let `L` be an algebraically closed extension of the ground field of a curve.  A bundle on the curve
over `L` has frames on the discs at all points over the ground field.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_discFrame_field`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite TensorProduct
open ClassicalLanglands LanglandsTheory LanglandsStatement
open scoped PowerSeries

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  {L : Type u} [Field L] [IsAlgClosed L] [Algebra k L]

/-- A torsor on the disc over an algebraically closed field has a section. -/
theorem exists_section_discOver (P : SchemeTorsor (hopfGroup k H) (discOver k L)) :
    ∃ s : discOver k L ⟶ P.tot, s ≫ P.proj = 𝟙 _ := by
  obtain ⟨A, _, _, _, _, ρ, hρ, i, hi⟩ := P.exists_isModel
  have := hi.isTorsor.smooth
  have := hi.isTorsor.faithfullyFlat
  let _ : Algebra L⟦X⟧ L := PowerSeries.constantCoeff.toAlgebra
  obtain ⟨z⟩ : Nonempty (L ⊗[L⟦X⟧] A →ₐ[L] L) := by
    have : Nontrivial (L ⊗[L⟦X⟧] A) := Module.FaithfullyFlat.rTensor_nontrivial L⟦X⟧ A L
    exact exists_algHom_of_finiteType
  let p : A →+* L :=
    z.toRingHom.comp (Algebra.TensorProduct.includeRight : A →ₐ[L⟦X⟧] L ⊗[L⟦X⟧] A).toRingHom
  obtain ⟨q, hq⟩ := PowerSeries.exists_map_comp (R := L) (R' := L) p fun f => by
    refine (congrArg z ((AlgHom.commutes
      (Algebra.TensorProduct.includeRight : A →ₐ[L⟦X⟧] L ⊗[L⟦X⟧] A) f).trans
      (Algebra.TensorProduct.algebraMap_apply f))).trans ?_
    exact z.commutes (algebraMap L⟦X⟧ L f)
  have hq' (s : L⟦X⟧) : q (algebraMap L⟦X⟧ A s) = s := (hq s).trans (by simp)
  let σ : A →ₐ[k] L⟦X⟧ :=
    { q with
      commutes' := fun c => by
        change q (algebraMap k A c) = _
        rw [IsScalarTower.algebraMap_apply k L⟦X⟧ A]
        exact hq' _ }
  exact ⟨algHomEquivSpec σ ≫ i.inv, (Category.assoc _ _ _).trans
    ((congrArg (algHomEquivSpec σ ≫ ·) hi.inv_proj).trans ((algHomEquivSpec_comp _ _).symm.trans
      ((congrArg algHomEquivSpec (AlgHom.ext hq')).trans (algHomEquivSpec_id (k := k)))))⟩

variable {X : Over (Spec (CommRingCat.of k))} {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)}

/-- **Frames on discs** over an algebraically closed field. -/
theorem nonempty_discFrame_field (ht : IsUniformizerAt x t)
    (T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k L)))) :
    Nonempty (DiscFrame ht (⟨.of k L, T⟩ : BunPoint X (hopfGroup k H))) := by
  obtain ⟨s, hs⟩ := exists_section_discOver (T.pullback (discMapOver ht L))
  exact ⟨⟨s ≫ T.pullbackFst _, (Category.assoc _ _ _).trans ((congrArg (s ≫ ·)
    (T.pullbackFst_proj _)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hs).trans (Category.id_comp _))))⟩⟩

end SatakeTheory.MainEquivalence
