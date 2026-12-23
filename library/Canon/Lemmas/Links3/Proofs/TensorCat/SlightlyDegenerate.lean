import Canon.Lemmas.SharedLemmasB.SuperVectorCategory
import Canon.Lemmas.TensorCat.SlightlyDegenerate
import Canon.Lemmas.TensorCat.SubcategoryCentralizer
import Canon.Other.Proofs.Category.SuperVector

/-!
# Slightly degenerate braided fusion categories: the two definitions agree

`TensorCat.IsSlightlyDegenerate k C` asks that the Müger centre be braided equivalent to the
category of super vector spaces; `Canon.HasSuperVectorMuegerCentre C` asks of the Müger centre only
that its simple objects be the unit object and one fermion. The two agree for every braided fusion
category over an algebraically closed field in which `2` is not zero.
-/

universe w v u

namespace Published3.Links

open CategoryTheory MonoidalCategory TensorCat

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C]

/-- A braided fusion category over an algebraically closed field with `2 ≠ 0` is slightly
degenerate exactly when its transparent simple objects are the unit object and one fermion. -/
theorem hasSuperVectorMuegerCentre_iff (h2 : (2 : k) ≠ 0) :
    Canon.HasSuperVectorMuegerCentre C ↔ IsSlightlyDegenerate k C := by
  have h1 : Simple (𝟙_ C) := IsFusion.simple_unit k C
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
  constructor
  · rintro ⟨f, hf, hfc, hall⟩
    have : IsFusion k (mugerCenter C).FullSubcategory :=
      IsThickMonoidal.isFusion_fullSubcategory k _
    have hs (X : (mugerCenter C).FullSubcategory) : Simple X ↔ Simple X.obj :=
      SemisimpleAbelian.simple_fullSubcategory_iff (k := k) _ X
    have hf1 : IsEmpty (f ≅ 𝟙_ C) := by
      refine ⟨fun e => ?_⟩
      have hβ : (β_ (𝟙_ C) (𝟙_ C)).hom = -𝟙 _ := braiding_self_eq_neg_id_of_iso e.symm hf.3
      rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id, eq_neg_iff_add_eq_zero,
        ← two_smul k, smul_eq_zero] at hβ
      have : Simple (𝟙_ C ⊗ 𝟙_ C) := Simple.of_iso (λ_ (𝟙_ C))
      exact hβ.elim h2 (id_nonzero (𝟙_ C ⊗ 𝟙_ C))
    obtain ⟨t⟩ := hf.2
    let ψ : (mugerCenter C).FullSubcategory := ⟨f, hfc⟩
    have hψ1 : IsEmpty (ψ ≅ 𝟙_ _) := ⟨fun e => hf1.false ((mugerCenter C).ι.mapIso e)⟩
    have hψβ : (β_ ψ ψ).hom = -𝟙 (ψ ⊗ ψ) := ObjectProperty.hom_ext _ hf.3
    refine (SharedLemmasB.SuperVectorCategory.isBraidedEquivalent_superVec ((hs ψ).2 hf.1) hψ1
      ⟨(mugerCenter C).isoMk t⟩ hψβ fun Y hY => ?_).symm
    exact (hall Y.obj ((hs Y).1 hY) Y.property).imp (·.map (mugerCenter C).isoMk)
      (·.map (mugerCenter C).isoMk)
  · intro h
    obtain ⟨δ, hδ, hδs, hβ, e, -, hall⟩ := h.exists_simple_fermion
    exact ⟨δ, ⟨hδs, e, hβ⟩, hδ, fun X hX hXc => hall X hXc hX⟩

end Published3.Links
