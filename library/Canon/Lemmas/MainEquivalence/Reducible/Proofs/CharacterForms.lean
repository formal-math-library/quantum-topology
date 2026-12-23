import Canon.Lemmas.MainEquivalence.Reducible.Proofs.HighestForms
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LeviCharacters

/-!
# Forms on the characters of a parabolic subgroup

Forms on the products of the powers of a character of a parabolic subgroup with the representations
of the multiples of a highest weight: that of degree zero is an isomorphism, and that of degree one
is an isomorphism on the highest part.

## Main results

* `SatakeTheory.MainEquivalence.isIso_of_ne_zero_of_iso_unit`: forms on the unit.
* `SatakeTheory.MainEquivalence.exists_highestForms`
-/

noncomputable section

universe u

open CategoryTheory Limits InfinityCat DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral LanglandsSpectral.RankOne MonoidalCategory SatakeTheory.CoarseFunctor HopfAlgebra
  SatakeTheory.Tori _root_.MainEquivalence Functor.OplaxMonoidal Functor.LaxMonoidal

namespace SatakeTheory.MainEquivalence

attribute [local instance] preadditiveColours

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {B : Type u} [CommRing B] [HopfAlgebra k B]
  [Algebra.FiniteType k B] {BM : Prestack k} {ηM : classifyingPoints k B ⟶ BM.obj} {G' : _}
  (hG' : IsRealisation ηM G')

include hG' in
/-- Forms on objects that are the unit are isomorphisms or zero. -/
theorem isIso_of_ne_zero_of_iso_unit {A : ColoursQCoh hm BM} (e : A ≅ 𝟙_ _) {φ : A ⟶ 𝟙_ _}
    (hφ : φ ≠ 0) : IsIso φ := by
  have := hG'.full_sheaves
  have hz (I : HasZeroMorphisms (sheafColours BM)) : hG'.sheaves.PreservesZeroMorphisms := by
    obtain rfl : I = @Preadditive.preadditiveHasZeroMorphisms _ _ (additiveColours BM) :=
      Subsingleton.elim _ _
    have := hG'.additive_sheaves
    infer_instance
  let S : FDComod.{u, u} k B ⥤ ColoursQCoh hm BM := hG'.sheaves
  obtain ⟨g, hg⟩ := S.map_surjective (η S ≫ e.inv ≫ φ ≫ ε S)
  have h : φ = e.hom ≫ ε S ≫ S.map g ≫ η S := by
    rw [hg]
    simp
  have hg₀ : g ≠ 0 := fun h' => hφ <| by
    rw [h, h', (hz _).map_zero, zero_comp, comp_zero, comp_zero]
  have := isIso_of_hom_simple hg₀
  rw [h]
  infer_instance

variable {H A : Type u} [CommRing H] [HopfAlgebra k H] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] {π : H →ₐc[k] A} {ι : A →ₐc[k] B} {ρ : B →ₐc[k] A}
  {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ} {BG BL : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
  (hηM : IsClassifyingStack k B ηM) {ηL : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ BL.obj}
  (D : ParabolicStack π ι ρ η ηM) {g : GroupLike k A} {r : D.stack ⟶ BL}
  (hr : IsInducedClassifyingMap (groupLikeHom g⁻¹) D.toStack ηL r) {G : _} (hG : IsRealisation η G)
  {ψ : H →ₐc[k] AddMonoidAlgebra k ℤ} {j : H →ₐc[k] B} (D₀ : HighestPart ψ j)

include hηM hr

/-- **Forms on characters and the representations of the multiples of a highest weight.** -/
theorem exists_highestForms {τ : ((levelRepresentations ψ).ι ⋙ FDComod.corestrict
      (graphHom (.id k H) 1).toCoalgHom ⋙ hG.sheaves) ⋙ colourPullback (D.ofLevi ≫ D.toWhole) ⟶
        D₀.functor ⋙ hG'.sheaves}
    (hτ : ∀ (W : (levelRepresentations ψ).FullSubcategory) {n : ℤ} {U : FDComod.{u, u} k B},
      HasWeight (degreeCocharacter k H) n W.obj → HasWeight ζ n U →
        ∀ f : (((levelRepresentations ψ).ι ⋙ FDComod.corestrict
          (graphHom (.id k H) 1).toCoalgHom ⋙ hG.sheaves) ⋙
            colourPullback (D.ofLevi ≫ D.toWhole)).obj W ⟶ hG'.sheaves.obj U,
              ∃ f', f = τ.app W ≫ f')
    {w : ℤ} (hg : ζ (ι g.1) = AddMonoidAlgebra.single w 1)
    {W : ℕ → (levelRepresentations ψ).FullSubcategory} (i₀ : W 0 ≅ 𝟙_ _)
    (hW : HasWeight (degreeCocharacter k H) w (W 1).obj)
    (hW' : Module.finrank k (D₀.functor.obj (W 1)) = 1) {χ : ℕ → ColoursQCoh hm BL}
    (hχ : ∀ n : ℕ, IsRepresentationClass ηL (degreeZero (characterComodule
      (AddMonoidAlgebra.single (n : ℤ) (1 : k)) (AddMonoidAlgebra.isGroupLikeElem_single_one _)))
        (toSkeleton (χ n))) (i : 𝟙_ _ ≅ χ 0)
    {φ : ∀ n, (pullbackColourMap hm (D.ofLevi ≫ r)).obj (χ n) ⊗ (pullbackColourMap hm
      (D.ofLevi ≫ D.toWhole)).obj (((levelRepresentations ψ).ι ⋙ FDComod.corestrict
        (graphHom (.id k H) 1).toCoalgHom ⋙ hG.sheaves).obj (W n)) ⟶ 𝟙_ _} (hφ : ∀ n, φ n ≠ 0) :
    IsIso (φ 0) ∧ ∃ φ₁ : (pullbackColourMap hm (D.ofLevi ≫ r)).obj (χ 1) ⊗
      (D₀.functor ⋙ hG'.sheaves).obj (W 1) ≅ 𝟙_ _, φ 1 = _ ◁ τ.app (W 1) ≫ φ₁.hom := by
  refine ⟨isIso_of_ne_zero_of_iso_unit hG' ?_ (hφ 0), ?_⟩
  · let F := pullbackColourMap hm (D.ofLevi ≫ r)
    let F' : (levelRepresentations ψ).FullSubcategory ⥤ ColoursQCoh hm BM :=
      ((levelRepresentations ψ).ι ⋙ FDComod.corestrict (graphHom (.id k H) 1).toCoalgHom ⋙
        hG.sheaves) ⋙ pullbackColourMap hm (D.ofLevi ≫ D.toWhole)
    exact ((F.mapIso i.symm ≪≫ (Functor.Monoidal.εIso F).symm) ⊗ᵢ
      (F'.mapIso i₀ ≪≫ (Functor.Monoidal.εIso F').symm)) ≪≫ λ_ _
  · have h := hasWeight_character_zpow hg (-1)
    have h' := pullbackClass_ofLevi_eq hηM D hr (hχ 1) (hG'.isRepresentationClass_sheaves _)
    obtain ⟨e⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1
      ((toSkeleton_pullbackColourMap hm _ _).trans h')
    exact exists_factor_of_form hG hG' D₀ hτ e (Module.finrank_self k)
      (by simpa using h) hW hW' (hφ 1)

end SatakeTheory.MainEquivalence

end
