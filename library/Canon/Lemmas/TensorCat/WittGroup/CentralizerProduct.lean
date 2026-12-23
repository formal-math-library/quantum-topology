/-
The centralizer of a symmetric subcategory of one factor of a braided Deligne product.
-/
import Canon.Lemmas.DeligneProduct.ProductFunctor
import Canon.Lemmas.TensorCat.ModularDeligneProduct
import Canon.Lemmas.TensorCat.SubcategoryCentralizer
import Canon.Lemmas.TensorCat.SubcategoryLift
import Canon.Lemmas.TensorCat.WittGroup.Superization
import Canon.TensorCat.Centralizer.Subcategory

/-!
# Centralizers inside one factor of a product

Let braided functors `i : C ⥤ M` and `j : D ⥤ M` with centralizing images exhibit the braided
fusion category `M` as the Deligne product of `C` and `D`, and let `s : S ⥤ D` be a braided
full embedding of a symmetric category whose image is its own centralizer in `D`.

* `TensorCat.IsProdBraided.centralize_right`: when `T (X, Y)` and `T (X', Y')` centralize each
  other and so do `X` and `X'`, and `X`, `X'` are not zero, then so do `Y` and `Y'`.
* `TensorCat.exists_isDeligneProduct_centralizer`: the centralizer of the image of `s ⋙ j` in
  `M` is the Deligne product of `C` and `S`, and the second embedding is the lift of `s ⋙ j`.
-/

universe w v u₁ u₂ u₃ u₄

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal

namespace TensorCat

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D]
  {M : Type u₃} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalCategory M]
  [BraidedCategory M]

/-- In a braided Deligne product, if `T (X, Y)` centralizes `T (𝟙, Y')` and `X` is not zero,
then `Y` centralizes `Y'`. -/
theorem IsProdBraided.centralize_right {T : C × D ⥤ M} [T.Monoidal] (hb : IsProdBraided T)
    (hT : IsDeligneProduct k T) {X : C} {Y Y' : D} (hX : 𝟙 X ≠ 0)
    (h : Centralize (T.obj (X, Y)) (T.obj (𝟙_ C, Y'))) : Centralize Y Y' := by
  have h1 := hb.doubleBraiding X (𝟙_ C) Y Y'
  have h2 : (β_ (T.obj (X, Y)) (T.obj (𝟙_ C, Y'))).hom ≫
      (β_ (T.obj (𝟙_ C, Y')) (T.obj (X, Y))).hom = 𝟙 _ := h
  have h3 : (β_ X (𝟙_ C)).hom ≫ (β_ (𝟙_ C) X).hom = 𝟙 (X ⊗ 𝟙_ C) := centralize_unit_right X
  rw [h2, Category.id_comp, h3] at h1
  have hne : 𝟙 (X ⊗ 𝟙_ C) ≠ 0 := fun h0 => hX (by
    rw [← (ρ_ X).inv_hom_id, ← Category.id_comp (ρ_ X).hom, h0, zero_comp, comp_zero])
  refine hT.eq_of_map_eq_right hne ?_
  rw [← cancel_epi (μ T (X, Y) (𝟙_ C, Y')), ← h1]
  exact ((congrArg (μ T (X, Y) (𝟙_ C, Y') ≫ ·) (T.map_id _)).trans (Category.comp_id _)).symm

variable [IsAlgClosed k] [IsFusion k M]
  {S : Type u₄} [Category.{v} S] [Preadditive S] [Linear k S] [MonoidalCategory S]
  [SymmetricCategory S]

/-- **The centralizer of a symmetric subcategory of one factor.**  If `(X, Y) ↦ i X ⊗ j Y`
exhibits `M` as the product of `C` and `D` and the image of `s : S ⥤ D` contains its
centralizer, then the centralizer of the image of `s ⋙ j` is the product of `C` and `S`. -/
theorem exists_isDeligneProduct_centralizer (i : C ⥤ M) (j : D ⥤ M) (s : S ⥤ D) [i.Braided]
    [i.Additive] [i.Linear k] [j.Braided] [j.Additive] [j.Linear k] [s.Braided] [s.Additive]
    [s.Linear k] [s.Full] [s.Faithful] (hij : ∀ X Y, Centralize (i.obj X) (j.obj Y))
    (hM : IsDeligneProduct k (i.prod j ⋙ tensor M))
    (hs : centralizer s.essImage ≤ s.essImage)
    (hmem : ∀ V, centralizer (s ⋙ j).essImage ((s ⋙ j).obj V)) :
    ∃ (T : C × S ⥤ (centralizer (s ⋙ j).essImage).FullSubcategory) (_ : T.Monoidal),
      IsDeligneProduct k T ∧ IsProdBraided T ∧
        Nonempty ((centralizer (s ⋙ j).essImage).lift (s ⋙ j) hmem ≅
          CategoryTheory.Prod.sectR (𝟙_ C) S ⋙ T) := by
  classical
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := M)
  let _ : RigidCategory M := IsMultitensor.rigidCategory k M
  let Q : C × D ⥤ M := i.prod j ⋙ tensor M
  have hQb : IsProdBraided Q := isProdBraided_prod_comp_tensor i j hij
  let G : C × S ⥤ M := i.prod (s ⋙ j) ⋙ tensor M
  have hGmem : ∀ Z, centralizer (s ⋙ j).essImage (G.obj Z) := fun Z => by
    refine centralizer_tensor (fun W hW => ?_) (hmem Z.2)
    obtain ⟨V, ⟨e⟩⟩ := hW
    exact Centralize.of_iso_right e (hij Z.1 (s.obj V))
  let K : ObjectProperty M := centralizer (s ⋙ j).essImage
  have : IsFusion k K.FullSubcategory := IsThickMonoidal.isFusion_fullSubcategory k K
  let T : C × S ⥤ K.FullSubcategory := K.lift G hGmem
  let hTm : T.Monoidal := SubcategoryLift.monoidal _ G hGmem
  have hb : IsProdBraided T := fun X X' Y Y' => by
    have h := isProdBraided_prod_comp_tensor i (s ⋙ j) (fun X V => hij X (s.obj V)) X X' Y Y'
    exact ObjectProperty.hom_ext _ h
  refine ⟨T, hTm, ⟨IsLocallyFinite.hasFiniteBiproducts k _, fun X X' Y Y' => ?_, fun Z => ?_⟩,
    hb, ⟨NatIso.ofComponents (fun V => K.isoMk ((λ_ (j.obj (s.obj V))).symm ≪≫
      whiskerRightIso (Functor.Monoidal.εIso i) (j.obj (s.obj V)))) fun {V V'} g => ?_⟩⟩
  · obtain ⟨e, he⟩ := hM.exists_homEquiv X X' (s.obj Y) (s.obj Y')
    let eS : (Y ⟶ Y') ≃ₗ[k] (s.obj Y ⟶ s.obj Y') :=
      LinearEquiv.ofBijective (s.mapLinearMap k) ⟨s.map_injective, s.map_surjective⟩
    let eK : (T.obj (X, Y) ⟶ T.obj (X', Y')) ≃ₗ[k] (Q.obj (X, s.obj Y) ⟶ Q.obj (X', s.obj Y')) :=
      { toFun := fun f => f.hom
        invFun := fun f => ObjectProperty.homMk f
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine ⟨((TensorProduct.congr (LinearEquiv.refl k (X ⟶ X')) eS).trans e).trans eK.symm,
      fun f g => ?_⟩
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, TensorProduct.congr_tmul]
    exact ObjectProperty.hom_ext _ (he f (s.map g))
  · obtain ⟨n, X, W, b, ⟨hb'⟩, ⟨φ⟩⟩ := hM.exists_biproduct Z.obj
    have key : ∀ a, ∃ V : S, Nonempty (Q.obj (X a, s.obj V) ≅ Q.obj (X a, W a)) := by
      intro a
      have hKa : K (Q.obj (X a, W a)) :=
        centralizer_of_retract ⟨b.ι a ≫ φ.hom, φ.inv ≫ b.π a, by simp [Q]⟩ Z.property
      by_cases hX : 𝟙 (X a) = 0
      · have hz : ∀ Y, IsZero (Q.obj (X a, Y)) := fun Y => by
          rw [IsZero.iff_id_eq_zero]
          obtain ⟨e, he⟩ := hM.exists_homEquiv (X a) (X a) Y Y
          have h0 := he (𝟙 (X a)) (𝟙 Y)
          rw [hX, TensorProduct.zero_tmul, map_zero] at h0
          rw [h0, ← Q.map_id]
          exact congrArg Q.map (Prod.ext hX rfl)
        exact ⟨𝟙_ S, ⟨(hz _).iso (hz _)⟩⟩
      · have hW : centralizer s.essImage (W a) := by
          rintro Y ⟨V, ⟨e⟩⟩
          refine Centralize.of_iso_right e (hQb.centralize_right hM hX ?_)
          exact Centralize.of_iso_right
            ((λ_ (j.obj (s.obj V))).symm ≪≫
              whiskerRightIso (Functor.Monoidal.εIso i) (j.obj (s.obj V)))
            (hKa _ ((s ⋙ j).obj_mem_essImage V))
        obtain ⟨V, ⟨e⟩⟩ := hs _ hW
        exact ⟨V, ⟨Q.mapIso ((Iso.refl (X a)).prod e)⟩⟩
    choose V hV using key
    let ψ := fun a => Classical.choice (hV a)
    let b' : Bicone fun a => T.obj (X a, V a) :=
      { pt := Z
        π := fun a => ObjectProperty.homMk (φ.inv ≫ b.π a ≫ (ψ a).inv)
        ι := fun a => ObjectProperty.homMk ((ψ a).hom ≫ b.ι a ≫ φ.hom)
        ι_π := fun a a' => by
          apply ObjectProperty.hom_ext
          change ((ψ a).hom ≫ b.ι a ≫ φ.hom) ≫ φ.inv ≫ b.π a' ≫ (ψ a').inv = _
          by_cases h : a = a'
          · subst h
            simp
            rfl
          · simp [h, bicone_ι_π_ne_assoc b h] }
    refine ⟨n, X, V, b', ⟨isBilimitOfTotal b' ?_⟩, ⟨Iso.refl Z⟩⟩
    apply K.ι.map_injective
    rw [K.ι.map_sum, K.ι.map_id]
    change ∑ a, (φ.inv ≫ b.π a ≫ (ψ a).inv) ≫ (ψ a).hom ≫ b.ι a ≫ φ.hom = 𝟙 Z.obj
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Preadditive.comp_sum]
    simp only [← Category.assoc (b.π _) (b.ι _), ← Preadditive.sum_comp, IsBilimit.total hb',
      Category.id_comp, Iso.inv_hom_id]
  · apply ObjectProperty.hom_ext
    change j.map (s.map g) ≫ (λ_ _).inv ≫ ε i ▷ _ =
      ((λ_ _).inv ≫ ε i ▷ _) ≫ (i.map (𝟙 (𝟙_ C)) ⊗ₘ j.map (s.map g))
    rw [i.map_id, id_tensorHom, leftUnitor_inv_naturality_assoc, whisker_exchange,
      Category.assoc]

end TensorCat
