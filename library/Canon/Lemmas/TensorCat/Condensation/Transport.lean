/-
Braided Deligne product decompositions along braided equivalences and under reversing braidings.
-/
import Canon.Lemmas.DeligneProduct.ProductFunctor
import Canon.Lemmas.TensorCat.MatCompletion
import Canon.Lemmas.TensorCat.ProdBraided
import Canon.TensorCat.Functor

/-!
# Transport of a braided decomposition as a Deligne product

* `TensorCat.IsDeligneProduct.comp_isEquivalence`: a Deligne product functor followed by a linear
  equivalence is a Deligne product functor.
* `TensorCat.IsProdBraided.reverse`: a functor of two variables that is braided for the direct
  product braiding is so for the three reverse braidings.
* `TensorCat.IsBraidedEquivalent.reverse`: braided equivalent categories are so for the reverse
  braidings.
* `TensorCat.exists_isDeligneProduct_isProdBraided_of_isBraidedEquivalent`: a braided
  decomposition of `E` as a Deligne product of `C'` and `D'` gives one of `E'` as the product of
  `C` and `D`, along braided equivalences.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Functor.LaxMonoidal

universe w v v₁ v₂ v₃ u₁ u₂ u₃ u₄ u₅ u₆

namespace TensorCat

section Deligne

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E]
  {E' : Type u₄} [Category.{v} E'] [Preadditive E'] [Linear k E']

/-- A Deligne product functor followed by a linear equivalence of categories is a Deligne product
functor. -/
theorem IsDeligneProduct.comp_isEquivalence {T : C × D ⥤ E} (h : IsDeligneProduct k T)
    (H : E ⥤ E') [H.IsEquivalence] [H.Additive] [H.Linear k] :
    IsDeligneProduct k (T ⋙ H) := by
  have : H.asEquivalence.functor.Additive := inferInstanceAs H.Additive
  have : H.asEquivalence.functor.Linear k := inferInstanceAs (H.Linear k)
  have := h.hasFiniteBiproducts
  exact
    { hasFiniteBiproducts := hasFiniteBiproducts_of_equivalence H.asEquivalence
      exists_homEquiv := fun X X' Y Y' => by
        obtain ⟨e, he⟩ := h.exists_homEquiv X X' Y Y'
        exact exists_homEquiv_comp_equivalence T H.asEquivalence e he
      exists_biproduct :=
        exists_biproduct_comp_equivalence T H.asEquivalence h.exists_biproduct }

end Deligne

section Reverse

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
  {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E] [BraidedCategory E]

/-- A functor of two variables that is braided for the direct product braiding is braided for
the direct product of the reverse braidings, valued in the reverse braiding. -/
theorem IsProdBraided.reverse {T : C × D ⥤ E} [T.Monoidal] (h : IsProdBraided T) :
    @IsProdBraided C _ _ (reverseBraiding C) D _ _ (reverseBraiding D) E _ _
      (reverseBraiding E) T _ := by
  intro X X' Y Y'
  change μ T (X, Y) (X', Y') ≫ T.map (Prod.mkHom (β_ X' X).inv (β_ Y' Y).inv) =
    (β_ (T.obj (X', Y')) (T.obj (X, Y))).inv ≫ μ T (X', Y') (X, Y)
  rw [Iso.eq_inv_comp, ← reassoc_of% (h X' X Y' Y), ← T.map_comp]
  have : Prod.mkHom (β_ X' X).hom (β_ Y' Y).hom ≫ Prod.mkHom (β_ X' X).inv (β_ Y' Y).inv =
      𝟙 ((X', Y') ⊗ (X, Y) : C × D) :=
    Prod.ext (Iso.hom_inv_id _) (Iso.hom_inv_id _)
  exact (congrArg (fun f => μ T (X', Y') (X, Y) ≫ T.map f) this).trans
    ((congrArg (μ T (X', Y') (X, Y) ≫ ·) (T.map_id _)).trans (Category.comp_id _))

end Reverse

section ReverseEquivalent

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D]

/-- Braided equivalent categories are braided equivalent for the reverse braidings. -/
theorem IsBraidedEquivalent.reverse (h : IsBraidedEquivalent k C D) :
    @IsBraidedEquivalent k _ C _ _ _ _ D _ _ _ _ (reverseBraiding C) (reverseBraiding D) := by
  obtain ⟨F, hF, hT, hE⟩ := h
  refine ⟨F, @Functor.Braided.mk C _ _ (reverseBraiding C) D _ _ (reverseBraiding D) F
    hF.toMonoidal fun X Y => ?_, hT, hE⟩
  change μ F X Y ≫ F.map (β_ Y X).inv = (β_ (F.obj Y) (F.obj X)).inv ≫ μ F Y X
  rw [Iso.eq_inv_comp, ← reassoc_of% (Functor.LaxBraided.braided (F := F) Y X), ← F.map_comp,
    Iso.hom_inv_id, F.map_id, Category.comp_id]

end ReverseEquivalent

section Transport

variable (k : Type w) [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D]
  {C' : Type u₃} [Category.{v} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']
  [BraidedCategory C']
  {D' : Type u₄} [Category.{v} D'] [Preadditive D'] [Linear k D'] [MonoidalCategory D']
  [BraidedCategory D']
  {E : Type u₅} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E]
  {E' : Type u₆} [Category.{v} E'] [Preadditive E'] [Linear k E'] [MonoidalCategory E']
  [BraidedCategory E']

/-- **A braided decomposition as a Deligne product along braided equivalences.** If
`T : C' × D' ⥤ E` exhibits `E` as the braided Deligne product of `C'` and `D'`, and `C`, `D` and
`E` are braided equivalent to `C'`, `D'` and `E'`, then some functor exhibits `E'` as the braided
Deligne product of `C` and `D`. -/
theorem exists_isDeligneProduct_isProdBraided_of_isBraidedEquivalent {T : C' × D' ⥤ E}
    [T.Monoidal] (h : IsDeligneProduct k T) (hb : IsProdBraided T)
    (hC : IsBraidedEquivalent k C C') (hD : IsBraidedEquivalent k D D')
    (hE : IsBraidedEquivalent k E E') :
    ∃ (T' : C × D ⥤ E') (_ : T'.Monoidal), IsDeligneProduct k T' ∧ IsProdBraided T' := by
  obtain ⟨F, _, ⟨_, _, _, _, _⟩, _⟩ := hC
  obtain ⟨G, _, ⟨_, _, _, _, _⟩, _⟩ := hD
  obtain ⟨H, _, ⟨_, _, _, _, _⟩, _⟩ := hE
  exact ⟨(F.prod G ⋙ T) ⋙ H, inferInstance, (h.prod_comp k F G).comp_isEquivalence H,
    comp_braided_braiding (F.prod G ⋙ T) H (prod_braided_comp_braiding F G T hb)⟩

end Transport

end TensorCat
