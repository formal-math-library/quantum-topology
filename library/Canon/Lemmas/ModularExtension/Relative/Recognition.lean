import Canon.Lemmas.DeligneProduct.Solvable.Fusion
import Canon.Lemmas.FurtherTheorems.RelativeProduct.CanonicalAlgebra
import Canon.Lemmas.FurtherTheorems.RelativeProduct.Condensation
import Canon.Lemmas.FurtherTheorems.RelativeProduct.Legs
import Canon.Lemmas.FurtherTheorems.RelativeProduct.SecondGenerator
import Canon.FurtherTheorems.RelativeProduct

/-!
# Relative products and free modules over the canonical algebra

An extension `(Z, j)` is a relative product over a symmetric fusion category `E` of an extension
`(M, ι)` of `C` and an extension `(N, κ)` of `E` exactly when it is equivalent to the category of
local modules over the canonical algebra of `E` in a Deligne product of `M` and `N`, with the
functor of free modules.

* `FurtherTheorems.IsRelativeProduct.exists_isEquivalentExtension_glue`: a relative product.
* `FurtherTheorems.isRelativeProduct_of_isCondensation`,
  `FurtherTheorems.isRelativeProduct_of_isEquivalentExtension_glue`: the converse.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open TensorCat TensorCat.LocalMod FurtherTheorems.RelativeProduct StandardForms.GaloisSignature

universe v u₀ u u' u₁ u₂ u₃

namespace TensorCat

variable (E : Type u₀) [Category.{v} E] [MonoidalCategory E] [SymmetricCategory E]

/-- Every object of a symmetric category is transparent. -/
theorem mugerCenter_eq_essImage_id : mugerCenter E = (𝟭 E).essImage := by
  ext X
  exact ⟨fun _ => ⟨X, ⟨Iso.refl X⟩⟩, fun _ Y _ => SymmetricCategory.symmetry X Y⟩

/-- A symmetric fusion category is a braided fusion category over itself. -/
theorem isBraidedFusionOver_id [Preadditive E] [Linear ℂ E] [IsFusion ℂ E] :
    IsBraidedFusionOver ℂ (𝟭 E) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    (mugerCenter_eq_essImage_id E).symm⟩

end TensorCat

namespace FurtherTheorems

/-- The relative product, along a monoidal isomorphism of the second embedding. -/
theorem IsRelativeProduct.of_iso {E : Type u₀} [Category.{v} E] [Preadditive E] [Linear ℂ E]
    [MonoidalCategory E] [SymmetricCategory E] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] {D : Type u'} [Category.{v} D]
    [Preadditive D] [Linear ℂ D] [MonoidalCategory D] [BraidedCategory D] {M : Type u₁}
    [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M] [BraidedCategory M]
    {N : Type u₂} [Category.{v} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
    [BraidedCategory N] {Z : Type u₃} [Category.{v} Z] [Preadditive Z] [Linear ℂ Z]
    [MonoidalCategory Z] [BraidedCategory Z] {η : E ⥤ C} [η.Braided] {θ : E ⥤ D} [θ.Braided]
    {ι : C ⥤ M} [ι.Braided] {κ : D ⥤ N} [κ.Braided] {j : C ⥤ Z} [j.Braided] {l l' : D ⥤ Z}
    [l.Braided] [l'.Braided] (h : IsRelativeProduct η θ ι κ j l) (e : l ≅ l')
    [NatTrans.IsMonoidal e.hom] : IsRelativeProduct η θ ι κ j l' := by
  obtain ⟨hη, hθ, hι, hκ, P, _, _, _, _, _, _, _, _, _, _, T, _, hT, hb, A, _, _, hA, hg, H, _, h1,
    h2, h3, h4, u, _, hu⟩ := h
  let _ := Functor.constUnitMonoidalB D (D := M)
  exact ⟨hη, hθ, hι, hκ, P, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, T, ‹_›, hT, hb, A,
    ‹_›, ‹_›, hA, hg, H, ‹_›, h1, h2, h3, h4, u ≫ Functor.whiskerRight e.hom (H ⋙ forget A),
    inferInstance, fun d => isIso_comp_hom_act (hu d) (H.map (e.hom.app d))⟩

variable {E : Type u₀} [Category.{v} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
  [SymmetricCategory E] [MonoidalPreadditive E] [MonoidalLinear ℂ E] [RightRigidCategory E]
  [IsFusion ℂ E]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C]
  {M : Type u₁} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [IsFusion ℂ M]
  {N : Type u₂} [Category.{v} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
  [BraidedCategory N] [IsFusion ℂ N]
  {Z : Type u₃} [Category.{v} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]
  [BraidedCategory Z]
  {η : E ⥤ C} [η.Braided] [η.Additive] [η.Linear ℂ] [η.Full] [η.Faithful]
  {ι : C ⥤ M} [ι.Braided] [ι.Additive] [ι.Linear ℂ] [ι.Full] [ι.Faithful]
  {κ : E ⥤ N} [κ.Braided] [κ.Additive] [κ.Linear ℂ] [κ.Full] [κ.Faithful]
  {j : C ⥤ Z} [j.Braided]

omit [Preadditive C] [Linear ℂ C] in
/-- **Condensing an algebra** is taking free modules over it. -/
theorem RelativeProduct.IsCondensation.exists_isEquivalentExtension {P : Type u₁} [Category.{v} P]
    [Preadditive P] [Linear ℂ P] [MonoidalCategory P] [BraidedCategory P] [MonoidalPreadditive P]
    [MonoidalLinear ℂ P] [HasCoequalizers P]
    [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X)] {t : C ⥤ P} [t.Braided] {A : P}
    [MonObj A] [IsCommMonObj A] (h : IsCondensation t A j) :
    ∃ hd : ∀ c, Centralize (t.obj c) A, IsEquivalentExtension (freeFunctor t hd) j := by
  have hd (c : C) : Centralize (t.obj c) A := by
    obtain ⟨H, _, -, -, -, u, -, hu⟩ := h
    exact centralize_of_isIso (hu c)
  have : NatTrans.IsMonoidal (freeFunctor t hd).rightUnitor.symm.hom :=
    inferInstanceAs (NatTrans.IsMonoidal (freeFunctor t hd).rightUnitor.inv)
  have h' : IsCondensation t A (freeFunctor t hd) :=
    ⟨𝟭 _, inferInstance, inferInstance, inferInstance, inferInstance,
      (IsFreeOn.free hd).of_iso_right (freeFunctor t hd).rightUnitor.symm⟩
  exact ⟨hd, h'.isEquivalentExtension h⟩

omit [Preadditive M] [Linear ℂ M] [IsFusion ℂ M] [Preadditive N] [Linear ℂ N] [IsFusion ℂ N] in
/-- The functor `T` is braided also when the braiding of `M` is reversed twice. -/
instance {P : Type u₃} [Category.{v} P] [MonoidalCategory P] [BraidedCategory P]
    (T : M × N ⥤ P) [T.Monoidal] [h : Fact (IsProdBraided T)] : Fact (IsProdBraided (revRev T)) :=
  h

/-- **A relative product** is the category of local modules over the canonical algebra. -/
theorem IsRelativeProduct.exists_isEquivalentExtension_glue {l : E ⥤ Z} [l.Braided]
    (h : IsRelativeProduct η (𝟭 E) ι κ j l) :
    ∃ (P : Type (max 1 u₁ u₂)) (_ : Category.{v} P) (_ : Preadditive P) (_ : Linear ℂ P)
      (_ : MonoidalCategory P) (_ : BraidedCategory P) (_ : MonoidalPreadditive P)
      (_ : MonoidalLinear ℂ P) (_ : HasFiniteBiproducts P) (_ : IsFusion ℂ P)
      (_ : HasCoequalizers P) (_ : ∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X))
      (_ : ∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X))
      (T : M × N ⥤ P) (_ : T.Monoidal) (_ : Fact (IsDeligneProduct ℂ T))
      (_ : Fact (IsProdBraided T)) (hd : ∀ c, Centralize ((ι ⋙ fstFunctor T).obj c)
        (glue (η ⋙ ι) κ T)), IsEquivalentExtension (freeFunctor (ι ⋙ fstFunctor T) hd) j := by
  obtain ⟨-, -, -, -, P, _, _, _, _, _, _, _, _, _, _, T, _, hT, hb, A, _, _, hA, hg, H, _, h1, h2,
    h3, ⟨u, hu, hu'⟩, -⟩ := h
  have := hT.isFusion
  have := IsLocallyFinite.hasFiniteBiproducts ℂ P
  have : Fact (IsDeligneProduct ℂ T) := ⟨hT⟩
  have : Fact (IsProdBraided T) := ⟨hb⟩
  let _ := Functor.constUnitMonoidalB C (D := N)
  obtain ⟨i, _⟩ := exists_glue_iso (η ⋙ ι) κ T ((Published3.IsGluingAlgebra.id_comp_iff _ κ T).1 hg)
  obtain ⟨e, _⟩ := exists_prod'_const_iso ι T
  have h₁ : IsCondensation (Functor.prod' ι ((Functor.const C).obj (𝟙_ N)) ⋙ T) A j :=
    ⟨H, _, h1, h2, h3, u ≫ (Functor.associator j H (forget A)).inv, inferInstance, fun c => by
      simpa using hu' c⟩
  have h₂ : IsCondensation (ι ⋙ fstFunctor T) (glue (η ⋙ ι) κ T) j :=
    (h₁.of_isIso i.hom).of_iso e
  exact ⟨P, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, T, ‹_›, ‹_›, ‹_›,
    h₂.exists_isEquivalentExtension⟩

omit [MonoidalPreadditive E] [MonoidalLinear ℂ E] [RightRigidCategory E] in
/-- **Condensing the gluing algebra** of `E` in a Deligne product of an extension of `C` and an
extension of `E` gives a relative product.  The second embedding is the restriction of the first. -/
theorem isRelativeProduct_of_isCondensation (hη : IsBraidedFusionOver ℂ η)
    (hι : IsMinimalExtension ι) (hκ : IsMinimalExtension κ) {P : Type (max 1 u₁ u₂)}
    [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P] [BraidedCategory P]
    [MonoidalPreadditive P] [MonoidalLinear ℂ P] [HasCoequalizers P]
    [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X)] {T : M × N ⥤ P} [T.Monoidal]
    (hT : IsDeligneProduct ℂ T) (hb : IsProdBraided T) {A : P} [MonObj A] [IsCommMonObj A]
    (hA : IsCondensable ℂ A) (hg : Published3.IsGluingAlgebra ((η ⋙ ι).prod κ ⋙ T) A)
    (h : IsCondensation (ι ⋙ fstFunctor T) A j) : IsRelativeProduct η (𝟭 E) ι κ j (η ⋙ j) := by
  have := hT.isFusion
  let _ := Functor.constUnitMonoidalB C (D := N)
  let _ := Functor.constUnitMonoidalB E (D := M)
  obtain ⟨H, _, h1, h2, h3, h4⟩ := h
  obtain ⟨s, _⟩ := exists_prod'_const_iso ι T
  obtain ⟨s', _⟩ := exists_const_prod'_iso κ T
  have : NatTrans.IsMonoidal s.symm.hom := inferInstanceAs (NatTrans.IsMonoidal s.inv)
  have : NatTrans.IsMonoidal s'.symm.hom := inferInstanceAs (NatTrans.IsMonoidal s'.inv)
  have : NatTrans.IsMonoidal (Functor.associator η j H).symm.hom :=
    inferInstanceAs (NatTrans.IsMonoidal (Functor.associator η j H).inv)
  obtain ⟨w, hw, hw'⟩ := (h4.comp η).of_iso_left (Functor.associator η ι (fstFunctor T))
  have h5 : IsFreeOn (κ ⋙ sndFunctor T) A (η ⋙ j ⋙ H) :=
    exists_isMonoidal_sndFunctor (η ⋙ ι) κ T hT hb hg _ w hw hw'
  obtain ⟨u, _, hu⟩ := h4.of_iso_left s.symm
  obtain ⟨u', _, hu'⟩ :=
    (h5.of_iso_left s'.symm).of_iso_right (Functor.associator η j H).symm
  exact ⟨hη, isBraidedFusionOver_id E, hι, hκ, P, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›,
    T, ‹_›, hT, hb, A, ‹_›, ‹_›, hA, (Published3.IsGluingAlgebra.id_comp_iff _ κ T).2 hg, H, ‹_›,
    h1, h2, h3,
    ⟨u ≫ (Functor.associator j H (forget _)).hom, inferInstance, fun c => by simpa using hu c⟩,
    u' ≫ (Functor.associator (η ⋙ j) H (forget _)).hom, inferInstance,
    fun x => by simpa using hu' x⟩

/-- The local modules over the canonical algebra are a relative product. -/
theorem isRelativeProduct_of_isEquivalentExtension_glue (hη : IsBraidedFusionOver ℂ η)
    (hι : IsMinimalExtension ι) (hκ : IsMinimalExtension κ) {P : Type (max 1 u₁ u₂)}
    [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P] [BraidedCategory P]
    [MonoidalPreadditive P] [MonoidalLinear ℂ P] [HasFiniteBiproducts P] [HasCoequalizers P]
    [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X)] (T : M × N ⥤ P) [T.Monoidal]
    [hT : Fact (IsDeligneProduct ℂ T)] [hb : Fact (IsProdBraided T)]
    (hd : ∀ c, Centralize ((ι ⋙ fstFunctor T).obj c) (glue (η ⋙ ι) κ T))
    (e : IsEquivalentExtension (freeFunctor (ι ⋙ fstFunctor T) hd) j) :
    IsRelativeProduct η (𝟭 E) ι κ j (η ⋙ j) := by
  have := hT.out.isFusion
  obtain ⟨H, hH, h1, h2, h3, t, _⟩ := e.symm
  have : NatTrans.IsMonoidal t.symm.hom := inferInstanceAs (NatTrans.IsMonoidal t.inv)
  exact isRelativeProduct_of_isCondensation hη hι hκ hT.out hb.out (isCondensable_glue _ _ _ hb.out)
    (isGluingAlgebra_glue _ _ _) ⟨H, hH, h1, h2, h3, (IsFreeOn.free hd).of_iso_right t.symm⟩

end FurtherTheorems
