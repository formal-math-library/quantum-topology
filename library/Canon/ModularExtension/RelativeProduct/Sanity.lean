import Canon.ModularExtension.RelativeProduct
import Canon.ModularExtension.MinimalClasses.Sanity
import Canon.ModularExtension.Product.Sanity
import Canon.Lemmas.ModularExtension.Minimal.Torsor

/-!
# Tests for the relative product over super vector spaces

* Between unitary modular extensions it is the product of modular extensions.
* The embedding of `sVec` on the Müger centre is no choice; over `sVec` the relation is the
  condensation along the fermion.
* Super vector spaces are their own relative product; the toric code is the unit of the
  sixteen extensions of `sVec`, whose product multiplies sixteenth roots of unity.
* A category with trivial Müger centre has no relative products, and neither has a category
  with a larger Müger centre.
* In a relative product of minimal extensions `j` is again a minimal extension, so a
  `ℂ`-linear full embedding; the fermion of `N` that is condensed has self-braiding `-1`.
* Over the larger base `sVec ⊠ D` the relation is an action that is not everything.
* The relation is invariant under equivalence of the third extension, so it is defined for
  extensions without unitary structure, like the Drinfeld centre of `sVec`.
-/

namespace TensorCat.RelativeProductSanity

open CategoryTheory MonoidalCategory VecG groupCohomology

universe u u₁ u₂ u₃

section General

variable {B : Type u} [Category.{0} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B]

/-- Between modular extensions the relative product is their product over `sVec`. -/
theorem isRelativeProductOverSVec_iff_isProductOverSVec {E₁ : ModularExtension B}
    {E₂ : ModularExtension SVec.1} {E₃ : ModularExtension B} :
    IsRelativeProductOverSVec E₁.ι E₂.ι E₃.ι ↔ IsProductOverSVec E₁ E₂ E₃ :=
  Iff.rfl

variable {M : Type u₁} [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]
  {N : Type u₂} [Category.{0} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
  [BraidedCategory N]
  {Z : Type u₃} [Category.{0} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]
  [BraidedCategory Z]

/-- The embedding of `sVec` onto the Müger centre is no choice: for any one of them, `η`, the
relative products are the diagonal condensations along `η f`. -/
theorem iff_of_embedding (η : SVec.1 ⥤ B) [η.Braided] [η.Additive] [η.Linear ℂ] [η.Full]
    [η.Faithful] (hη : mugerCenter B = η.essImage) {ι : B ⥤ M} [ι.Braided] [ι.Additive]
    [ι.Linear ℂ] [ι.Full] [ι.Faithful] {κ : SVec.1 ⥤ N} [κ.Braided] [κ.Additive] [κ.Linear ℂ]
    [κ.Full] [κ.Faithful] {j : B ⥤ Z} [j.Braided] :
    IsRelativeProductOverSVec ι κ j ↔ IsDiagonalCondensation ι κ j (η.obj SVec.fermion) := by
  constructor
  · rintro ⟨η', _, _, _, _, _, hess, h⟩
    obtain ⟨e⟩ := SVec.nonempty_obj_fermion_iso_of_essImage_eq η' η (hess.symm.trans hη)
    have : NatTrans.IsMonoidal (Iso.refl ι).hom := inferInstanceAs (NatTrans.IsMonoidal (𝟙 ι))
    exact h.of_iso (Iso.refl ι) (Iso.refl _) e
  · intro h
    exact ⟨η, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hη, h⟩

/-- A category with trivial Müger centre has no fermion to condense: it has no relative
products. -/
theorem not_of_hasTrivialMugerCenter (h : HasTrivialMugerCenter B) {ι : B ⥤ M}
    [ι.Braided] [ι.Additive] [ι.Linear ℂ] [ι.Full] [ι.Faithful] {κ : SVec.1 ⥤ N} [κ.Braided]
    [κ.Additive] [κ.Linear ℂ] [κ.Full] [κ.Faithful] {j : B ⥤ Z} [j.Braided] :
    ¬ IsRelativeProductOverSVec ι κ j := by
  rintro ⟨η, _, _, _, _, _, hess, -⟩
  have hψ : mugerCenter B (η.obj SVec.fermion) := by
    rw [hess]
    exact η.obj_mem_essImage _
  obtain ⟨n, b, ⟨hb⟩, ⟨i⟩⟩ := h _ hψ
  have hz : ∀ g : 𝟙_ B ⟶ η.obj SVec.fermion, g = 0 := by
    intro g
    obtain ⟨g', hg'⟩ := η.map_surjective (Functor.OplaxMonoidal.η η ≫ g)
    have h0 : g' = 0 := by
      by_contra hne
      have := isIso_of_hom_simple hne
      exact SVec.not_nonempty_fermion_iso_unit ⟨(asIso g').symm⟩
    rw [h0, η.map_zero] at hg'
    rw [← Category.id_comp g, ← Functor.Monoidal.ε_η η, Category.assoc, ← hg', Limits.comp_zero]
  have hpt : 𝟙 b.pt = 0 := hb.isColimit.hom_ext fun k => by
    have h1 := hz (b.ι k.as ≫ i.inv)
    change b.ι k.as ≫ 𝟙 b.pt = b.ι k.as ≫ 0
    rw [Category.comp_id, Limits.comp_zero, ← Category.comp_id (b.ι k.as), ← i.inv_hom_id,
      ← Category.assoc, h1, Limits.zero_comp]
  have hid : 𝟙 (η.obj SVec.fermion) = 0 := by
    rw [← i.hom_inv_id, ← Category.id_comp i.inv, hpt, Limits.zero_comp, Limits.comp_zero]
  exact SVec.id_fermion_ne_zero (η.map_injective (by rw [η.map_id, hid, η.map_zero]))

/-- A relative product is a diagonal condensation along a transparent object. -/
theorem exists_fermion {ι : B ⥤ M} [ι.Braided] [ι.Additive] [ι.Linear ℂ] [ι.Full]
    [ι.Faithful] {κ : SVec.1 ⥤ N} [κ.Braided] [κ.Additive] [κ.Linear ℂ] [κ.Full] [κ.Faithful]
    {j : B ⥤ Z} [j.Braided] (h : IsRelativeProductOverSVec ι κ j) :
    ∃ ψ : B, mugerCenter B ψ ∧ IsDiagonalCondensation ι κ j ψ := by
  obtain ⟨η, _, _, _, _, _, hess, h⟩ := h
  exact ⟨η.obj SVec.fermion, hess ▸ η.obj_mem_essImage _, h⟩

end General

/-- Super vector spaces, embedded in themselves, are their own relative product: no
minimality or unitary structure is needed. -/
theorem isRelativeProductOverSVec_id_sVec :
    IsRelativeProductOverSVec (𝟭 SVec.1) (𝟭 SVec.1) (𝟭 SVec.1) :=
  (iff_of_embedding (𝟭 SVec.1) (by
    rw [SVec.mugerCenter_eq_top]
    exact funext fun X => propext ⟨fun _ => ⟨X, ⟨Iso.refl _⟩⟩, fun _ => trivial⟩)).2
    isDiagonalCondensation_id_sVec

/-- Over `sVec` the relative product of minimal non-degenerate extensions is the diagonal
condensation along the fermion of `sVec`. -/
theorem sVec_iff {E₁ E₂ E₃ : MinimalExtension SVec.1} :
    IsRelativeProductOverSVec E₁.ι E₂.ι E₃.ι ↔
      IsDiagonalCondensation E₁.ι E₂.ι E₃.ι SVec.fermion :=
  iff_of_embedding (𝟭 SVec.1) (by
    rw [SVec.mugerCenter_eq_top]
    exact funext fun X => propext ⟨fun _ => ⟨X, ⟨Iso.refl _⟩⟩, fun _ => trivial⟩)

/-- The toric code is the unit: every modular extension of `sVec` is its relative product with
it; the square of the three fermion category is the toric code, and the square of the toric
code is not the three fermion category. -/
theorem toric_threeFermion :
    (∀ E : ModularExtension SVec.1,
      IsRelativeProductOverSVec E.ι toricSVecExtension.ι E.ι) ∧
    IsRelativeProductOverSVec threeFermionSVecExtension.ι threeFermionSVecExtension.ι
      toricSVecExtension.ι ∧
    ¬ IsRelativeProductOverSVec toricSVecExtension.ι toricSVecExtension.ι
      threeFermionSVecExtension.ι :=
  ⟨isProductOverSVec_toric_right, isProductOverSVec_threeFermion_threeFermion,
    not_isProductOverSVec_toric_toric_threeFermion⟩

/-- On the sixteen standard extensions of `sVec` the relative product multiplies the roots of
unity: it is the law of the cyclic group of order sixteen. -/
theorem std_iff (ξ₁ ξ₂ ξ₃ : {ξ : ℂ // ξ ^ 16 = 1}) :
    IsRelativeProductOverSVec (Sixteen.std ξ₁).ι (Sixteen.std ξ₂).ι (Sixteen.std ξ₃).ι ↔
      ξ₃.1 = ξ₁.1 * ξ₂.1 :=
  isProductOverSVec_std_iff ξ₁ ξ₂ ξ₃

/-- Any two modular extensions of `sVec` have a relative product, and an extension without
chosen unitary structure that is equivalent to one is one too. -/
theorem exists_and_of_isEquivalentExtension (E₁ E₂ : ModularExtension SVec.1) :
    ∃ E₃ : ModularExtension SVec.1, IsRelativeProductOverSVec E₁.ι E₂.ι E₃.ι ∧
      ∀ E : MinimalExtension SVec.1, IsEquivalentExtension E.ι E₃.ι →
        IsRelativeProductOverSVec E₁.ι E₂.ι E.ι := by
  obtain ⟨E₃, η, _, h₁, h₂, h₃, h₄, h₅, h⟩ := exists_isProductOverSVec_sVec E₁ E₂
  exact ⟨E₃, ⟨η, inferInstance, h₁, h₂, h₃, h₄, h₅, h⟩,
    fun E he => ⟨η, inferInstance, h₁, h₂, h₃, h₄, h₅, h.of_isEquivalentExtension he⟩⟩

/-- Over the larger base `sVec ⊠ D`: the square of the toric code is fixed by the toric code,
and the product of the square and the toric code is not every extension. -/
theorem toricSq :
    IsRelativeProductOverSVec toricSqSVecToricExtension.ι toricSVecExtension.ι
        toricSqSVecToricExtension.ι ∧
      ¬ IsRelativeProductOverSVec toricSqSVecToricExtension.ι toricSVecExtension.ι
        threeFermionToricSVecToricExtension.ι :=
  ⟨isProductOverSVec_toricSq_toric.1, not_isProductOverSVec_toricSq_toric_threeFermionToric⟩

/-- A transparent fermion is not enough: over `sVec ⊠ Rep(ℤ/2)`, whose Müger centre is
everything, the square of the toric code is a diagonal condensation along a fermion and no
relative product. -/
theorem sVecRep :
    IsDiagonalCondensation toricSqSVecRepExtension.ι toricSVecExtension.ι
        toricSqSVecRepExtension.ι ((ofSVec (sVecToSVecRep ℂ)).obj SVec.fermion) ∧
      ¬ IsRelativeProductOverSVec toricSqSVecRepExtension.ι toricSVecExtension.ι
        toricSqSVecRepExtension.ι :=
  ⟨isDiagonalCondensation_and_not_isProductOverSVec_sVecRep.1,
    isDiagonalCondensation_and_not_isProductOverSVec_sVecRep.2 _ _⟩

/-- The source's embedding of the base: in a relative product of minimal extensions the functor
`j` is a `ℂ`-linear full embedding, and again a minimal extension. -/
theorem embedding_of_isMinimalExtension {B : Type u} [Category.{0} B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [BraidedCategory B] [IsFusion ℂ B] (E₁ : MinimalExtension B)
    (E₂ : MinimalExtension SVec.1) {Z : Type u₃} [Category.{0} Z] [Preadditive Z] [Linear ℂ Z]
    [MonoidalCategory Z] [BraidedCategory Z] {j : B ⥤ Z} [j.Braided]
    (h : IsRelativeProductOverSVec E₁.ι E₂.ι j) :
    j.Full ∧ j.Faithful ∧ j.Linear ℂ ∧ IsMinimalExtension j := by
  have hj := h.isMinimalExtension E₁.isMinimalExtension E₂.isMinimalExtension
  exact ⟨hj.full, hj.faithful, (have := hj.additive; hj.linear), hj⟩

/-- The object of `N` that is condensed is the fermion embedded there: `κ` is braided, so its
self-braiding is `-1` and its square is the unit. -/
theorem fermion_of_embedding {N : Type u₂} [Category.{0} N] [Preadditive N] [Linear ℂ N]
    [MonoidalCategory N] [BraidedCategory N] (κ : SVec.1 ⥤ N) [κ.Braided] [κ.Additive]
    [κ.Linear ℂ] :
    (β_ (κ.obj SVec.fermion) (κ.obj SVec.fermion)).hom = -𝟙 _ ∧
      Nonempty (κ.obj SVec.fermion ⊗ κ.obj SVec.fermion ≅ 𝟙_ N) :=
  ⟨braiding_map_fermion κ, nonempty_map_fermion_tensor_iso_unit κ⟩

end TensorCat.RelativeProductSanity
