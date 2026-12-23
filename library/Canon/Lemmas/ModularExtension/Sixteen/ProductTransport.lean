import Canon.Lemmas.ModularExtension.EquivalentExtension
import Canon.Lemmas.TensorCat.CondensableUnique
import Canon.Lemmas.TensorCat.FusionMultiplicity
import Canon.Lemmas.TensorCat.LocalModule.FreeFunctor
import Canon.Lemmas.TensorCat.SVec
import Canon.ModularExtension.EquivalentExtension
import Canon.ModularExtension.Product

/-!
# Transport of the product of modular extensions over super vector spaces

The product over `sVec` of two modular extensions is a relation,
`TensorCat.IsProductOverSVec`, given by a diagonal condensation,
`TensorCat.IsDiagonalCondensation`.  This file collects the ways in which that relation is
produced and moved, for the proof that the modular extensions of `sVec` form a group:

* `TensorCat.IsDiagonalCondensation.of_isEquivalentExtension`: a diagonal condensation may be
  replaced by an equivalent extension of the base category;
* `TensorCat.IsDiagonalCondensation.of_localMod`: the local modules over a condensable algebra
  on `𝟙 ⊕ T (ι ψ, ι' f)`, with the free module functor, are a diagonal condensation;
* `TensorCat.IsDiagonalCondensation.of_obj_iso`: the condensed object `ψ` matters only up to
  isomorphism;
* `TensorCat.isProductOverSVec_iff_isDiagonalCondensation_fermion`: over `sVec` itself, a
  product of modular extensions is a diagonal condensation along the fermion.
-/

universe u u₁ u₂ u₃ u₄

namespace TensorCat

open CategoryTheory MonoidalCategory Limits

section Transport

variable {B : Type u} [Category.{0} B] [MonoidalCategory B] [BraidedCategory B]
  {M : Type u₁} [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]
  {K : Type u₂} [Category.{0} K] [Preadditive K] [Linear ℂ K] [MonoidalCategory K]
  [BraidedCategory K]
  {Z : Type u₃} [Category.{0} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]
  [BraidedCategory Z]
  {Z' : Type u₄} [Category.{0} Z'] [Preadditive Z'] [Linear ℂ Z'] [MonoidalCategory Z']
  [BraidedCategory Z']

/-- A diagonal condensation may be replaced by an equivalent extension of the base category:
if `(Z, j)` is the diagonal condensation of `(M, ι)` and `(K, ι')` along `ψ`, and `(Z', j')` is
an extension of `B` equivalent to `(Z, j)`, then `(Z', j')` is a diagonal condensation of the
same pair along `ψ`. -/
theorem IsDiagonalCondensation.of_isEquivalentExtension {ι : B ⥤ M} [ι.Monoidal]
    {ι' : SVec.1 ⥤ K} {j : B ⥤ Z} [j.Braided] {j' : B ⥤ Z'} [j'.Braided] {ψ : B}
    (h : IsDiagonalCondensation ι ι' j ψ) (hj : IsEquivalentExtension j' j) :
    IsDiagonalCondensation ι ι' j' ψ := by
  obtain ⟨P, _, _, _, _, _, _, _, _, _, _, T, _, hT, hT', A, _, _, hA, hb, H, _, _, _, _, u, hu,
    hiso⟩ := h
  obtain ⟨G, _, _, _, _, e, he⟩ := hj
  let _ := Functor.constUnitMonoidalB B (D := K)
  refine ⟨P, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, T, inferInstance,
    hT, hT', A, inferInstance, inferInstance, hA, hb, G ⋙ H, inferInstance, inferInstance,
    inferInstance, inferInstance,
    u ≫ Functor.whiskerRight e.inv (H ⋙ LocalMod.forget A) ≫
      (Functor.associator j' G (H ⋙ LocalMod.forget A)).hom ≫
      Functor.whiskerLeft j' (Functor.associator G H (LocalMod.forget A)).inv, ?_, ?_⟩
  · infer_instance
  · intro c
    have key : ∀ {X Y : P} (x : X ⟶ Y) (act : X ⊗ A ⟶ X) (act' : Y ⊗ A ⟶ Y)
        (v : ((Functor.prod' ι ((Functor.const B).obj (𝟙_ K)) ⋙ T).obj c) ⟶ X),
        act ≫ x = x ▷ A ≫ act' → (v ≫ x ≫ 𝟙 _ ≫ 𝟙 _) ▷ A ≫ act' = (v ▷ A ≫ act) ≫ x := by
      intro X Y x act act' v h
      rw [Category.comp_id, Category.comp_id, comp_whiskerRight, Category.assoc, Category.assoc, h]
    have hx : IsIso ((LocalMod.forget A).map (H.map (e.inv.app c))) := inferInstance
    have hx' : IsIso (H.map (e.inv.app c)).1 := hx
    have := hiso c
    have hi : IsIso ((u.app c ▷ A ≫ ((j ⋙ H).obj c).act) ≫ (H.map (e.inv.app c)).1) :=
      IsIso.comp_isIso
    exact (congrArg IsIso (key (H.map (e.inv.app c)).1 ((j ⋙ H).obj c).act
      ((j' ⋙ G ⋙ H).obj c).act (u.app c) (H.map (e.inv.app c)).2)).mpr hi

omit [BraidedCategory B] in
open MonObj in
/-- The diagonal condensation depends on the condensed object only up to isomorphism: if
`(Z, j)` is the diagonal condensation of `(M, ι)` and `(K, ι')` along `ψ`, and `ψ'` is
isomorphic to `ψ`, then it is their diagonal condensation along `ψ'`. -/
theorem IsDiagonalCondensation.of_obj_iso {ι : B ⥤ M} [ι.Monoidal] {ι' : SVec.1 ⥤ K}
    {j : B ⥤ Z} [j.Monoidal] {ψ ψ' : B} (h : IsDiagonalCondensation ι ι' j ψ) (t : ψ' ≅ ψ) :
    IsDiagonalCondensation ι ι' j ψ' := by
  obtain ⟨P, _, _, _, _, _, _, _, _, _, _, T, _, hT, hT', A, _, _, hA,
    ⟨b, e, ⟨hb⟩, hη, φ, hφ⟩, hH⟩ := h
  let s : T.obj (ι.obj ψ', ι'.obj SVec.fermion) ≅ T.obj (ι.obj ψ, ι'.obj SVec.fermion) :=
    T.mapIso ((ι.mapIso t).prod (Iso.refl (ι'.obj SVec.fermion)))
  let b' : BinaryBicone (𝟙_ P) (T.obj (ι.obj ψ', ι'.obj SVec.fermion)) :=
    { pt := b.pt
      fst := b.fst
      snd := b.snd ≫ s.inv
      inl := b.inl
      inr := s.hom ≫ b.inr
      inl_fst := b.inl_fst
      inl_snd := by rw [← Category.assoc, b.inl_snd, zero_comp]
      inr_fst := by rw [Category.assoc, b.inr_fst, comp_zero]
      inr_snd := by
        rw [Category.assoc, ← Category.assoc b.inr, b.inr_snd, Category.id_comp, Iso.hom_inv_id] }
  have hb' : b'.IsBilimit := isBinaryBilimitOfTotal b' (by
    change b.fst ≫ b.inl + (b.snd ≫ s.inv) ≫ s.hom ≫ b.inr = 𝟙 _
    rw [Category.assoc, Iso.inv_hom_id_assoc]
    exact IsBilimit.binary_total hb)
  have hφ' : (((s.hom ≫ b.inr) ≫ e.inv) ⊗ₘ ((s.hom ≫ b.inr) ≫ e.inv)) ≫ μ[A] =
      ((s.hom ⊗ₘ s.hom) ≫ φ.hom) ≫ η[A] := by
    rw [Category.assoc (s.hom ⊗ₘ s.hom), ← hφ, Category.assoc s.hom, ← tensorHom_comp_tensorHom,
      Category.assoc]
  exact ⟨P, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, T, inferInstance,
    hT, hT', A, inferInstance, inferInstance, hA, ⟨b', e, ⟨hb'⟩, hη, (s ⊗ᵢ s) ≪≫ φ, hφ'⟩, hH⟩

end Transport

section Construction

variable {B : Type u} [Category.{0} B] [MonoidalCategory B]
  {M : Type u₁} [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]
  {K : Type u₂} [Category.{0} K] [Preadditive K] [Linear ℂ K] [MonoidalCategory K]
  [BraidedCategory K]

/-- The local modules over the diagonal algebra are a diagonal condensation.  Let
`T : M × K ⥤ P` be a Deligne product of the two factors that is braided for the product
braiding, and `A` a condensable algebra of `P` whose underlying object is a direct sum of the
unit object and `X = T (ι ψ, ι' f)`, where `X ⊗ X ≅ 𝟙`, such that every object `T (ι c, 𝟙)`
centralizes `A`.  Then the category of local `A`-modules, with the free module functor
`c ↦ T (ι c, 𝟙) ⊗ A`, is the diagonal condensation of `(M, ι)` and `(K, ι')` along `ψ`. -/
theorem IsDiagonalCondensation.of_localMod {ι : B ⥤ M} [ι.Monoidal] (ι' : SVec.1 ⥤ K) {ψ : B}
    {P : Type (max u₁ u₂)} [Category.{0} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
    [BraidedCategory P] [MonoidalPreadditive P] [MonoidalLinear ℂ P] [HasCoequalizers P]
    [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
    (T : M × K ⥤ P) [T.Monoidal] (hT : IsDeligneProduct ℂ T) (hT' : IsProdBraided T)
    (A : P) [MonObj A] [IsCommMonObj A] (hA : IsCondensable ℂ A)
    (b : BinaryBicone (𝟙_ P) (T.obj (ι.obj ψ, ι'.obj SVec.fermion))) (hb : b.IsBilimit)
    (e : A ≅ b.pt)
    (ε : T.obj (ι.obj ψ, ι'.obj SVec.fermion) ⊗ T.obj (ι.obj ψ, ι'.obj SVec.fermion) ≅ 𝟙_ P)
    (h : ∀ c : B, Centralize (T.obj (ι.obj c, 𝟙_ K)) A) :
    letI := Functor.constUnitMonoidalB B (D := K)
    IsDiagonalCondensation ι ι'
      (LocalMod.freeFunctor (Functor.prod' ι ((Functor.const B).obj (𝟙_ K)) ⋙ T) h) ψ := by
  let _ := Functor.constUnitMonoidalB B (D := K)
  obtain ⟨e', he'⟩ := exists_iso_unit_eq_inl_of_isCondensable b hb e ε hA
  have hm := LocalMod.freeUnit_isMonoidal (Functor.prod' ι ((Functor.const B).obj (𝟙_ K)) ⋙ T) h
  refine ⟨P, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, T, inferInstance,
    hT, hT', A, inferInstance, inferInstance, hA, ⟨b, e', ⟨hb⟩, he'⟩, 𝟭 (LocalMod A),
    inferInstance, inferInstance, inferInstance, inferInstance,
    LocalMod.freeUnit (Functor.prod' ι ((Functor.const B).obj (𝟙_ K)) ⋙ T) h,
    ⟨hm.unit.trans (by simp), fun X Y => (hm.tensor X Y).trans (by simp)⟩,
    LocalMod.isIso_freeUnit_app_whiskerRight_act _ h⟩

end Construction

section SVec

variable {B : Type u} [Category.{0} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]

/-- Two full embeddings of `sVec` in `B` with the same essential image send the fermion to
isomorphic objects: an object of `sVec` whose endomorphisms are the scalars is the unit object
or the fermion, and the unit object goes to the unit object. -/
theorem SVec.nonempty_obj_fermion_iso_of_essImage_eq_essImage (η η' : SVec.1 ⥤ B) [η.Monoidal]
    [η'.Monoidal] [η.Additive] [η.Linear ℂ] [η.Full] [η.Faithful] [η'.Additive] [η'.Linear ℂ]
    [η'.Full] [η'.Faithful] (h : η.essImage = η'.essImage) :
    Nonempty (η'.obj SVec.fermion ≅ η.obj SVec.fermion) := by
  have hmem : η'.essImage (η.obj SVec.fermion) := by
    rw [← h]
    exact η.obj_mem_essImage _
  obtain ⟨X, ⟨i⟩⟩ := hmem
  have h1 : Module.finrank ℂ (X ⟶ X) = 1 := by
    have e1 := (LinearEquiv.ofBijective (η'.mapLinearMap ℂ (X := X) (Y := X))
      ⟨η'.map_injective, η'.map_surjective⟩).finrank_eq
    have e2 := (Linear.homCongr ℂ i i).finrank_eq
    have e3 := (LinearEquiv.ofBijective
      (η.mapLinearMap ℂ (X := SVec.fermion) (Y := SVec.fermion))
      ⟨η.map_injective, η.map_surjective⟩).finrank_eq
    have : FiniteDimensional ℂ (SVec.fermion ⟶ SVec.fermion) :=
      IsLocallyFinite.finite_hom (k := ℂ) _ _
    rw [e1, e2, ← e3]
    exact finrank_endomorphism_simple_eq_one ℂ SVec.fermion
  have hX : Simple X := simple_of_finrank_end_eq_one ℂ X h1
  rcases SVec.nonempty_iso_unit_or_fermion_of_simple X with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · exact absurd ⟨η.preimageIso (i.symm ≪≫ η'.mapIso e ≪≫ (Functor.Monoidal.εIso η').symm ≪≫
      Functor.Monoidal.εIso η)⟩ SVec.not_nonempty_fermion_iso_unit
  · exact ⟨η'.mapIso e.symm ≪≫ i⟩

/-- Over `sVec` itself a product of modular extensions is a diagonal condensation along the
fermion: a modular extension `E₃` of `sVec` is a product over `sVec` of the modular extensions
`E₁` and `E₂` of `sVec` exactly when `(E₃, ι₃)` is the diagonal condensation of `(E₁, ι₁)` and
`(E₂, ι₂)` along the fermion of `sVec`. -/
theorem isProductOverSVec_iff_isDiagonalCondensation_fermion
    {E₁ E₂ E₃ : ModularExtension SVec.1} :
    IsProductOverSVec E₁ E₂ E₃ ↔ IsDiagonalCondensation E₁.ι E₂.ι E₃.ι SVec.fermion := by
  have hη : mugerCenter SVec.1 = (𝟭 SVec.1).essImage := by
    rw [SVec.mugerCenter_eq_top]
    exact funext fun X => propext ⟨fun _ => ⟨X, ⟨Iso.refl _⟩⟩, fun _ => trivial⟩
  constructor
  · rintro ⟨η', _, _, _, _, _, hess, h⟩
    obtain ⟨t⟩ := SVec.nonempty_obj_fermion_iso_of_essImage_eq_essImage η' (𝟭 SVec.1)
      (hess.symm.trans hη)
    exact h.of_obj_iso t
  · intro h
    exact ⟨𝟭 SVec.1, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      hη, h⟩

end SVec

end TensorCat
