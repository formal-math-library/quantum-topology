/-
Centralizers of the two factors in a Deligne product, and the transparent fermion of a
super-modular category.
-/
import Canon.Lemmas.ModularExtension.Sixteen.DiagonalBoson
import Canon.Lemmas.Semisimple.SimpleClassTrees
import Canon.Lemmas.SemisimpleAbelian.FullSubcategory
import Canon.Lemmas.TensorCat.CentralizeSum
import Canon.Lemmas.TensorCat.Equivalence.Simples
import Canon.Lemmas.TensorCat.ModularDeligneProduct
import Canon.Lemmas.TensorCat.SVec
import Canon.ModularExtension.Basic

/-!
# Centralizing the two factors of a Deligne product

Let a monoidal functor `T : C × D ⥤ E` exhibit `E` as the Deligne product of two braided fusion
categories, compatibly with the braidings.

* `TensorCat.IsProdBraided.centralize_left`, `TensorCat.IsProdBraided.centralize_right`: if
  `T (X, Y)` and `T (X', Y')` centralize each other and so do the non-zero objects `Y` and `Y'`,
  then `X` and `X'` centralize each other; and the same with the factors exchanged.
* `TensorCat.IsProdBraided.exists_iso_obj_of_simple_of_centralize`: a simple object of `E` that
  centralizes `T (x₀, 𝟙)` and `T (𝟙, y₀)` is `T (x, y)` for simple objects `x` centralizing
  `x₀` and `y` centralizing `y₀`.
* `TensorCat.IsProdBraided.braiding_map_unit_eq_neg`: the braiding of `T (x, 𝟙)` with itself
  is `-𝟙` when that of `x` is.
* `TensorCat.IsMinimalExtension.essImage_of_centralize`: in a minimal extension of a braided
  fusion category whose transparent simple objects are the unit object and `ψ`, an object that
  centralizes the image of `ψ` lies in the image.
* `TensorCat.IsSuperModular.exists_simple_fermion`: a super-modular category has a transparent
  fermion `ψ`, and its transparent simple objects are the unit object and `ψ`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v v₁ v₂ u u₁ u₂ u₃

namespace TensorCat

section Product

open Functor.LaxMonoidal

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E]
  {T : C × D ⥤ E} [T.Monoidal]

/-- In a Deligne product whose product functor is braided for the product braiding, if
`T (X, Y)` and `T (X', Y')` centralize each other, `Y` and `Y'` centralize each other and
`Y ⊗ Y'` is not a zero object, then `X` and `X'` centralize each other. -/
theorem IsProdBraided.centralize_left (hb : IsProdBraided T) (hT : IsDeligneProduct k T)
    {X X' : C} {Y Y' : D} (hY : 𝟙 (Y ⊗ Y') ≠ 0) (hYc : Centralize Y Y')
    (h : Centralize (T.obj (X, Y)) (T.obj (X', Y'))) : Centralize X X' := by
  have h1 := hb.doubleBraiding X X' Y Y'
  have h2 : (β_ (T.obj (X, Y)) (T.obj (X', Y'))).hom ≫
      (β_ (T.obj (X', Y')) (T.obj (X, Y))).hom = 𝟙 _ := h
  have h3 : (β_ Y Y').hom ≫ (β_ Y' Y).hom = 𝟙 (Y ⊗ Y') := hYc
  rw [h2, Category.id_comp, h3] at h1
  refine hT.eq_of_map_eq hY ?_
  rw [← cancel_epi (μ T (X, Y) (X', Y')), ← h1]
  exact ((congrArg (μ T (X, Y) (X', Y') ≫ ·) (T.map_id _)).trans (Category.comp_id _)).symm

/-- In a Deligne product whose product functor is braided for the product braiding, if
`T (X, Y)` and `T (X', Y')` centralize each other, `X` and `X'` centralize each other and
`X ⊗ X'` is not a zero object, then `Y` and `Y'` centralize each other. -/
theorem IsProdBraided.centralize_right (hb : IsProdBraided T) (hT : IsDeligneProduct k T)
    {X X' : C} {Y Y' : D} (hX : 𝟙 (X ⊗ X') ≠ 0) (hXc : Centralize X X')
    (h : Centralize (T.obj (X, Y)) (T.obj (X', Y'))) : Centralize Y Y' := by
  have h1 := hb.doubleBraiding X X' Y Y'
  have h2 : (β_ (T.obj (X, Y)) (T.obj (X', Y'))).hom ≫
      (β_ (T.obj (X', Y')) (T.obj (X, Y))).hom = 𝟙 _ := h
  have h3 : (β_ X X').hom ≫ (β_ X' X).hom = 𝟙 (X ⊗ X') := hXc
  rw [h2, Category.id_comp, h3] at h1
  refine hT.eq_of_map_eq_right hX ?_
  rw [← cancel_epi (μ T (X, Y) (X', Y')), ← h1]
  exact ((congrArg (μ T (X, Y) (X', Y') ≫ ·) (T.map_id _)).trans (Category.comp_id _)).symm

omit [Preadditive C] [Linear k C] [BraidedCategory C] [Preadditive D] [Linear k D]
  [BraidedCategory D] [Preadditive E] [Linear k E] [BraidedCategory E] in
/-- The object `T (x, y)` of a monoidal functor of two variables is the tensor product of
`T (x, 𝟙)` and `T (𝟙, y)`. -/
theorem nonempty_obj_iso_tensor_obj_unit (T : C × D ⥤ E) [T.Monoidal] (x : C) (y : D) :
    Nonempty (T.obj (x, y) ≅ T.obj (x, 𝟙_ D) ⊗ T.obj (𝟙_ C, y)) :=
  ⟨T.mapIso (Iso.prod (ρ_ x).symm (λ_ y).symm) ≪≫
    (Functor.Monoidal.μIso T (x, 𝟙_ D) (𝟙_ C, y)).symm⟩

/-- In a Deligne product whose product functor is braided for the product braiding, the
braiding of `T (x, 𝟙)` with itself is `-𝟙` when the braiding of `x` with itself is. -/
theorem IsProdBraided.braiding_map_unit_eq_neg (hb : IsProdBraided T)
    (hT : IsDeligneProduct k T) {x : C} (hx : (β_ x x).hom = -𝟙 (x ⊗ x)) :
    (β_ (T.obj (x, 𝟙_ D)) (T.obj (x, 𝟙_ D))).hom = -𝟙 (T.obj (x, 𝟙_ D) ⊗ T.obj (x, 𝟙_ D)) := by
  have h1 := hb x x (𝟙_ D) (𝟙_ D)
  have h2 : (β_ (𝟙_ D) (𝟙_ D)).hom = 𝟙 (𝟙_ D ⊗ 𝟙_ D) := by
    rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]
  have h3 : T.map (Prod.mkHom (-𝟙 (x ⊗ x)) (𝟙 (𝟙_ D ⊗ 𝟙_ D))) =
      -𝟙 (T.obj ((x, 𝟙_ D) ⊗ (x, 𝟙_ D))) := by
    have h4 := hT.map_smul_id_smul_id (-1 : k) 1 (x ⊗ x) (𝟙_ D ⊗ 𝟙_ D)
    rw [neg_smul, one_smul, one_smul, mul_one, neg_smul, one_smul] at h4
    exact h4
  rw [hx, h2, h3, Preadditive.comp_neg, Category.comp_id] at h1
  rw [← cancel_mono (μ T (x, 𝟙_ D) (x, 𝟙_ D)), ← h1, Preadditive.neg_comp, Category.id_comp]

variable [IsAlgClosed k] [RightRigidCategory E]

/-- **Simple objects of a Deligne product centralizing an object of each factor.**  In a
Deligne product of two braided fusion categories, a simple object that centralizes `T (x₀, 𝟙)`
and `T (𝟙, y₀)` is isomorphic to `T (x, y)` for a simple object `x` that centralizes `x₀` and
a simple object `y` that centralizes `y₀`. -/
theorem IsProdBraided.exists_iso_obj_of_simple_of_centralize [IsFusion k C] [IsFusion k D]
    (hb : IsProdBraided T) (hT : IsDeligneProduct k T) {x₀ : C} {y₀ : D} {S : E}
    (hS : Simple S) (h1 : Centralize (T.obj (x₀, 𝟙_ D)) S)
    (h2 : Centralize (T.obj (𝟙_ C, y₀)) S) :
    ∃ (x : C) (y : D), Simple x ∧ Simple y ∧ Centralize x₀ x ∧ Centralize y₀ y ∧
      Nonempty (S ≅ T.obj (x, y)) := by
  obtain ⟨x, y, hx, hy, ⟨e⟩⟩ := (hT.simple_iff_exists_iso_obj S).1 hS
  have hx0 : 𝟙 (𝟙_ C ⊗ x) ≠ 0 := fun h0 => id_nonzero x (by
    rw [← (λ_ x).inv_hom_id, ← Category.id_comp (λ_ x).hom, h0, zero_comp, comp_zero])
  have hy0 : 𝟙 (𝟙_ D ⊗ y) ≠ 0 := fun h0 => id_nonzero y (by
    rw [← (λ_ y).inv_hom_id, ← Category.id_comp (λ_ y).hom, h0, zero_comp, comp_zero])
  exact ⟨x, y, hx, hy, hb.centralize_left hT hy0 (centralize_unit_left y) (h1.of_iso_right e),
    hb.centralize_right hT hx0 (centralize_unit_left x) (h2.of_iso_right e), ⟨e⟩⟩

end Product

section Extension

variable {B : Type u₁} [Category.{v₁} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [IsFusion ℂ B]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] {ι : B ⥤ M} [ι.Braided]

/-- In a minimal extension of a braided fusion category `B` whose transparent simple objects
are, up to isomorphism, the unit object and `ψ`, every object that centralizes the image of
`ψ` lies in the image of `B`. -/
theorem IsMinimalExtension.essImage_of_centralize (hι : IsMinimalExtension ι) {ψ : B}
    (hψ : ∀ c : B, Simple c → mugerCenter B c → Nonempty (c ≅ 𝟙_ B) ∨ Nonempty (c ≅ ψ))
    {x : M} (hx : Centralize (ι.obj ψ) x) : ι.essImage x := by
  have := hι.isFusion
  have := hι.additive
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := M)
  rw [← hι.centralizer_map_mugerCenter]
  rintro Y ⟨t, ht, ⟨e⟩⟩
  refine Centralize.of_iso_right e ?_
  obtain ⟨dec⟩ := Semisimple.nonempty_decomposition_simpleClass_out (k := ℂ) t
  refine (Centralize.of_sum_comp_eq_id (fun j => ι.map (dec.π j)) (fun j => ι.map (dec.ι j))
    ?_ fun j => ?_).symm
  · simp only [← Functor.map_comp]
    rw [← ι.map_sum, dec.total, ι.map_id]
  · have hs : Simple (dec.idx j).1.out := (dec.idx j).2
    have hm : mugerCenter B (dec.idx j).1.out :=
      centralizer_of_retract ⟨dec.ι j, dec.π j, dec.ι_π j⟩ ht
    rcases hψ _ hs hm with ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩
    · exact Centralize.of_iso_left (Functor.Monoidal.εIso ι ≪≫ ι.mapIso i.symm)
        (centralize_unit_left x)
    · exact Centralize.of_iso_left (ι.mapIso i.symm) hx

end Extension

section SuperModular

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [RightRigidCategory B] [IsFusion ℂ B] [DaggerCategory B]
  [IsUnitaryBraidedFusion B] {θ : 𝟭 B ≅ 𝟭 B}

/-- A super-modular category has a transparent fermion `ψ`: a transparent object whose
braiding with itself is `-𝟙` and whose tensor square is the unit object; and every transparent
simple object is isomorphic to the unit object or to `ψ`. -/
theorem IsSuperModular.exists_simple_fermion (h : IsSuperModular B θ) :
    ∃ ψ : B, mugerCenter B ψ ∧ (β_ ψ ψ).hom = -𝟙 (ψ ⊗ ψ) ∧ Nonempty (ψ ⊗ ψ ≅ 𝟙_ B) ∧
      ∀ c : B, Simple c → mugerCenter B c → Nonempty (c ≅ 𝟙_ B) ∨ Nonempty (c ≅ ψ) := by
  obtain ⟨F, _, ⟨_, _, _, _, _⟩, _⟩ := h.2.2
  let X' : (mugerCenter B).FullSubcategory := F.objPreimage SVec.fermion
  let e : F.obj X' ≅ SVec.fermion := F.objObjPreimageIso SVec.fermion
  have h1 : (β_ (F.obj X') (F.obj X')).hom = -𝟙 _ :=
    braiding_self_eq_neg_id_of_iso e SVec.braiding_fermion_fermion
  have h2 : (β_ X' X').hom = -𝟙 _ := braiding_self_eq_neg_id_of_map (k := ℂ) F h1
  refine ⟨X'.obj, X'.property, ?_, ?_, ?_⟩
  · have h3 := congrArg (mugerCenter B).ι.map h2
    rw [Functor.map_neg, CategoryTheory.Functor.map_id] at h3
    exact h3
  · obtain ⟨t⟩ := SVec.nonempty_fermion_tensor_fermion_iso_unit
    let i : F.obj (X' ⊗ X') ≅ F.obj (𝟙_ _) :=
      (Functor.Monoidal.μIso F X' X').symm ≪≫ (e ⊗ᵢ e) ≪≫ t ≪≫ Functor.Monoidal.εIso F
    exact ⟨(mugerCenter B).ι.mapIso (F.preimageIso i)⟩
  · intro c hc hcm
    let Y : (mugerCenter B).FullSubcategory := ⟨c, hcm⟩
    have hY : Simple Y :=
      (SemisimpleAbelian.simple_fullSubcategory_iff ℂ (mugerCenter B) Y).2 hc
    have hFY : Simple (F.obj Y) := simple_obj F Y
    rcases SVec.nonempty_iso_unit_or_fermion_of_simple (F.obj Y) with ⟨⟨φ⟩⟩ | ⟨⟨φ⟩⟩
    · exact Or.inl ⟨(mugerCenter B).ι.mapIso (F.preimageIso (φ ≪≫ Functor.Monoidal.εIso F))⟩
    · exact Or.inr ⟨(mugerCenter B).ι.mapIso (F.preimageIso (φ ≪≫ e.symm))⟩

end SuperModular

end TensorCat
