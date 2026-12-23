import Canon.Lemmas.DeligneProduct.FirstVariable
import Canon.Lemmas.DeligneProduct.Simples
import Canon.Lemmas.TensorCat.DeligneProductPremodular
import Canon.Lemmas.TensorCat.LocalModule.FreeMonodromy
import Canon.Lemmas.TensorCat.ModularityCriterion
import Canon.Lemmas.TensorCat.MugerCenterSimple
import Canon.Lemmas.TensorCat.VecG.External
import Canon.Lemmas.TensorCat.VecG.Ribbon
import Canon.TensorCat.ProdTwist

/-!
# The Deligne product of two modular categories is modular

Let a monoidal functor `T : C × D ⥤ E` exhibit `E` as the Deligne product of two braided fusion
categories over an algebraically closed field, compatibly with the braidings.

* `TensorCat.IsProdBraided.mugerCenter_left`, `TensorCat.IsProdBraided.mugerCenter_right`: if
  `T (X, Y)` is transparent in `E`, then `X` is transparent in `C` and `Y` in `D`.
* `TensorCat.IsProdBraided.centralize_map_prod`: `T (X, Y)` and `T (X', Y')` centralize each
  other when `X`, `X'` and `Y`, `Y'` do.
* `TensorCat.IsProdTwist.map_app_of_iso`: an additive functor `F` out of `E` with `T ⋙ F`
  isomorphic to a second functor `T'` carries the product twist along `T` to the product twist
  along `T'`.
* `TensorCat.IsProdBraided.eq_braiding_of_natural`: the braiding of `E` is the only natural
  family of morphisms `Z ⊗ W ⟶ W ⊗ Z` that is the pair of the braidings of `C` and `D` on the
  objects `T (X, Y)`.
* `TensorCat.IsDeligneProduct.simple_iff_exists_iso_obj`: the simple objects of `E` are the
  objects `T (X, Y)` with `X` and `Y` simple, up to isomorphism.
* `TensorCat.hasTrivialMugerCenter_of_isDeligneProduct`: the Müger centre of `E` is trivial when
  those of `C` and `D` are.
* `TensorCat.isModular_of_isDeligneProduct`: `E` is modular, with the product twist, when `C`
  and `D` are modular.  The proof is by Müger's criterion: the dimension of `E` is the product
  of the dimensions of `C` and `D`, and the Müger centre of `E` is trivial.
* `TensorCat.sPairing_map_prod`, `TensorCat.endScalar_sPairing_map_prod`: the entry of the
  S-matrix of `E` at `T (X, Y)` and `T (X', Y')` is the product of the entries at `X`, `X'` and
  at `Y`, `Y'`.
* `TensorCat.card_simpleClass_of_isDeligneProduct`: the number of classes of simple objects of
  `E` is the product of the numbers for `C` and `D`.

* `TensorCat.VecG.isProdTwist_twist_external`: in graded vector spaces, the ribbon twist of
  `Vec_{G × H}` is the product of the ribbon twists of `Vec_G` and `Vec_H` along the external
  product functor.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct

universe w v u₁ u₂ u₃ u₄

namespace TensorCat

section Linear

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E]
  {T : C × D ⥤ E}

/-- In a Deligne product, `T (f₀, g) = T (f₀, g')` for a non-zero morphism `f₀` only if
`g = g'`. -/
theorem IsDeligneProduct.eq_of_map_eq_right (hT : IsDeligneProduct k T) {X X' : C} {Y Y' : D}
    {f₀ : X ⟶ X'} {g g' : Y ⟶ Y'} (hf : f₀ ≠ 0)
    (h : T.map (Prod.mkHom f₀ g) = T.map (Prod.mkHom f₀ g')) : g = g' := by
  obtain ⟨e, he⟩ := hT.exists_homEquiv X X' Y Y'
  rw [← he, ← he] at h
  have h1 : f₀ ⊗ₜ[k] (g - g') = 0 := by
    rw [TensorProduct.tmul_sub, e.injective h, sub_self]
  rcases (tmul_eq_zero_iff _ _).1 h1 with h2 | h2
  · exact absurd h2 hf
  · exact sub_eq_zero.1 h2

end Linear

section Equivalence

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E]
  {E' : Type u₄} [Category.{v} E'] [Preadditive E']
  {T : C × D ⥤ E} {T' : C × D ⥤ E'} {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D} {θE : 𝟭 E ≅ 𝟭 E}
  {θE' : 𝟭 E' ≅ 𝟭 E'}

/-- **The product twist is carried along functors of Deligne products.**  Let `T : C × D ⥤ E`
exhibit `E` as a Deligne product, let `F : E ⥤ E'` be an additive functor and let `T ⋙ F` be
isomorphic to a functor `T' : C × D ⥤ E'`.  If `θE` and `θE'` are the products of the twists
`θ` and `θ'` along `T` and along `T'`, then `F` carries `θE` to `θE'`. -/
theorem IsProdTwist.map_app_of_iso (h : IsProdTwist T θ θ' θE) (hT : IsDeligneProduct k T)
    (h' : IsProdTwist T' θ θ' θE') (F : E ⥤ E') [F.Additive] (i : T ⋙ F ≅ T') (Z : E) :
    F.map (θE.hom.app Z) = θE'.hom.app (F.obj Z) := by
  have key : ∀ (X : C) (Y : D),
      F.map (θE.hom.app (T.obj (X, Y))) = θE'.hom.app (F.obj (T.obj (X, Y))) := by
    intro X Y
    have h1 : F.map (T.map (Prod.mkHom (θ.hom.app X) (θ'.hom.app Y))) ≫ i.hom.app (X, Y) =
        i.hom.app (X, Y) ≫ T'.map (Prod.mkHom (θ.hom.app X) (θ'.hom.app Y)) :=
      i.hom.naturality (Prod.mkHom (θ.hom.app X) (θ'.hom.app Y))
    have h2 : i.hom.app (X, Y) ≫ θE'.hom.app (T'.obj (X, Y)) =
        θE'.hom.app (F.obj (T.obj (X, Y))) ≫ i.hom.app (X, Y) :=
      θE'.hom.naturality (i.hom.app (X, Y))
    rw [h X Y, ← cancel_mono (i.hom.app (X, Y)), h1, ← h' X Y, h2]
  obtain ⟨n, X, Y, π, ι, hsum⟩ := hT.exists_sum_comp_eq_id Z
  have h1 : ∀ a, ι a ≫ θE.hom.app Z = θE.hom.app (T.obj (X a, Y a)) ≫ ι a := fun a =>
    θE.hom.naturality (ι a)
  have h2 : ∀ a, F.map (ι a) ≫ θE'.hom.app (F.obj Z) =
      θE'.hom.app (F.obj (T.obj (X a, Y a))) ≫ F.map (ι a) := fun a =>
    θE'.hom.naturality (F.map (ι a))
  calc F.map (θE.hom.app Z) = F.map ((∑ a, π a ≫ ι a) ≫ θE.hom.app Z) := by
        rw [hsum, Category.id_comp]
    _ = ∑ a, F.map (π a) ≫ F.map (ι a) ≫ θE'.hom.app (F.obj Z) := by
        rw [Preadditive.sum_comp, F.map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Category.assoc, h1 a, F.map_comp, F.map_comp, key, h2 a]
    _ = F.map (∑ a, π a ≫ ι a) ≫ θE'.hom.app (F.obj Z) := by
        rw [F.map_sum, Preadditive.sum_comp]
        exact Finset.sum_congr rfl fun a _ => by rw [F.map_comp, Category.assoc]
    _ = θE'.hom.app (F.obj Z) := by rw [hsum, F.map_id, Category.id_comp]

end Equivalence

section Transparent

open Functor.LaxMonoidal

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E]
  {T : C × D ⥤ E} [T.Monoidal]

omit [Preadditive C] [Preadditive D] [Preadditive E] in
/-- For a monoidal functor `T : C × D ⥤ E` that is braided for the product braiding, the
objects `T (X, Y)` and `T (X', Y')` centralize each other when `X` and `X'` do in `C` and `Y`
and `Y'` do in `D`. -/
theorem IsProdBraided.centralize_map_prod (hb : IsProdBraided T) {X X' : C} {Y Y' : D}
    (hX : Centralize X X') (hY : Centralize Y Y') :
    Centralize (T.obj (X, Y)) (T.obj (X', Y')) := by
  have h1 := hb.doubleBraiding X X' Y Y'
  have hX' : (β_ X X').hom ≫ (β_ X' X).hom = 𝟙 (X ⊗ X') := hX
  have hY' : (β_ Y Y').hom ≫ (β_ Y' Y).hom = 𝟙 (Y ⊗ Y') := hY
  rw [hX', hY'] at h1
  change _ = 𝟙 _
  rw [← cancel_mono (μ T (X, Y) (X', Y')), h1, Category.id_comp]
  exact (congrArg (μ T (X, Y) (X', Y') ≫ ·) (T.map_id _)).trans (Category.comp_id _)

/-- **The braiding of a Deligne product is determined by the braidings of the factors.**  In a
Deligne product with bilinear tensor product whose product functor `T` is braided for the
product braiding, let `σ` be a family of morphisms `Z ⊗ W ⟶ W ⊗ Z`, natural in `Z` and `W`,
that on the objects `T (X, Y)` and `T (X', Y')` is the pair of the braidings of `X`, `X'` and
of `Y`, `Y'`, as the braiding is.  Then `σ` is the braiding. -/
theorem IsProdBraided.eq_braiding_of_natural [MonoidalPreadditive E] (hb : IsProdBraided T)
    (hT : IsDeligneProduct k T) (σ : ∀ Z W : E, Z ⊗ W ⟶ W ⊗ Z)
    (hσ : ∀ {Z Z' W W' : E} (f : Z ⟶ Z') (g : W ⟶ W'),
      (f ⊗ₘ g) ≫ σ Z' W' = σ Z W ≫ (g ⊗ₘ f))
    (hσT : ∀ (X X' : C) (Y Y' : D),
      μ T (X, Y) (X', Y') ≫ T.map (Prod.mkHom (β_ X X').hom (β_ Y Y').hom) =
        σ (T.obj (X, Y)) (T.obj (X', Y')) ≫ μ T (X', Y') (X, Y)) (Z W : E) :
    σ Z W = (β_ Z W).hom := by
  obtain ⟨n, X, Y, π, ι, h⟩ := hT.exists_sum_comp_eq_id Z
  obtain ⟨m, X', Y', π', ι', h'⟩ := hT.exists_sum_comp_eq_id W
  refine IsDeligneProduct.tensor_hom_ext_of_cover ι π h ι' π' h' fun a b => ?_
  have h1 : σ (T.obj (X a, Y a)) (T.obj (X' b, Y' b)) =
      (β_ (T.obj (X a, Y a)) (T.obj (X' b, Y' b))).hom := by
    rw [← cancel_mono (μ T (X' b, Y' b) (X a, Y a)), ← hσT, hb]
  rw [hσ, h1, BraidedCategory.braiding_naturality]

/-- In a Deligne product whose product functor is braided for the product braiding, if
`T (X, Y)` is transparent and `Y` is not a zero object, then `X` is transparent. -/
theorem IsProdBraided.mugerCenter_left (hb : IsProdBraided T) (hT : IsDeligneProduct k T)
    {X : C} {Y : D} (hY : 𝟙 Y ≠ 0) (h : mugerCenter E (T.obj (X, Y))) : mugerCenter C X := by
  rw [mugerCenter_iff] at h ⊢
  intro X'
  have h1 := hb.doubleBraiding X X' Y (𝟙_ D)
  have h2 : (β_ (T.obj (X, Y)) (T.obj (X', 𝟙_ D))).hom ≫
      (β_ (T.obj (X', 𝟙_ D)) (T.obj (X, Y))).hom = 𝟙 _ := h _
  have h3 : (β_ Y (𝟙_ D)).hom ≫ (β_ (𝟙_ D) Y).hom = 𝟙 (Y ⊗ 𝟙_ D) := centralize_unit_right Y
  rw [h2, Category.id_comp, h3] at h1
  have hne : 𝟙 (Y ⊗ 𝟙_ D) ≠ 0 := fun h0 => hY (by
    rw [← (ρ_ Y).inv_hom_id, ← Category.id_comp (ρ_ Y).hom, h0, zero_comp, comp_zero])
  refine hT.eq_of_map_eq hne ?_
  rw [← cancel_epi (μ T (X, Y) (X', 𝟙_ D)), ← h1]
  exact ((congrArg (μ T (X, Y) (X', 𝟙_ D) ≫ ·) (T.map_id _)).trans (Category.comp_id _)).symm

/-- In a Deligne product whose product functor is braided for the product braiding, if
`T (X, Y)` is transparent and `X` is not a zero object, then `Y` is transparent. -/
theorem IsProdBraided.mugerCenter_right (hb : IsProdBraided T) (hT : IsDeligneProduct k T)
    {X : C} {Y : D} (hX : 𝟙 X ≠ 0) (h : mugerCenter E (T.obj (X, Y))) : mugerCenter D Y := by
  rw [mugerCenter_iff] at h ⊢
  intro Y'
  have h1 := hb.doubleBraiding X (𝟙_ C) Y Y'
  have h2 : (β_ (T.obj (X, Y)) (T.obj (𝟙_ C, Y'))).hom ≫
      (β_ (T.obj (𝟙_ C, Y')) (T.obj (X, Y))).hom = 𝟙 _ := h _
  have h3 : (β_ X (𝟙_ C)).hom ≫ (β_ (𝟙_ C) X).hom = 𝟙 (X ⊗ 𝟙_ C) := centralize_unit_right X
  rw [h2, Category.id_comp, h3] at h1
  have hne : 𝟙 (X ⊗ 𝟙_ C) ≠ 0 := fun h0 => hX (by
    rw [← (ρ_ X).inv_hom_id, ← Category.id_comp (ρ_ X).hom, h0, zero_comp, comp_zero])
  refine hT.eq_of_map_eq_right hne ?_
  rw [← cancel_epi (μ T (X, Y) (𝟙_ C, Y')), ← h1]
  exact ((congrArg (μ T (X, Y) (𝟙_ C, Y') ≫ ·) (T.map_id _)).trans (Category.comp_id _)).symm

end Transparent

section Modular

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] [RightRigidCategory E]
  {T : C × D ⥤ E} [T.Monoidal] {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D} {θE : 𝟭 E ≅ 𝟭 E}

omit [BraidedCategory C] [RightRigidCategory C] [BraidedCategory D] [RightRigidCategory D] in
/-- **The simple objects of a Deligne product.**  In a Deligne product of two fusion categories
over an algebraically closed field, along a monoidal functor to a braided category with duals,
the simple objects are the objects isomorphic to `T (X, Y)` for simple objects `X` and `Y`. -/
theorem IsDeligneProduct.simple_iff_exists_iso_obj [IsFusion k C] [IsFusion k D]
    (hT : IsDeligneProduct k T) (Z : E) :
    Simple Z ↔ ∃ (X : C) (Y : D), Simple X ∧ Simple Y ∧ Nonempty (Z ≅ T.obj (X, Y)) := by
  have hE : IsFusion k E := isFusion_of_isDeligneProduct hT
  have := IsLocallyFinite.hasKernels k E
  constructor
  · intro hZ
    obtain ⟨X, Y, g, p, hX, hY, hgp⟩ := hT.exists_simple_retract (id_nonzero Z)
    have hS : Simple (T.obj (X, Y)) := hT.simple_obj hX hY
    have hg : g ≠ 0 := fun h0 => id_nonzero (T.obj (X, Y)) (by rw [← hgp, h0, zero_comp])
    have : IsIso g := isIso_of_hom_simple hg
    exact ⟨X, Y, hX, hY, ⟨(asIso g).symm⟩⟩
  · rintro ⟨X, Y, hX, hY, ⟨e⟩⟩
    have hS : Simple (T.obj (X, Y)) := hT.simple_obj hX hY
    exact Simple.of_iso e

omit [RightRigidCategory C] [RightRigidCategory D] in
/-- **The Müger centre of a Deligne product.**  Let a monoidal functor `T : C × D ⥤ E` exhibit
`E` as the Deligne product of two braided fusion categories over an algebraically closed field,
compatibly with the braidings.  If the Müger centres of `C` and `D` are trivial, so is the
Müger centre of `E`: a transparent simple object of `E` is some `T (X, Y)` with `X` and `Y`
simple and transparent, hence isomorphic to the unit objects. -/
theorem hasTrivialMugerCenter_of_isDeligneProduct [IsFusion k C] [IsFusion k D]
    (hT : IsDeligneProduct k T) (hb : IsProdBraided T) (hC : HasTrivialMugerCenter C)
    (hD : HasTrivialMugerCenter D) : HasTrivialMugerCenter E := by
  have hE : IsFusion k E := isFusion_of_isDeligneProduct hT
  have : Simple (𝟙_ C) := IsFusion.simple_unit k C
  have : Simple (𝟙_ D) := IsFusion.simple_unit k D
  have : Simple (𝟙_ E) := IsFusion.simple_unit k E
  rw [hasTrivialMugerCenter_iff_forall_simple k] at hC hD ⊢
  intro Z hZ hZT
  obtain ⟨X, Y, g, p, hX, hY, hgp⟩ := hT.exists_simple_retract (id_nonzero Z)
  have hS : Simple (T.obj (X, Y)) := hT.simple_obj hX hY
  have hg : g ≠ 0 := fun h0 => id_nonzero (T.obj (X, Y)) (by rw [← hgp, h0, zero_comp])
  have := IsLocallyFinite.hasKernels k E
  have : IsIso g := isIso_of_hom_simple hg
  have hXY : mugerCenter E (T.obj (X, Y)) := centralizer_of_iso (asIso g).symm hZT
  obtain ⟨eX⟩ := hC X hX (hb.mugerCenter_left hT (id_nonzero Y) hXY)
  obtain ⟨eY⟩ := hD Y hY (hb.mugerCenter_right hT (id_nonzero X) hXY)
  exact ⟨(asIso g).symm ≪≫ T.mapIso (eX.prod eY) ≪≫ (Functor.Monoidal.εIso T).symm⟩

/-- **The Deligne product of two modular categories is modular.**  Let `C` and `D` be modular
categories over an algebraically closed field, with twists `θ` and `θ'`, and let a monoidal
functor `T : C × D ⥤ E` exhibit the braided category with duals `E` as their Deligne product,
compatibly with the braidings, and let `θE` be the product of the twists along `T`.  Then `E`
is modular with twist `θE`. -/
theorem isModular_of_isDeligneProduct (hC : IsModular k θ) (hD : IsModular k θ')
    (hT : IsDeligneProduct k T) (hb : IsProdBraided T) (hθ : IsProdTwist T θ θ' θE) :
    IsModular k θE := by
  have := hC.1.1
  have := hD.1.1
  have hE : IsPremodular k θE := isPremodular_of_isDeligneProduct hC.1 hD.1 hT hb hθ
  have := hE.1
  have hC' := (isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter k θ hC.1
    fun X _ => IsLocallyFinite.bijective_algebraMap_end k X).mp hC
  have hD' := (isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter k θ' hD.1
    fun X _ => IsLocallyFinite.bijective_algebraMap_end k X).mp hD
  rw [isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter k θE hE
      fun X _ => IsLocallyFinite.bijective_algebraMap_end k X,
    premodularDim_eq_mul_of_isDeligneProduct hC.1 hD.1 hE hT hb hθ]
  exact ⟨mul_ne_zero hC'.1 hD'.1, hasTrivialMugerCenter_of_isDeligneProduct hT hb hC'.2 hD'.2⟩

omit [Field k] [IsAlgClosed k] [Preadditive C] [Linear k C] [Preadditive D] [Linear k D]
  [Preadditive E] [Linear k E] in
/-- Let `T : C × D ⥤ E` be a monoidal functor that is braided for the direct product braiding
and carries the pair of automorphisms `θ`, `θ'` of the identity functors to `θE`.  Then the
trace of the double braiding of `T (X, Y)` and `T (X', Y')` is the image under `T` of the pair
of the traces of the double braidings of `X`, `X'` and of `Y`, `Y'`, transported along the unit
isomorphism of `T`. -/
theorem sPairing_map_prod (hb : IsProdBraided T) (hθ : IsProdTwist T θ θ' θE) (X X' : C)
    (Y Y' : D) :
    sPairing θE (T.obj (X, Y)) (T.obj (X', Y')) =
      ε T ≫ T.map (Prod.mkHom (sPairing θ X X') (sPairing θ' Y Y')) ≫ η T := by
  have h := hb.doubleBraiding X X' Y Y'
  have h' : (β_ (T.obj (X, Y)) (T.obj (X', Y'))).hom ≫ (β_ (T.obj (X', Y')) (T.obj (X, Y))).hom =
      (Functor.Monoidal.μIso T (X, Y) (X', Y')).symm.inv ≫
        T.map (Prod.mkHom ((β_ X X').hom ≫ (β_ X' X).hom) ((β_ Y Y').hom ≫ (β_ Y' Y).hom)) ≫
        (Functor.Monoidal.μIso T (X, Y) (X', Y')).symm.hom := by
    rw [← Category.assoc]
    exact (Iso.eq_comp_inv _).2 h
  unfold sPairing
  rw [h', ribbonTrace_conj]
  exact ribbonTrace_map_prod T hb θ θ' θE hθ _ _

omit [IsAlgClosed k] in
/-- **The S-matrix of a Deligne product.**  In a Deligne product of two braided categories with
twists whose unit objects have only scalar endomorphisms, the entry of the S-matrix at
`T (X, Y)` and `T (X', Y')` is the product of the entries at `X`, `X'` and at `Y`, `Y'`. -/
theorem endScalar_sPairing_map_prod (hT : IsDeligneProduct k T) (hb : IsProdBraided T)
    (hθ : IsProdTwist T θ θ' θE) (hC : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (hD : Function.Bijective (algebraMap k (End (𝟙_ D)))) (X X' : C) (Y Y' : D) :
    endScalar k (sPairing θE (T.obj (X, Y)) (T.obj (X', Y'))) =
      endScalar k (sPairing θ X X') * endScalar k (sPairing θ' Y Y') := by
  have hne : 𝟙 (𝟙_ E) ≠ 0 := by
    intro h0
    have h1 : 𝟙 (T.obj (𝟙_ (C × D))) = 0 := by
      rw [← Functor.Monoidal.η_ε T, ← Category.id_comp (ε T), h0, zero_comp, comp_zero]
    exact hT.id_ne_zero (id_ne_zero_of_bijective_algebraMap hC)
      (id_ne_zero_of_bijective_algebraMap hD) h1
  have hx : sPairing θ X X' = endScalar k (sPairing θ X X') • 𝟙 (𝟙_ C) :=
    (endScalar_smul_id_eq hC _).symm
  have hy : sPairing θ' Y Y' = endScalar k (sPairing θ' Y Y') • 𝟙 (𝟙_ D) :=
    (endScalar_smul_id_eq hD _).symm
  have h1 : sPairing θE (T.obj (X, Y)) (T.obj (X', Y')) =
      (endScalar k (sPairing θ X X') * endScalar k (sPairing θ' Y Y')) • 𝟙 (𝟙_ E) := by
    rw [sPairing_map_prod hb hθ, hx, hy, hT.map_smul_id_smul_id, Linear.smul_comp,
      Linear.comp_smul, ← hx, ← hy]
    exact congrArg _ ((congrArg (ε T ≫ ·) (Category.id_comp (η T))).trans
      (Functor.Monoidal.ε_η T))
  rw [h1]
  exact endScalar_smul_id k hne _

/-- **The rank of a Deligne product.**  In a Deligne product of two braided fusion categories
over an algebraically closed field, the number of isomorphism classes of simple objects is the
product of the numbers for the two factors. -/
theorem card_simpleClass_of_isDeligneProduct [IsFusion k C] [IsFusion k D]
    (hT : IsDeligneProduct k T) (hb : IsProdBraided T) :
    Nat.card (SimpleClass E) = Nat.card (SimpleClass C) * Nat.card (SimpleClass D) := by
  have hE : IsFusion k E := isFusion_of_isDeligneProduct hT
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : Finite (SimpleClass D) := SimpleClass.finite_of_isFiniteAbelian k D
  have : Finite (SimpleClass E) := SimpleClass.finite_of_isFiniteAbelian k E
  have := Fintype.ofFinite (SimpleClass C)
  have := Fintype.ofFinite (SimpleClass D)
  have := Fintype.ofFinite (SimpleClass E)
  obtain ⟨θE, hθ⟩ : ∃ θE : 𝟭 E ≅ 𝟭 E, IsProdTwist T (Iso.refl (𝟭 C)) (Iso.refl (𝟭 D)) θE :=
    ⟨Iso.refl _, fun X Y => (T.map_id (X, Y)).symm⟩
  have h := finsum_twistScalar_ribbonScalarDim_eq_sum_of_isDeligneProduct hT hb hθ
    (fun _ _ => (1 : ℕ))
  rw [finsum_eq_sum_of_fintype] at h
  simpa [Nat.card_eq_fintype_card] using h

end Modular

namespace VecG

open groupCohomology

variable {k : Type u₁} [CommRing k] {G : Type u₂} [CommGroup G] {H : Type u₃} [CommGroup H]
  (ζ : mulAbelianCocycles₃ G kˣ) (ζ' : mulAbelianCocycles₃ H kˣ)

/-- Graded vector spaces with the braidings of abelian 3-cocycles on `G` and on `H`: the ribbon
twist of `Vec_{G × H}` for the product cocycle is the product of the ribbon twists of `Vec_G`
and `Vec_H` along the external product functor. -/
theorem isProdTwist_twist_external :
    IsProdTwist (external ζ ζ') (twist ζ) (twist ζ') (twist (mulAbelianCocycles₃.prod ζ ζ')) := by
  intro X Y
  rw [twist_hom_app, twist_hom_app, twist_hom_app]
  change _ = extMap _ _
  rw [extMap_mono]
  exact mono_congr (fun _ => rfl) (fun p => (Units.val_mul _ _).trans rfl)

end VecG

end TensorCat
