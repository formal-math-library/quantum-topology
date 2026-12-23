import Canon.Lemmas.DeligneProduct.Simples
import Canon.Lemmas.DrinfeldCenter.EmbeddingClass
import Canon.Lemmas.DrinfeldCenter.Transport
import Canon.Lemmas.ModularExtension.Mext.CanonicalAlgebraHom
import Canon.Lemmas.ModularExtension.Relative.CentralFactor
import Canon.Lemmas.ModularExtension.Relative.CentralPairs
import Canon.Lemmas.ModularExtension.Relative.Character
import Canon.Lemmas.ModularExtension.Relative.Extension
import Canon.Lemmas.TensorCat.FPGauss.Deligne
import Canon.Lemmas.TensorCat.RankBound
import Canon.Lemmas.TensorCat.StrongFrobenius.Core
import Canon.Lemmas.TensorCat.WittGroup.DeligneFPdim

/-!
# A fusion category as the modules over a canonical algebra

Let `B` be a braided fusion category with braided functors `ι₁ : B ⥤ M₁` and `ι₂ : B ⥤ M₂`, the
second one full, and let `L = ⨁ₓ T (ι₁ x*, ι₂ x)` be the canonical algebra of `B` in the Deligne
product `P` of `M₁`, with the reverse braiding, and `M₂`. Let `F` be a fusion category with braided
functors from `M₁`, with the reverse braiding, and from `M₂` to its Drinfeld centre, which are full
and faithful to `F`, have values that centralize each other and agree on `B` in `F`. If they have no
other common values in `F` than those of `B`, and `F` has the dimension of the category of modules
over `L`, then `F` is this category: `TensorCat.canonicalAlgebra.exists_equivalence`.

* `TensorCat.canonicalAlgebra.exists_character`: the algebra map from the image of `L` in `F` to the
  unit object.
* `TensorCat.canonicalAlgebra.FPdim_eq`: the dimension of `L` is that of `B`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor (MonoidallyIso)

universe v₁ v u₁ u₂ u₃ u₄ u₅

namespace TensorCat

section Support

variable {k : Type*} [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [RightRigidCategory D] [IsFusion k D]
  {F : Type u₃} [Category.{v} F] [Preadditive F] [Linear k F] [MonoidalCategory F] [IsFusion k F]
  [MonoidalPreadditive F]

include k in
/-- Full and faithful monoidal functors `S` and `S'` between fusion categories agree at `m` and the
dual of `n` when there is a morphism `S m ⊗ S' n ⟶ 𝟙` that is not zero. -/
theorem nonempty_iso_obj_rightDual (S : C ⥤ F) [S.Additive] [S.Linear k] [S.Full] [S.Faithful]
    (S' : D ⥤ F) [S'.Monoidal] [S'.Additive] [S'.Linear k] [S'.Full] [S'.Faithful] {m : C} {n : D}
    (hm : Simple m) (hn : Simple n) {g : S.obj m ⊗ S'.obj n ⟶ 𝟙_ F} (hg : g ≠ 0) :
    Nonempty (S.obj m ≅ S'.obj nᘁ) := by
  let _ := Functor.Monoidal.mapExactPairing S' n nᘁ
  have := simple_map_of_full k S m
  have : Simple nᘁ := IsMultitensor.simple_of_exactPairing k n nᘁ
  have := simple_map_of_full k S' nᘁ
  have := IsLocallyFinite.hasKernels k F
  have h : Published3.GluingAlgebra.bend (S'.obj nᘁ) g ≠ 0 := fun h0 => hg (by
    rw [← Published3.GluingAlgebra.bend_tensorHom_id_comp_evaluation (S'.obj nᘁ) g, h0,
      MonoidalPreadditive.zero_tensor, zero_comp])
  have := isIso_of_hom_simple h
  exact ⟨asIso (Published3.GluingAlgebra.bend (S'.obj nᘁ) g)⟩

end Support

namespace canonicalAlgebra

open CanonicalAlgebra Published3.GluingAlgebra

attribute [local instance] CanonicalAlgebra.fintypeSimpleClass

variable {B : Type u₁} [Category.{v₁} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RightRigidCategory B]
  [IsFusion ℂ B]
  {M₁ : Type u₂} [Category.{v} M₁] [Preadditive M₁] [Linear ℂ M₁] [MonoidalCategory M₁]
  [BraidedCategory M₁]
  {M₂ : Type u₃} [Category.{v} M₂] [Preadditive M₂] [Linear ℂ M₂] [MonoidalCategory M₂]
  [BraidedCategory M₂]
  {P : Type u₄} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [BraidedCategory P] [MonoidalPreadditive P] [HasFiniteBiproducts P]
  (ι₁ : B ⥤ M₁) [ι₁.Braided] [ι₁.Additive] [ι₁.Linear ℂ]
  (ι₂ : B ⥤ M₂) [ι₂.Braided] [ι₂.Additive] [ι₂.Linear ℂ]
  (T : RevBraided M₁ × M₂ ⥤ P) [T.Monoidal]
  [hT : Fact (IsDeligneProduct ℂ T)] [hb : Fact (IsProdBraided T)]
  {F : Type u₅} [Category.{v} F] [Preadditive F] [Linear ℂ F] [MonoidalCategory F]
  [MonoidalPreadditive F] [MonoidalLinear ℂ F]

omit [BraidedCategory P] hb [Linear ℂ F] [MonoidalLinear ℂ F] in
/-- The character of the canonical algebra that is given by a monoidal isomorphism. -/
theorem exists_character (G : P ⥤ F) [G.Monoidal] [G.Additive] (S : B ⥤ F) [S.Monoidal]
    (h : MonoidallyIso (pairFunctor ι₁ ι₂ T ⋙ G) (tensor B ⋙ S)) :
    ∃ (e : G.obj (canonicalAlgebra ι₁ ι₂ T) ⟶ 𝟙_ F),
      (Functor.LaxMonoidal.ε G ≫ G.map MonObj.one ≫ e = 𝟙 (𝟙_ F)) ∧
      (Functor.LaxMonoidal.μ G _ _ ≫ G.map MonObj.mul ≫ e = (e ⊗ₘ e) ≫ (λ_ (𝟙_ F)).hom) ∧
      ∀ [S.Full] (x y : B) (g : G.obj ((pairFunctor ι₁ ι₂ T).obj (x, y)) ⟶ 𝟙_ F),
        ∃ t : (pairFunctor ι₁ ι₂ T).obj (x, y) ⟶ canonicalAlgebra ι₁ ι₂ T, G.map t ≫ e = g := by
  obtain ⟨ψ, hψ⟩ := h
  obtain ⟨e, h₀, h₁, h₂⟩ := Published3.GluingAlgebra.exists_character
    (fun c : SimpleClass B => (c.out)ᘁ) (isBilinear_pairFunctor ι₁ ι₂ hT.out)
    (isSplitSemisimple_out ℂ inferInstance) G S ψ
  refine ⟨e, h₁, h₂, fun {_} x y g => ?_⟩
  obtain ⟨f, hf⟩ := S.map_surjective (ψ.inv.app (x, y) ≫ g ≫ Functor.LaxMonoidal.ε S)
  refine ⟨_, (h₀ f).trans ?_⟩
  rw [hf]
  simp

variable [IsFusion ℂ M₁] [IsFusion ℂ M₂]

omit [BraidedCategory B] [MonoidalPreadditive B] [MonoidalLinear ℂ B] [BraidedCategory M₁]
  [BraidedCategory M₂] [MonoidalCategory P] [BraidedCategory P] [MonoidalPreadditive P]
  [ι₁.Braided] [ι₁.Additive] [Functor.Linear ℂ ι₁] [ι₂.Braided] [ι₂.Additive]
  [Functor.Linear ℂ ι₂] [T.Monoidal] hb [Linear ℂ F] [MonoidalPreadditive F] [MonoidalLinear ℂ F] in
/-- A character of the canonical algebra `L` through which every morphism from a value of the
functor of pairs factors is universal: every morphism `G X ⟶ 𝟙` factors through it, if only the
values of the functor of pairs have such morphisms. -/
theorem exists_map_comp_eq (G : P ⥤ F) [G.Additive] (e : G.obj (canonicalAlgebra ι₁ ι₂ T) ⟶ 𝟙_ F)
    (he : ∀ (x y : B) (g : G.obj ((pairFunctor ι₁ ι₂ T).obj (x, y)) ⟶ 𝟙_ F),
      ∃ t : (pairFunctor ι₁ ι₂ T).obj (x, y) ⟶ canonicalAlgebra ι₁ ι₂ T, G.map t ≫ e = g)
    (hG : ∀ (m : RevBraided M₁) (n : M₂) (g : G.obj (T.obj (m, n)) ⟶ 𝟙_ F), Simple m → Simple n →
      g ≠ 0 → ∃ x y : B, Nonempty (m ≅ (RevBraided.toRev ι₁).obj x) ∧ Nonempty (n ≅ ι₂.obj y))
    (X : P) (g : G.obj X ⟶ 𝟙_ F) : ∃ t : X ⟶ canonicalAlgebra ι₁ ι₂ T, G.map t ≫ e = g := by
  obtain ⟨D⟩ := hT.out.nonempty_decomposition_out X
  have h (j : Fin D.n) : ∃ t, G.map t ≫ e = G.map (D.ι j) ≫ g := by
    by_cases h0 : G.map (D.ι j) ≫ g = 0
    · exact ⟨0, by rw [h0, G.map_zero, zero_comp]⟩
    · obtain ⟨x, y, ⟨a⟩, ⟨b⟩⟩ := hG _ _ _ inferInstance inferInstance h0
      let i : T.obj ((D.idx j).1.out, (D.idx j).2.out) ≅ (pairFunctor ι₁ ι₂ T).obj (x, y) :=
        T.mapIso (a.prod b)
      obtain ⟨t, ht⟩ := he x y (G.map i.inv ≫ G.map (D.ι j) ≫ g)
      refine ⟨i.hom ≫ t, ?_⟩
      rw [G.map_comp, Category.assoc, ht, ← G.map_comp_assoc, Iso.hom_inv_id, G.map_id,
        Category.id_comp]
  choose t ht using h
  refine ⟨∑ j, D.π j ≫ t j, ?_⟩
  rw [G.map_sum, Preadditive.sum_comp]
  calc ∑ j, G.map (D.π j ≫ t j) ≫ e = ∑ j, G.map (D.π j ≫ D.ι j) ≫ g :=
        Finset.sum_congr rfl fun j _ => by
          rw [G.map_comp, Category.assoc, ht, G.map_comp, Category.assoc]
    _ = g := by rw [← Preadditive.sum_comp, ← G.map_sum, D.total, G.map_id, Category.id_comp]

omit [MonoidalPreadditive B] [MonoidalLinear ℂ B] [BraidedCategory P] [MonoidalPreadditive P]
  [Functor.Linear ℂ ι₁] [Functor.Linear ℂ ι₂] hb in
/-- The canonical algebra has the dimension of the category. -/
theorem FPdim_eq [IsFusion ℂ P] : FPdim (canonicalAlgebra ι₁ ι₂ T) = FPdimCat ℂ B := by
  classical
  let e := Fintype.equivFin (SimpleClass B)
  let S : Fin (Fintype.card (SimpleClass B)) → P := fun i =>
    summand (pairFunctor ι₁ ι₂ T) (fun c : SimpleClass B => c.out)
      (fun c : SimpleClass B => (c.out)ᘁ) (e.symm i)
  let φ : ⨁ S ≅ canonicalAlgebra ι₁ ι₂ T :=
    biproduct.whiskerEquiv e.symm fun i => Iso.refl (S i)
  rw [← FrobeniusPerron.FPdim_eq_of_iso φ]
  refine (FPdim_bicone ℂ (biproduct.bicone S) (biproduct.isBilimit S)).trans ?_
  rw [FPdimCat, finsum_eq_sum_of_fintype, ← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  let _ := IsLocallyFinite.toAbelian ℂ B
  let _ := IsLocallyFinite.toAbelian ℂ (RevBraided M₁)
  let _ := IsLocallyFinite.toAbelian ℂ M₂
  have := preservesFiniteLimits_of_isSemisimple ℂ (RevBraided.toRev ι₁)
  have := preservesFiniteColimits_of_isSemisimple ℂ (RevBraided.toRev ι₁)
  have := preservesFiniteLimits_of_isSemisimple ℂ ι₂
  have := preservesFiniteColimits_of_isSemisimple ℂ ι₂
  change FPdim (T.obj ((RevBraided.toRev ι₁).obj ((e.symm i).out)ᘁ, ι₂.obj (e.symm i).out)) = _
  rw [hT.out.FPdim_map_prod, FrobeniusPerron.FPdim_map_obj ℂ ℂ (RevBraided.toRev ι₁),
    FrobeniusPerron.FPdim_map_obj ℂ ℂ ι₂,
    show FPdim (((e.symm i).out)ᘁ : B) = FPdim (e.symm i).out from
      GrothendieckRing.perronEigenvalue_mk_eq_of_exactPairing_of_isFusion ℂ (e.symm i).out
        (((e.symm i).out)ᘁ : B), sq]

variable [IsFusion ℂ P] [MonoidalLinear ℂ P] [IsFusion ℂ F] {A : P} [MonObj A] [IsCommMonObj A]

/-- **Reconstruction.** A fusion category `F` with functors `x₁` and `x₂` to its centre that agree
on `B`, as described above, is the category of modules over the canonical algebra, or over an
algebra `A` isomorphic to it: there is a braided functor `Φ` to the centre of `F` extending `x₁` and
`x₂`, and an equivalence `K` from the modules over `A` to `F` that carries the free module on `X` to
`Φ X`. -/
theorem exists_equivalence [ι₂.Full] (hA : IsCondensable ℂ A) (i : canonicalAlgebra ι₁ ι₂ T ≅ A)
    [IsMonHom i.hom] (x₁ : RevBraided M₁ ⥤ DrinfeldCenter F) [x₁.Braided] [x₁.Additive]
    [x₁.Linear ℂ] [(x₁ ⋙ DrinfeldCenter.forget F).Full] [(x₁ ⋙ DrinfeldCenter.forget F).Faithful]
    (x₂ : M₂ ⥤ DrinfeldCenter F) [x₂.Braided] [x₂.Additive] [x₂.Linear ℂ]
    [(x₂ ⋙ DrinfeldCenter.forget F).Full] [(x₂ ⋙ DrinfeldCenter.forget F).Faithful]
    (hc : ∀ X Y, Centralize (x₁.obj X) (x₂.obj Y))
    (hσ : MonoidallyIso (RevBraided.toRev ι₁ ⋙ x₁ ⋙ DrinfeldCenter.forget F)
      (ι₂ ⋙ x₂ ⋙ DrinfeldCenter.forget F))
    (hJ : ∀ X Y, Nonempty ((x₁ ⋙ DrinfeldCenter.forget F).obj X ≅
      (x₂ ⋙ DrinfeldCenter.forget F).obj Y) → ∃ b : B, Nonempty (Y ≅ ι₂.obj b))
    (hF : FPdimCat ℂ F * FPdimCat ℂ B ≤ FPdimCat ℂ M₁ * FPdimCat ℂ M₂) :
    ∃ (Φ : P ⥤ DrinfeldCenter F) (_ : Φ.Braided) (K : ProjMod A ⥤ F) (_ : K.Monoidal),
      Φ.Additive ∧ Φ.Linear ℂ ∧ MonoidallyIso (T ⋙ Φ) (x₁.prod x₂ ⋙ tensor (DrinfeldCenter F)) ∧
        K.IsEquivalence ∧ K.Additive ∧ K.Linear ℂ ∧
          MonoidallyIso (ProjMod.free A ⋙ K) (Φ ⋙ DrinfeldCenter.forget F) := by
  let U := DrinfeldCenter.forget F
  have : HasFiniteBiproducts F := IsLocallyFinite.hasFiniteBiproducts ℂ F
  have : HasFiniteBiproducts (DrinfeldCenter F) := CenterBiproduct.hasFiniteBiproducts
  obtain ⟨Φ, _, _, _, hΦ⟩ := hT.out.exists_extension_monoidallyIso hb.out x₁ x₂ hc
  let J := (RevBraided.toRev ι₁).prod ι₂
  let S := (ι₂ ⋙ x₂) ⋙ U
  have h₁ : MonoidallyIso ((J ⋙ T) ⋙ Φ ⋙ U) (J ⋙ ((x₁.prod x₂ ⋙ tensor (DrinfeldCenter F)) ⋙ U)) :=
    (MonoidallyIso.assoc J T (Φ ⋙ U)).trans
      (((MonoidallyIso.assoc T Φ U).symm.trans (hΦ.comp_right U)).comp_left J)
  have h₂ : MonoidallyIso (J ⋙ ((x₁.prod x₂ ⋙ tensor (DrinfeldCenter F)) ⋙ U))
      (((RevBraided.toRev ι₁ ⋙ x₁).prod (ι₂ ⋙ x₂) ⋙ tensor (DrinfeldCenter F)) ⋙ U) :=
    (MonoidallyIso.assoc J (x₁.prod x₂ ⋙ tensor (DrinfeldCenter F)) U).symm.trans
      (((MonoidallyIso.assoc J (x₁.prod x₂) (tensor (DrinfeldCenter F))).symm.trans
        ((MonoidallyIso.prod_comp (RevBraided.toRev ι₁) ι₂ x₁ x₂).comp_right _)).comp_right U)
  have h₃ := DrinfeldCenter.monoidallyIso_prod_tensor (RevBraided.toRev ι₁ ⋙ x₁) (ι₂ ⋙ x₂)
    ((MonoidallyIso.assoc (RevBraided.toRev ι₁) x₁ U).trans
      (hσ.trans (MonoidallyIso.assoc ι₂ x₂ U).symm))
  have h₄ : MonoidallyIso (pairFunctor ι₁ ι₂ T ⋙ Φ ⋙ U) (tensor B ⋙ S) :=
    h₁.trans (h₂.trans (h₃.trans (MonoidallyIso.assoc (tensor B) (ι₂ ⋙ x₂) U)))
  have : S.Full := inferInstanceAs (ι₂ ⋙ (x₂ ⋙ U)).Full
  obtain ⟨e, he₁, he₂, he₃⟩ := exists_character ι₁ ι₂ T (Φ ⋙ U) S h₄
  have hsupp (m : RevBraided M₁) (n : M₂) (g : (Φ ⋙ U).obj (T.obj (m, n)) ⟶ 𝟙_ F) (hm : Simple m)
      (hn : Simple n) (hg : g ≠ 0) : ∃ x y : B, Nonempty (m ≅ (RevBraided.toRev ι₁).obj x) ∧
        Nonempty (n ≅ ι₂.obj y) := by
    let _ : RightRigidCategory M₂ := (IsMultitensor.rigidCategory ℂ M₂).toRightRigidCategory
    obtain ⟨θ, _⟩ := hΦ
    obtain ⟨σ, _⟩ := hσ
    let g' : (x₁ ⋙ U).obj m ⊗ (x₂ ⋙ U).obj n ⟶ 𝟙_ F := (U).map (θ.inv.app (m, n)) ≫ g
    have hg' : g' ≠ 0 := fun h0 => by
      have h1 : (U).map (θ.hom.app (m, n)) ≫ (U).map (θ.inv.app (m, n)) ≫ g = g := by
        rw [← (U).map_comp_assoc, Iso.hom_inv_id_app, (U).map_id]
        exact Category.id_comp g
      exact hg (h1.symm.trans ((congrArg (_ ≫ ·) h0).trans comp_zero))
    obtain ⟨a⟩ := nonempty_iso_obj_rightDual (k := ℂ) (x₁ ⋙ U) (x₂ ⋙ U) hm hn hg'
    obtain ⟨b, ⟨c⟩⟩ := hJ m nᘁ ⟨a⟩
    obtain ⟨y, ⟨p⟩⟩ := IsMultitensor.exists_leftDual ℂ b
    let _ := Functor.Monoidal.mapExactPairing ι₂ y b
    exact ⟨b, y, ⟨(x₁ ⋙ U).preimageIso (a ≪≫ (x₂ ⋙ U).mapIso c ≪≫ (σ.app b).symm)⟩,
      ⟨leftDualIso (inferInstance : ExactPairing n nᘁ) (exactPairingCongrRight c)⟩⟩
  have he₄ := exists_map_comp_eq ι₁ ι₂ T (Φ ⋙ U) e he₃ hsupp
  have := hA.1
  let G := Φ ⋙ U
  let e' : G.obj A ⟶ 𝟙_ F := G.map i.inv ≫ e
  have he₁' : Functor.LaxMonoidal.ε G ≫ G.map MonObj.one ≫ e' = 𝟙 (𝟙_ F) := by
    rw [← he₁, ← Functor.map_comp_assoc, IsMonHom.one_hom]
  have he₂' : Functor.LaxMonoidal.μ G A A ≫ G.map MonObj.mul ≫ e' =
      (e' ⊗ₘ e') ≫ (λ_ (𝟙_ F)).hom := by
    rw [← Functor.map_comp_assoc, IsMonHom.mul_hom, G.map_comp, Category.assoc,
      ← Functor.LaxMonoidal.μ_natural_assoc, he₂, tensorHom_comp_tensorHom_assoc]
  have he₄' (X : P) (g : G.obj X ⟶ 𝟙_ F) : ∃ t : X ⟶ A, G.map t ≫ e' = g := by
    obtain ⟨t, ht⟩ := he₄ X g
    exact ⟨t ≫ i.hom, by rw [← ht, ← Functor.map_comp_assoc, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]⟩
  have hFP : FPdimCat ℂ F * FPdim A ≤ FPdimCat ℂ P := by
    rw [← FrobeniusPerron.FPdim_eq_of_iso i, FPdim_eq, hT.out.FPdimCat_eq_mul]
    exact hF
  obtain ⟨K, hK, h⟩ := ProjMod.exists_equivalence_of_central ℂ hA Φ e' he₁' he₂' he₄' hFP
  exact ⟨Φ, inferInstance, K, hK, inferInstance, inferInstance, hΦ, h⟩

end canonicalAlgebra

end TensorCat
