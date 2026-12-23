import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.Copower
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Deligne–Kelly products as balanced products over vector spaces

Let vector spaces act on two linear categories with small coproducts by copowers. A bifunctor out
of them which is linear and cocontinuous in each variable carries exactly one balancing, every
transformation of such bifunctors respects it, and so a balanced Deligne–Kelly product over vector
spaces is a Deligne–Kelly product.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon.Copower

universe v u₁ u₂ u₃ u

variable {k : Type v} [Field k]
  {M : Type u₁} [Category.{v} M] [Preadditive M] [Linear k M] [HasCoproducts.{v} M]
  {N : Type u₂} [Category.{v} N] [Preadditive N] [Linear k N] [HasCoproducts.{v} N]

attribute [local instance] leftAction rightAction

section Value

variable {L : Type u₃} [Category.{v} L] [Preadditive L] [Linear k L] {G : M ⥤ L}
  (hG : IsCocontinuousLinear k G) {V W : ModuleCat.{v} k} {m : M} {Z : L}

include hG in
/-- The value of a cocontinuous linear functor at a copower is a coproduct of its values at the
object. -/
theorem nonempty_isColimit_map :
    Nonempty (IsColimit (Cofan.mk (G.obj (obj V m)) fun i ↦
      G.map (ι V m (Module.Basis.ofVectorSpace k V i)))) := by
  have := hG.preservesColimits
  refine ⟨isColimitCofanMkObjOfIsColimit G _ _ (IsColimit.ofIsoColimit
    (coproductIsCoproduct fun _ : Module.Basis.ofVectorSpaceIndex k V ↦ m) ?_)⟩
  exact Cofan.ext (Iso.refl _) fun i ↦ (Category.comp_id _).trans (ι_basis i).symm

include hG in
/-- Morphisms out of the value at a copower agree if they agree after the image of every
coprojection. -/
theorem map_hom_ext {f g : G.obj (obj V m) ⟶ Z}
    (h : ∀ x, G.map (ι V m x) ≫ f = G.map (ι V m x) ≫ g) : f = g :=
  Cofan.IsColimit.hom_ext (nonempty_isColimit_map hG).some _ _ fun _ ↦ h _

include hG in
/-- Morphisms out of the value at the copower by a tensor product agree if they agree at pure
tensors. -/
theorem map_hom_ext_tensor {f g : G.obj (obj (V ⊗ W) m) ⟶ Z}
    (h : ∀ (x : V) (y : W), G.map (ι _ m (x ⊗ₜ y)) ≫ f = G.map (ι _ m (x ⊗ₜ y)) ≫ g) : f = g := by
  have := hG.additive
  have := hG.linear
  refine map_hom_ext hG fun t ↦ ?_
  exact LinearMap.congr_fun (TensorProduct.ext'
    (g := Linear.rightComp k _ f ∘ₗ G.mapLinearMap k ∘ₗ ι (V ⊗ W) m)
    (h := Linear.rightComp k _ g ∘ₗ G.mapLinearMap k ∘ₗ ι (V ⊗ W) m) h) t

/-- The morphism out of the value at a copower given by a linear map. -/
noncomputable def mapDesc (φ : V →ₗ[k] (G.obj m ⟶ Z)) : G.obj (obj V m) ⟶ Z :=
  Cofan.IsColimit.desc (nonempty_isColimit_map hG).some
    fun i ↦ φ (Module.Basis.ofVectorSpace k V i)

/-- A morphism out of the value at a copower given by a linear map has that map's values at the
images of the coprojections. -/
@[simp]
theorem map_ι_mapDesc (φ : V →ₗ[k] (G.obj m ⟶ Z)) (x : V) :
    G.map (ι V m x) ≫ mapDesc hG φ = φ x :=
  have := hG.additive
  have := hG.linear
  LinearMap.congr_fun ((Module.Basis.ofVectorSpace k V).ext
    (f₁ := Linear.rightComp k _ (mapDesc hG φ) ∘ₗ G.mapLinearMap k ∘ₗ ι V m) (f₂ := φ)
    fun i ↦ Cofan.IsColimit.fac (nonempty_isColimit_map hG).some
      (fun j ↦ φ (Module.Basis.ofVectorSpace k V j)) i) x

end Value

variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  {F : M ⥤ N ⥤ P} (hF : IsCocontinuousBilinear k F)

/-- The images of the coprojections in the second variable, linearly in the vector. -/
noncomputable def mapSecond (V : ModuleCat.{v} k) (m : M) (n : N) :
    V →ₗ[k] ((F.obj m).obj n ⟶ (F.obj m).obj (obj V n)) :=
  have := (hF.cocontinuousLinear_left m).additive
  have := (hF.cocontinuousLinear_left m).linear
  (F.obj m).mapLinearMap k ∘ₗ ι V n

/-- The images of the coprojections in the first variable, linearly in the vector. -/
noncomputable def mapFirst (V : ModuleCat.{v} k) (m : M) (n : N) :
    V →ₗ[k] ((F.obj m).obj n ⟶ (F.obj (obj V m)).obj n) :=
  have := (hF.cocontinuousLinear_right n).additive
  have := (hF.cocontinuousLinear_right n).linear
  (F.flip.obj n).mapLinearMap k ∘ₗ ι V m

/-- A bifunctor cocontinuous in each variable commutes with copowers in each variable. -/
noncomputable def balanceIso (V : ModuleCat.{v} k) (m : M) (n : N) :
    (F.obj (obj V m)).obj n ≅ (F.obj m).obj (obj V n) where
  hom := mapDesc (hF.cocontinuousLinear_right n) (mapSecond hF V m n)
  inv := mapDesc (hF.cocontinuousLinear_left m) (mapFirst hF V m n)
  hom_inv_id := map_hom_ext (hF.cocontinuousLinear_right n) fun x ↦ by
    rw [← Category.assoc, map_ι_mapDesc]
    exact (map_ι_mapDesc _ _ x).trans (Category.comp_id _).symm
  inv_hom_id := map_hom_ext (hF.cocontinuousLinear_left m) fun x ↦ by
    rw [← Category.assoc, map_ι_mapDesc]
    exact (map_ι_mapDesc (hF.cocontinuousLinear_right n) _ x).trans (Category.comp_id _).symm

/-- The balancing exchanges the images of the coprojections. -/
theorem map_ι_balanceIso_hom (V : ModuleCat.{v} k) (m : M) (n : N) (x : V) :
    (F.map (ι V m x)).app n ≫ (balanceIso hF V m n).hom = (F.obj m).map (ι V n x) :=
  map_ι_mapDesc (hF.cocontinuousLinear_right n) _ x

/-- A bifunctor cocontinuous in each variable as a balanced functor over vector spaces. -/
noncomputable def balanced : BalancedFunctor k (ModuleCat.{v} k) M N P where
  toFunctor := F
  rightExactLinear_left m := (hF.cocontinuousLinear_left m).isRightExactLinear
  rightExactLinear_right n := (hF.cocontinuousLinear_right n).isRightExactLinear
  balance m V n := balanceIso hF V m n
  balance_naturality_left {m m'} f V n := map_hom_ext (hF.cocontinuousLinear_right n) fun x ↦ by
    change (F.map (ι V m x)).app n ≫ (F.map (mapRight V f)).app n ≫ _ =
      (F.map (ι V m x)).app n ≫ _ ≫ _
    rw [← NatTrans.comp_app_assoc, ← F.map_comp, ι_mapRight, reassoc_of% map_ι_balanceIso_hom,
      F.map_comp, NatTrans.comp_app_assoc, map_ι_balanceIso_hom]
    exact ((F.map f).naturality _).symm
  balance_naturality_middle m {V W} g n := map_hom_ext (hF.cocontinuousLinear_right n) fun x ↦ by
    change (F.map (ι V m x)).app n ≫ (F.map (mapLeft g m)).app n ≫ _ =
      (F.map (ι V m x)).app n ≫ _ ≫ (F.obj m).map (mapLeft g n)
    rw [← NatTrans.comp_app_assoc, ← F.map_comp, ι_mapLeft, map_ι_balanceIso_hom,
      reassoc_of% map_ι_balanceIso_hom, ← (F.obj m).map_comp, ι_mapLeft]
  balance_naturality_right m V {n n'} h := map_hom_ext (hF.cocontinuousLinear_right n) fun x ↦ by
    change (F.map (ι V m x)).app n ≫ (F.obj (obj V m)).map h ≫ _ =
      (F.map (ι V m x)).app n ≫ _ ≫ (F.obj m).map (mapRight V h)
    rw [← (F.map (ι V m x)).naturality_assoc, map_ι_balanceIso_hom,
      reassoc_of% map_ι_balanceIso_hom, ← (F.obj m).map_comp, ← (F.obj m).map_comp, ι_mapRight]
  pentagon m V W n := map_hom_ext_tensor (hF.cocontinuousLinear_right n) fun x y ↦ by
    change (F.map (ι (V ⊗ W) m (x ⊗ₜ y))).app n ≫ _ ≫ (F.obj m).map (assoc V W n).hom =
      (F.map (ι (V ⊗ W) m (x ⊗ₜ y))).app n ≫ (F.map (assocRight V W m).hom).app n ≫
        (balanceIso hF W (obj V m) n).hom ≫ (balanceIso hF V m (obj W n)).hom
    rw [reassoc_of% map_ι_balanceIso_hom, ← NatTrans.comp_app_assoc, ← F.map_comp,
      ← (F.obj m).map_comp, ι_assoc_hom, ι_assocRight_hom, F.map_comp, NatTrans.comp_app_assoc,
      reassoc_of% map_ι_balanceIso_hom, ← NatTrans.naturality_assoc, map_ι_balanceIso_hom,
      (F.obj m).map_comp]
  triangle m n := map_hom_ext (hF.cocontinuousLinear_right n) fun x ↦ by
    change (F.map (ι (𝟙_ (ModuleCat.{v} k)) m x)).app n ≫ _ ≫ (F.obj m).map (unitIso k n).hom =
      (F.map (ι (𝟙_ (ModuleCat.{v} k)) m x)).app n ≫ (F.map (unitIso k m).hom).app n
    have := (hF.cocontinuousLinear_left m).additive
    have := (hF.cocontinuousLinear_left m).linear
    have := (hF.cocontinuousLinear_right n).additive
    have := (hF.cocontinuousLinear_right n).linear
    rw [reassoc_of% map_ι_balanceIso_hom, ← NatTrans.comp_app, ← F.map_comp,
      ← (F.obj m).map_comp, ι_unitIso_hom, ι_unitIso_hom]
    change (F.obj m).map ((show k from x) • 𝟙 n) = (F.flip.obj n).map ((show k from x) • 𝟙 m)
    rw [(F.obj m).map_smul, (F.flip.obj n).map_smul, (F.obj m).map_id, (F.flip.obj n).map_id]
    rfl

/-- The balancing of any balanced functor over vector spaces exchanges the images of the
coprojections. -/
theorem map_ι_balance (B : BalancedFunctor k (ModuleCat.{v} k) M N P) (V : ModuleCat.{v} k)
    (m : M) (n : N) (x : V) :
    (B.toFunctor.map (ι V m x)).app n ≫ (B.balance m V n).hom =
      (B.toFunctor.obj m).map (ι V n x) := by
  have h : (B.toFunctor.map (unitIso k m).inv).app n ≫ (B.balance m (𝟙_ _) n).hom =
      (B.toFunctor.obj m).map (unitIso k n).inv := by
    rw [← cancel_mono ((B.toFunctor.obj m).map (unitIso k n).hom), Category.assoc,
      ← (B.toFunctor.obj m).map_comp, Iso.inv_hom_id, (B.toFunctor.obj m).map_id]
    erw [B.triangle m n]
    rw [← NatTrans.comp_app, ← B.toFunctor.map_comp]
    erw [(unitIso k m).inv_hom_id, B.toFunctor.map_id]
    rfl
  let g : 𝟙_ (ModuleCat.{v} k) ⟶ V := ModuleCat.ofHom (LinearMap.toSpanSingleton k V x)
  have hm : ι V m x = (unitIso k m).inv ≫ mapLeft g m :=
    ((ι_mapLeft g m (1 : k)).trans (congrArg _ (one_smul k x))).symm
  have hn : ι V n x = (unitIso k n).inv ≫ mapLeft g n :=
    ((ι_mapLeft g n (1 : k)).trans (congrArg _ (one_smul k x))).symm
  rw [hm, hn, B.toFunctor.map_comp, NatTrans.comp_app, Category.assoc]
  erw [B.balance_naturality_middle m g n]
  rw [← Category.assoc, h]
  exact ((B.toFunctor.obj m).map_comp _ _).symm

/-- A transformation of balanced functors over vector spaces, cocontinuous in each variable, is
balanced. -/
def balancedTransformation {B B' : BalancedFunctor k (ModuleCat.{v} k) M N P}
    (hB : IsCocontinuousBilinear k B.toFunctor) (η : B.toFunctor ⟶ B'.toFunctor) :
    BalancedTransformation B B' where
  toNatTrans := η
  comm m V n := map_hom_ext (hB.cocontinuousLinear_right n) fun x ↦ by
    change (B.toFunctor.map (ι V m x)).app n ≫ _ ≫ (η.app m).app (obj V n) =
      (B.toFunctor.map (ι V m x)).app n ≫ (η.app (obj V m)).app n ≫ _
    rw [reassoc_of% map_ι_balance, ← NatTrans.comp_app_assoc, η.naturality,
      NatTrans.comp_app_assoc, map_ι_balance, (η.app m).naturality]

/-- Forgetting the balancing, from balanced functors over vector spaces to bifunctors, both
cocontinuous in each variable. -/
def forgetBalance (L : Type u) [Category.{v} L] [Preadditive L] [Linear k L] :
    CocontinuousBalancedFunctor k (ModuleCat.{v} k) M N L ⥤
      CocontinuousBilinearFunctor k M N L where
  obj B := ⟨B.obj.toFunctor, B.property⟩
  map η := ObjectProperty.homMk η.hom.toNatTrans

instance forgetBalance_isEquivalence (L : Type u) [Category.{v} L] [Preadditive L] [Linear k L] :
    (forgetBalance (M := M) (N := N) (k := k) L).IsEquivalence where
  faithful := ⟨fun {_ _ _ _} h ↦ ObjectProperty.hom_ext _ (BalancedFunctor.hom_ext congr(($h).hom))⟩
  full := ⟨fun {B _} η ↦
    ⟨ObjectProperty.homMk (balancedTransformation B.property η.hom), rfl⟩⟩
  essSurj := ⟨fun F ↦ ⟨⟨balanced F.property, F.property⟩, ⟨Iso.refl _⟩⟩⟩

/-- A balanced Deligne–Kelly product over vector spaces is a Deligne–Kelly product. -/
theorem isDeligneKellyProduct {B : BalancedFunctor k (ModuleCat.{v} k) M N P}
    (h : B.IsBalancedDeligneKellyProduct) : IsDeligneKellyProduct k B.toFunctor where
  isLocallyPresentable := h.isLocallyPresentable
  isCocontinuousBilinear := h.isCocontinuousBilinear
  isEquivalence L _ _ _ _ := by
    have := h.isEquivalence L
    have : (h.isCocontinuousBilinear.postcomp k L).IsEquivalence :=
      inferInstanceAs (BalancedFunctor.cocontinuousPostcomp h.isCocontinuousBilinear L ⋙
        forgetBalance L).IsEquivalence
    exact (h.isCocontinuousBilinear.postcomp k L).asEquivalence.core.isEquivalence_functor

end Canon.Copower
