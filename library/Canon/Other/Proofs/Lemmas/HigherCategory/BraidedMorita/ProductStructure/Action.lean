import Canon.Other.Proofs.HigherCategory.BraidedMorita.Product
import Canon.Other.Proofs.Lemmas.Category.Action.Transport
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.ActionExtension
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.Monoidal
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.PairBifunctor
import Canon.Other.Proofs.Lemmas.Category.Action.Prod

/-!
# Componentwise actions of a product of tensor categories

Let `P` be a product of tensor categories `C` and `D`, and `Z` a Deligne–Kelly product of
categories `M` and `N` with actions of `C` and `D`, cocontinuous in each variable. Then `P` acts on
`Z`, cocontinuously in each variable, and pairs act on pairs componentwise.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 2.2.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe w v u u₁ u₂

variable {k : Type w} [CommRing k]

/-- Cocontinuous linear endofunctors of a Deligne–Kelly product restrict uniquely to pairs. -/
theorem IsDeligneKellyProduct.restrictsUniquely {C : Type u₁} [Category.{v} C] [Preadditive C]
    [Linear k C] {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
    {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P] {box : C × D ⥤ P}
    (h : IsDeligneKellyProduct k (Functor.curry.obj box)) :
    RestrictsUniquely box (cocontinuousLinearFunctors k P P) where
  id_mem := ⟨inferInstance, inferInstance, inferInstance⟩
  comp_mem hF hG := hF.comp hG
  bijective {F G} hF hG := by
    have := h.isLocallyPresentable
    exact ⟨fun η θ e ↦ h.natTrans_ext_pairs hF hG fun x ↦ congr_app e x,
      fun θ ↦ (h.exists_natTrans_pairs hF hG θ).imp fun η hη ↦ NatTrans.ext (funext hη)⟩

variable {C D P : TensorCat.{w, v, u} k} {M N Z : PresentableLinearCategory.{w, v, u} k}
  [MonoidalLeftAction C.carrier M.carrier] [MonoidalLeftAction D.carrier N.carrier]
  {box : M.carrier × N.carrier ⥤ Z.carrier}

attribute [local instance] prodLeftAction

/-- A product of tensor categories acts on a product of categories acted on by the factors, and
pairs act on pairs componentwise. -/
theorem TensorCatProduct.exists_action (π : TensorCatProduct C D P)
    (h : IsDeligneKellyProduct k (Functor.curry.obj box))
    (hM : ∀ c : C.carrier, IsCocontinuousLinear k (actionLeft M.carrier c))
    (hM' : ∀ m : M.carrier, IsCocontinuousLinear k (actionRight C.carrier m))
    (hN : ∀ d : D.carrier, IsCocontinuousLinear k (actionLeft N.carrier d))
    (hN' : ∀ n : N.carrier, IsCocontinuousLinear k (actionRight D.carrier n)) :
    ∃ _ : MonoidalLeftAction P.carrier Z.carrier,
      (∀ p : P.carrier, IsCocontinuousLinear k (actionLeft Z.carrier p)) ∧
      (∀ z : Z.carrier, IsCocontinuousLinear k (actionRight P.carrier z)) ∧
      ∃ ι : ∀ (x : C.carrier × D.carrier) (y : M.carrier × N.carrier),
          π.box.obj x ⊙ₗ box.obj y ≅ box.obj (x ⊙ₗ y),
        (∀ {x x'} (f : x ⟶ x') {y y'} (g : y ⟶ y'),
          (π.box.map f ⊙ₗₘ box.map g) ≫ (ι x' y').hom = (ι x y).hom ≫ box.map (f ⊙ₗₘ g)) ∧
        (∀ x x' y, (ι (x ⊗ x') y).hom ≫ box.map (αₗ x x' y).hom =
          δ π.box x x' ⊵ₗ _ ≫ (αₗ _ _ _).hom ≫ π.box.obj x ⊴ₗ (ι x' y).hom ≫
            (ι x _).hom) ∧
        ∀ y, (ι (𝟙_ _) y).hom ≫ box.map (λₗ y).hom = η π.box ⊵ₗ _ ≫ (λₗ _).hom := by
  have := Z.isLocallyPresentable
  have hb := h.isCocontinuousBilinear
  have hRU := h.restrictsUniquely
  choose G hG e using fun x : C.carrier × D.carrier ↦ h.exists_functor_pairs
    ((actionLeft M.carrier x.1).prod (actionLeft N.carrier x.2) ⋙ box)
    (hb.prod_comp (hM x.1) (hN x.2))
  let L : ActionExtension box (cocontinuousLinearFunctors k Z.carrier Z.carrier)
      (C.carrier × D.carrier) :=
    { functor := G
      mem := hG
      iso := fun x y ↦ (e x).some.app y
      iso_naturality := fun x _ _ f ↦ (e x).some.hom.naturality f }
  let := L.toAction hRU
  have hl : ∀ x : C.carrier × D.carrier, IsCocontinuousLinear k (actionLeft Z.carrier x) :=
    fun x ↦ (hG x).of_iso (NatIso.ofComponents (fun _ ↦ Iso.refl _)
      fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm)
  have hact : ∀ {x x' : C.carrier × D.carrier} (f : x ⟶ x') y,
      f ⊵ₗ box.obj y ≫ (L.iso x' y).hom = (L.iso x y).hom ≫ box.map (f ⊵ₗ y) :=
    fun f y ↦ L.actMap_app_comp hRU f y
  have hr : ∀ z : Z.carrier, IsCocontinuousBilinear k
      (Functor.curry.obj ((curriedAction (C.carrier × D.carrier) Z.carrier).flip.obj z)) :=
    fun z ↦ by
    refine ⟨fun c ↦ (h.isCocontinuousLinear_flip
        (T := Prod.sectR c D.carrier ⋙ curriedAction _ Z.carrier) (fun _ ↦ hl _)
        (fun y ↦ ((hN' y.2).comp (hb.cocontinuousLinear_left (c ⊙ₗ y.1))).of_iso
          (NatIso.ofComponents (fun d ↦ (L.iso (c, d) y).symm) fun {d d'} g ↦ ?_)) z).of_iso
        (NatIso.ofComponents (fun _ ↦ Iso.refl _)
          fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm),
      fun d ↦ (h.isCocontinuousLinear_flip
        (T := Prod.sectL C.carrier d ⋙ curriedAction _ Z.carrier) (fun _ ↦ hl _)
        (fun y ↦ ((hM' y.1).comp (hb.cocontinuousLinear_right (d ⊙ₗ y.2))).of_iso
          (NatIso.ofComponents (fun c ↦ (L.iso (c, d) y).symm) fun {c c'} g ↦ ?_)) z).of_iso
        (NatIso.ofComponents (fun _ ↦ Iso.refl _)
          fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm)⟩
    · change box.map (𝟙 (c ⊙ₗ y.1) ×ₘ (g ⊵ₗ y.2)) ≫ (L.iso (c, d') y).inv =
        (L.iso (c, d) y).inv ≫ (𝟙 c ×ₘ g) ⊵ₗ box.obj y
      refine (Iso.comp_inv_eq _).2 (Eq.trans ?_
        (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (hact (𝟙 c ×ₘ g) y))).trans
          (Iso.inv_hom_id_assoc _ _)).symm)
      exact congrArg box.map (Prod.ext (MonoidalLeftAction.id_actionHomLeft _ _).symm rfl)
    · change box.map ((g ⊵ₗ y.1) ×ₘ 𝟙 (d ⊙ₗ y.2)) ≫ (L.iso (c', d) y).inv =
        (L.iso (c, d) y).inv ≫ (g ×ₘ 𝟙 d) ⊵ₗ box.obj y
      refine (Iso.comp_inv_eq _).2 (Eq.trans ?_
        (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (hact (g ×ₘ 𝟙 d) y))).trans
          (Iso.inv_hom_id_assoc _ _)).symm)
      exact congrArg box.map (Prod.ext rfl (MonoidalLeftAction.id_actionHomLeft _ _).symm)
  obtain ⟨A, hA, hA', θ, hθ, hθ', hθ₂, hθ₀⟩ := π.isDeligneKellyProduct.exists_action
    P.isCocontinuousLinear_tensorLeft P.isCocontinuousLinear_tensorRight hl hr
  refine ⟨A, hA, hA', fun x y ↦ (θ x _).symm ≪≫ L.iso x y, fun {x x'} f {y y'} g ↦ ?_,
    fun x x' y ↦ ?_, fun y ↦ ?_⟩
  · have h₁ : π.box.map f ⊵ₗ box.obj y ≫ (θ x' _).inv = (θ x _).inv ≫ f ⊵ₗ box.obj y := by
      rw [Iso.comp_inv_eq, Category.assoc, hθ, Iso.inv_hom_id_assoc]
    have h₂ : π.box.obj x' ⊴ₗ box.map g ≫ (θ x' _).inv = (θ x' _).inv ≫ x' ⊴ₗ box.map g := by
      rw [Iso.comp_inv_eq, Category.assoc, hθ', Iso.inv_hom_id_assoc]
    have h₃ : x' ⊴ₗ box.map g ≫ (L.iso x' y').hom =
        (L.iso x' y).hom ≫ box.map (x' ⊴ₗ g) := L.iso_naturality x' g
    simp only [Iso.trans_hom, Iso.symm_hom, MonoidalLeftAction.actionHom_def f g,
      MonoidalLeftAction.actionHom_def (π.box.map f), Category.assoc, Functor.map_comp]
    rw [reassoc_of% h₂, h₃, reassoc_of% h₁, reassoc_of% hact]
  · have h₁ : δ π.box x x' ⊵ₗ box.obj y ≫ (αₗ _ _ _).hom ≫ π.box.obj x ⊴ₗ (θ x' _).inv ≫
        (θ x _).inv = (θ (x ⊗ x') _).inv ≫ (αₗ x x' _).hom := by
      rw [Iso.eq_inv_comp, reassoc_of% hθ₂]
      simp
    have h₂ : π.box.obj x ⊴ₗ (L.iso x' y).hom ≫ (θ x _).inv =
        (θ x _).inv ≫ x ⊴ₗ (L.iso x' y).hom := by
      rw [Iso.comp_inv_eq, Category.assoc, hθ', Iso.inv_hom_id_assoc]
    have h₃ : (αₗ x x' (box.obj y)).hom ≫ x ⊴ₗ (L.iso x' y).hom ≫ (L.iso x (x' ⊙ₗ y)).hom =
        (L.iso (x ⊗ x') y).hom ≫ box.map (αₗ x x' y).hom :=
      L.actAssoc_hom_app_comp hRU x x' y
    simp only [Iso.trans_hom, Iso.symm_hom, MonoidalLeftAction.actionHomRight_comp, Category.assoc]
    rw [reassoc_of% h₂]
    erw [reassoc_of% h₁]
    exact (congrArg (_ ≫ ·) h₃).symm
  · have h₁ : η π.box ⊵ₗ box.obj y ≫ (λₗ _).hom = (θ (𝟙_ _) _).inv ≫ (λₗ (box.obj y)).hom := by
      rw [Iso.eq_inv_comp, hθ₀]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, h₁]
    exact congrArg (_ ≫ ·) (L.actUnit_hom_app hRU y).symm

end Canon
