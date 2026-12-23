import Canon.Other.Proofs.Lemmas.Category.Action.Transport
import Canon.Other.Proofs.Lemmas.Category.DeligneProduct.ActionExtension
import Canon.Other.Proofs.Lemmas.Category.Monoidal.OppositeAbelian
import Canon.Other.Proofs.Lemmas.Category.Monoidal.OppositeMap
import Mathlib.CategoryTheory.Monoidal.Action.Opposites

/-!
# Actions carried along two bases

Let `b : E ⥤ P` be a monoidal functor and `p : T ⥤ X` a functor, both extension bases, and let `E`
act on `T` so that the translations extend to right exact linear endofunctors of `X` and the orbit
maps to right exact linear functors out of `P`. Then `P` acts on `X`, right exact linearly in each
variable, and `p` carries one action to the other up to coherent isomorphism. The same holds for
right actions, read through the monoidal opposite.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction

namespace Canon

universe w v₁ v₂ u₁ u₂

variable {k : Type w} [Field k] {E : Type u₁} [Category.{v₁} E] [MonoidalCategory E]
  {P : Type (w + 1)} [Category.{w} P] [Abelian P] [Linear k P] [MonoidalCategory P]
  {T : Type u₂} [Category.{v₂} T] [MonoidalLeftAction E T]
  {X : Type (w + 1)} [Category.{w} X] [Abelian X] [Linear k X]
  {b : E ⥤ P} [b.Monoidal] {p : T ⥤ X}

/-- An action on the source of a base, whose translations and orbit maps extend, gives an action
on the target of the base by the target of a monoidal base. -/
theorem exists_leftAction_along (hb : IsExtensionBase k b) (hp : IsExtensionBase k p)
    (hPl : ∀ A : P, IsRightExactLinear k (tensorLeft A))
    (hPr : ∀ A : P, IsRightExactLinear k (tensorRight A))
    (hl : ∀ x : E, ∃ G : X ⥤ X, IsRightExactLinear k G ∧ Nonempty (p ⋙ G ≅ actionLeft T x ⋙ p))
    (hr : ∀ t : T, ∃ G : P ⥤ X, IsRightExactLinear k G ∧ Nonempty (b ⋙ G ≅ actionRight E t ⋙ p)) :
    ∃ _ : MonoidalLeftAction P X,
      (∀ q : P, IsRightExactLinear k (actionLeft X q)) ∧
      (∀ Z : X, IsRightExactLinear k (actionRight P Z)) ∧
      ∃ l : ∀ (x : E) (t : T), b.obj x ⊙ₗ p.obj t ≅ p.obj (x ⊙ₗ t),
        (∀ {x y : E} (f : x ⟶ y) {t t' : T} (g : t ⟶ t'),
          (b.map f ⊙ₗₘ p.map g) ≫ (l y t').hom = (l x t).hom ≫ p.map (f ⊙ₗₘ g)) ∧
        (∀ (x y : E) (t : T),
          Functor.LaxMonoidal.μ b x y ⊵ₗ p.obj t ≫ (l (x ⊗ y) t).hom ≫ p.map (αₗ x y t).hom =
            (αₗ (b.obj x) (b.obj y) (p.obj t)).hom ≫ b.obj x ⊴ₗ (l y t).hom ≫
              (l x (y ⊙ₗ t)).hom) ∧
        ∀ t : T, Functor.LaxMonoidal.ε b ⊵ₗ p.obj t ≫ (l (𝟙_ E) t).hom ≫ p.map (λₗ t).hom =
          (λₗ (p.obj t)).hom := by
  have hres : RestrictsUniquely p (rightExactLinearFunctors k (M := X) (N := X)) :=
    { id_mem := ⟨inferInstance, inferInstance, inferInstance⟩
      comp_mem := fun hF hG => hF.comp hG
      bijective := fun {F G} hF hG => hp.bijective X F G hF hG }
  choose F hF hF' using hl
  let L : ActionExtension p (rightExactLinearFunctors k (M := X) (N := X)) E :=
    { functor := F
      mem := hF
      iso := fun x t => (hF' x).some.app t
      iso_naturality := fun x _ _ g => (hF' x).some.hom.naturality g }
  let : MonoidalLeftAction E X := L.toAction hres
  have hT : ∀ x : E, IsRightExactLinear k (((curriedAction E X).flip).flip.obj x) :=
    fun x => L.mem x
  have hTb : ∀ t : T, ∃ G : P ⥤ X, IsRightExactLinear k G ∧
      Nonempty (b ⋙ G ≅ (curriedAction E X).flip.obj (p.obj t)) := fun t => by
    obtain ⟨G, hG, ⟨i⟩⟩ := hr t
    refine ⟨G, hG, ⟨i ≪≫ NatIso.ofComponents (fun x => (L.iso x t).symm) fun {x y} f => ?_⟩⟩
    change p.map (f ⊵ₗ t) ≫ (L.iso y t).inv = (L.iso x t).inv ≫ (L.actMap hres f).app (p.obj t)
    rw [Iso.eq_inv_comp, ← Category.assoc, ← L.actMap_app_comp hres, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  obtain ⟨act, hact₁, hact₂, θ, hθ₁, hθ₂, hθ₃, hθ₄⟩ := exists_actionExtension (M := X) hb hPl hPr
    L.mem fun Z => hp.exists_extension_of_presentation hb (curriedAction E X).flip hT hTb Z
  let := act
  refine ⟨act, hact₁, hact₂, fun x t => (θ x (p.obj t)).symm ≪≫ L.iso x t,
    fun {x y} f {t t'} g => ?_, fun x y t => ?_, fun t => ?_⟩
  · rw [MonoidalLeftAction.actionHom_def, MonoidalLeftAction.actionHom_def f g, Iso.trans_hom,
      Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, ← cancel_epi (θ x (p.obj t)).hom]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, p.map_comp]
    rw [← reassoc_of% (hθ₁ f (p.obj t)), ← reassoc_of% (hθ₂ y (p.map g)),
      Iso.hom_inv_id_assoc]
    exact (congrArg (_ ≫ ·) (L.iso_naturality y g)).trans
      (((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (L.actMap_app_comp hres f t))).trans (Category.assoc _ _ _))
  · have e₁ : Functor.LaxMonoidal.μ b x y ⊵ₗ p.obj t ≫ (θ (x ⊗ y) (p.obj t)).inv ≫
        (αₗ x y (p.obj t)).hom =
          (αₗ (b.obj x) (b.obj y) (p.obj t)).hom ≫ b.obj x ⊴ₗ (θ y (p.obj t)).inv ≫
            (θ x (y ⊙ₗ p.obj t)).inv := by
      rw [← cancel_epi (Functor.OplaxMonoidal.δ b x y ⊵ₗ p.obj t),
        ← MonoidalLeftAction.comp_actionHomLeft_assoc, Functor.Monoidal.δ_μ,
        MonoidalLeftAction.id_actionHomLeft, Category.id_comp,
        ← cancel_epi (θ (x ⊗ y) (p.obj t)).hom, Iso.hom_inv_id_assoc,
        reassoc_of% (hθ₃ x y (p.obj t))]
      simp [← MonoidalLeftAction.actionHomRight_comp_assoc]
    have e₂ : b.obj x ⊴ₗ (L.iso y t).hom ≫ (θ x (p.obj (y ⊙ₗ t))).inv =
        (θ x (y ⊙ₗ p.obj t)).inv ≫ x ⊴ₗ (L.iso y t).hom := by
      rw [Iso.eq_inv_comp, ← Category.assoc, ← hθ₂, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    have e₃ : (αₗ x y (p.obj t)).hom ≫ x ⊴ₗ (L.iso y t).hom ≫ (L.iso x (y ⊙ₗ t)).hom =
        (L.iso (x ⊗ y) t).hom ≫ p.map (αₗ x y t).hom :=
      L.actAssoc_hom_app_comp hres x y t
    simp only [Iso.trans_hom, Iso.symm_hom, MonoidalLeftAction.actionHomRight_comp, Category.assoc]
    rw [reassoc_of% e₂, ← reassoc_of% e₁, e₃]
  · have e₁ : Functor.LaxMonoidal.ε b ⊵ₗ p.obj t ≫ (θ (𝟙_ E) (p.obj t)).inv ≫
        (λₗ (p.obj t) : (𝟙_ E) ⊙ₗ p.obj t ≅ p.obj t).hom = (λₗ (p.obj t)).hom := by
      rw [← cancel_epi (Functor.OplaxMonoidal.η b ⊵ₗ p.obj t),
        ← MonoidalLeftAction.comp_actionHomLeft_assoc, Functor.Monoidal.η_ε,
        MonoidalLeftAction.id_actionHomLeft, Category.id_comp,
        ← cancel_epi (θ (𝟙_ E) (p.obj t)).hom, Iso.hom_inv_id_assoc, hθ₄]
    have e₂ : (λₗ (p.obj t) : (𝟙_ E) ⊙ₗ p.obj t ≅ p.obj t).hom =
        (L.iso (𝟙_ E) t).hom ≫ p.map (λₗ t).hom := L.actUnit_hom_app hres t
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [← e₂]
    exact e₁

section Right

open MonoidalRightAction
open MonoidalOpposite

attribute [local instance] mopPreadditive mopLinear mopAbelian

omit [MonoidalCategory P] [MonoidalLeftAction E T] [b.Monoidal] [MonoidalCategory E] in
/-- A base is still one between the monoidal opposites. -/
theorem IsExtensionBase.mopMap (hb : IsExtensionBase k b) : IsExtensionBase k (mopMap b) where
  bijective A _ _ _ G G' hG hG' := by
    have : (mopFunctor P).IsEquivalence := (mopEquiv P).isEquivalence_functor
    have hm : IsRightExactLinear k (mopFunctor P) := ⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩, inferInstance⟩
    refine ⟨fun η η' e => ?_, fun θ => ?_⟩
    · refine NatTrans.ext (funext fun q => ?_)
      exact hb.app_eq (hm.comp hG) (hm.comp hG') (fun q => η.app (mop q))
        (fun q => η'.app (mop q)) (fun u => η.naturality u.mop) (fun u => η'.naturality u.mop)
        (fun x => congr_app e (mop x)) q.unmop
    · obtain ⟨η, hη⟩ := hb.exists_natTrans (hm.comp hG) (hm.comp hG')
        { app := fun x => θ.app (mop x), naturality := fun x y f => θ.naturality f.mop }
      exact ⟨{ app := fun q => η.app q.unmop, naturality := fun _ _ u => η.naturality u.unmop },
        NatTrans.ext (funext fun x => hη x.unmop)⟩
  presentation Z := by
    obtain ⟨x, y, g, π, h, ⟨hc⟩⟩ := hb.presentation Z.unmop
    have : (mopFunctor P).IsEquivalence := (mopEquiv P).isEquivalence_functor
    have : (mopFunctor P).Additive := ⟨rfl⟩
    exact ⟨mop x, mop y, g.mop, π.mop, congrArg Quiver.Hom.mop h,
      ⟨CokernelCofork.mapIsColimit _ hc (mopFunctor P)⟩⟩

variable {T' : Type u₂} [Category.{v₂} T'] [MonoidalRightAction E T'] {p' : T' ⥤ X}

omit [MonoidalLeftAction E T] in
/-- The same for right actions. -/
theorem exists_rightAction_along (hb : IsExtensionBase k b) (hp : IsExtensionBase k p')
    (hPl : ∀ A : P, IsRightExactLinear k (tensorLeft A))
    (hPr : ∀ A : P, IsRightExactLinear k (tensorRight A))
    (hl : ∀ x : E, ∃ G : X ⥤ X, IsRightExactLinear k G ∧
      Nonempty (p' ⋙ G ≅ MonoidalRightAction.actionRight T' x ⋙ p'))
    (hr : ∀ t : T', ∃ G : P ⥤ X, IsRightExactLinear k G ∧
      Nonempty (b ⋙ G ≅ MonoidalRightAction.actionLeft E t ⋙ p')) :
    ∃ _ : MonoidalRightAction P X,
      (∀ q : P, IsRightExactLinear k (MonoidalRightAction.actionRight X q)) ∧
      (∀ Z : X, IsRightExactLinear k (MonoidalRightAction.actionLeft P Z)) ∧
      ∃ r : ∀ (t : T') (x : E), p'.obj t ⊙ᵣ b.obj x ≅ p'.obj (t ⊙ᵣ x),
        (∀ {t t' : T'} (g : t ⟶ t') {x y : E} (f : x ⟶ y),
          (p'.map g ⊙ᵣₘ b.map f) ≫ (r t' y).hom = (r t x).hom ≫ p'.map (g ⊙ᵣₘ f)) ∧
        (∀ (t : T') (x y : E),
          p'.obj t ⊴ᵣ Functor.LaxMonoidal.μ b x y ≫ (r t (x ⊗ y)).hom ≫ p'.map (αᵣ t x y).hom =
            (αᵣ (p'.obj t) (b.obj x) (b.obj y)).hom ≫ (r t x).hom ⊵ᵣ b.obj y ≫
              (r (t ⊙ᵣ x) y).hom) ∧
        ∀ t : T', p'.obj t ⊴ᵣ Functor.LaxMonoidal.ε b ≫ (r t (𝟙_ E)).hom ≫
            p'.map (ρᵣ t).hom = (ρᵣ (p'.obj t)).hom := by
  have : (unmopFunctor P).IsEquivalence := (unmopEquiv P).isEquivalence_functor
  have : (mopFunctor P).IsEquivalence := (mopEquiv P).isEquivalence_functor
  have hm : IsRightExactLinear k (mopFunctor P) := ⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩, inferInstance⟩
  have hu : IsRightExactLinear k (unmopFunctor P) := ⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩, inferInstance⟩
  let := MonoidalLeftAction.monoidalOppositeLeftAction E T'
  obtain ⟨act, h₁, h₂, l, hl₁, hl₂, hl₃⟩ := exists_leftAction_along (P := Pᴹᵒᵖ) (T := T')
    hb.mopMap hp (fun A => ((hu.comp (hPr A.unmop)).comp hm :))
    (fun A => ((hu.comp (hPl A.unmop)).comp hm :)) (fun x => hl x.unmop) fun t => by
      obtain ⟨G, hG, ⟨i⟩⟩ := hr t
      exact ⟨unmopFunctor P ⋙ G, hu.comp hG,
        ⟨NatIso.ofComponents (fun x => i.app x.unmop) fun f => i.hom.naturality f.unmop⟩⟩
  let := act
  refine ⟨MonoidalRightAction.rightActionOfMonoidalOppositeLeftAction P X, fun q => h₁ (mop q),
    fun Z => (hm.comp (h₂ Z) :), fun t x => l (mop x) t, fun {t t'} g {x y} f => hl₁ f.mop g,
    fun t x y => hl₂ (mop y) (mop x) t, fun t => hl₃ t⟩

end Right

end Canon
