import Canon.Other.Proofs.HigherCategory.BraidedMorita.BimoduleComposition
import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.Extension
import Canon.Other.Proofs.Lemmas.Category.CocontinuousLinear
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.Monoidal

/-!
# Transformations of the right action through a composite

Let a tensor category `C` be the composite of bimodules `M : C → D` and `N : D → C`. A natural
family `θ n : n ⊙ᵣ t ⟶ n ⊙ᵣ t'` linear for the left action of `D` comes from exactly one morphism
`g : t ⟶ t'` of `C`: whiskered with a pure tensor of `m` and `n` it is the image of `θ n`. If `θ`
respects half-braidings of `t` and `t'`, then so does `g`.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.2.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace Canon

universe w v u

variable {k : Type w} [CommRing k] {C D : TensorCat.{w, v, u} k}
  {M : TensorCatBimodule C D} {N : TensorCatBimodule D C}

attribute [local instance] MonoidalCategory.selfLeftAction MonoidalCategory.selRightfAction
  BimoduleCategory.regular

namespace BimoduleBalancedFunctor

variable (T : BimoduleBalancedFunctor k C.carrier D.carrier C.carrier M.carrier N.carrier
  C.carrier)

/-- The morphism `g`, whiskered with the pure tensors, is given by the family `θ`. -/
def Represents {t t' : C.carrier} (g : t ⟶ t') (θ : ∀ n : N.carrier, n ⊙ᵣ t ⟶ n ⊙ᵣ t') : Prop :=
  ∀ m n, (T.toFunctor.obj m).obj n ◁ g ≫ (T.rightIso m n t').hom =
    (T.rightIso m n t).hom ≫ (T.toFunctor.obj m).map (θ n)

variable {T}

namespace Represents

variable {t t' t'' : C.carrier} {g : t ⟶ t'} {θ : ∀ n : N.carrier, n ⊙ᵣ t ⟶ n ⊙ᵣ t'}

/-- The identity represents identities. -/
theorem id (t : C.carrier) : T.Represents (𝟙 t) (fun n ↦ 𝟙 (n ⊙ᵣ t)) := fun m n ↦ by simp

/-- A morphism represents its action. -/
theorem actionHomRight {t t' : C.carrier} (g : t ⟶ t') :
    T.Represents g (fun n ↦ n ⊴ᵣ g) := fun m n ↦ T.rightIso_naturality_right m n g

/-- Composites represent composites. -/
theorem comp (hg : T.Represents g θ) {g' : t' ⟶ t''} {θ' : ∀ n : N.carrier, n ⊙ᵣ t' ⟶ n ⊙ᵣ t''}
    (hg' : T.Represents g' θ') : T.Represents (g ≫ g') (fun n ↦ θ n ≫ θ' n) := fun m n ↦ by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hg' m n, ← Category.assoc, hg m n,
    Category.assoc, ← Functor.map_comp]

/-- Tensoring on the right represents acting after the family. -/
theorem whiskerRight (hg : T.Represents g θ) (y : C.carrier) :
    T.Represents (g ▷ y) (fun n ↦ (αᵣ n t y).hom ≫ θ n ⊵ᵣ y ≫ (αᵣ n t' y).inv) := fun m n ↦ by
  rw [← cancel_mono ((T.toFunctor.obj m).map (αᵣ n t' y).hom), Category.assoc, Category.assoc,
    T.rightIso_assoc, ← Functor.map_comp, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, Functor.map_comp, reassoc_of% T.rightIso_assoc m n t y,
    ← T.rightIso_naturality_middle m (θ n) y]
  change _ ◁ (g ▷ y) ≫ (α_ _ t' y).inv ≫ (T.rightIso m n t').hom ▷ y ≫ _ =
    (α_ _ t y).inv ≫ (T.rightIso m n t).hom ▷ y ≫ (T.toFunctor.obj m).map (θ n) ▷ y ≫ _
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, hg m n,
    comp_whiskerRight_assoc]

/-- Tensoring on the left represents the family at an acted object. -/
theorem whiskerLeft (hg : T.Represents g θ) (y : C.carrier) :
    T.Represents (y ◁ g) (fun n ↦ (αᵣ n y t).hom ≫ θ (n ⊙ᵣ y) ≫ (αᵣ n y t').inv) := fun m n ↦ by
  rw [← cancel_mono ((T.toFunctor.obj m).map (αᵣ n y t').hom), Category.assoc, Category.assoc,
    T.rightIso_assoc, ← Functor.map_comp, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, Functor.map_comp, reassoc_of% T.rightIso_assoc m n y t]
  change _ ◁ (y ◁ g) ≫ (α_ _ y t').inv ≫ (T.rightIso m n y).hom ▷ t' ≫ _ =
    (α_ _ y t).inv ≫ (T.rightIso m n y).hom ▷ t ≫ _ ≫ _
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  exact congrArg (fun f ↦ (α_ _ y t).inv ≫ (T.rightIso m n y).hom ▷ t ≫ f) (hg m (n ⊙ᵣ y))

variable (hT : T.toBalancedFunctor.IsBalancedDeligneKellyProduct)
include hT

/-- At most one morphism represents a family. -/
theorem unique (hg : T.Represents g θ) {g' : t ⟶ t'} (hg' : T.Represents g' θ) : g = g' := by
  have := C.isLocallyPresentable
  have h := hT.hom_ext (C.isCocontinuousLinear_tensorRight t)
    (C.isCocontinuousLinear_tensorRight t') (fun x ↦ x ◁ g) (fun x ↦ x ◁ g')
    (fun u ↦ (whisker_exchange u g).symm) (fun u ↦ (whisker_exchange u g').symm)
    (fun m n ↦ (cancel_mono (T.rightIso m n t').hom).1 ((hg m n).trans (hg' m n).symm))
    (𝟙_ C.carrier)
  simpa using h

/-- A morphism representing a family that respects half-braidings respects them. -/
theorem crossing (hg : T.Represents g θ) {y : C.carrier} (σ : t ⊗ y ⟶ y ⊗ t)
    (σ' : t' ⊗ y ⟶ y ⊗ t')
    (hθ : ∀ n : N.carrier, θ n ⊵ᵣ y ≫ (αᵣ n t' y).inv ≫ n ⊴ᵣ σ' ≫ (αᵣ n y t').hom =
      (αᵣ n t y).inv ≫ n ⊴ᵣ σ ≫ (αᵣ n y t).hom ≫ θ (n ⊙ᵣ y)) :
    g ▷ y ≫ σ' = σ ≫ y ◁ g := by
  have h₁ := (hg.whiskerRight y).comp (actionHomRight σ')
  have h₂ := (actionHomRight σ).comp (hg.whiskerLeft y)
  have h : ∀ n : N.carrier, ((αᵣ n t y).hom ≫ θ n ⊵ᵣ y ≫ (αᵣ n t' y).inv) ≫ n ⊴ᵣ σ' =
      n ⊴ᵣ σ ≫ (αᵣ n y t).hom ≫ θ (n ⊙ᵣ y) ≫ (αᵣ n y t').inv := fun n ↦ by
    rw [← cancel_mono (αᵣ n y t').hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hθ n, Iso.hom_inv_id_assoc]
  simp only [h] at h₁
  exact h₁.unique hT h₂

end Represents

variable (hT : T.toBalancedFunctor.IsBalancedDeligneKellyProduct)
  {t t' : C.carrier}

include hT

/-- A natural left linear family is represented by a morphism. -/
theorem exists_represents (θ : ∀ n : N.carrier, n ⊙ᵣ t ⟶ n ⊙ᵣ t')
    (hn : ∀ {n n' : N.carrier} (f : n ⟶ n'), f ⊵ᵣ t ≫ θ n' = θ n ≫ f ⊵ᵣ t')
    (hl : ∀ (d : D.carrier) (n : N.carrier),
      θ (d ⊙ₗ n) ≫ (BimoduleCategory.middle k d n t').hom =
        (BimoduleCategory.middle k d n t).hom ≫ d ⊴ₗ θ n) :
    ∃ g : t ⟶ t', T.Represents g θ := by
  have := C.isLocallyPresentable
  let φ : ∀ m n, (T.toFunctor.obj m).obj n ⊗ t ⟶ (T.toFunctor.obj m).obj n ⊗ t' := fun m n ↦
    (T.rightIso m n t).hom ≫ (T.toFunctor.obj m).map (θ n) ≫ (T.rightIso m n t').inv
  obtain ⟨α, hα⟩ := hT.exists_natTrans (C.isCocontinuousLinear_tensorRight t)
    (C.isCocontinuousLinear_tensorRight t') φ
    (fun {m m'} f n ↦ by
      refine (cancel_mono (T.rightIso m' n t').hom).1 ?_
      change ((T.toFunctor.map f).app n ⊵ᵣ t ≫ _) ≫ _ =
        (_ ≫ (T.toFunctor.map f).app n ⊵ᵣ t') ≫ _
      simp only [φ, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        reassoc_of% T.rightIso_naturality_left f n t, T.rightIso_naturality_left f n t',
        NatTrans.naturality, Iso.inv_hom_id_assoc])
    (fun m {n n'} h ↦ by
      refine (cancel_mono (T.rightIso m n' t').hom).1 ?_
      change ((T.toFunctor.obj m).map h ⊵ᵣ t ≫ _) ≫ _ =
        (_ ≫ (T.toFunctor.obj m).map h ⊵ᵣ t') ≫ _
      simp only [φ, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        reassoc_of% T.rightIso_naturality_middle m h t, T.rightIso_naturality_middle m h t',
        ← Functor.map_comp, hn, Iso.inv_hom_id_assoc])
    (fun m d n ↦ by
      refine (cancel_mono (T.rightIso m (d ⊙ₗ n) t').hom).1 ?_
      change ((T.balance m d n).hom ⊵ᵣ t ≫ _) ≫ _ = (_ ≫ (T.balance m d n).hom ⊵ᵣ t') ≫ _
      have e : (BimoduleCategory.middle k d n t).inv ≫ θ (d ⊙ₗ n) =
          d ⊴ₗ θ n ≫ (BimoduleCategory.middle k d n t').inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]; exact hl d n
      simp only [φ, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        reassoc_of% T.rightIso_balance m d n t, T.rightIso_balance m d n t', ← Functor.map_comp,
        e, Iso.inv_hom_id_assoc]
      rw [Functor.map_comp, reassoc_of% T.balance_naturality_right m d (θ n)])
  have hl' : ∀ (c x : C.carrier),
      α.app (c ⊗ x) = (α_ c x t).hom ≫ c ◁ α.app x ≫ (α_ c x t').inv := fun c ↦
    hT.hom_ext ((C.isCocontinuousLinear_tensorLeft c).comp (C.isCocontinuousLinear_tensorRight t))
      ((C.isCocontinuousLinear_tensorLeft c).comp (C.isCocontinuousLinear_tensorRight t'))
      (fun x ↦ α.app (c ⊗ x)) (fun x ↦ (α_ c x t).hom ≫ c ◁ α.app x ≫ (α_ c x t').inv)
      (fun u ↦ α.naturality (c ◁ u))
      (fun {x x'} u ↦ by
        have hu : u ▷ t ≫ α.app x' = α.app x ≫ u ▷ t' := α.naturality u
        change (c ◁ u) ▷ t ≫ _ = _ ≫ (c ◁ u) ▷ t'
        rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, hu,
          whiskerLeft_comp_assoc, Category.assoc, Category.assoc,
          associator_inv_naturality_middle])
      fun m n ↦ by
        have h := α.naturality (T.leftIso c m n).hom
        change (T.leftIso c m n).hom ▷ t ≫ α.app _ =
          α.app (c ⊗ (T.toFunctor.obj m).obj n) ≫ (T.leftIso c m n).hom ▷ t' at h
        simp only [hα] at h ⊢
        have hlr : ∀ e, (T.leftIso c m n).hom ▷ e ≫ (T.rightIso (c ⊙ₗ m) n e).hom =
            (α_ c ((T.toFunctor.obj m).obj n) e).hom ≫ c ◁ (T.rightIso m n e).hom ≫
              (T.leftIso c m (n ⊙ᵣ e)).hom := fun e ↦ T.leftIso_rightIso c m n e
        have hln : c ◁ (T.toFunctor.obj m).map (θ n) ≫ (T.leftIso c m (n ⊙ᵣ t')).hom =
            (T.leftIso c m (n ⊙ᵣ t)).hom ≫ (T.toFunctor.obj (c ⊙ₗ m)).map (θ n) :=
          T.leftIso_naturality_right c m (θ n)
        refine (cancel_mono ((T.leftIso c m n).hom ▷ t')).1 (h.symm.trans ?_)
        refine (cancel_mono (T.rightIso (c ⊙ₗ m) n t').hom).1 ?_
        simp only [φ, Category.assoc, Iso.inv_hom_id, Category.comp_id,
          reassoc_of% hlr t, hlr t', MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id_assoc,
          whiskerLeft_inv_hom_assoc, hln]
  refine ⟨(λ_ t).inv ≫ α.app (𝟙_ C.carrier) ≫ (λ_ t').hom, fun m n ↦ ?_⟩
  have key : ∀ x, α.app x = x ◁ ((λ_ t).inv ≫ α.app (𝟙_ C.carrier) ≫ (λ_ t').hom) := fun x ↦ by
    have h : (ρ_ x).hom ▷ t ≫ α.app x = α.app (x ⊗ 𝟙_ C.carrier) ≫ (ρ_ x).hom ▷ t' :=
      α.naturality (ρ_ x).hom
    rw [hl', ← triangle x t, ← triangle x t'] at h
    rw [← cancel_epi ((α_ x (𝟙_ C.carrier) t).hom ≫ x ◁ (λ_ t).hom), h]
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id_assoc,
      whiskerLeft_hom_inv_assoc]
  rw [← key, hα]
  simp only [φ, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- A natural left linear family of isomorphisms that respects half-braidings comes from an
isomorphism in the centre. -/
theorem exists_iso_center {Z Z' : DrinfeldCenter C.carrier}
    (θ : ∀ n : N.carrier, n ⊙ᵣ Z.1 ≅ n ⊙ᵣ Z'.1)
    (hn : ∀ {n n' : N.carrier} (f : n ⟶ n'), f ⊵ᵣ Z.1 ≫ (θ n').hom = (θ n).hom ≫ f ⊵ᵣ Z'.1)
    (hl : ∀ (d : D.carrier) (n : N.carrier),
      (θ (d ⊙ₗ n)).hom ≫ (BimoduleCategory.middle k d n Z'.1).hom =
        (BimoduleCategory.middle k d n Z.1).hom ≫ d ⊴ₗ (θ n).hom)
    (hc : ∀ (n : N.carrier) (y : C.carrier),
      (θ n).hom ⊵ᵣ y ≫ (αᵣ n Z'.1 y).inv ≫ n ⊴ᵣ (Z'.2.β y).hom ≫ (αᵣ n y Z'.1).hom =
        (αᵣ n Z.1 y).inv ≫ n ⊴ᵣ (Z.2.β y).hom ≫ (αᵣ n y Z.1).hom ≫ (θ (n ⊙ᵣ y)).hom) :
    Nonempty (Z ≅ Z') := by
  obtain ⟨g, hg⟩ := exists_represents hT _ hn hl
  obtain ⟨g', hg'⟩ := exists_represents hT (fun n ↦ (θ n).inv)
    (fun {n n'} f ↦ by rw [← cancel_epi (θ n).hom, ← reassoc_of% hn f]; simp)
    (fun d n ↦ by
      rw [← cancel_epi (θ (d ⊙ₗ n)).hom, Iso.hom_inv_id_assoc, reassoc_of% hl d n,
        ← MonoidalLeftAction.actionHomRight_comp, Iso.hom_inv_id,
        MonoidalLeftAction.actionHomRight_id, Category.comp_id])
  have e₁ : g ≫ g' = 𝟙 _ :=
    (hg.comp hg').unique hT (by simpa using Represents.id (T := T) Z.1)
  have e₂ : g' ≫ g = 𝟙 _ :=
    (hg'.comp hg).unique hT (by simpa using Represents.id (T := T) Z'.1)
  let f : Z ⟶ Z' := ⟨g, fun y ↦ hg.crossing hT _ _ fun n ↦ hc n y⟩
  have : IsIso f.f := ⟨g', e₁, e₂⟩
  exact ⟨Center.isoMk f⟩

end BimoduleBalancedFunctor

end Canon
