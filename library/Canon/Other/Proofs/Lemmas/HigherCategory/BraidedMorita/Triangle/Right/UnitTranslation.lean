import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.OppositeAdjoint.Unit

/-!
# Translations in the unit bimodule of a pairing

In the unit bimodule of a pairing of `C` with `D`, the images of `C` in a composite act by
multiplication from the right, and this is linear for the left action of `A`.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe v₁ v₂ u₁ u₂

section

variable {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P]
  {M : Type u₂} [Category.{v₂} M] [MonoidalRightAction P M] {m : M}

/-- A crossing between products of translations, read after translating. -/
theorem transport_crossing {p g pg gp : P} {mp mg X Y : M} (e₁ : g ⊗ p ≅ gp) (e₂ : p ⊗ g ≅ pg)
    (f : gp ⟶ pg) {w₁ : m ⊙ᵣ g ⟶ mg} {w₂ : m ⊙ᵣ p ⟶ mp} {X₁ Y₁ : M} {v₁ : mg ⊙ᵣ p ⟶ X₁}
    {v₂ : mp ⊙ᵣ g ⟶ Y₁} {a₁ : X₁ ⟶ X} {a₂ : Y₁ ≅ Y} {u₁ : m ⊙ᵣ gp ⟶ X} {u₂ : m ⊙ᵣ pg ⟶ Y}
    {t : X ⟶ Y} (h₁ : m ⊴ᵣ e₁.hom ≫ u₁ = (αᵣ m g p).hom ≫ w₁ ⊵ᵣ p ≫ v₁ ≫ a₁)
    (h₂ : m ⊴ᵣ e₂.hom ≫ u₂ = (αᵣ m p g).hom ≫ w₂ ⊵ᵣ g ≫ v₂ ≫ a₂.hom)
    (hf : m ⊴ᵣ f ≫ u₂ = u₁ ≫ t) :
    m ⊴ᵣ (e₁.hom ≫ f ≫ e₂.inv) ≫ (αᵣ m p g).hom ≫ w₂ ⊵ᵣ g ≫ v₂ =
      (αᵣ m g p).hom ≫ w₁ ⊵ᵣ p ≫ v₁ ≫ a₁ ≫ t ≫ a₂.inv := by
  rw [← cancel_mono a₂.hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, ← h₂, ← reassoc_of% h₁, ← hf]
  simp

/-- An object slides past a translated one by crossing it. -/
theorem slide_translation {l g p : P} {s mp mg X Y S T : M} (i : s ⟶ m ⊙ᵣ l)
    (i' : S ≅ (m ⊙ᵣ p) ⊙ᵣ l) (β : l ⊗ p ≅ p ⊗ l) (W : l ⟶ g) {q : g ⊗ p ⟶ p ⊗ g}
    (h : β.hom ≫ p ◁ W = W ▷ p ≫ q) {o : T ⟶ Y} {w : m ⊙ᵣ p ⟶ mp} (j : T ⟶ mp ⊙ᵣ l)
    {Lw : S ⟶ T} (hn : Lw ≫ j = i'.hom ≫ w ⊵ᵣ l) {wg : m ⊙ᵣ g ⟶ mg} {b : s ⟶ mg}
    (hb : i ≫ m ⊴ᵣ W ≫ wg = b) {v : mp ⊙ᵣ g ⟶ Y} (ho : j ≫ mp ⊴ᵣ W ≫ v = o)
    {v' : mg ⊙ᵣ p ⟶ X} {t : X ⟶ Y}
    (hq : m ⊴ᵣ q ≫ (αᵣ m p g).hom ≫ w ⊵ᵣ g ≫ v = (αᵣ m g p).hom ≫ wg ⊵ᵣ p ≫ v' ≫ t) :
    ((i ⊵ᵣ p ≫ ((αᵣ m l p).inv ≫ m ⊴ᵣ β.hom ≫ (αᵣ m p l).hom) ≫ i'.inv) ≫ Lw) ≫ o =
      b ⊵ᵣ p ≫ v' ≫ t := by
  subst hb ho
  simp only [Category.assoc, reassoc_of% hn, Iso.inv_hom_id_assoc]
  rw [← MonoidalRightAction.action_exchange_assoc w W]
  have hW : (αᵣ m p l).hom ≫ (m ⊙ᵣ p) ⊴ᵣ W = m ⊴ᵣ (p ◁ W) ≫ (αᵣ m p g).hom := by simp
  rw [reassoc_of% hW, ← MonoidalRightAction.actionHomRight_comp_assoc, h,
    MonoidalRightAction.actionHomRight_comp_assoc, hq]
  simp

end

end Canon

namespace Canon.CentralAlgebra.MopPairing

universe w v u

attribute [local instance] endofunctorMonoidalCategory MopPairing.unitLeftAction

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, v, u} k}
  {C : CentralAlgebra A B} {D : CentralAlgebra B A} (h : MopPairing C D)
  {P : CentralAlgebra A A} {γ : CentralAlgebraComposition C D P}
  (G : P.carrier ⥤ CocontinuousLinearFunctor k C.carrier C.carrier)
  (α : γ.proj ⋙ G ≅ h.pairAction)

/-- The image of `c` in the composite acts by multiplication by `c` from the right. -/
noncomputable def translateIso (m c : C.carrier) :
    ((rightEndofunctor G).obj (γ.proj.obj (c, 𝟙_ D.carrier))).obj m ≅ m ⊗ c :=
  ((ObjectProperty.ι _).mapIso (α.app (c, 𝟙_ D.carrier)) ≪≫ h.pairActionTensorRight c).app m

@[reassoc]
theorem translateIso_naturality_left {m m' : C.carrier} (g : m ⟶ m') (c : C.carrier) :
    ((rightEndofunctor G).obj (γ.proj.obj (c, 𝟙_ D.carrier))).map g ≫
        (h.translateIso G α m' c).hom =
      (h.translateIso G α m c).hom ≫ g ▷ c :=
  ((ObjectProperty.ι _).mapIso (α.app (c, 𝟙_ D.carrier)) ≪≫
    h.pairActionTensorRight c).hom.naturality g

theorem pairActionTensorRight_naturality (m : C.carrier) {c c' : C.carrier} (f : c ⟶ c') :
    (h.pairAction.map (f ×ₘ 𝟙 (𝟙_ D.carrier))).hom.app m ≫
        (h.pairActionTensorRight c').hom.app m =
      (h.pairActionTensorRight c).hom.app m ≫ m ◁ f := by
  change ((h.functor.map (𝟙 (𝟙_ D.carrier))).unmop ▷ m ⊗ₘ f) ≫
      ((η h.functor).unmop ▷ m ≫ (λ_ m).hom) ▷ c' =
    ((η h.functor).unmop ▷ m ≫ (λ_ m).hom) ▷ c ≫ m ◁ f
  have hf : (h.functor.map (𝟙 (𝟙_ D.carrier))).unmop ▷ m ⊗ₘ f = _ ◁ f := by
    rw [h.functor.map_id]
    exact (congrArg (· ⊗ₘ f) (id_whiskerRight _ _)).trans (id_tensorHom _ _)
  rw [hf]
  exact whisker_exchange _ _

@[reassoc]
theorem translateIso_naturality_right (m : C.carrier) {c c' : C.carrier} (f : c ⟶ c') :
    ((rightEndofunctor G).map (γ.proj.map (f ×ₘ 𝟙 (𝟙_ D.carrier)))).app m ≫
        (h.translateIso G α m c').hom =
      (h.translateIso G α m c).hom ≫ m ◁ f := by
  have h₁ := congrArg (fun t ↦ t.hom.app m) (α.hom.naturality (f ×ₘ 𝟙 (𝟙_ D.carrier)))
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₁)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (h.pairActionTensorRight_naturality m f)).trans (Category.assoc _ _ _).symm))

theorem pairActionTensorRight_tensor (m c c' : C.carrier) :
    (μ h.pairAction (c, 𝟙_ D.carrier) (c', 𝟙_ D.carrier)).hom.app m ≫
        (h.pairAction.map (𝟙 (c ⊗ c') ×ₘ (λ_ (𝟙_ D.carrier)).hom)).hom.app m ≫
          (h.pairActionTensorRight (c ⊗ c')).hom.app m =
      (h.pairAction.obj (c', 𝟙_ D.carrier)).obj.map ((h.pairActionTensorRight c).hom.app m) ≫
        (h.pairActionTensorRight c').hom.app (m ⊗ c) ≫ (α_ m c c').hom := by
  let X := (h.functor.obj (𝟙_ D.carrier)).unmop
  let e : X ⟶ 𝟙_ C.carrier := (η h.functor).unmop
  have hh : (μ h.functor (𝟙_ D.carrier) (𝟙_ D.carrier)).unmop ≫
      (h.functor.map (λ_ (𝟙_ D.carrier)).hom).unmop ≫ e =
        (e ⊗ₘ e) ≫ (λ_ (𝟙_ C.carrier)).hom := by
    have h₁ : μ h.functor (𝟙_ D.carrier) (𝟙_ D.carrier) ≫ h.functor.map (λ_ (𝟙_ D.carrier)).hom ≫
        η h.functor = (η h.functor ⊗ₘ η h.functor) ≫ (λ_ (𝟙_ C.carrierᴹᵒᵖ)).hom := by
      simp [tensorHom_def]
    refine (congrArg (fun t ↦ t.unmop) h₁).trans ?_
    change (e ⊗ₘ e) ≫ (ρ_ (𝟙_ C.carrier)).hom = _
    rw [unitors_equal]
  change ((((α_ X (X ⊗ m) c).inv ≫ (α_ X X m).inv ▷ c) ▷ c' ≫ (α_ _ c c').hom) ≫
      ((μ h.functor (𝟙_ D.carrier) (𝟙_ D.carrier)).unmop ▷ m ⊗ₘ (𝟙 (c ⊗ c')))) ≫
      ((h.functor.map (λ_ (𝟙_ D.carrier)).hom).unmop ▷ m ⊗ₘ 𝟙 (c ⊗ c')) ≫
        (e ▷ m ≫ (λ_ m).hom) ▷ (c ⊗ c') =
    (X ◁ ((e ▷ m ≫ (λ_ m).hom) ▷ c)) ▷ c' ≫
      (e ▷ (m ⊗ c) ≫ (λ_ (m ⊗ c)).hom) ▷ c' ≫ (α_ m c c').hom
  simp only [tensorHom_id, Category.assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight]
  rw [hh, tensorHom_def']
  simp only [Category.assoc]
  monoidal

variable [G.Monoidal] [NatTrans.IsMonoidal α.hom]

/-- Translation is compatible with tensor products. -/
theorem translateIso_tensor (m c c' : C.carrier) :
    letI := actionOfMonoidalFunctorToEndofunctor (rightEndofunctor G)
    m ⊴ᵣ μ γ.proj (c, 𝟙_ D.carrier) (c', 𝟙_ D.carrier) ≫
        m ⊴ᵣ γ.proj.map (𝟙 (c ⊗ c') ×ₘ (λ_ (𝟙_ D.carrier)).hom) ≫
          (h.translateIso G α m (c ⊗ c')).hom =
      (αᵣ m (γ.proj.obj (c, 𝟙_ D.carrier)) (γ.proj.obj (c', 𝟙_ D.carrier))).hom ≫
        (h.translateIso G α m c).hom ⊵ᵣ γ.proj.obj (c', 𝟙_ D.carrier) ≫
          (h.translateIso G α (m ⊗ c) c').hom ≫ (α_ m c c').hom := by
  let p : C.carrier × D.carrier := (c, 𝟙_ D.carrier)
  let q : C.carrier × D.carrier := (c', 𝟙_ D.carrier)
  let f : p ⊗ q ⟶ (c ⊗ c', 𝟙_ D.carrier) := 𝟙 (c ⊗ c') ×ₘ (λ_ (𝟙_ D.carrier)).hom
  have h₁ : G.map (μ γ.proj p q) ≫ G.map (γ.proj.map f) ≫ α.hom.app (c ⊗ c', 𝟙_ D.carrier) =
      δ G (γ.proj.obj p) (γ.proj.obj q) ≫ (α.hom.app p ⊗ₘ α.hom.app q) ≫
        μ h.pairAction p q ≫ h.pairAction.map f := by
    have t := NatTrans.IsMonoidal.tensor (τ := α.hom) p q
    rw [comp_μ, Category.assoc] at t
    rw [← cancel_epi (μ G (γ.proj.obj p) (γ.proj.obj q)), Functor.Monoidal.μ_δ_assoc,
      ← reassoc_of% t]
    exact congrArg (fun t ↦ μ G _ _ ≫ G.map _ ≫ t) (α.hom.naturality f)
  have h₂ := congrArg (fun t ↦ t.hom.app m ≫ (h.pairActionTensorRight (c ⊗ c')).hom.app m) h₁
  have h₃ : ∀ {X Y : C.carrier} (g : X ⟶ Y) {Z} (r : _ ⟶ Z),
      (G.obj (γ.proj.obj q)).obj.map g ≫ (α.hom.app q).hom.app Y ≫ r =
        (α.hom.app q).hom.app X ≫ (h.pairAction.obj q).obj.map g ≫ r :=
    fun {_ _} g {_} r ↦ (α.hom.app q).hom.naturality_assoc g r
  refine Eq.trans ?_ (h₂.trans ?_)
  · change (G.map (μ γ.proj p q)).hom.app m ≫ (G.map (γ.proj.map f)).hom.app m ≫
        (α.hom.app (c ⊗ c', 𝟙_ D.carrier)).hom.app m ≫
          (h.pairActionTensorRight (c ⊗ c')).hom.app m =
      ((G.map (μ γ.proj p q)).hom.app m ≫ (G.map (γ.proj.map f)).hom.app m ≫
        (α.hom.app (c ⊗ c', 𝟙_ D.carrier)).hom.app m) ≫
          (h.pairActionTensorRight (c ⊗ c')).hom.app m
    simp only [Category.assoc]
  change ((δ G (γ.proj.obj p) (γ.proj.obj q)).hom.app m ≫
      ((α.hom.app q).hom.app _ ≫ (h.pairAction.obj q).obj.map ((α.hom.app p).hom.app m)) ≫
        (μ h.pairAction p q).hom.app m ≫ (h.pairAction.map f).hom.app m) ≫
          (h.pairActionTensorRight (c ⊗ c')).hom.app m =
    ((δ G (γ.proj.obj p) (γ.proj.obj q)).hom.app m ≫ 𝟙 _) ≫
      (G.obj (γ.proj.obj q)).obj.map ((α.hom.app p).hom.app m ≫
        (h.pairActionTensorRight c).hom.app m) ≫
      ((α.hom.app q).hom.app (m ⊗ c) ≫ (h.pairActionTensorRight c').hom.app (m ⊗ c)) ≫
        (α_ m c c').hom
  simp only [Category.assoc, Category.comp_id]
  erw [h₃, Functor.map_comp_assoc]
  rw [h.pairActionTensorRight_tensor]

/-- Translation by the unit is the action of the unit. -/
theorem translateIso_unit (m : C.carrier) :
    letI := actionOfMonoidalFunctorToEndofunctor (rightEndofunctor G)
    (h.translateIso G α m (𝟙_ C.carrier)).hom ≫ (ρ_ m).hom =
      m ⊴ᵣ η γ.proj ≫ (ρᵣ m).hom := by
  have h₁ : G.map (η γ.proj) ≫ η G = α.hom.app (𝟙_ (C.carrier × D.carrier)) ≫ η h.pairAction := by
    have u := NatTrans.IsMonoidal.unit (τ := α.inv)
    rw [← cancel_epi (α.inv.app (𝟙_ (C.carrier × D.carrier))), Iso.inv_hom_id_app_assoc,
      ← cancel_epi (Functor.Monoidal.εIso h.pairAction).hom]
    change ε h.pairAction ≫ _ = ε h.pairAction ≫ _
    rw [reassoc_of% u, ← comp_η, Functor.Monoidal.ε_η, Functor.Monoidal.ε_η]
  refine Eq.trans ?_ (Eq.trans (congrArg (fun t ↦ t.hom.app m) h₁).symm
    (show (G.map (η γ.proj)).hom.app m ≫ (η G).hom.app m =
      (G.map (η γ.proj)).hom.app m ≫ (η G).hom.app m ≫ 𝟙 m by erw [Category.comp_id]))
  change ((α.hom.app (𝟙_ C.carrier, 𝟙_ D.carrier)).hom.app m ≫
      ((η h.functor).unmop ▷ m ≫ (λ_ m).hom) ▷ 𝟙_ C.carrier) ≫ (ρ_ m).hom =
    (α.hom.app (𝟙_ C.carrier, 𝟙_ D.carrier)).hom.app m ≫
      ((η h.functor).unmop ▷ m ⊗ₘ 𝟙 (𝟙_ C.carrier)) ≫ (ρ_ _).hom ≫ (λ_ m).hom
  have key : ∀ {X Y Z : C.carrier} (a : X ⟶ Y ⊗ 𝟙_ C.carrier) (e : Y ⟶ Z) (l : Z ⟶ m),
      (a ≫ (e ≫ l) ▷ 𝟙_ C.carrier) ≫ (ρ_ m).hom =
        a ≫ (e ⊗ₘ 𝟙 (𝟙_ C.carrier)) ≫ (ρ_ Z).hom ≫ l := fun a e l ↦ by
    simp
  exact key _ _ _

/-- The comparison of the two actions of `A` is the half-braiding. -/
theorem unitComparison_translateIso (a : A.carrier) (m : C.carrier) :
    letI := actionOfMonoidalFunctorToEndofunctor (rightEndofunctor G)
    ((h.unitComparison G α).iso a m).hom ≫ m ⊴ᵣ γ.leftIso.hom.app a ≫
        (h.translateIso G α m (C.central.left.obj a).1).hom =
      ((C.central.left.obj a).2.β m).hom := by
  let L := (C.central.left.obj a).1
  let W := G.map (γ.leftIso.hom.app a)
  let U := W ≫ α.hom.app (C.leftFunctor.obj a, 𝟙_ D.carrier) ≫
    C.toTensorCat.twoSidedTensor.map (h.inclLeftIso.hom.app (C.leftFunctor.obj a))
  have hU : ((h.unitLeftIso G α).inv.app a).app m ≫ U.hom.app m = 𝟙 _ :=
    (congrArg (fun t ↦ ((h.unitLeftIso G α).inv.app a).app m ≫ t.app m)
      (h.unitLeftIso_hom_app G α a)).symm.trans
        (congr_app ((h.unitLeftIso G α).inv_hom_id_app a) m)
  have key : ∀ {X₀ X₁ X₂ X₃ X₄ X₆ : C.carrier} (b : X₀ ⟶ X₆) (l : X₆ ⟶ X₁) (x : X₁ ⟶ X₂)
      {w : X₂ ⟶ X₃} {a' : X₃ ⟶ X₄} {u : X₄ ⟶ X₁} {t : X₁ ⟶ X₆} {r : X₄ ⟶ X₆},
      x ≫ w ≫ a' ≫ u = 𝟙 X₁ → l ≫ t = 𝟙 X₆ → u ≫ t = r →
        ((b ≫ l) ≫ x) ≫ w ≫ a' ≫ r = b := by
    intro _ _ _ _ _ _ b l x w a' u t r hx hl hr
    subst hr
    simp only [Category.assoc]
    rw [reassoc_of% hx, hl, Category.comp_id]
  exact key _ _ _ (t := (λ_ m).hom ▷ L) hU (by simp [L]) (by
    change ((η h.functor).unmop ▷ m ⊗ₘ 𝟙 L) ≫ (λ_ m).hom ▷ L =
      ((η h.functor).unmop ▷ m ≫ (λ_ m).hom) ▷ L
    simp)

/-- Translations are linear for the left action of `A`. -/
theorem middle_translateIso (a : A.carrier) (m c : C.carrier) :
    letI := actionOfMonoidalFunctorToEndofunctor (rightEndofunctor G)
    ((h.unitComparison G α).middle a m (γ.proj.obj (c, 𝟙_ D.carrier))).hom ≫
        (C.central.left.obj a).1 ◁ (h.translateIso G α m c).hom =
      (h.translateIso G α ((C.central.left.obj a).1 ⊗ m) c).hom ≫
        (α_ (C.central.left.obj a).1 m c).hom := by
  let := actionOfMonoidalFunctorToEndofunctor (rightEndofunctor G)
  let z := C.central.left.obj a
  let L := z.1
  let p := γ.proj.obj (c, 𝟙_ D.carrier)
  let W := γ.leftIso.hom.app a
  let ω (n x : C.carrier) := (h.translateIso G α n x).hom
  let κ := h.unitComparison G α
  let e (x y : C.carrier) : γ.proj.obj (x, 𝟙_ D.carrier) ⊗ γ.proj.obj (y, 𝟙_ D.carrier) ≅
      γ.proj.obj (x ⊗ y, 𝟙_ D.carrier) :=
    Functor.Monoidal.μIso γ.proj (x, 𝟙_ D.carrier) (y, 𝟙_ D.carrier) ≪≫
      γ.proj.mapIso (Iso.prod (Iso.refl _) (λ_ (𝟙_ D.carrier)))
  have he (x y : C.carrier) : m ⊴ᵣ (e x y).hom ≫ ω m (x ⊗ y) =
      (αᵣ m _ _).hom ≫ ω m x ⊵ᵣ γ.proj.obj (y, 𝟙_ D.carrier) ≫ ω (m ⊗ x) y ≫ (α_ m x y).hom := by
    refine Eq.trans ?_ (h.translateIso_tensor G α m x y)
    rw [← MonoidalRightAction.actionHomRight_comp_assoc]
    rfl
  have hcross : ((P.central.left.obj a).2.β p).hom ≫ p ◁ W =
      W ▷ p ≫ (e L c).hom ≫ γ.proj.map ((z.2.β c).hom ×ₘ 𝟙 (𝟙_ D.carrier)) ≫ (e c L).inv := by
    refine (γ.leftIso_crossing a (c, 𝟙_ D.carrier)).trans (congrArg (W ▷ p ≫ ·) ?_)
    simp only [e, pairCrossing, Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom,
      Functor.mapIso_inv, Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv,
      ← γ.proj.map_comp_assoc]
    erw [Category.assoc, ← γ.proj.map_comp_assoc]
    refine congrArg (fun t ↦ μ γ.proj (L, 𝟙_ D.carrier) (c, 𝟙_ D.carrier) ≫ γ.proj.map t ≫
      δ γ.proj (c, 𝟙_ D.carrier) (L, 𝟙_ D.carrier)) (Prod.ext ?_ ?_)
    · change (z.2.β c).hom = 𝟙 _ ≫ (z.2.β c).hom ≫ 𝟙 _
      simp
    · change (λ_ (𝟙_ D.carrier)).hom ≫ (ρ_ (𝟙_ D.carrier)).inv =
        (λ_ (𝟙_ D.carrier)).hom ≫ 𝟙 _ ≫ (λ_ (𝟙_ D.carrier)).inv
      simp only [Category.id_comp]
      rw [unitors_equal, unitors_inv_equal]
  have hq : m ⊴ᵣ ((e L c).hom ≫ γ.proj.map ((z.2.β c).hom ×ₘ 𝟙 (𝟙_ D.carrier)) ≫ (e c L).inv) ≫
      (αᵣ m _ _).hom ≫ ω m c ⊵ᵣ γ.proj.obj (L, 𝟙_ D.carrier) ≫ ω (m ⊗ c) L =
        (αᵣ m _ _).hom ≫ ω m L ⊵ᵣ p ≫ ω (m ⊗ L) c ≫
          (α_ m L c).hom ≫ m ◁ (z.2.β c).hom ≫ (α_ m c L).inv :=
    transport_crossing (e L c) (e c L) (γ.proj.map ((z.2.β c).hom ×ₘ 𝟙 (𝟙_ D.carrier))) (he L c)
      (he c L) (h.translateIso_naturality_right G α m (z.2.β c).hom)
  have h₁ : (z.2.β m).hom ⊵ᵣ p ≫ ω (m ⊗ L) c = ω (L ⊗ m) c ≫ (z.2.β m).hom ▷ c :=
    h.translateIso_naturality_left G α (z.2.β m).hom c
  refine (cancel_mono (z.2.β (m ⊗ c)).hom).1 ?_
  refine Eq.trans (slide_translation (κ.iso a m).hom (κ.iso a (m ⊙ᵣ p))
    ((P.central.left.obj a).2.β p) W (h := hcross) (κ.iso a (m ⊗ c)).hom
    (κ.naturality_right a (ω m c))
    (h.unitComparison_translateIso G α a m) (h.unitComparison_translateIso G α a (m ⊗ c)) hq) ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
  rw [z.2.monoidal m c]
  exact (Category.assoc _ _ _).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc _ _))).symm

end Canon.CentralAlgebra.MopPairing
