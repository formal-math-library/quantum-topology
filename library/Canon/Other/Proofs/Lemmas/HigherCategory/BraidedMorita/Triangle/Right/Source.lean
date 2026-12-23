import Canon.Other.Proofs.Category.Center.Dual
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.OppositeAdjoint.Unit
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Triangle.Right.Comparisons
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Triangle.Linear
import Canon.Other.Proofs.HigherCategory.BraidedMorita.AlgebraCoherence

/-!
# The first whiskering of the second triangle

In the whiskering of the unit by `D`, translates of values by `D` and by triples are values at
translates, triples acting on `C` by multiplication from both sides through the pairing.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon.CentralAlgebra.MopPairing

universe w v u

attribute [local instance] endofunctorMonoidalCategory CenteredBimodule.outerRightAction
  CenteredBimodule.outerLeftAction

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, v, u} k}
  {C : CentralAlgebra A B} {D S : CentralAlgebra B A} (h : MopPairing C D)
  {P : CentralAlgebra A A} {γP : CentralAlgebraComposition C D P}
  {γS' : CentralAlgebraComposition D P S}
  {r : CentralAlgebraComposition D (CentralAlgebra.id A) D}
  (G : P.carrier ⥤ CocontinuousLinearFunctor k C.carrier C.carrier) [G.Monoidal]
  (α : γP.proj ⋙ G ≅ h.pairAction) [NatTrans.IsMonoidal α.hom]
  (hG : ∀ m, IsCocontinuousLinear k ((rightEndofunctor G).flip.obj m))

/-- The unit acting as a product of units acts trivially. -/
theorem unitor_assoc {C : Type*} [Category C] [MonoidalCategory C] {D : Type*} [Category D]
    [MonoidalLeftAction C D] (d : D) :
    (λₗ d).hom = (λ_ (𝟙_ C)).inv ⊵ₗ d ≫ (αₗ (𝟙_ C) (𝟙_ C) d).hom ≫ 𝟙_ C ⊴ₗ (λₗ d).hom ≫
      (λₗ d).hom := by
  rw [← MonoidalLeftAction.actionUnitIso_hom_naturality (C := C) (λₗ d).hom,
    ← cancel_epi ((λ_ (𝟙_ C)).hom ⊵ₗ d), MonoidalLeftAction.hom_inv_actionHomLeft_assoc,
    MonoidalLeftAction.leftUnitor_actionHom]
  simp

/-- The comparison of tensor products of an embedding as pairs with unit second entry. -/
theorem inclLeft_δ {X : Type*} [Category X] [MonoidalCategory X] {Y : Type*} [Category Y]
    [MonoidalCategory Y] (x x' : X) :
    δ (inclLeft X Y) x x' = 𝟙 (x ⊗ x') ×ₘ (λ_ (𝟙_ Y)).inv :=
  Prod.ext (by simp) (by simp; rfl)

/-- A monoidal isomorphism of endofunctor-valued functors, read backwards at an object. -/
theorem monoidalIso_δ_app {W : Type*} [Category W] [MonoidalCategory W] {X : Type*} [Category X]
    {F F' : W ⥤ X ⥤ X} [F.Monoidal] [F'.Monoidal] (σ : F ≅ F') [NatTrans.IsMonoidal σ.hom]
    (a b : W) (c : X) :
    (σ.hom.app (a ⊗ b)).app c ≫ (δ F' a b).app c =
      (δ F a b).app c ≫ (F.obj b).map ((σ.hom.app a).app c) ≫
        (σ.hom.app b).app ((F'.obj a).obj c) := by
  have e : σ.hom.app (a ⊗ b) ≫ δ F' a b = δ F a b ≫ (σ.hom.app a ⊗ₘ σ.hom.app b) := by
    rw [← cancel_epi (μ F a b), ← Category.assoc, NatTrans.IsMonoidal.tensor]
    simp
  refine (NatTrans.congr_app e c).trans (congrArg (_ ≫ ·) ?_)
  exact ((σ.hom.app b).naturality ((σ.hom.app a).app c)).symm

/-- Pairing a morphism with a chain of morphisms. -/
theorem uncurry_map_chain {X : Type*} [Category X] {Y : Type*} [Category Y] {Z : Type*}
    [Category Z] (F : X ⥤ Y ⥤ Z) {a a' : X} (f : a ⟶ a') {y₀ y₁ y₂ y₃ y₄ y₅ : Y} (g₁ : y₀ ⟶ y₁)
    (g₂ : y₁ ⟶ y₂) (g₃ : y₂ ⟶ y₃) (g₄ : y₃ ⟶ y₄) (g₅ : y₄ ⟶ y₅) :
    (Functor.uncurry.obj F).map (𝟙 a ×ₘ g₁) ≫ (Functor.uncurry.obj F).map (f ×ₘ g₂) ≫
        (Functor.uncurry.obj F).map (𝟙 a' ×ₘ g₃) ≫ (F.obj a').map g₄ ≫ (F.obj a').map g₅ =
      (F.map f).app y₀ ≫ (F.obj a').map (g₁ ≫ g₂ ≫ g₃ ≫ g₄ ≫ g₅) := by
  simp

/-- Bookkeeping for moving past the pair of units. -/
theorem translate_algebra {X : Type*} [Category X] {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ : X}
    {a : x₀ ⟶ x₁} {l : x₁ ⟶ x₂} {u₁ : x₂ ⟶ x₃} {u₂ : x₃ ⟶ x₄} {u₃ : x₄ ⟶ x₅} {r : x₅ ⟶ x₆}
    {i : x₆ ⟶ x₆} {e : x₆ ⟶ x₇} {R : x₇ ⟶ x₈} {z : x₅ ⟶ x₈} {x₉ : X} {p : x₈ ⟶ x₉}
    {w : x₂ ⟶ x₉} (hi : i = 𝟙 x₆) (hR : r ≫ e ≫ R = z)
    (h : u₁ ≫ u₂ ≫ u₃ ≫ z ≫ p = w) :
    ((a ≫ l ≫ u₁) ≫ u₂ ≫ ((u₃ ≫ r) ≫ i)) ≫ e ≫ R ≫ p = a ≫ l ≫ w := by
  subst hi hR h
  simp

/-- Composing back an identification of the object acting. -/
theorem image_cancel {T : Type*} [Category T] [MonoidalCategory T] {M : Type*} [Category M]
    [MonoidalRightAction T M] {s t z : T} {m a b p : M} (l : s ≅ t) (g : z ⟶ t)
    (u : a ⟶ m ⊙ᵣ z) (R : m ⊙ᵣ t ⟶ b) (q : b ⟶ p) :
    (u ≫ m ⊴ᵣ (g ≫ l.inv)) ≫ m ⊴ᵣ l.hom ≫ R ≫ q = u ≫ m ⊴ᵣ g ≫ R ≫ q := by
  simp

/-- Moving a morphism to the other side of a unit. -/
theorem unit_shift {V : Type*} [Category V] [MonoidalCategory V] {E R I : V} (e : E ⟶ 𝟙_ V)
    (g : R ⟶ I) :
    (ρ_ E).hom ▷ R ≫ e ▷ R ≫ (λ_ R).hom ≫ (g ≫ 𝟙 I) ≫ (λ_ I).inv =
      (𝟙 (E ⊗ 𝟙_ V) ⊗ₘ g) ≫ (e ▷ 𝟙_ V ≫ (λ_ (𝟙_ V)).hom) ▷ I := by
  simp only [Category.comp_id, id_tensorHom]
  rw [leftUnitor_inv_naturality g, Iso.hom_inv_id_assoc, whisker_exchange, unitors_equal,
    rightUnitor_naturality, comp_whiskerRight, Category.assoc]

/-- Bookkeeping for the agreement on the pair of units. -/
theorem agree_algebra {X : Type*} [Category X] {Y : Type*} [Category Y] {Z : Type*}
    [Category Z] (F : X ⥤ Y ⥤ Z) {a : X} {y₀ y₁ y₂ y₃ : Y} {z z' : Z} {i : z ⟶ z} {i' : z' ⟶ z'}
    {R : z ⟶ (F.obj a).obj y₀} {R' : z' ≅ (F.obj a).obj y₃} {w : z ⟶ z'} {f : y₀ ⟶ y₃}
    {g₁ : y₀ ⟶ y₁} {g₂ : y₁ ⟶ y₂} {s : y₃ ≅ y₂} (hi : i = 𝟙 z) (hi' : i' = 𝟙 z')
    (hR : w ≫ R'.hom = R ≫ (F.obj a).map f) (hf : g₁ ≫ g₂ = f ≫ s.hom) :
    (i ≫ R ≫ (Functor.uncurry.obj F).map (𝟙 a ×ₘ g₁)) ≫
      (Functor.uncurry.obj F).map (𝟙 a ×ₘ g₂) ≫
        (((Functor.uncurry.obj F).map (𝟙 a ×ₘ s.inv) ≫ R'.inv) ≫ i') = w := by
  subst hi hi'
  rw [← cancel_mono R'.hom, hR]
  simp [← Functor.map_comp, reassoc_of% hf]

/-- Bookkeeping for the middle isomorphism on the pair of units. -/
theorem mid_algebra {W : Type*} [Category W] {X : Type*} [Category X] {K : Type*} [Category K]
    (F : W ⥤ X ⥤ X) {L L' : K ⥤ W} (θ : L ≅ L') (b : K) {w : W} (f : L.obj b ⟶ w) {c x₁ x₂ x₃ : X}
    {a₁ : (F.obj (L'.obj b)).obj c ⟶ x₁} {a₂ : (F.obj (L.obj b)).obj c ⟶ x₂}
    {a₃ : (F.obj w).obj c ⟶ x₃} {m : x₂ ⟶ x₁} {u : x₁ ⟶ x₃} {p : x₂ ⟶ x₃}
    (e : (F.map (θ.hom.app b)).app c ≫ a₁ = a₂ ≫ m) (hm : m ≫ u = p)
    (nat : (F.map f).app c ≫ a₃ = a₂ ≫ p) :
    (F.map (θ.hom.app b)).app c ≫ (F.map (θ.inv.app b ≫ f)).app c ≫ a₃ =
      (F.map (θ.hom.app b)).app c ≫ a₁ ≫ u := by
  rw [← NatTrans.comp_app_assoc, ← F.map_comp, Iso.hom_inv_id_app_assoc, nat, reassoc_of% e, hm]

/-- Bookkeeping for two centred structures carried by one action. -/
theorem centered_algebra {X : Type*} [Category X] {x₀ xl xr l l' l'' m₀ m r s s' : X}
    {e : x₀ ⟶ xl} {e' : x₀ ⟶ xr} {χ : xl ⟶ l} {χ' : xr ⟶ r} {lI : l ⟶ l'} {Pg : l' ⟶ l''}
    {Pl : l ⟶ l''} {S : l'' ⟶ m} {Sl Sl' : l' ⟶ m₀} {T : m₀ ≅ xl} {p : m₀ ⟶ m} {rI : r ⟶ s}
    {S₁ S₁' : s ⟶ s'} {T' : s' ≅ xr} {A : s' ⟶ m}
    (eL : χ ≫ lI ≫ Sl ≫ T.hom = 𝟙 xl) (eR : χ' ≫ rI ≫ S₁ ≫ T'.hom = 𝟙 xr)
    (hl : Sl' = Sl) (hr : S₁' = S₁) (hP : Pl = lI ≫ Pg) (nat : Pg ≫ S = Sl' ≫ p)
    (core : e ≫ T.inv ≫ p = e' ≫ T'.inv ≫ A) :
    (e ≫ χ) ≫ Pl ≫ S = (e' ≫ χ') ≫ rI ≫ S₁' ≫ A := by
  subst hl hr hP
  have h₁ : χ ≫ lI ≫ Sl' = T.inv := by rw [← cancel_mono T.hom]; simpa using eL
  have h₂ : χ' ≫ rI ≫ S₁' = T'.inv := by rw [← cancel_mono T'.hom]; simpa using eR
  simp [nat, reassoc_of% h₁, reassoc_of% h₂, core]

/-- Moving a morphism through a half-braiding with the unit. -/
theorem centered_core {V : Type*} [Category V] [MonoidalCategory V] {E I z : V}
    {e : 𝟙_ V ⟶ E} {η' : E ⟶ 𝟙_ V} (he : e ≫ η' = 𝟙 _) (g : z ⟶ I)
    {β : z ⊗ 𝟙_ V ⟶ 𝟙_ V ⊗ z} (hβ : β = (ρ_ z).hom ≫ (λ_ z).inv)
    {t : (E ⊗ 𝟙_ V) ⊗ I ⟶ 𝟙_ V ⊗ I} (ht : t = (η' ▷ 𝟙_ V ≫ (λ_ (𝟙_ V)).hom) ▷ I) :
    β ≫ (λ_ (𝟙_ V)).inv ▷ z ≫ (e ▷ 𝟙_ V ⊗ₘ 𝟙 z) ≫ (𝟙 E ▷ 𝟙_ V ⊗ₘ g) ≫ t =
      (ρ_ (z ⊗ 𝟙_ V)).inv ≫ (((g ≫ 𝟙 I) ▷ 𝟙_ V) ⊗ₘ (𝟙 (𝟙_ V) ≫ 𝟙 _)) ≫
        (ρ_ (I ⊗ 𝟙_ V)).hom ≫ (ρ_ I).hom ≫ (λ_ I).inv := by
  subst hβ ht
  simp only [MonoidalCategory.id_whiskerRight, id_tensorHom, tensorHom_id, Category.comp_id]
  rw [whisker_exchange]
  simp only [← MonoidalCategory.comp_whiskerRight_assoc, Category.assoc]
  simp [reassoc_of% he]

/-- Bookkeeping for the inverse agreement on the pair of units. -/
theorem agreeInv_algebra {X : Type*} [Category X] {Y : Type*} [Category Y] {Z : Type*}
    [Category Z] (F : X ⥤ Y ⥤ Z) {a a' : X} (p : a ⟶ a') {y y₁ y₂ y₃ y₄ y' : Y}
    {z₀ z₁ z₄ z₅ : Z} {i : z₁ ⟶ z₁} {i' : z₄ ⟶ z₄} {v : z₀ ⟶ z₁} {v' : z₄ ⟶ z₅}
    {R' : z₁ ⟶ (F.obj a).obj y₁} {R : z₄ ≅ (F.obj a).obj y₄}
    {Rw : z₀ ⟶ (F.obj a).obj y} {Rw' : z₅ ⟶ (F.obj a).obj y'}
    {g : y ⟶ y₁} {s₁ : y₁ ⟶ y₂} {s₂ : y₂ ⟶ y₃} {s₃ : y₃ ⟶ y₄} {g' : y₄ ⟶ y'} {q : y ⟶ y'}
    (hi : i = 𝟙 z₁) (hi' : i' = 𝟙 z₄) (hg : v ≫ R' = Rw ≫ (F.obj a).map g)
    (hg' : v' ≫ Rw' = R.hom ≫ (F.obj a).map g') (hq : g ≫ s₁ ≫ s₂ ≫ s₃ ≫ g' = q) :
    v ≫ (((i ≫ R' ≫ (Functor.uncurry.obj F).map (𝟙 a ×ₘ s₁)) ≫
        (Functor.uncurry.obj F).map (𝟙 a ×ₘ s₂)) ≫
          (((Functor.uncurry.obj F).map (𝟙 a ×ₘ s₃) ≫ R.inv) ≫ i')) ≫
        v' ≫ Rw' ≫ (F.map p).app y' =
      Rw ≫ (F.map p).app y ≫ (F.obj a').map q := by
  subst hi hi' hq
  simp [reassoc_of% hg, reassoc_of% hg']

/-- Cancelling isomorphisms between two centred structures. -/
theorem centered_cancel {X : Type*} [Category X] {x₀ l r l₁ m r₁ r₂ : X} {uL : x₀ ≅ l}
    {uR : x₀ ⟶ r}
    {g₁ : l ⟶ l₁} {g₂ : l₁ ⟶ m} {g₃ : r ≅ r₁} {s : r₁ ≅ r₂} {t : r₂ ≅ m}
    (h : uL.hom ≫ g₁ ≫ g₂ = uR ≫ g₃.hom ≫ s.hom ≫ t.hom) :
    g₁ ≫ g₂ ≫ t.inv ≫ s.inv ≫ g₃.inv = uL.inv ≫ uR := by
  rw [Iso.eq_inv_comp, reassoc_of% h]
  simp

/-- Bookkeeping for the centred structure on the second central image. -/
theorem rightImage_algebra {T : Type*} [Category T] [MonoidalCategory T] {E : Type*}
    [Category E] [MonoidalCategory E] {Z : Type*} [Category Z] [MonoidalLeftAction E Z]
    [MonoidalRightAction T Z] {X : Type*} [Category X] {Y : Type*} [Category Y]
    (F : X ⥤ Y ⥤ Z) {a a' : X} {cA cL cR : Y} {e v₁ q q' w w₁ w₂ : Z} {d d₁ d₂ : E}
    {s sx z₀ z₁ z₂ z₃ z₄ : T} (rS : s ≅ z₄)
    {mv : d ⊙ₗ e ⟶ e ⊙ᵣ sx} {η' : sx ⟶ z₀} {mid : z₀ ⟶ z₁} (g : z₁ ⟶ z₂) (g' : z₃ ⟶ z₄)
    {agr : e ⊙ᵣ z₂ ⟶ e ⊙ᵣ z₃} {Rw' : e ⊙ᵣ z₄ ⟶ q'} {p' : q' ⟶ (F.obj a').obj cR}
    {Rw : e ⊙ᵣ z₁ ⟶ q} {p : q ⟶ (F.obj a').obj cL}
    {rr : d ⟶ d₂} {ii : d ⟶ d₁} {mm : d₁ ⟶ d₂} {L₁ : d₁ ⊙ₗ e ⟶ v₁} {b b' : v₁ ⟶ w}
    {R₁ : e ⊙ᵣ z₀ ⟶ w₂} {ρG : w₂ ⟶ w₁} {l : w ⟶ w₁} {bal : w₁ ⟶ (F.obj a').obj cA}
    {uL : cA ≅ cL} {uR : cA ⟶ cR} {L₂ : d₂ ⊙ₗ e ⟶ (F.obj a).obj cA} {lam : a ⟶ a'}
    (hr : rr = ii ≫ mm) (hb : b' = b)
    (hmove : mv ≫ e ⊴ᵣ η' ≫ R₁ ≫ ρG = ii ⊵ₗ e ≫ L₁ ≫ b ≫ l)
    (hL : L₁ ≫ b' ≫ l ≫ bal = mm ⊵ₗ e ≫ L₂ ≫ (F.map lam).app cA)
    (hR : R₁ ≫ ρG ≫ bal ≫ (F.obj a').map uL.hom = e ⊴ᵣ mid ≫ Rw ≫ p)
    (hagree : e ⊴ᵣ g ≫ agr ≫ e ⊴ᵣ g' ≫ Rw' ≫ p' =
      Rw ≫ p ≫ (F.obj a').map (uL.inv ≫ uR)) :
    (mv ≫ e ⊴ᵣ (η' ≫ mid ≫ g) ≫ agr ≫ e ⊴ᵣ (g' ≫ rS.inv)) ≫ e ⊴ᵣ rS.hom ≫ Rw' ≫ p' =
      rr ⊵ₗ e ≫ L₂ ≫ (F.obj a).map uR ≫ (F.map lam).app cR := by
  subst hr hb
  simp only [MonoidalRightAction.actionHomRight_comp, MonoidalLeftAction.comp_actionHomLeft,
    Category.assoc, MonoidalRightAction.actionHomRight_inv_hom_assoc]
  rw [hagree, ← reassoc_of% hR, ← Functor.map_comp, Iso.hom_inv_id_assoc,
    reassoc_of% hmove, reassoc_of% hL, NatTrans.naturality]

/-- A translate by a pair through the composite is the translate by the pair. -/
noncomputable def unitTranslate :
    γP.proj ⋙ rightEndofunctor G ≅ h.pairAction ⋙ ObjectProperty.ι _ :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight α (ObjectProperty.ι _)

/-- On the unit, the middle isomorphism followed by the agreement is the identification of the
images. -/
theorem middle_unitAgree (b : B.carrier) :
    (h.middle.hom.app b).hom.app (𝟙_ C.carrier) ≫ (h.unitAgree (D.leftFunctor.obj b)).hom =
      (h.pairAction.map (((unmopFunctor C.carrier).mapIso (h.leftIso.app b).symm).hom ×ₘ
        𝟙 (𝟙_ D.carrier))).hom.app (𝟙_ C.carrier) := by
  rw [h.middle_hom_app]
  let g : (C.central.right.obj b).1 ⟶ h.image (D.leftFunctor.obj b) := (h.leftIso.inv.app b).unmop
  let z := C.central.right.obj b
  have hβ : (z.2.β (𝟙_ C.carrier)).inv = (λ_ z.1).hom ≫ (ρ_ z.1).inv := by
    rw [← cancel_epi (z.2.β (𝟙_ C.carrier)).hom, Iso.hom_inv_id,
      DrinfeldCenter.halfBraiding_unit z.2]
    simp
  refine (cancel_mono (h.fstTranslate (𝟙_ C.carrier) (h.image (D.leftFunctor.obj b))).hom).1 ?_
  change (((((η h.functor).unmop ▷ 𝟙_ C.carrier) ⊗ₘ 𝟙 z.1) ≫
      ((λ_ (𝟙_ C.carrier)).hom ▷ z.1 ≫ (z.2.β (𝟙_ C.carrier)).inv ≫ (ρ_ _).inv) ≫
        (((g ≫ 𝟙 _) ▷ 𝟙_ C.carrier) ⊗ₘ (𝟙 (𝟙_ C.carrier) ≫ 𝟙 _))) ≫ _) ≫ _ =
      ((h.functor.map (𝟙 (𝟙_ D.carrier))).unmop ▷ 𝟙_ C.carrier ⊗ₘ g) ≫ _
  rw [hβ]
  simp [unitAgree]
  exact (unit_shift (η h.functor).unmop g).trans
    (congrArg (_ ≫ ·) (h.fstTranslate_hom _ _).symm)

attribute [local instance] pairsLeftAction

/-- Pairs of `D` and `C` as pairs of objects of the whiskered bimodules. -/
noncomputable def valuePairs :
    D.carrier × C.carrier ⥤ D.identityBimodule.carrier × (h.unit G α hG).carrier :=
  𝟭 _

/-- On pairs of `D` and `C`, the actions of `D` and of triples are componentwise, the unit of `A`
acting trivially and pairs through the composite. -/
noncomputable def sourceComparison :
    letI := h.pairsRightAction
    letI := prodLeftAction D.carrier (CentralAlgebra.id A).carrier D.identityBimodule.carrier
      (h.unit G α hG).carrier
    letI : MonoidalRightAction (D.carrier × P.carrier)
        (D.identityBimodule.carrier × (h.unit G α hG).carrier) :=
      prodRightAction D.carrier P.carrier
    BimoduleMapAlong (inclLeft D.carrier (CentralAlgebra.id A).carrier)
      ((𝟭 D.carrier).prod γP.proj) (h.valuePairs G α hG) h.pairsMiddle
      (fun p m q ↦ Iso.prod (BimoduleCategory.middle k p.1 m.1 q.1)
        (BimoduleCategory.middle k p.2 m.2 q.2)) :=
  letI := h.pairsRightAction
  letI := prodLeftAction D.carrier (CentralAlgebra.id A).carrier D.identityBimodule.carrier
    (h.unit G α hG).carrier
  letI : MonoidalRightAction (D.carrier × P.carrier)
      (D.identityBimodule.carrier × (h.unit G α hG).carrier) :=
    prodRightAction D.carrier P.carrier
  { left := fun x m ↦ Iso.prod (Iso.refl _)
      (MonoidalLeftAction.actionUnitIso (C := (CentralAlgebra.id A).carrier)
        (D := (h.unit G α hG).carrier) m.2)
    right := fun m w ↦ Iso.prod (Iso.refl _) (((h.unitTranslate G α).app w.2).app m.2)
    left_natural_left := fun {x x'} f c ↦ Prod.ext
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((congrArg (· ≫ _) (MonoidalLeftAction.id_actionHomLeft (C := (CentralAlgebra.id A).carrier)
        (D := (h.unit G α hG).carrier) (𝟙_ _) c.2)).trans
          ((Category.id_comp _).trans (Category.comp_id _).symm))
    left_natural_right := fun x {c c'} g ↦ Prod.ext
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      (MonoidalLeftAction.actionUnitIso_hom_naturality (C := (CentralAlgebra.id A).carrier)
        (D := (h.unit G α hG).carrier) g.2).symm
    right_natural_right := fun c {w w'} f ↦ Prod.ext
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      (NatTrans.congr_app ((h.unitTranslate G α).hom.naturality f.2) c.2)
    right_natural_left := fun {c c'} g w ↦ Prod.ext
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      (((h.unitTranslate G α).hom.app w.2).naturality g.2)
    left_assoc := fun x x' c ↦ by
      rw [inclLeft_δ]
      refine Prod.ext ?_ ?_
      · change 𝟙 _ ≫ (α_ x x' c.1).hom =
          𝟙 (x ⊗ x') ▷ c.1 ≫ (α_ x x' c.1).hom ≫ x ◁ 𝟙 (x' ⊗ c.1) ≫ 𝟙 _
        simp
      · exact (Category.comp_id _).trans (unitor_assoc (C := (CentralAlgebra.id A).carrier)
          (D := (h.unit G α hG).carrier) c.2)
    right_assoc := fun c w w' ↦ by
      refine Prod.ext ?_ ?_
      · change 𝟙 _ ≫ (α_ c.1 w.1 w'.1).inv =
          c.1 ◁ 𝟙 (w.1 ⊗ w'.1) ≫ (α_ c.1 w.1 w'.1).inv ≫ 𝟙 (c.1 ⊗ w.1) ▷ w'.1 ≫ 𝟙 _
        simp
      · have : NatTrans.IsMonoidal (h.unitTranslate G α).hom := by
          dsimp only [unitTranslate]
          simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom]
          infer_instance
        refine (monoidalIso_δ_app (h.unitTranslate G α) w.2 w'.2 c.2).trans ?_
        exact Category.assoc _ _ _
    left_right := fun x c w ↦ by
      refine Prod.ext ?_ ?_
      · change 𝟙 (x ⊗ c.1) ▷ w.1 ≫ 𝟙 _ ≫ (α_ x c.1 w.1).hom =
          (α_ x c.1 w.1).hom ≫ x ◁ 𝟙 _ ≫ 𝟙 _
        simp
      · have e := BimoduleCategory.triangle_left (k := k) (C := (CentralAlgebra.id A).carrier)
          (D := P.carrier) (M := (h.unit G α hG).carrier) c.2 (γP.proj.obj w.2)
        have n := MonoidalLeftAction.actionUnitIso_hom_naturality
          (C := (CentralAlgebra.id A).carrier) (D := (h.unit G α hG).carrier)
          (((h.unitTranslate G α).hom.app w.2).app c.2)
        exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans
          (((congrArg (· ≫ _) e.symm).trans (Category.assoc _ _ _)).trans (congrArg (_ ≫ ·) n)) }


/-- On the unit, the two centred structures of the unit bimodule differ by the agreement. -/
theorem centered_unitAgree (a : A.carrier) :
    ((h.unit G α hG).centeredLeft.iso a (𝟙_ C.carrier)).hom ≫
        ((rightEndofunctor G).map (γP.leftIso.hom.app a ≫ γP.proj.map
          (((unmopFunctor C.carrier).mapIso (h.rightIso.app a).symm).hom ×ₘ
            𝟙 (𝟙_ D.carrier)))).app (𝟙_ C.carrier) ≫
          ((h.unitTranslate G α).hom.app (h.image (D.rightFunctor.obj a), 𝟙_ D.carrier)).app
            (𝟙_ C.carrier) =
      ((h.unit G α hG).centeredRight.iso a (𝟙_ C.carrier)).hom ≫
        ((rightEndofunctor G).map (γP.rightIso.hom.app a)).app (𝟙_ C.carrier) ≫
          ((h.unitTranslate G α).hom.app (𝟙_ C.carrier, D.rightFunctor.obj a)).app
            (𝟙_ C.carrier) ≫ (h.unitAgree (D.rightFunctor.obj a)).hom := by
  let c₁ := 𝟙_ C.carrier
  let z := C.central.left.obj a
  let g : z.1 ⟶ h.image (D.rightFunctor.obj a) := (h.rightIso.inv.app a).unmop
  have hσ : ∀ v, ((h.unitTranslate G α).hom.app v).app c₁ = (α.hom.app v).hom.app c₁ := fun v ↦ by
    simp [unitTranslate]
  have nat := NatTrans.congr_app ((h.unitTranslate G α).hom.naturality
    (X := (C.leftFunctor.obj a, 𝟙_ D.carrier))
    (((unmopFunctor C.carrier).mapIso (h.rightIso.app a).symm).hom ×ₘ 𝟙 (𝟙_ D.carrier))) c₁
  have eL := (congrArg (fun t ↦ ((h.unitLeftIso G α).inv.app a).app c₁ ≫ NatTrans.app t c₁)
    (h.unitLeftIso_hom_app G α a)).symm.trans
      (NatTrans.congr_app ((h.unitLeftIso G α).inv_hom_id_app a) c₁)
  have eR := (congrArg (fun t ↦ ((h.unitRightIso G α).inv.app a).app c₁ ≫ NatTrans.app t c₁)
    (h.unitRightIso_hom_app G α a)).symm.trans
      (NatTrans.congr_app ((h.unitRightIso G α).inv_hom_id_app a) c₁)
  change ((((z.2.β c₁).hom ≫ (λ_ c₁).inv ▷ z.1) ≫
      ((h.unitLeftIso G α).inv.app a).app c₁) ≫ _ ≫ _) =
    ((ρ_ (z.1 ⊗ c₁)).inv ≫ ((h.unitRightIso G α).inv.app a).app c₁) ≫ _
  let T := ((ObjectProperty.ι _).mapIso (C.toTensorCat.twoSidedTensor.mapIso
    (h.inclLeftIso.app (C.leftFunctor.obj a)))).app c₁
  let T' := ((ObjectProperty.ι _).mapIso (C.toTensorCat.twoSidedTensor.mapIso
    (h.inclRightIso.app (D.rightFunctor.obj a) ≪≫
      (inclRight C.carrier C.carrierᴹᵒᵖ).mapIso (h.rightIso.app a)))).app c₁
  refine centered_algebra (T := T) (T' := T') eL eR (hσ _) (hσ _)
    (NatTrans.congr_app ((rightEndofunctor G).map_comp _ _) c₁) nat ?_
  refine (cancel_mono (h.fstTranslate c₁ (h.image (D.rightFunctor.obj a))).hom).1 ?_
  change (((z.2.β c₁).hom ≫ (λ_ c₁).inv ▷ z.1) ≫ ((ε h.functor).unmop ▷ c₁ ⊗ₘ 𝟙 z.1) ≫
      ((h.functor.map (𝟙 (𝟙_ D.carrier))).unmop ▷ c₁ ⊗ₘ g)) ≫ _ =
    ((ρ_ (z.1 ⊗ c₁)).inv ≫ (((g ≫ 𝟙 _) ▷ c₁) ⊗ₘ (𝟙 (𝟙_ C.carrier) ≫ 𝟙 _)) ≫
      (h.unitAgree (D.rightFunctor.obj a)).hom) ≫ _
  have hu : (h.unitAgree (D.rightFunctor.obj a)).hom ≫
      (h.fstTranslate c₁ (h.image (D.rightFunctor.obj a))).hom =
        (ρ_ _).hom ≫ (ρ_ _).hom ≫ (λ_ _).inv := by simp [unitAgree, c₁]
  rw [CategoryTheory.Functor.map_id, unmop_id]
  simp only [Category.assoc]
  refine (centered_core (e := (ε h.functor).unmop) (η' := (η h.functor).unmop) (h.ε_η_unmop)
    g (DrinfeldCenter.halfBraiding_unit z.2) (h.fstTranslate_hom _ _)).trans ?_
  exact (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) hu)).symm

variable {DU : CenteredBimodule D S}
  (n : HorizontalComposition r γS' D.identityBimodule (h.unit G α hG) DU)
  (ι : inclLeft D.carrier (CentralAlgebra.id A).carrier ⋙ r.proj ≅ 𝟭 D.carrier)
  [NatTrans.IsMonoidal ι.hom]

/-- Translates of values by `D` and by triples are values at translates. -/
noncomputable def sourceLinear :
    letI := h.pairsRightAction
    BimoduleMapAlong (𝟭 D.carrier) (tripleProjRight γP γS')
      (Functor.uncurry.obj n.toFunctor : D.carrier × C.carrier ⥤ DU.carrier)
      h.pairsMiddle (BimoduleCategory.middle k) :=
  letI := h.pairsRightAction
  letI := prodLeftAction D.carrier (CentralAlgebra.id A).carrier D.identityBimodule.carrier
    (h.unit G α hG).carrier
  letI : MonoidalRightAction (D.carrier × P.carrier)
      (D.identityBimodule.carrier × (h.unit G α hG).carrier) :=
    prodRightAction D.carrier P.carrier
  have : NatTrans.IsMonoidal ι.symm.hom := inferInstanceAs (NatTrans.IsMonoidal ι.inv)
  have : NatTrans.IsMonoidal (Iso.refl (tripleProjRight γP γS')).hom :=
    inferInstanceAs (NatTrans.IsMonoidal (𝟙 (tripleProjRight γP γS')))
  ((h.sourceComparison G α hG).comp n.linearAlong).ofIso ι.symm
    (Iso.refl (tripleProjRight γP γS'))

/-- The pair of units of `D` and `C`, moved past `D` and agreeing, carried to the whiskering. -/
noncomputable abbrev sourceElement :=
  letI := h.pairsRightAction
  CrossingFrame.Left.map (h.sourceLinear G α hG n ι) h.unitPairLeft

/-- The unit of the composite acts on the unit as the pair of units. -/
theorem unitTranslate_unit :
    (ε (h.pairAction ⋙ ObjectProperty.ι _)).app (𝟙_ C.carrier) ≫
      ((h.unitTranslate G α).inv.app (𝟙_ _)).app (𝟙_ C.carrier) ≫
        ((rightEndofunctor G).map (η γP.proj)).app (𝟙_ C.carrier) ≫
          (η (rightEndofunctor G)).app (𝟙_ C.carrier) = 𝟙 _ := by
  let σ := h.unitTranslate G α
  have : NatTrans.IsMonoidal σ.hom := by
    dsimp only [σ, unitTranslate]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom]
    infer_instance
  have e : ε (h.pairAction ⋙ ObjectProperty.ι _) ≫ σ.inv.app (𝟙_ _) ≫
      (rightEndofunctor G).map (η γP.proj) ≫ η (rightEndofunctor G) = 𝟙 _ := by
    rw [← NatTrans.IsMonoidal.unit (τ := σ.hom)]
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
    rw [Functor.LaxMonoidal.comp_ε, Category.assoc, ← (rightEndofunctor G).map_comp_assoc,
      Functor.Monoidal.ε_η, CategoryTheory.Functor.map_id, Category.id_comp,
      Functor.Monoidal.ε_η]
  exact NatTrans.congr_app e (𝟙_ C.carrier)

omit [NatTrans.IsMonoidal ι.hom] in
/-- The componentwise action from the right is natural in the composite. -/
theorem rightIso_map {x : D.carrier} {w w' : P.carrier} (f : w ⟶ w') :
    (n.toFunctor.obj (𝟙_ D.carrier)).obj (𝟙_ C.carrier) ⊴ᵣ γS'.proj.map (𝟙 x ×ₘ f) ≫
        (n.rightIso (𝟙_ D.carrier) (𝟙_ C.carrier) (x, w')).hom =
      (n.rightIso (𝟙_ D.carrier) (𝟙_ C.carrier) (x, w)).hom ≫
        (n.toFunctor.obj _).map (((rightEndofunctor G).map f).app (𝟙_ C.carrier)) := by
  let m₁ : D.identityBimodule.carrier := 𝟙_ D.carrier
  let c₁ : (h.unit G α hG).carrier := 𝟙_ C.carrier
  have := n.rightIso_naturality (𝟙 m₁) (𝟙 c₁) (f := (𝟙 x ×ₘ f))
  simp at this
  exact this

/-- Moving an object past the pair of units, down to the unit of the composite. -/
theorem source_move_unit (x : D.carrier) :
    ((h.sourceElement G α hG n ι).move x).hom ≫
        _ ⊴ᵣ γS'.proj.map (𝟙 x ×ₘ η γP.proj) ≫
          (n.rightIso (𝟙_ D.carrier) (𝟙_ C.carrier) (x, 𝟙_ P.carrier)).hom ≫
            (n.toFunctor.obj _).map (MonoidalRightAction.actionUnitIso (C := P.carrier)
              (D := (h.unit G α hG).carrier) (𝟙_ C.carrier)).hom =
      ι.inv.app x ⊵ₗ _ ≫
        (n.leftIso (x, 𝟙_ (CentralAlgebra.id A).carrier) (𝟙_ D.carrier) (𝟙_ C.carrier)).hom ≫
          (n.toFunctor.map ((ρ_ x).hom ≫ (λ_ x).inv)).app _ ≫
            (n.toFunctor.obj _).map (MonoidalLeftAction.actionUnitIso
              (C := (CentralAlgebra.id A).carrier) (D := (h.unit G α hG).carrier)
                (𝟙_ C.carrier)).hom := by
  let m₁ : D.identityBimodule.carrier := 𝟙_ D.carrier
  let c₁ : (h.unit G α hG).carrier := 𝟙_ C.carrier
  let e₁ := (n.toFunctor.obj m₁).obj c₁
  let U := Functor.uncurry.obj n.toFunctor
  let L := n.leftIso (x, 𝟙_ (CentralAlgebra.id A).carrier) m₁ c₁
  let R := n.rightIso m₁ c₁ (x, 𝟙_ P.carrier)
  let R' := n.rightIso m₁ c₁ (x, γP.proj.obj (𝟙_ (C.carrier × D.carrier)))
  have hR : R'.inv ≫ e₁ ⊴ᵣ γS'.proj.map (𝟙 x ×ₘ η γP.proj) ≫ R.hom =
      (n.toFunctor.obj _).map (c₁ ⊴ᵣ η γP.proj) := by
    rw [Iso.inv_comp_eq]
    have := n.rightIso_naturality (𝟙 m₁) (𝟙 c₁) (f := (𝟙 x ×ₘ η γP.proj))
    simp at this
    exact this
  have hC : (MonoidalLeftAction.actionUnitIso (C := (CentralAlgebra.id A).carrier) c₁).hom ≫
      (ε (h.pairAction ⋙ ObjectProperty.ι _)).app (𝟙_ C.carrier) ≫
        ((h.unitTranslate G α).inv.app (𝟙_ _)).app (𝟙_ C.carrier) ≫ c₁ ⊴ᵣ η γP.proj ≫
          (MonoidalRightAction.actionUnitIso (C := P.carrier) c₁).hom =
      (MonoidalLeftAction.actionUnitIso (C := (CentralAlgebra.id A).carrier) c₁).hom :=
    (congrArg (_ ≫ ·) (h.unitTranslate_unit G α)).trans (Category.comp_id _)
  change (((ι.inv.app x ⊵ₗ e₁ ≫ L.hom ≫
      U.map (𝟙 _ ×ₘ (MonoidalLeftAction.actionUnitIso (C := (CentralAlgebra.id A).carrier)
        c₁).hom)) ≫
    U.map (((ρ_ x).hom ≫ (λ_ x).inv) ×ₘ
      (ε (h.pairAction ⋙ ObjectProperty.ι _)).app (𝟙_ C.carrier)) ≫
    ((U.map (𝟙 _ ×ₘ ((h.unitTranslate G α).inv.app (𝟙_ _)).app (𝟙_ C.carrier)) ≫ R'.inv) ≫
      e₁ ⊴ᵣ 𝟙 _))) ≫ _ = _
  refine translate_algebra (MonoidalRightAction.actionHomRight_id _ _) hR
    ((uncurry_map_chain n.toFunctor ((ρ_ x).hom ≫ (λ_ x).inv)
      (MonoidalLeftAction.actionUnitIso (C := (CentralAlgebra.id A).carrier) c₁).hom
      ((ε (h.pairAction ⋙ ObjectProperty.ι _)).app (𝟙_ C.carrier))
      (((h.unitTranslate G α).inv.app (𝟙_ _)).app (𝟙_ C.carrier)) (c₁ ⊴ᵣ η γP.proj)
      (MonoidalRightAction.actionUnitIso (C := P.carrier) c₁).hom).trans ?_)
  exact congrArg (_ ≫ ·) (congrArg ((n.toFunctor.obj _).map) hC)

variable (hι : ∀ b : B.carrier, r.leftIso.hom.app b ≫ ι.hom.app (D.central.left.obj b).1 = 𝟙 _)

include hι in
/-- On the first central image, moving past the pair of units is the centred structure. -/
theorem source_leftImage_move (b : B.carrier) :
    ((h.sourceElement G α hG n ι).move (D.leftFunctor.obj b)).hom ≫
        _ ⊴ᵣ (h.leftImageFst γP γS' b).inv =
      (DU.centeredLeft.iso b
        ((n.toFunctor.obj (𝟙_ D.carrier)).obj (𝟙_ C.carrier))).hom := by
  let e₁ := (n.toFunctor.obj (𝟙_ D.carrier)).obj (𝟙_ C.carrier)
  let F := (MonoidalRightAction.actionLeft S.carrier e₁).mapIso (γS'.leftIso.app b) ≪≫
    n.rightIso (𝟙_ D.carrier) (𝟙_ C.carrier) ((D.central.left.obj b).1, 𝟙_ P.carrier) ≪≫
      (n.toFunctor.obj _).mapIso (MonoidalRightAction.actionUnitIso (C := P.carrier)
        (D := (h.unit G α hG).carrier) (𝟙_ C.carrier))
  refine (cancel_mono F.hom).1 (Eq.trans ?_ (n.centeredLeft b (𝟙_ D.carrier) (𝟙_ C.carrier)).symm)
  have hl : r.leftIso.hom.app b = ι.inv.app (D.leftFunctor.obj b) :=
    (cancel_mono (ι.hom.app (D.central.left.obj b).1)).1
      ((hι b).trans (ι.inv_hom_id_app _).symm)
  have hβ : (D.identityBimodule.centeredLeft.iso b (𝟙_ D.carrier)).hom =
      (ρ_ (D.leftFunctor.obj b)).hom ≫ (λ_ (D.leftFunctor.obj b)).inv :=
    DrinfeldCenter.halfBraiding_unit (D.central.left.obj b).2
  rw [hl, hβ]
  refine Eq.trans ?_ (h.source_move_unit G α hG n ι (D.leftFunctor.obj b))
  exact image_cancel (γS'.leftIso.app b) (γS'.proj.map (_ ×ₘ _)) _ _ _

/-- The agreement on the pair of units comes from a morphism of values acting as that agreement. -/
theorem source_agree (x : D.carrier)
    (f : γP.proj.obj (𝟙_ C.carrier, x) ⟶ γP.proj.obj (h.image x, 𝟙_ D.carrier))
    (hf : ((rightEndofunctor G).map f).app (𝟙_ C.carrier) ≫
        ((h.unitTranslate G α).hom.app (h.image x, 𝟙_ D.carrier)).app (𝟙_ C.carrier) =
      ((h.unitTranslate G α).hom.app (𝟙_ C.carrier, x)).app (𝟙_ C.carrier) ≫
        (h.unitAgree x).hom) :
    ((h.sourceElement G α hG n ι).agree x).hom =
      _ ⊴ᵣ γS'.proj.map (𝟙 (𝟙_ D.carrier) ×ₘ f) := by
  let m₁ : D.identityBimodule.carrier := 𝟙_ D.carrier
  let c₁ : (h.unit G α hG).carrier := 𝟙_ C.carrier
  let e₁ := (n.toFunctor.obj m₁).obj c₁
  let U := Functor.uncurry.obj n.toFunctor
  let R := n.rightIso m₁ c₁ (𝟙_ D.carrier, γP.proj.obj (𝟙_ C.carrier, x))
  let R' := n.rightIso m₁ c₁ (𝟙_ D.carrier, γP.proj.obj (h.image x, 𝟙_ D.carrier))
  let s : c₁ ⊙ᵣ γP.proj.obj (h.image x, 𝟙_ D.carrier) ≅ _ :=
    ((h.unitTranslate G α).app (h.image x, 𝟙_ D.carrier)).app (𝟙_ C.carrier)
  have hR : e₁ ⊴ᵣ γS'.proj.map (𝟙 (𝟙_ D.carrier) ×ₘ f) ≫ R'.hom =
      R.hom ≫ (n.toFunctor.obj _).map (c₁ ⊴ᵣ f) := by
    have := n.rightIso_naturality (𝟙 m₁) (𝟙 c₁) (f := (𝟙 (𝟙_ D.carrier) ×ₘ f))
    simp at this
    exact this
  change (e₁ ⊴ᵣ 𝟙 _ ≫ R.hom ≫
      U.map (𝟙 _ ×ₘ ((h.unitTranslate G α).hom.app (𝟙_ C.carrier, x)).app (𝟙_ C.carrier))) ≫
    U.map (𝟙 _ ×ₘ (h.unitAgree x).hom) ≫
      ((U.map (𝟙 _ ×ₘ s.inv) ≫ R'.inv) ≫ e₁ ⊴ᵣ 𝟙 _) =
        e₁ ⊴ᵣ γS'.proj.map (𝟙 (𝟙_ D.carrier) ×ₘ f)
  exact agree_algebra n.toFunctor (MonoidalRightAction.actionHomRight_id _ _)
    (MonoidalRightAction.actionHomRight_id _ _) hR hf.symm

/-- On the first central image, the agreement on the pair of units is that of the values. -/
theorem source_leftImage_agree
    (hmid : ∀ b, G.map (γP.middle.hom.app b) ≫
        α.hom.app (𝟙_ C.carrier, (D.central.left.obj b).1) =
      α.hom.app ((C.central.right.obj b).1, 𝟙_ D.carrier) ≫ h.middle.hom.app b)
    (b : B.carrier) :
    ((h.sourceElement G α hG n ι).agree (D.leftFunctor.obj b)).hom =
      _ ⊴ᵣ (h.leftImageMid γP γS' b).hom := by
  let g : ((C.central.right.obj b).1, 𝟙_ D.carrier) ⟶
      (h.image (D.leftFunctor.obj b), 𝟙_ D.carrier) :=
    ((unmopFunctor C.carrier).mapIso (h.leftIso.app b).symm).hom ×ₘ 𝟙 (𝟙_ D.carrier)
  refine h.source_agree G α hG n ι (D.leftFunctor.obj b) (γP.middle.inv.app b ≫ γP.proj.map g) ?_
  refine (cancel_epi (((rightEndofunctor G).map (γP.middle.hom.app b)).app (𝟙_ C.carrier))).1 ?_
  have hσ : ∀ v, ((h.unitTranslate G α).hom.app v).app (𝟙_ C.carrier) =
      (α.hom.app v).hom.app (𝟙_ C.carrier) := fun v ↦ by
    simp [unitTranslate]
  have e : ((rightEndofunctor G).map (γP.middle.hom.app b)).app (𝟙_ C.carrier) ≫
      ((h.unitTranslate G α).hom.app (𝟙_ C.carrier, D.leftFunctor.obj b)).app (𝟙_ C.carrier) =
      ((h.unitTranslate G α).hom.app ((C.central.right.obj b).1, 𝟙_ D.carrier)).app
          (𝟙_ C.carrier) ≫ (h.middle.hom.app b).hom.app (𝟙_ C.carrier) := by
    erw [hσ, hσ]
    exact NatTrans.congr_app (congrArg InducedCategory.Hom.hom (hmid b)) (𝟙_ C.carrier)
  have m := h.middle_unitAgree b
  have nat := NatTrans.congr_app ((h.unitTranslate G α).hom.naturality g) (𝟙_ C.carrier)
  exact mid_algebra (rightEndofunctor G) γP.middle b (γP.proj.map g) e m nat

/-- The inverse agreement on the pair of units between morphisms of values. -/
theorem source_agree_inv (x : D.carrier) {w w' : P.carrier}
    (g : w ⟶ γP.proj.obj (h.image x, 𝟙_ D.carrier))
    (g' : γP.proj.obj (𝟙_ C.carrier, x) ⟶ w')
    {X : ((rightEndofunctor G).obj w).obj (𝟙_ C.carrier) ⟶
      ((rightEndofunctor G).obj w').obj (𝟙_ C.carrier)}
    (hX : ((rightEndofunctor G).map g).app (𝟙_ C.carrier) ≫
      ((h.unitTranslate G α).hom.app (h.image x, 𝟙_ D.carrier)).app (𝟙_ C.carrier) ≫
        (h.unitAgree x).inv ≫
          ((h.unitTranslate G α).inv.app (𝟙_ C.carrier, x)).app (𝟙_ C.carrier) ≫
            ((rightEndofunctor G).map g').app (𝟙_ C.carrier) = X) :
    _ ⊴ᵣ γS'.proj.map (𝟙 (𝟙_ D.carrier) ×ₘ g) ≫ ((h.sourceElement G α hG n ι).agree x).inv ≫
        _ ⊴ᵣ γS'.proj.map (𝟙 (𝟙_ D.carrier) ×ₘ g') ≫
          (n.rightIso (𝟙_ D.carrier) (𝟙_ C.carrier) (𝟙_ D.carrier, w')).hom ≫
            (n.toFunctor.map (MonoidalRightAction.actionUnitIso (C := D.carrier)
              (D := D.identityBimodule.carrier) (𝟙_ D.carrier)).hom).app _ =
      (n.rightIso (𝟙_ D.carrier) (𝟙_ C.carrier) (𝟙_ D.carrier, w)).hom ≫
        (n.toFunctor.map (MonoidalRightAction.actionUnitIso (C := D.carrier)
          (D := D.identityBimodule.carrier) (𝟙_ D.carrier)).hom).app _ ≫
          (n.toFunctor.obj _).map X := by
  let m₁ : D.identityBimodule.carrier := 𝟙_ D.carrier
  let c₁ : (h.unit G α hG).carrier := 𝟙_ C.carrier
  let e₁ := (n.toFunctor.obj m₁).obj c₁
  let U := Functor.uncurry.obj n.toFunctor
  let R := n.rightIso m₁ c₁ (𝟙_ D.carrier, γP.proj.obj (𝟙_ C.carrier, x))
  let R' := n.rightIso m₁ c₁ (𝟙_ D.carrier, γP.proj.obj (h.image x, 𝟙_ D.carrier))
  change e₁ ⊴ᵣ _ ≫ (((e₁ ⊴ᵣ 𝟙 _ ≫ R'.hom ≫
      U.map (𝟙 _ ×ₘ ((h.unitTranslate G α).hom.app (h.image x, 𝟙_ D.carrier)).app _)) ≫
      U.map (𝟙 _ ×ₘ (h.unitAgree x).inv)) ≫
    ((U.map (𝟙 _ ×ₘ ((h.unitTranslate G α).inv.app (𝟙_ C.carrier, x)).app _) ≫ R.inv) ≫
      e₁ ⊴ᵣ 𝟙 _)) ≫ _ = _
  exact agreeInv_algebra n.toFunctor _ (MonoidalRightAction.actionHomRight_id _ _)
    (MonoidalRightAction.actionHomRight_id _ _)
    (h.rightIso_map G α hG n g) (h.rightIso_map G α hG n g') hX

/-- On the second central image, moving past the pair of units and agreeing is the centred
structure. -/
theorem source_rightImage
    (hι' : ∀ a : A.carrier,
      r.middle.hom.app a = ι.hom.app (D.central.right.obj a).1 ≫ r.rightIso.hom.app a)
    (a : A.carrier) :
    ((h.sourceElement G α hG n ι).move (D.rightFunctor.obj a)).hom ≫
        _ ⊴ᵣ (h.rightImageMid γP γS' a).hom ≫
          ((h.sourceElement G α hG n ι).agree (D.rightFunctor.obj a)).inv ≫
            _ ⊴ᵣ (h.rightImageSnd γP γS' a).inv =
      (DU.centeredRight.iso a
        ((n.toFunctor.obj (𝟙_ D.carrier)).obj (𝟙_ C.carrier))).hom := by
  let m₁ : D.identityBimodule.carrier := 𝟙_ D.carrier
  let c₁ : (h.unit G α hG).carrier := 𝟙_ C.carrier
  let e₁ := (n.toFunctor.obj m₁).obj c₁
  let x := D.rightFunctor.obj a
  let g : (P.central.left.obj a).1 ⟶ γP.proj.obj (h.image x, 𝟙_ D.carrier) :=
    γP.leftIso.hom.app a ≫ γP.proj.map
      (((unmopFunctor C.carrier).mapIso (h.rightIso.app a).symm).hom ×ₘ 𝟙 (𝟙_ D.carrier))
  let uL := (h.unit G α hG).centeredLeft.iso a c₁
  let uR := (h.unit G α hG).centeredRight.iso a c₁
  have hX : ((rightEndofunctor G).map g).app (𝟙_ C.carrier) ≫
      ((h.unitTranslate G α).hom.app (h.image x, 𝟙_ D.carrier)).app (𝟙_ C.carrier) ≫
        (h.unitAgree x).inv ≫
          ((h.unitTranslate G α).inv.app (𝟙_ C.carrier, x)).app (𝟙_ C.carrier) ≫
            ((rightEndofunctor G).map (γP.rightIso.inv.app a)).app (𝟙_ C.carrier) =
        uL.inv ≫ uR.hom :=
    centered_cancel (g₃ := ((rightEndofunctor G).mapIso (γP.rightIso.app a)).app (𝟙_ C.carrier))
      (s := ((h.unitTranslate G α).app (𝟙_ C.carrier, x)).app (𝟙_ C.carrier))
      (t := h.unitAgree x) (uL := uL) (h.centered_unitAgree G α hG a)
  have hr : r.rightIso.hom.app a = ι.inv.app x ≫ r.middle.hom.app a :=
    ((congrArg (ι.inv.app x ≫ ·) (hι' a)).trans (ι.inv_hom_id_app_assoc x _)).symm
  have hβ : (D.identityBimodule.centeredRight.iso a m₁).hom = (ρ_ x).hom ≫ (λ_ x).inv :=
    DrinfeldCenter.halfBraiding_unit (D.central.right.obj a).2
  let F := (MonoidalRightAction.actionLeft S.carrier e₁).mapIso (γS'.rightIso.app a) ≪≫
    n.rightIso m₁ c₁ (𝟙_ D.carrier, (P.central.right.obj a).1) ≪≫
    (n.toFunctor.mapIso (MonoidalRightAction.actionUnitIso (C := D.carrier) m₁)).app _
  refine (cancel_mono F.hom).1 (Eq.trans ?_ (n.centeredRight a m₁ c₁).symm)
  change (((h.sourceElement G α hG n ι).move x).hom ≫
      e₁ ⊴ᵣ (γS'.proj.map (𝟙 x ×ₘ η γP.proj) ≫ γS'.middle.hom.app a ≫
        γS'.proj.map (𝟙 (𝟙_ D.carrier) ×ₘ g)) ≫
        ((h.sourceElement G α hG n ι).agree x).inv ≫
          e₁ ⊴ᵣ (γS'.proj.map (𝟙 (𝟙_ D.carrier) ×ₘ γP.rightIso.inv.app a) ≫
            γS'.rightIso.inv.app a)) ≫
    (e₁ ⊴ᵣ γS'.rightIso.hom.app a ≫
      (n.rightIso m₁ c₁ (𝟙_ D.carrier, (P.central.right.obj a).1)).hom ≫ _) = _
  exact rightImage_algebra n.toFunctor (γS'.rightIso.app a) _ _ hr
    (congrArg (fun t ↦ (n.toFunctor.map t).app _) hβ)
    (h.source_move_unit G α hG n ι x) (n.leftIso_middle a m₁ c₁)
    (n.rightIso_middle a m₁ c₁)
    (h.source_agree_inv G α hG n ι x g (γP.rightIso.inv.app a) hX)

end Canon.CentralAlgebra.MopPairing
