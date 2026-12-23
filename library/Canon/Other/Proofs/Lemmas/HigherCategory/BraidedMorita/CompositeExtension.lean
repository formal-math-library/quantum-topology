import Canon.Other.Proofs.HigherCategory.BraidedMorita.AlgebraComposition
import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.Bifunctor
import Canon.Other.Proofs.Lemmas.Category.CocontinuousLinear.Endofunctors
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.Monoidal
import Canon.Other.Proofs.Lemmas.Category.MonoidalDescent.Middle
import Mathlib.CategoryTheory.Monoidal.Opposite

/-!
# Functors out of a composite of central algebras

Out of the balanced product underlying a composite of central algebras, cocontinuous linear
functors are given on pairs by families respecting the middle isomorphisms tensored with pairs.
The same holds for functors to endofunctors that are cocontinuous in each variable.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.6.
-/

open CategoryTheory Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe w v u v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

section

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {T : Type u₃} [Category.{v₃} T] [MonoidalCategory T]
  {B : Type u₄} [Category.{v₄} B] [MonoidalCategory B]
  {P : C × D ⥤ T} [P.Monoidal] {F : B ⥤ C} {G : B ⥤ D}
  (θ : F ⋙ inclLeft C D ⋙ P ≅ G ⋙ inclRight C D ⋙ P)

variable (κ : ∀ b (y : C × D), (F.obj b, 𝟙_ D) ⊗ y ⟶ y ⊗ (F.obj b, 𝟙_ D))
  (κ' : ∀ b (y : C × D), y ⊗ (𝟙_ C, G.obj b) ⟶ (𝟙_ C, G.obj b) ⊗ y)

/-- The source of the balancing, moved to a pair tensored with the middle object. -/
def middleSplit (c : C) (b : B) (d : D) : (c ⊗ F.obj b, d) ⟶ (c, d) ⊗ (F.obj b, 𝟙_ D) :=
  ((c ◁ (ρ_ (F.obj b)).inv) ×ₘ ((λ_ d).inv ≫ (λ_ _).inv)) ≫ (c, 𝟙_ D) ◁ κ b (𝟙_ C, d) ≫
    (α_ (c, 𝟙_ D) (𝟙_ C, d) _).inv ≫ ((ρ_ c).hom ×ₘ (λ_ d).hom) ▷ _

/-- A pair tensored with the middle object, moved to the target of the balancing. -/
def middleJoin (c : C) (b : B) (d : D) : (c, d) ⊗ (𝟙_ C, G.obj b) ⟶ (c, G.obj b ⊗ d) :=
  ((ρ_ c).inv ×ₘ (λ_ d).inv) ▷ _ ≫ (α_ (c, 𝟙_ D) (𝟙_ C, d) _).hom ≫
    (c, 𝟙_ D) ◁ κ' b (𝟙_ C, d) ≫ ((c ◁ (λ_ (𝟙_ C)).hom ≫ (ρ_ c).hom) ×ₘ (λ_ _).hom)

omit [MonoidalCategory B] in
/-- The move of the source is invertible. -/
theorem isIso_middleSplit [∀ b y, IsIso (κ b y)] (c : C) (b : B) (d : D) :
    IsIso (middleSplit κ c b d) := by
  have h₁ : IsIso ((c ◁ (ρ_ (F.obj b)).inv) ×ₘ ((λ_ d).inv ≫ (λ_ _).inv) :
      (c ⊗ F.obj b, d) ⟶ (c, 𝟙_ D) ⊗ (F.obj b, 𝟙_ D) ⊗ (𝟙_ C, d)) :=
    (isIso_prod_iff C D).2 ⟨inferInstance, inferInstance⟩
  have h₂ : IsIso ((ρ_ c).hom ×ₘ (λ_ d).hom : (c, 𝟙_ D) ⊗ (𝟙_ C, d) ⟶ (c, d)) :=
    (isIso_prod_iff C D).2 ⟨inferInstance, inferInstance⟩
  unfold middleSplit
  infer_instance

omit [MonoidalCategory B] in
/-- The move to the target is invertible. -/
theorem isIso_middleJoin [∀ b y, IsIso (κ' b y)] (c : C) (b : B) (d : D) :
    IsIso (middleJoin κ' c b d) := by
  have h₁ : IsIso ((c ◁ (λ_ (𝟙_ C)).hom ≫ (ρ_ c).hom) ×ₘ (λ_ _).hom :
      (c, 𝟙_ D) ⊗ (𝟙_ C, G.obj b) ⊗ (𝟙_ C, d) ⟶ (c, G.obj b ⊗ d)) :=
    (isIso_prod_iff C D).2 ⟨inferInstance, inferInstance⟩
  have h₂ : IsIso ((ρ_ c).inv ×ₘ (λ_ d).inv : (c, d) ⟶ (c, 𝟙_ D) ⊗ (𝟙_ C, d)) :=
    (isIso_prod_iff C D).2 ⟨inferInstance, inferInstance⟩
  unfold middleJoin
  infer_instance

omit [MonoidalCategory B] in
/-- When the middle isomorphism crosses pairs, the balancing is the middle isomorphism tensored
with a pair, up to images of morphisms of pairs. -/
theorem middleBalance_eq
    (hb : ∀ b y, δ P (F.obj b, 𝟙_ D) y ≫ θ.hom.app b ▷ P.obj y ≫ μ P (𝟙_ C, G.obj b) y =
      P.map (κ b y) ≫ whiskeredMiddle (l := fun b ↦ (F.obj b, 𝟙_ D))
        (r := fun b ↦ (𝟙_ C, G.obj b)) P (fun b ↦ θ.hom.app b) y b ≫ P.map (κ' b y))
    (c : C) (b : B) (d : D) :
    (middleBalance θ c b d).hom = P.map (middleSplit κ c b d) ≫
      whiskeredMiddle (l := fun b ↦ (F.obj b, 𝟙_ D)) (r := fun b ↦ (𝟙_ C, G.obj b)) P
        (fun b ↦ θ.hom.app b) (c, d) b ≫ P.map (middleJoin κ' c b d) := by
  let m := fun z ↦ whiskeredMiddle (l := fun b ↦ (F.obj b, 𝟙_ D))
    (r := fun b ↦ (𝟙_ C, G.obj b)) P (fun b ↦ θ.hom.app b) z b
  have m_nat : ∀ {z z' : C × D} (h : z ⟶ z'),
      P.map (h ▷ (F.obj b, 𝟙_ D)) ≫ m z' = m z ≫ P.map (h ▷ (𝟙_ C, G.obj b)) :=
    fun h ↦ whiskeredMiddle_naturality P (fun b ↦ θ.hom.app b) h b
  let u : C × D := (c, 𝟙_ D)
  let y : C × D := (𝟙_ C, d)
  let f₀ : (c ⊗ F.obj b, d) ⟶ u ⊗ ((F.obj b, 𝟙_ D) ⊗ y) :=
    (c ◁ (ρ_ (F.obj b)).inv) ×ₘ ((λ_ d).inv ≫ (λ_ _).inv)
  let g₀ : u ⊗ ((𝟙_ C, G.obj b) ⊗ y) ⟶ (c, G.obj b ⊗ d) :=
    (c ◁ (λ_ (𝟙_ C)).hom ≫ (ρ_ c).hom) ×ₘ (λ_ _).hom
  have h₀ : (middleBalance θ c b d).hom = P.map f₀ ≫ δ P u ((F.obj b, 𝟙_ D) ⊗ y) ≫
      P.obj u ◁ (δ P (F.obj b, 𝟙_ D) y ≫ θ.hom.app b ▷ P.obj y ≫ μ P (𝟙_ C, G.obj b) y) ≫
        μ P u ((𝟙_ C, G.obj b) ⊗ y) ≫ P.map g₀ := by
    let l : C × D := (F.obj b, 𝟙_ D)
    let r : C × D := (𝟙_ C, G.obj b)
    let t : P.obj l ⟶ P.obj r := θ.hom.app b
    let a₁ : (c ⊗ F.obj b, d) ⟶ (c ⊗ F.obj b, 𝟙_ D) ⊗ y := (ρ_ _).inv ×ₘ (λ_ d).inv
    let a₂ : (c ⊗ F.obj b, 𝟙_ D) ⟶ u ⊗ l := 𝟙 _ ×ₘ (λ_ (𝟙_ D)).inv
    let a₃ : r ⊗ y ⟶ (𝟙_ C, G.obj b ⊗ d) := (λ_ (𝟙_ C)).hom ×ₘ 𝟙 _
    let a₄ : u ⊗ (𝟙_ C, G.obj b ⊗ d) ⟶ (c, G.obj b ⊗ d) := (ρ_ c).hom ×ₘ (λ_ _).hom
    have e : (middleBalance θ c b d).hom = P.map a₁ ≫ δ P _ y ≫
        (P.map a₂ ≫ δ P u l) ▷ P.obj y ≫ (α_ (P.obj u) (P.obj l) (P.obj y)).hom ≫
          P.obj u ◁ (t ▷ P.obj y ≫ μ P r y ≫ P.map a₃) ≫ μ P u _ ≫ P.map a₄ := by
      have eL : δ (inclLeft C D ⋙ P) c (F.obj b) = P.map a₂ ≫ δ P u l := by
        refine (Functor.OplaxMonoidal.comp_δ (inclLeft C D) P c (F.obj b)).trans ?_
        refine congrArg (· ≫ _) (congrArg P.map ?_)
        apply Prod.ext <;> simp [a₂]
        rfl
      have eR : (Functor.Monoidal.μIso (inclRight C D ⋙ P) (G.obj b) d).hom =
          μ P r y ≫ P.map a₃ := by
        refine (Functor.LaxMonoidal.comp_μ (inclRight C D) P (G.obj b) d).trans ?_
        refine congrArg (_ ≫ ·) (congrArg P.map ?_)
        apply Prod.ext <;> simp [a₃] <;> rfl
      have hs : (splitPair P (c ⊗ F.obj b) d).hom = P.map a₁ ≫ δ P _ y := rfl
      have hs' : (splitPair P c (G.obj b ⊗ d)).inv = μ P u _ ≫ P.map a₄ := rfl
      simp only [middleBalance, middleCore, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
        Iso.symm_hom, Functor.Monoidal.μIso_inv, eL, eR, hs, hs']
      refine (Category.assoc _ _ _).trans (congrArg (P.map a₁ ≫ ·) (congrArg (δ P _ y ≫ ·) ?_))
      refine (Category.assoc _ _ _).trans (congrArg _ ?_)
      exact Category.assoc _ _ _
    have e₁ : a₁ ≫ a₂ ▷ y ≫ (α_ u l y).hom = f₀ := by
      apply Prod.ext <;> simp [a₁, a₂, f₀, u, y, l]
    have e₄ : u ◁ a₃ ≫ a₄ = g₀ := by
      apply Prod.ext <;> simp [a₃, a₄, g₀, u, y, r]
    have e₂ : δ P (u ⊗ l) y ≫ δ P u l ▷ P.obj y ≫ (α_ _ _ _).hom =
        P.map (α_ u l y).hom ≫ δ P u (l ⊗ y) ≫ P.obj u ◁ δ P l y :=
      Functor.OplaxMonoidal.associativity P u l y
    change _ = P.map f₀ ≫ δ P u (l ⊗ y) ≫
      P.obj u ◁ (δ P l y ≫ t ▷ P.obj y ≫ μ P r y) ≫ μ P u (r ⊗ y) ≫ P.map g₀
    rw [e, ← e₁, ← e₄]
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc, P.map_comp]
    rw [δ_natural_left_assoc, μ_natural_right_assoc, reassoc_of% e₂]
  have h₁ := whiskerLeft_whiskeredMiddle (l := fun b ↦ (F.obj b, 𝟙_ D))
    (r := fun b ↦ (𝟙_ C, G.obj b)) P (fun b ↦ θ.hom.app b) u y b
  let e : u ⊗ y ⟶ (c, d) := (ρ_ c).hom ×ₘ (λ_ d).hom
  let e' : (c, d) ⟶ u ⊗ y := (ρ_ c).inv ×ₘ (λ_ d).inv
  have hee : e ≫ e' = 𝟙 (u ⊗ y) := Prod.ext (ρ_ c).hom_inv_id (λ_ d).hom_inv_id
  have h₂ : m (u ⊗ y) = P.map (e ▷ _) ≫ m (c, d) ≫ P.map (e' ▷ _) := by
    rw [reassoc_of% (m_nat e), ← P.map_comp, ← comp_whiskerRight, hee]
    simp
  change _ = P.map (f₀ ≫ u ◁ κ b y ≫ (α_ u y _).inv ≫ e ▷ _) ≫ m (c, d) ≫
    P.map (e' ▷ _ ≫ (α_ u y _).hom ≫ u ◁ κ' b y ≫ g₀)
  rw [h₀, hb]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, P.map_comp]
  rw [δ_natural_right_assoc, μ_natural_right_assoc, reassoc_of% h₁]
  change _ ≫ _ ≫ _ ≫ m (u ⊗ y) ≫ _ = _
  rw [h₂]
  simp only [Category.assoc]

end

/-- Extension along `box` into a monoidal category gives extension into its monoidal opposite. -/
theorem ExtendsAlong.mop {X : Type u₁} [Category.{v₁} X] {P : Type u₂} [Category.{v₂} P]
    [MonoidalCategory P] {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E] {box : X ⥤ P}
    {W : ∀ ⦃x y : X⦄, (box.obj x ⟶ box.obj y) → Prop} {S : ObjectProperty (P ⥤ E)}
    (hS : ExtendsAlong box W S) :
    ExtendsAlong box W
      (fun G : P ⥤ Eᴹᵒᵖ ↦ S (G ⋙ unmopFunctor E)) where
  exists_natIso {G G'} hG hG' θ hθ := by
    obtain ⟨η, hη⟩ := hS.exists_natIso hG hG'
      (Functor.isoWhiskerRight θ (unmopFunctor E))
      fun _ _ f hf ↦ congrArg (unmopFunctor E).map (hθ f hf)
    exact ⟨NatIso.ofComponents (fun p ↦ (η.app p).mop)
      fun u ↦ MonoidalOpposite.hom_ext (η.hom.naturality u),
      fun x ↦ MonoidalOpposite.hom_ext (hη x)⟩
  app_eq hG hG' f g hf hg hfg p :=
    MonoidalOpposite.hom_ext (hS.app_eq hG hG' (fun p ↦ (f p).unmop) (fun p ↦ (g p).unmop)
      (fun u ↦ congrArg (unmopFunctor E).map (hf u))
      (fun u ↦ congrArg (unmopFunctor E).map (hg u))
      (fun x ↦ congrArg (unmopFunctor E).map (hfg x)) p)
  comp_tensorLeft e _ hG := hS.comp_tensorRight e.unmop hG
  comp_tensorRight e _ hG := hS.comp_tensorLeft e.unmop hG
  tensorLeft_comp p _ hG := hS.tensorLeft_comp p hG
  tensorRight_comp p _ hG := hS.tensorRight_comp p hG

variable {k : Type w} [CommRing k] {A B E : BraidedTensorCat.{w, v, u} k}
  {C : CentralAlgebra A B} {D : CentralAlgebra B E}

namespace CentralAlgebraComposition

/-- The crossing of the image of the middle category in `C` past a pair. -/
noncomputable def crossLeft (b : B.carrier) (y : C.carrier × D.carrier) :
    ((C.central.right.obj b).1, 𝟙_ D.carrier) ⊗ y ⟶
      y ⊗ ((C.central.right.obj b).1, 𝟙_ D.carrier) :=
  ((C.central.right.obj b).2.β y.1).hom ×ₘ ((𝟙_ (DrinfeldCenter D.carrier)).2.β y.2).hom

/-- The crossing back of the image of the middle category in `D` past a pair. -/
noncomputable def crossRight (b : B.carrier) (y : C.carrier × D.carrier) :
    y ⊗ (𝟙_ C.carrier, (D.central.left.obj b).1) ⟶
      (𝟙_ C.carrier, (D.central.left.obj b).1) ⊗ y :=
  ((𝟙_ (DrinfeldCenter C.carrier)).2.β y.1).inv ×ₘ ((D.central.left.obj b).2.β y.2).inv

end CentralAlgebraComposition

namespace CompositeMiddle

variable {T : TensorCat.{w, v, u} k} {proj : C.carrier × D.carrier ⥤ T.carrier} [proj.Monoidal]
  (middle : C.rightFunctor ⋙ inclLeft C.carrier D.carrier ⋙ proj ≅
    D.leftFunctor ⋙ inclRight C.carrier D.carrier ⋙ proj)

/-- An isomorphism between the two images of the middle category tensored with pairs, between
values of a monoidal functor on pairs. -/
def middleFamily : ∀ ⦃x y : C.carrier × D.carrier⦄, (proj.obj x ⟶ proj.obj y) → Prop :=
  IsWhiskeredMiddle (l := fun b ↦ ((C.central.right.obj b).1, 𝟙_ D.carrier))
    (r := fun b ↦ (𝟙_ C.carrier, (D.central.left.obj b).1)) proj fun b ↦ middle.hom.app b

variable (hc : ∀ (b : B.carrier) (p : C.carrier × D.carrier),
  pairCrossing proj (C.central.right.obj b) (𝟙_ _) p ≫ proj.obj p ◁ middle.hom.app b =
    middle.hom.app b ▷ proj.obj p ≫ pairCrossing proj (𝟙_ _) (D.central.left.obj b) p)

include hc

/-- An identification of the two images of the middle category respecting the half-braidings
crosses pairs by them. -/
theorem middle_whiskerRight (b : B.carrier) (y : C.carrier × D.carrier) :
    δ proj ((C.central.right.obj b).1, 𝟙_ D.carrier) y ≫
        middle.hom.app b ▷ proj.obj y ≫
          μ proj (𝟙_ C.carrier, (D.central.left.obj b).1) y =
      proj.map (CentralAlgebraComposition.crossLeft b y) ≫
        whiskeredMiddle (l := fun b ↦ ((C.central.right.obj b).1, 𝟙_ D.carrier))
          (r := fun b ↦ (𝟙_ C.carrier, (D.central.left.obj b).1)) proj
          (fun b ↦ middle.hom.app b) y b ≫ proj.map (CentralAlgebraComposition.crossRight b y) := by
  let a : (proj.obj ((C.central.right.obj b).1, 𝟙_ D.carrier)) ⟶
      proj.obj (𝟙_ C.carrier, (D.central.left.obj b).1) := middle.hom.app b
  let z : (𝟙_ C.carrier, (D.central.left.obj b).1) ⊗ y ⟶
      y ⊗ (𝟙_ C.carrier, (D.central.left.obj b).1) :=
    ((𝟙_ (DrinfeldCenter C.carrier)).2.β y.1).hom ×ₘ ((D.central.left.obj b).2.β y.2).hom
  have hz : z ≫ CentralAlgebraComposition.crossRight b y = 𝟙 _ :=
    Prod.ext ((𝟙_ (DrinfeldCenter C.carrier)).2.β y.1).hom_inv_id
      ((D.central.left.obj b).2.β y.2).hom_inv_id
  have h : (μ proj _ y ≫ proj.map (CentralAlgebraComposition.crossLeft b y) ≫ δ proj y _) ≫
      proj.obj y ◁ a =
      a ▷ proj.obj y ≫ μ proj _ y ≫ proj.map z ≫ δ proj y _ :=
    hc b y
  change δ proj _ y ≫ a ▷ proj.obj y ≫ μ proj _ y =
    proj.map (CentralAlgebraComposition.crossLeft b y) ≫
        (δ proj y _ ≫ proj.obj y ◁ a ≫ μ proj y _) ≫
      proj.map (CentralAlgebraComposition.crossRight b y)
  simp only [Category.assoc] at h ⊢
  rw [← cancel_epi (μ proj _ y), Functor.Monoidal.μ_δ_assoc, reassoc_of% h,
    Functor.Monoidal.δ_μ_assoc, ← proj.map_comp, hz]
  simp

/-- A natural family on pairs which respects the middle isomorphisms tensored with pairs respects
the balancing. -/
theorem map_balance {L : Type*} [Category L] {G G' : T.carrier ⥤ L}
    (θ : proj ⋙ G ⟶ proj ⋙ G')
    (hθ : ∀ ⦃x y⦄ (f : proj.obj x ⟶ proj.obj y), middleFamily middle f →
      G.map f ≫ θ.app y = θ.app x ≫ G'.map f) (c : C.carrier) (b : B.carrier) (d : D.carrier) :
    G.map (middleBalance middle c b d).hom ≫ θ.app _ =
      θ.app _ ≫ G'.map (middleBalance middle c b d).hom := by
  have h := middleBalance_eq middle CentralAlgebraComposition.crossLeft
      CentralAlgebraComposition.crossRight
    (fun b y ↦ middle_whiskerRight middle hc b y) c b d
  have hn : ∀ {x y} (u : x ⟶ y), G.map (proj.map u) ≫ θ.app y =
      θ.app x ≫ G'.map (proj.map u) := fun u ↦ θ.naturality u
  have key : ∀ {x x' y y'} (f : x ⟶ x') (g : y ⟶ y') (w : proj.obj x' ⟶ proj.obj y),
      middleFamily middle w → G.map (proj.map f ≫ w ≫ proj.map g) ≫ θ.app y' =
        θ.app x ≫ G'.map (proj.map f ≫ w ≫ proj.map g) := fun {x x' y y'} f g w hw ↦ by
    simp only [G.map_comp, G'.map_comp, Category.assoc]
    rw [hn g, reassoc_of% (hθ _ hw), reassoc_of% (hn f)]
  rw [h]
  exact key _ _ _ (.mk _ b)

/-- Out of a balanced product with respect to such an identification, cocontinuous linear functors
into a tensor category are given on pairs. -/
theorem extendsAlong [NatTrans.IsMonoidal middle.hom]
    (hb : IsCocontinuousBilinear k (Functor.curry.obj proj))
    (hU : letI := restrictRightAction C.rightFunctor C.carrier
      letI := restrictLeftAction D.leftFunctor D.carrier
      (middleBalancedFunctor middle
        (fun c ↦ (hb.cocontinuousLinear_left c).isRightExactLinear)
        (fun d ↦ (hb.cocontinuousLinear_right d).isRightExactLinear)
        ).IsBalancedDeligneKellyProduct)
    (L : TensorCat.{w, v, u} k) :
    ExtendsAlong proj (middleFamily middle)
      (fun G : T.carrier ⥤ L.carrier ↦ IsCocontinuousLinear k G) where
  exists_natIso hG hG' θ hθ := by
    have := L.isLocallyPresentable
    let := restrictRightAction C.rightFunctor C.carrier
    let := restrictLeftAction D.leftFunctor D.carrier
    obtain ⟨η, hη⟩ := hU.exists_natIso hG hG' (fun c d ↦ θ.hom.app (c, d))
      (fun f d ↦ θ.hom.naturality (f ×ₘ 𝟙 d)) (fun c _ _ g ↦ θ.hom.naturality (𝟙 c ×ₘ g))
      (fun c b d ↦ map_balance middle hc θ.hom hθ c b d) (fun c d ↦ (θ.app (c, d)).isIso_hom)
    exact ⟨η, fun x ↦ hη x.1 x.2⟩
  app_eq hG hG' f g hf hg hfg p :=
    have := L.isLocallyPresentable
    let := restrictRightAction C.rightFunctor C.carrier
    let := restrictLeftAction D.leftFunctor D.carrier
    hU.hom_ext hG hG' f g hf hg (fun c d ↦ hfg (c, d)) p
  comp_tensorLeft e _ hG := hG.comp (L.isCocontinuousLinear_tensorLeft e)
  comp_tensorRight e _ hG := hG.comp (L.isCocontinuousLinear_tensorRight e)
  tensorLeft_comp p _ hG := (T.isCocontinuousLinear_tensorLeft p).comp hG
  tensorRight_comp p _ hG := (T.isCocontinuousLinear_tensorRight p).comp hG

end CompositeMiddle

namespace CentralAlgebraComposition

variable {T : CentralAlgebra A E} (γ : CentralAlgebraComposition C D T)

/-- The middle isomorphisms tensored with pairs, between values of the projection. -/
def middleFamily : ∀ ⦃x y : C.carrier × D.carrier⦄, (γ.proj.obj x ⟶ γ.proj.obj y) → Prop :=
  CompositeMiddle.middleFamily (T := T.toTensorCat) γ.middle

/-- The middle isomorphisms cross pairs by the half-braidings. -/
theorem middle_whiskerRight (b : B.carrier) (y : C.carrier × D.carrier) :
    δ γ.proj ((C.central.right.obj b).1, 𝟙_ D.carrier) y ≫
        γ.middle.hom.app b ▷ γ.proj.obj y ≫
          μ γ.proj (𝟙_ C.carrier, (D.central.left.obj b).1) y =
      γ.proj.map (crossLeft b y) ≫
        whiskeredMiddle (l := fun b ↦ ((C.central.right.obj b).1, 𝟙_ D.carrier))
          (r := fun b ↦ (𝟙_ C.carrier, (D.central.left.obj b).1)) γ.proj
          (fun b ↦ γ.middle.hom.app b) y b ≫ γ.proj.map (crossRight b y) := by
  exact CompositeMiddle.middle_whiskerRight (T := T.toTensorCat) γ.middle γ.middle_crossing b y

/-- A natural family on pairs which respects the middle isomorphisms tensored with pairs respects
the balancing. -/
theorem map_balance {L : Type*} [Category L] {G G' : T.carrier ⥤ L}
    (θ : γ.proj ⋙ G ⟶ γ.proj ⋙ G')
    (hθ : ∀ ⦃x y⦄ (f : γ.proj.obj x ⟶ γ.proj.obj y), γ.middleFamily f →
      G.map f ≫ θ.app y = θ.app x ≫ G'.map f) (c : C.carrier) (b : B.carrier) (d : D.carrier) :
    G.map (middleBalance γ.middle c b d).hom ≫ θ.app _ =
      θ.app _ ≫ G'.map (middleBalance γ.middle c b d).hom := by
  exact CompositeMiddle.map_balance (T := T.toTensorCat) γ.middle γ.middle_crossing θ hθ c b d

/-- Out of a composite, cocontinuous linear functors into a tensor category are given on pairs. -/
theorem extendsAlong (L : TensorCat.{w, v, u} k) :
    ExtendsAlong γ.proj γ.middleFamily
      (fun G : T.carrier ⥤ L.carrier ↦ IsCocontinuousLinear k G) :=
  haveI := γ.middle_isMonoidal
  CompositeMiddle.extendsAlong (T := T.toTensorCat) γ.middle γ.middle_crossing
    γ.cocontinuousBilinear γ.universal L

attribute [local instance] endofunctorMonoidalCategory

/-- Out of a composite, functors into cocontinuous linear endofunctors that are cocontinuous and
linear at every object are given on pairs. -/
theorem extendsAlong_endofunctors (M : PresentableLinearCategory.{w, v, u} k) :
    ExtendsAlong γ.proj γ.middleFamily
      (fun G : T.carrier ⥤ CocontinuousLinearFunctor k M.carrier M.carrier ↦
        ∀ m, IsCocontinuousLinear k ((G ⋙ ObjectProperty.ι _).flip.obj m)) where
  exists_natIso {G G'} hG hG' θ hθ := by
    have := M.isLocallyPresentable
    let := restrictRightAction C.rightFunctor C.carrier
    let := restrictLeftAction D.leftFunctor D.carrier
    let J := ObjectProperty.ι (cocontinuousLinearFunctors k M.carrier M.carrier)
    have hJ : ∀ ⦃x y⦄ (f : γ.proj.obj x ⟶ γ.proj.obj y), γ.middleFamily f →
        (G ⋙ J).map f ≫ J.map (θ.hom.app y) = J.map (θ.hom.app x) ≫ (G' ⋙ J).map f :=
      fun _ _ f hf ↦ congrArg J.map (hθ f hf)
    obtain ⟨η, hη⟩ := γ.universal.exists_natIso₂ (Φ := G ⋙ J) (Ψ := G' ⋙ J) hG hG'
      (fun c d ↦ J.map (θ.hom.app (c, d)))
      (fun f d ↦ congrArg J.map (θ.hom.naturality (f ×ₘ 𝟙 d)))
      (fun c _ _ g ↦ congrArg J.map (θ.hom.naturality (𝟙 c ×ₘ g)))
      (fun c b d ↦ γ.map_balance (G := G ⋙ J) (G' := G' ⋙ J)
          (Functor.whiskerRight θ.hom J) hJ c b d)
      (fun c d ↦ (J.mapIso (θ.app (c, d))).isIso_hom)
    exact ⟨Functor.fullyFaithfulCancelRight J η,
      fun x ↦ J.map_injective (((J.map_preimage _)).trans (hη x.1 x.2))⟩
  app_eq {G G'} hG hG' f g hf hg hfg p := by
    have := M.isLocallyPresentable
    let := restrictRightAction C.rightFunctor C.carrier
    let := restrictLeftAction D.leftFunctor D.carrier
    let J := ObjectProperty.ι (cocontinuousLinearFunctors k M.carrier M.carrier)
    refine J.map_injective (NatTrans.ext (funext fun m ↦ ?_))
    exact γ.universal.hom_ext (hG m) (hG' m) (fun q ↦ (J.map (f q)).app m)
      (fun q ↦ (J.map (g q)).app m) (fun u ↦ congr_app (congrArg J.map (hf u)) m)
      (fun u ↦ congr_app (congrArg J.map (hg u)) m)
      (fun c d ↦ congr_app (congrArg J.map (hfg (c, d))) m) p
  comp_tensorLeft e _ hG m := hG (e.obj.obj m)
  comp_tensorRight e _ hG m := (hG m).comp e.property
  tensorLeft_comp p _ hG m := (T.toTensorCat.isCocontinuousLinear_tensorLeft p).comp (hG m)
  tensorRight_comp p _ hG m := (T.toTensorCat.isCocontinuousLinear_tensorRight p).comp (hG m)

end CentralAlgebraComposition

end Canon
