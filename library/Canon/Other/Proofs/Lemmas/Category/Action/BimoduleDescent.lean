import Canon.Other.Proofs.HigherCategory.TensorMorita.Bimodule
import Mathlib.CategoryTheory.ObjectProperty.Basic

/-!
# Commuting actions descended along monoidal functors

Let `b : X ⥤ P` and `b' : Y ⥤ Q` be monoidal functors along which transformations between
admissible functors into `Z` are given by families natural for a class of morphisms between
values. A left action of `P` and a right action of `Q` on `Z` which commute on values, naturally
and coherently, commute: they form a bimodule category.
-/

open CategoryTheory MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe w v v₁ v₂ v₃ v₄ u u₁ u₂ u₃ u₄

/-- Transformations between functors in `S` out of `P` are given on the values of `b` by families
natural for the morphisms in `V`, which contains the images under `b`; `S` is closed under tensoring
in `P` and composition with endofunctors in `T`. -/
structure DescendsAlong {X : Type u₁} [Category.{v₁} X] {P : Type u₂} [Category.{v₂} P]
    [MonoidalCategory P] {Z : Type u} [Category.{v} Z] (b : X ⥤ P)
    (V : ∀ ⦃x y : X⦄, (b.obj x ⟶ b.obj y) → Prop) (S : ObjectProperty (P ⥤ Z))
    (T : ObjectProperty (Z ⥤ Z)) : Prop where
  map_mem {x y : X} (f : x ⟶ y) : V (b.map f)
  /-- A family natural for `V` extends. -/
  exists_natTrans {F G : P ⥤ Z} (hF : S F) (hG : S G) (t : ∀ x, F.obj (b.obj x) ⟶ G.obj (b.obj x))
      (ht : ∀ ⦃x y⦄ (f : b.obj x ⟶ b.obj y), V f → F.map f ≫ t y = t x ≫ G.map f) :
    ∃ η : F ⟶ G, ∀ x, η.app (b.obj x) = t x
  /-- Natural families are determined on values. -/
  app_eq {F G : P ⥤ Z} (hF : S F) (hG : S G) (f g : ∀ p, F.obj p ⟶ G.obj p)
    (hf : ∀ {p q} (u : p ⟶ q), F.map u ≫ f q = f p ≫ G.map u)
    (hg : ∀ {p q} (u : p ⟶ q), F.map u ≫ g q = g p ≫ G.map u)
    (h : ∀ x, f (b.obj x) = g (b.obj x)) (p : P) : f p = g p
  tensorLeft_comp (A : P) {F : P ⥤ Z} (hF : S F) : S (tensorLeft A ⋙ F)
  tensorRight_comp (A : P) {F : P ⥤ Z} (hF : S F) : S (tensorRight A ⋙ F)
  comp {F : P ⥤ Z} {G : Z ⥤ Z} (hF : S F) (hG : T G) : S (F ⋙ G)

/-- A family of isomorphisms natural for `V` extends. -/
theorem DescendsAlong.exists_natIso {X : Type u₁} [Category.{v₁} X] {P : Type u₂}
    [Category.{v₂} P] [MonoidalCategory P] {Z : Type u} [Category.{v} Z] {b : X ⥤ P}
    {V : ∀ ⦃x y : X⦄, (b.obj x ⟶ b.obj y) → Prop} {S : ObjectProperty (P ⥤ Z)}
    {T : ObjectProperty (Z ⥤ Z)} (hd : DescendsAlong b V S T) {F G : P ⥤ Z} (hF : S F) (hG : S G)
    (e : ∀ x, F.obj (b.obj x) ≅ G.obj (b.obj x))
    (he : ∀ ⦃x y⦄ (f : b.obj x ⟶ b.obj y), V f → F.map f ≫ (e y).hom = (e x).hom ≫ G.map f) :
    ∃ η : F ≅ G, ∀ x, η.hom.app (b.obj x) = (e x).hom := by
  obtain ⟨η, hη⟩ := hd.exists_natTrans hF hG (fun x ↦ (e x).hom) he
  obtain ⟨θ, hθ⟩ := hd.exists_natTrans hG hF (fun x ↦ (e x).inv) fun x y f hf ↦ by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← he f hf, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  refine ⟨⟨η, θ, ?_, ?_⟩, hη⟩
  · ext p
    exact hd.app_eq hF hF (fun p ↦ η.app p ≫ θ.app p) (fun p ↦ 𝟙 _) (fun u ↦ by simp)
      (fun u ↦ by simp) (fun x ↦ by simp [hη, hθ]) p
  · ext p
    exact hd.app_eq hG hG (fun p ↦ θ.app p ≫ η.app p) (fun p ↦ 𝟙 _) (fun u ↦ by simp)
      (fun u ↦ by simp) (fun x ↦ by simp [hη, hθ]) p

variable {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
  {P : Type u₂} [Category.{v₂} P] [MonoidalCategory P]
  {Y : Type u₃} [Category.{v₃} Y] [MonoidalCategory Y]
  {Q : Type u₄} [Category.{v₄} Q] [MonoidalCategory Q]
  {Z : Type u} [Category.{v} Z] [MonoidalLeftAction P Z] [MonoidalRightAction Q Z]
  {b : X ⥤ P} [b.Monoidal] {b' : Y ⥤ Q} [b'.Monoidal]
  {V : ∀ ⦃x y : X⦄, (b.obj x ⟶ b.obj y) → Prop} {S : ObjectProperty (P ⥤ Z)}
  {V' : ∀ ⦃x y : Y⦄, (b'.obj x ⟶ b'.obj y) → Prop} {S' : ObjectProperty (Q ⥤ Z)}
  {T : ObjectProperty (Z ⥤ Z)}
  (hP : DescendsAlong b V S T) (hQ : DescendsAlong b' V' S' T)
  (hSP : ∀ z : Z, S (MonoidalLeftAction.actionRight P z))
  (hSQ : ∀ z : Z, S' (MonoidalRightAction.actionLeft Q z))
  (hTP : ∀ p : P, T (MonoidalLeftAction.actionLeft Z p))
  (hTQ : ∀ q : Q, T (MonoidalRightAction.actionRight Z q))

/-- An isomorphism by which the two actions commute on values: natural in the object acted on and
for the morphisms in `V` and `V'`, and coherent for tensor products and units of values. -/
structure CommuteOnValues (b : X ⥤ P) [b.Monoidal] (b' : Y ⥤ Q) [b'.Monoidal]
    (V : ∀ ⦃x y : X⦄, (b.obj x ⟶ b.obj y) → Prop)
    (V' : ∀ ⦃x y : Y⦄, (b'.obj x ⟶ b'.obj y) → Prop) where
  /-- The isomorphism. -/
  μ (x : X) (z : Z) (y : Y) : (b.obj x ⊙ₗ z) ⊙ᵣ b'.obj y ≅ b.obj x ⊙ₗ (z ⊙ᵣ b'.obj y)
  naturality_left ⦃x x' : X⦄ (f : b.obj x ⟶ b.obj x') (hf : V f) (z : Z) (y : Y) :
    (f ⊵ₗ z) ⊵ᵣ b'.obj y ≫ (μ x' z y).hom = (μ x z y).hom ≫ f ⊵ₗ (z ⊙ᵣ b'.obj y)
  naturality (x : X) {z z' : Z} (g : z ⟶ z') (y : Y) :
    (b.obj x ⊴ₗ g) ⊵ᵣ b'.obj y ≫ (μ x z' y).hom = (μ x z y).hom ≫ b.obj x ⊴ₗ (g ⊵ᵣ b'.obj y)
  naturality_right (x : X) (z : Z) ⦃y y' : Y⦄ (h : b'.obj y ⟶ b'.obj y') (hh : V' h) :
    (b.obj x ⊙ₗ z) ⊴ᵣ h ≫ (μ x z y').hom = (μ x z y).hom ≫ b.obj x ⊴ₗ (z ⊴ᵣ h)
  pentagon_left (x x' : X) (z : Z) (y : Y) :
    (μ (x ⊗ x') z y).hom ≫ δ b x x' ⊵ₗ (z ⊙ᵣ b'.obj y) ≫ (αₗ _ _ _).hom =
      (δ b x x' ⊵ₗ z ≫ (αₗ _ _ _).hom) ⊵ᵣ b'.obj y ≫
        (μ x (b.obj x' ⊙ₗ z) y).hom ≫ b.obj x ⊴ₗ (μ x' z y).hom
  pentagon_right (x : X) (z : Z) (y y' : Y) :
    (μ x z (y ⊗ y')).hom ≫ b.obj x ⊴ₗ (z ⊴ᵣ δ b' y y' ≫ (αᵣ _ _ _).hom) =
      (b.obj x ⊙ₗ z) ⊴ᵣ δ b' y y' ≫ (αᵣ _ _ _).hom ≫
        (μ x z y).hom ⊵ᵣ b'.obj y' ≫ (μ x (z ⊙ᵣ b'.obj y) y').hom
  triangle_left (z : Z) (y : Y) :
    (μ (𝟙_ X) z y).hom ≫ η b ⊵ₗ (z ⊙ᵣ b'.obj y) ≫ (λₗ _).hom =
      (η b ⊵ₗ z ≫ (λₗ _).hom) ⊵ᵣ b'.obj y
  triangle_right (x : X) (z : Z) :
    (μ x z (𝟙_ Y)).hom ≫ b.obj x ⊴ₗ (z ⊴ᵣ η b' ≫ (ρᵣ _).hom) =
      (b.obj x ⊙ₗ z) ⊴ᵣ η b' ≫ (ρᵣ _).hom

variable (c : CommuteOnValues (Z := Z) b b' V V')

include hP hQ hSP hSQ hTP hTQ

omit [MonoidalCategory X] [MonoidalCategory Y] [b.Monoidal] [b'.Monoidal] in
/-- The commutation on values extends, naturally. -/
theorem exists_middle_of_values
    (μ : ∀ x (z : Z) y, (b.obj x ⊙ₗ z) ⊙ᵣ b'.obj y ≅ b.obj x ⊙ₗ (z ⊙ᵣ b'.obj y))
    (h₁ : ∀ ⦃x x' : X⦄ (f : b.obj x ⟶ b.obj x'), V f → ∀ (z : Z) (y : Y),
      (f ⊵ₗ z) ⊵ᵣ b'.obj y ≫ (μ x' z y).hom = (μ x z y).hom ≫ f ⊵ₗ (z ⊙ᵣ b'.obj y))
    (h₂ : ∀ (x : X) {z z' : Z} (g : z ⟶ z') (y : Y),
      (b.obj x ⊴ₗ g) ⊵ᵣ b'.obj y ≫ (μ x z' y).hom = (μ x z y).hom ≫ b.obj x ⊴ₗ (g ⊵ᵣ b'.obj y))
    (h₃ : ∀ (x : X) (z : Z) ⦃y y' : Y⦄ (h : b'.obj y ⟶ b'.obj y'), V' h →
      (b.obj x ⊙ₗ z) ⊴ᵣ h ≫ (μ x z y').hom = (μ x z y).hom ≫ b.obj x ⊴ₗ (z ⊴ᵣ h)) :
    ∃ m : ∀ (p : P) (z : Z) (q : Q), (p ⊙ₗ z) ⊙ᵣ q ≅ p ⊙ₗ (z ⊙ᵣ q),
      (∀ {p p'} (f : p ⟶ p') z q,
        (f ⊵ₗ z) ⊵ᵣ q ≫ (m p' z q).hom = (m p z q).hom ≫ f ⊵ₗ (z ⊙ᵣ q)) ∧
      (∀ p {z z'} (g : z ⟶ z') q,
        (p ⊴ₗ g) ⊵ᵣ q ≫ (m p z' q).hom = (m p z q).hom ≫ p ⊴ₗ (g ⊵ᵣ q)) ∧
      (∀ p z {q q'} (h : q ⟶ q'),
        (p ⊙ₗ z) ⊴ᵣ h ≫ (m p z q').hom = (m p z q).hom ≫ p ⊴ₗ (z ⊴ᵣ h)) ∧
      ∀ x z y, (m (b.obj x) z (b'.obj y)).hom = (μ x z y).hom := by
  choose η hη using fun z y ↦ hP.exists_natIso
    (hP.comp (hSP z) (hTQ (b'.obj y))) (hSP (z ⊙ᵣ b'.obj y)) (fun x ↦ μ x z y)
    (fun x x' f hf ↦ h₁ f hf z y)
  obtain ⟨e, he, ηleft⟩ : ∃ e : ∀ (p : P) (z : Z) (y : Y),
      (p ⊙ₗ z) ⊙ᵣ b'.obj y ≅ p ⊙ₗ (z ⊙ᵣ b'.obj y),
      (∀ x z y, (e (b.obj x) z y).hom = (μ x z y).hom) ∧
      ∀ {p p'} (f : p ⟶ p') z y,
        (f ⊵ₗ z) ⊵ᵣ b'.obj y ≫ (e p' z y).hom = (e p z y).hom ≫ f ⊵ₗ (z ⊙ᵣ b'.obj y) :=
    ⟨fun p z y ↦ (η z y).app p, fun x z y ↦ hη z y x, fun f z y ↦ (η z y).hom.naturality f⟩
  have ηmid : ∀ p {z z'} (g : z ⟶ z') y,
      (p ⊴ₗ g) ⊵ᵣ b'.obj y ≫ (e p z' y).hom = (e p z y).hom ≫ p ⊴ₗ (g ⊵ᵣ b'.obj y) :=
    fun p {z z'} g y ↦ hP.app_eq (hP.comp (hSP z) (hTQ _)) (hSP (z' ⊙ᵣ b'.obj y))
      (fun p ↦ (p ⊴ₗ g) ⊵ᵣ b'.obj y ≫ (e p z' y).hom)
      (fun p ↦ (e p z y).hom ≫ p ⊴ₗ (g ⊵ᵣ b'.obj y))
      (fun {p p'} u ↦ by
        change (u ⊵ₗ z) ⊵ᵣ b'.obj y ≫ _ ≫ _ = (_ ≫ _) ≫ u ⊵ₗ _
        rw [← MonoidalRightAction.comp_actionHomLeft_assoc,
          ← MonoidalLeftAction.action_exchange, MonoidalRightAction.comp_actionHomLeft_assoc,
          ηleft, Category.assoc])
      (fun {p p'} u ↦ by
        change (u ⊵ₗ z) ⊵ᵣ b'.obj y ≫ _ ≫ _ = (_ ≫ _) ≫ u ⊵ₗ _
        rw [reassoc_of% ηleft, Category.assoc, ← MonoidalLeftAction.action_exchange])
      (fun x ↦ by rw [he, he]; exact h₂ x g y) p
  have ηright : ∀ p z {y y'} (h : b'.obj y ⟶ b'.obj y'), V' h →
      (p ⊙ₗ z) ⊴ᵣ h ≫ (e p z y').hom = (e p z y).hom ≫ p ⊴ₗ (z ⊴ᵣ h) :=
    fun p z {y y'} h hh ↦ hP.app_eq (hP.comp (hSP z) (hTQ _)) (hSP (z ⊙ᵣ b'.obj y'))
      (fun p ↦ (p ⊙ₗ z) ⊴ᵣ h ≫ (e p z y').hom)
      (fun p ↦ (e p z y).hom ≫ p ⊴ₗ (z ⊴ᵣ h))
      (fun {p p'} u ↦ by
        change (u ⊵ₗ z) ⊵ᵣ b'.obj y ≫ _ ≫ _ = (_ ≫ _) ≫ u ⊵ₗ _
        rw [← MonoidalRightAction.action_exchange_assoc, ηleft, Category.assoc])
      (fun {p p'} u ↦ by
        change (u ⊵ₗ z) ⊵ᵣ b'.obj y ≫ _ ≫ _ = (_ ≫ _) ≫ u ⊵ₗ _
        rw [reassoc_of% ηleft, Category.assoc, ← MonoidalLeftAction.action_exchange])
      (fun x ↦ by rw [he, he]; exact h₃ x z h hh) p
  choose θ hθ using fun p z ↦ hQ.exists_natIso
    (hSQ (p ⊙ₗ z)) (hQ.comp (hSQ z) (hTP p)) (fun y ↦ e p z y)
    (fun y y' h hh ↦ ηright p z h hh)
  obtain ⟨m, hm, θright⟩ : ∃ m : ∀ (p : P) (z : Z) (q : Q), (p ⊙ₗ z) ⊙ᵣ q ≅ p ⊙ₗ (z ⊙ᵣ q),
      (∀ p z y, (m p z (b'.obj y)).hom = (e p z y).hom) ∧
      ∀ p z {q q'} (h : q ⟶ q'),
        (p ⊙ₗ z) ⊴ᵣ h ≫ (m p z q').hom = (m p z q).hom ≫ p ⊴ₗ (z ⊴ᵣ h) :=
    ⟨fun p z q ↦ (θ p z).app q, fun p z y ↦ hθ p z y, fun p z _ _ h ↦ (θ p z).hom.naturality h⟩
  refine ⟨m, fun {p p'} f z q ↦ ?_, fun p {z z'} g q ↦ ?_,
    fun p z _ _ h ↦ θright p z h, fun x z y ↦ (hm (b.obj x) z y).trans (he x z y)⟩
  · refine hQ.app_eq (hSQ (p ⊙ₗ z)) (hQ.comp (hSQ z) (hTP p'))
      (fun q ↦ (f ⊵ₗ z) ⊵ᵣ q ≫ (m p' z q).hom)
      (fun q ↦ (m p z q).hom ≫ f ⊵ₗ (z ⊙ᵣ q)) (fun {q q'} u ↦ ?_) (fun {q q'} u ↦ ?_)
      (fun y ↦ ?_) q
    · change (p ⊙ₗ z) ⊴ᵣ u ≫ _ ≫ _ = (_ ≫ _) ≫ p' ⊴ₗ (z ⊴ᵣ u)
      rw [MonoidalRightAction.action_exchange_assoc, θright, Category.assoc]
    · change (p ⊙ₗ z) ⊴ᵣ u ≫ _ ≫ _ = (_ ≫ _) ≫ p' ⊴ₗ (z ⊴ᵣ u)
      rw [reassoc_of% θright, Category.assoc, MonoidalLeftAction.action_exchange]
    · rw [hm, hm]
      exact ηleft f z y
  · refine hQ.app_eq (hSQ (p ⊙ₗ z)) (hQ.comp (hSQ z') (hTP p))
      (fun q ↦ (p ⊴ₗ g) ⊵ᵣ q ≫ (m p z' q).hom)
      (fun q ↦ (m p z q).hom ≫ p ⊴ₗ (g ⊵ᵣ q)) (fun {q q'} u ↦ ?_) (fun {q q'} u ↦ ?_)
      (fun y ↦ ?_) q
    · change (p ⊙ₗ z) ⊴ᵣ u ≫ _ ≫ _ = (_ ≫ _) ≫ p ⊴ₗ (z' ⊴ᵣ u)
      rw [MonoidalRightAction.action_exchange_assoc, θright, Category.assoc]
    · change (p ⊙ₗ z) ⊴ᵣ u ≫ _ ≫ _ = (_ ≫ _) ≫ p ⊴ₗ (z' ⊴ᵣ u)
      erw [reassoc_of% θright, Category.assoc, ← MonoidalLeftAction.actionHomRight_comp,
        ← MonoidalLeftAction.actionHomRight_comp, MonoidalRightAction.action_exchange]
      rfl
    · rw [hm, hm]
      exact ηmid p g y

/-- Commuting on values, the two actions commute coherently. -/
theorem exists_middle :
    ∃ m : ∀ (p : P) (z : Z) (q : Q), (p ⊙ₗ z) ⊙ᵣ q ≅ p ⊙ₗ (z ⊙ᵣ q),
      ((∀ {p p'} (f : p ⟶ p') z q,
        (f ⊵ₗ z) ⊵ᵣ q ≫ (m p' z q).hom = (m p z q).hom ≫ f ⊵ₗ (z ⊙ᵣ q)) ∧
      (∀ p {z z'} (g : z ⟶ z') q,
        (p ⊴ₗ g) ⊵ᵣ q ≫ (m p z' q).hom = (m p z q).hom ≫ p ⊴ₗ (g ⊵ᵣ q)) ∧
      ∀ p z {q q'} (h : q ⟶ q'),
        (p ⊙ₗ z) ⊴ᵣ h ≫ (m p z q').hom = (m p z q).hom ≫ p ⊴ₗ (z ⊴ᵣ h)) ∧
      ((∀ p p' z q, (m (p ⊗ p') z q).hom ≫ (αₗ p p' (z ⊙ᵣ q)).hom =
        (αₗ p p' z).hom ⊵ᵣ q ≫ (m p (p' ⊙ₗ z) q).hom ≫ p ⊴ₗ (m p' z q).hom) ∧
      (∀ p z q q', (m p z (q ⊗ q')).hom ≫ p ⊴ₗ (αᵣ z q q').hom =
        (αᵣ (p ⊙ₗ z) q q').hom ≫ (m p z q).hom ⊵ᵣ q' ≫ (m p (z ⊙ᵣ q) q').hom) ∧
      (∀ z q, (m (𝟙_ P) z q).hom ≫ (λₗ (z ⊙ᵣ q)).hom = (λₗ z).hom ⊵ᵣ q) ∧
      ∀ p z, (m p z (𝟙_ Q)).hom ≫ p ⊴ₗ (ρᵣ z).hom = (ρᵣ (p ⊙ₗ z)).hom) ∧
      ∀ x z y, (m (b.obj x) z (b'.obj y)).hom = (c.μ x z y).hom := by
  obtain ⟨m, m₁, m₂, m₃, hm⟩ := exists_middle_of_values hP hQ hSP hSQ hTP hTQ c.μ
    c.naturality_left c.naturality c.naturality_right
  refine ⟨m, ⟨m₁, m₂, m₃⟩, ⟨?_, ?_, ?_, ?_⟩, hm⟩
  · have h₀ : ∀ x x' z y,
        (m (b.obj x ⊗ b.obj x') z (b'.obj y)).hom ≫ (αₗ _ _ _).hom =
        (αₗ (b.obj x) (b.obj x') z).hom ⊵ᵣ b'.obj y ≫ (m (b.obj x) _ (b'.obj y)).hom ≫
          b.obj x ⊴ₗ (m (b.obj x') z (b'.obj y)).hom := fun x x' z y ↦ by
      have h := c.pentagon_left x x' z y
      rw [← hm, ← hm, ← hm, ← reassoc_of% m₁, MonoidalRightAction.comp_actionHomLeft,
        Category.assoc] at h
      have : IsIso ((δ b x x' ⊵ₗ z) ⊵ᵣ b'.obj y) := inferInstance
      exact (cancel_epi _).1 h
    have h₁ : ∀ p x' z y,
        (m (p ⊗ b.obj x') z (b'.obj y)).hom ≫ (αₗ _ _ _).hom =
        (αₗ p (b.obj x') z).hom ⊵ᵣ b'.obj y ≫ (m p _ (b'.obj y)).hom ≫
          p ⊴ₗ (m (b.obj x') z (b'.obj y)).hom := fun p x' z y ↦
      hP.app_eq (hP.comp (hP.tensorRight_comp (b.obj x') (hSP z)) (hTQ _))
        (hSP (b.obj x' ⊙ₗ (z ⊙ᵣ b'.obj y)))
        (fun p ↦ (m (p ⊗ b.obj x') z (b'.obj y)).hom ≫ (αₗ _ _ _).hom)
        (fun p ↦ (αₗ p (b.obj x') z).hom ⊵ᵣ b'.obj y ≫ (m p _ (b'.obj y)).hom ≫
          p ⊴ₗ (m (b.obj x') z (b'.obj y)).hom)
        (fun {p q} u ↦ by
          change ((u ▷ b.obj x') ⊵ₗ z) ⊵ᵣ b'.obj y ≫ _ ≫ _ = (_ ≫ _) ≫ u ⊵ₗ _
          rw [reassoc_of% m₁]
          simp)
        (fun {p q} u ↦ by
          change ((u ▷ b.obj x') ⊵ₗ z) ⊵ᵣ b'.obj y ≫ _ ≫ _ ≫ _ = (_ ≫ _ ≫ _) ≫ u ⊵ₗ _
          rw [← MonoidalRightAction.comp_actionHomLeft_assoc,
            MonoidalLeftAction.whiskerRight_actionHomLeft]
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
            MonoidalRightAction.comp_actionHomLeft]
          rw [reassoc_of% m₁, MonoidalLeftAction.action_exchange])
        (fun x ↦ h₀ x x' z y) p
    have h₂ : ∀ p p' z y,
        (m (p ⊗ p') z (b'.obj y)).hom ≫ (αₗ _ _ _).hom =
        (αₗ p p' z).hom ⊵ᵣ b'.obj y ≫ (m p _ (b'.obj y)).hom ≫
          p ⊴ₗ (m p' z (b'.obj y)).hom := fun p p' z y ↦
      hP.app_eq (hP.comp (hP.tensorLeft_comp p (hSP z)) (hTQ _))
        (hP.comp (hSP (z ⊙ᵣ b'.obj y)) (hTP p))
        (fun p' ↦ (m (p ⊗ p') z (b'.obj y)).hom ≫ (αₗ _ _ _).hom)
        (fun p' ↦ (αₗ p p' z).hom ⊵ᵣ b'.obj y ≫ (m p _ (b'.obj y)).hom ≫
          p ⊴ₗ (m p' z (b'.obj y)).hom)
        (fun {q q'} u ↦ by
          change ((p ◁ u) ⊵ₗ z) ⊵ᵣ b'.obj y ≫ _ ≫ _ = (_ ≫ _) ≫ p ⊴ₗ (u ⊵ₗ _)
          rw [reassoc_of% m₁]
          simp)
        (fun {q q'} u ↦ by
          change ((p ◁ u) ⊵ₗ z) ⊵ᵣ b'.obj y ≫ _ ≫ _ ≫ _ = (_ ≫ _ ≫ _) ≫ p ⊴ₗ (u ⊵ₗ _)
          rw [← MonoidalRightAction.comp_actionHomLeft_assoc,
            MonoidalLeftAction.whiskerLeft_actionHomLeft]
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
            MonoidalRightAction.comp_actionHomLeft]
          erw [reassoc_of% m₂, ← MonoidalLeftAction.actionHomRight_comp, m₁,
            MonoidalLeftAction.actionHomRight_comp]
          exact congrArg (_ ≫ ·) (Category.assoc _ _ _).symm)
        (fun x' ↦ h₁ p x' z y) p'
    exact fun p p' z q ↦ hQ.app_eq (hSQ ((p ⊗ p') ⊙ₗ z))
      (hQ.comp (hQ.comp (hSQ z) (hTP p')) (hTP p))
      (fun q ↦ (m (p ⊗ p') z q).hom ≫ (αₗ _ _ _).hom)
      (fun q ↦ (αₗ p p' z).hom ⊵ᵣ q ≫ (m p _ q).hom ≫ p ⊴ₗ (m p' z q).hom)
      (fun {q q'} u ↦ by
        change ((p ⊗ p') ⊙ₗ z) ⊴ᵣ u ≫ _ ≫ _ = (_ ≫ _) ≫ p ⊴ₗ (p' ⊴ₗ (z ⊴ᵣ u))
        rw [reassoc_of% m₃]
        simp)
      (fun {q q'} u ↦ by
        change ((p ⊗ p') ⊙ₗ z) ⊴ᵣ u ≫ _ ≫ _ ≫ _ = (_ ≫ _ ≫ _) ≫ p ⊴ₗ (p' ⊴ₗ (z ⊴ᵣ u))
        erw [MonoidalRightAction.action_exchange_assoc, reassoc_of% m₃,
          ← MonoidalLeftAction.actionHomRight_comp, m₃, MonoidalLeftAction.actionHomRight_comp]
        exact ((Category.assoc _ _ _).trans
          (congrArg (fun t ↦ (αₗ p p' z).hom ⊵ᵣ q ≫ t) (Category.assoc _ _ _))).symm)
      (fun y ↦ h₂ p p' z y) q
  · have h₀ : ∀ x z y y',
        (m (b.obj x) z (b'.obj y ⊗ b'.obj y')).hom ≫ b.obj x ⊴ₗ (αᵣ z _ _).hom =
        (αᵣ (b.obj x ⊙ₗ z) (b'.obj y) (b'.obj y')).hom ≫
          (m (b.obj x) z (b'.obj y)).hom ⊵ᵣ b'.obj y' ≫
            (m (b.obj x) _ (b'.obj y')).hom := fun x z y y' ↦ by
      have h := c.pentagon_right x z y y'
      rw [← hm, ← hm, ← hm, MonoidalLeftAction.actionHomRight_comp, ← reassoc_of% m₃] at h
      exact (cancel_epi _).1 h
    have h₁ : ∀ p z y y',
        (m p z (b'.obj y ⊗ b'.obj y')).hom ≫ p ⊴ₗ (αᵣ z _ _).hom =
        (αᵣ (p ⊙ₗ z) (b'.obj y) (b'.obj y')).hom ≫
          (m p z (b'.obj y)).hom ⊵ᵣ b'.obj y' ≫ (m p _ (b'.obj y')).hom := fun p z y y' ↦
      hP.app_eq (hP.comp (hSP z) (hTQ _)) (hSP ((z ⊙ᵣ b'.obj y) ⊙ᵣ b'.obj y'))
        (fun p ↦ (m p z (b'.obj y ⊗ b'.obj y')).hom ≫ p ⊴ₗ (αᵣ z _ _).hom)
        (fun p ↦ (αᵣ (p ⊙ₗ z) (b'.obj y) (b'.obj y')).hom ≫
          (m p z (b'.obj y)).hom ⊵ᵣ b'.obj y' ≫ (m p _ (b'.obj y')).hom)
        (fun {p q} u ↦ by
          change (u ⊵ₗ z) ⊵ᵣ (b'.obj y ⊗ b'.obj y') ≫ _ ≫ _ = (_ ≫ _) ≫ u ⊵ₗ _
          rw [reassoc_of% m₁, ← MonoidalLeftAction.action_exchange, Category.assoc])
        (fun {p q} u ↦ by
          change (u ⊵ₗ z) ⊵ᵣ (b'.obj y ⊗ b'.obj y') ≫ _ ≫ _ ≫ _ = (_ ≫ _ ≫ _) ≫ u ⊵ₗ _
          rw [MonoidalRightAction.actionHomLeft_tensor]
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
          rw [← MonoidalRightAction.comp_actionHomLeft_assoc, m₁,
            MonoidalRightAction.comp_actionHomLeft_assoc, m₁])
        (fun x ↦ h₀ x z y y') p
    have h₂ : ∀ p z y q',
        (m p z (b'.obj y ⊗ q')).hom ≫ p ⊴ₗ (αᵣ z _ _).hom =
        (αᵣ (p ⊙ₗ z) (b'.obj y) q').hom ≫
          (m p z (b'.obj y)).hom ⊵ᵣ q' ≫ (m p _ q').hom := fun p z y q' ↦
      hQ.app_eq (hQ.tensorLeft_comp (b'.obj y) (hSQ (p ⊙ₗ z)))
        (hQ.comp (hSQ (z ⊙ᵣ b'.obj y)) (hTP p))
        (fun q' ↦ (m p z (b'.obj y ⊗ q')).hom ≫ p ⊴ₗ (αᵣ z _ _).hom)
        (fun q' ↦ (αᵣ (p ⊙ₗ z) (b'.obj y) q').hom ≫
          (m p z (b'.obj y)).hom ⊵ᵣ q' ≫ (m p _ q').hom)
        (fun {q q'} u ↦ by
          change (p ⊙ₗ z) ⊴ᵣ (b'.obj y ◁ u) ≫ _ ≫ _ = (_ ≫ _) ≫ p ⊴ₗ (_ ⊴ᵣ u)
          have n : z ⊴ᵣ (b'.obj y ◁ u) ≫ (αᵣ z (b'.obj y) q').hom =
              (αᵣ z (b'.obj y) q).hom ≫ (z ⊙ᵣ b'.obj y) ⊴ᵣ u := by
            simp
          erw [reassoc_of% m₃, ← MonoidalLeftAction.actionHomRight_comp, n,
            MonoidalLeftAction.actionHomRight_comp]
          exact (Category.assoc _ _ _).symm)
        (fun {q q'} u ↦ by
          change (p ⊙ₗ z) ⊴ᵣ (b'.obj y ◁ u) ≫ _ ≫ _ ≫ _ = (_ ≫ _ ≫ _) ≫ p ⊴ₗ (_ ⊴ᵣ u)
          rw [MonoidalRightAction.whiskerRight_actionHomLeft]
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
          rw [MonoidalRightAction.action_exchange_assoc, m₃])
        (fun y' ↦ h₁ p z y y') q'
    exact fun p z q q' ↦ hQ.app_eq (hQ.tensorRight_comp q' (hSQ (p ⊙ₗ z)))
      (hQ.comp (hQ.comp (hSQ z) (hTQ q')) (hTP p))
      (fun q ↦ (m p z (q ⊗ q')).hom ≫ p ⊴ₗ (αᵣ z _ _).hom)
      (fun q ↦ (αᵣ (p ⊙ₗ z) q q').hom ≫ (m p z q).hom ⊵ᵣ q' ≫ (m p _ q').hom)
      (fun {q r} u ↦ by
        change (p ⊙ₗ z) ⊴ᵣ (u ▷ q') ≫ _ ≫ _ = (_ ≫ _) ≫ p ⊴ₗ ((z ⊴ᵣ u) ⊵ᵣ q')
        have n : z ⊴ᵣ (u ▷ q') ≫ (αᵣ z r q').hom = (αᵣ z q q').hom ≫ (z ⊴ᵣ u) ⊵ᵣ q' := by
          simp
        erw [reassoc_of% m₃, ← MonoidalLeftAction.actionHomRight_comp, n,
          MonoidalLeftAction.actionHomRight_comp]
        exact (Category.assoc _ _ _).symm)
      (fun {q r} u ↦ by
        change (p ⊙ₗ z) ⊴ᵣ (u ▷ q') ≫ _ ≫ _ ≫ _ = (_ ≫ _ ≫ _) ≫ p ⊴ₗ ((z ⊴ᵣ u) ⊵ᵣ q')
        rw [MonoidalRightAction.actionHomRight_whiskerRight]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        rw [← MonoidalRightAction.comp_actionHomLeft_assoc, m₃,
          MonoidalRightAction.comp_actionHomLeft_assoc, m₂])
      (fun y ↦ h₂ p z y q') q
  · exact fun z q ↦ hQ.app_eq (hSQ (𝟙_ P ⊙ₗ z)) (hSQ z)
      (fun q ↦ (m (𝟙_ P) z q).hom ≫ (λₗ (z ⊙ᵣ q)).hom) (fun q ↦ (λₗ z).hom ⊵ᵣ q)
      (fun {q q'} u ↦ by
        change (𝟙_ P ⊙ₗ z) ⊴ᵣ u ≫ _ ≫ _ = (_ ≫ _) ≫ z ⊴ᵣ u
        rw [reassoc_of% m₃]
        simp)
      (fun {q q'} u ↦ MonoidalRightAction.action_exchange _ u)
      (fun y ↦ by
        have h := c.triangle_left z y
        rw [← hm, ← reassoc_of% m₁, MonoidalRightAction.comp_actionHomLeft] at h
        exact (Iso.cancel_iso_hom_left
          (asIso ((η b ⊵ₗ z) ⊵ᵣ b'.obj y)) _ _).1 h) q
  · exact fun p z ↦ hP.app_eq (hP.comp (hSP z) (hTQ _)) (hSP z)
      (fun p ↦ (m p z (𝟙_ Q)).hom ≫ p ⊴ₗ (ρᵣ z).hom) (fun p ↦ (ρᵣ (p ⊙ₗ z)).hom)
      (fun {p q} u ↦ by
        change (u ⊵ₗ z) ⊵ᵣ 𝟙_ Q ≫ _ ≫ _ = (_ ≫ _) ≫ u ⊵ₗ z
        rw [reassoc_of% m₁, ← MonoidalLeftAction.action_exchange, Category.assoc])
      (fun {p q} u ↦ by
        change (u ⊵ₗ z) ⊵ᵣ 𝟙_ Q ≫ _ = _ ≫ u ⊵ₗ z
        simp)
      (fun x ↦ by
        have h := c.triangle_right x z
        rw [← hm, MonoidalLeftAction.actionHomRight_comp, ← reassoc_of% m₃] at h
        exact (Iso.cancel_iso_hom_left (asIso ((b.obj x ⊙ₗ z) ⊴ᵣ η b')) _ _).1 h) p

variable {k : Type w} [CommRing k] [Preadditive P] [Linear k P] [Preadditive Q] [Linear k Q]
  [Preadditive Z] [Linear k Z]

/-- Commuting on values, the two actions form a bimodule category with that middle on values. -/
theorem exists_bimoduleCategory
    (hl : ∀ p : P, IsRightExactLinear k (MonoidalLeftAction.actionLeft Z p))
    (hl' : ∀ z : Z, IsRightExactLinear k (MonoidalLeftAction.actionRight P z))
    (hr : ∀ q : Q, IsRightExactLinear k (MonoidalRightAction.actionRight Z q))
    (hr' : ∀ z : Z, IsRightExactLinear k (MonoidalRightAction.actionLeft Q z)) :
    ∃ B : BimoduleCategory k P Q Z,
      ∀ x z y, (B.middle (b.obj x) z (b'.obj y)).hom = (c.μ x z y).hom := by
  obtain ⟨m, ⟨m₁, m₂, m₃⟩, ⟨p₁, p₂, t₁, t₂⟩, hm⟩ := exists_middle hP hQ hSP hSQ hTP hTQ c
  exact ⟨
    { left_actionLeft := hl
      left_actionRight := hl'
      right_actionRight := hr
      right_actionLeft := hr'
      middle := m
      middle_naturality_left := m₁
      middle_naturality := m₂
      middle_naturality_right := m₃
      pentagon_left := p₁
      pentagon_right := p₂
      triangle_left := t₁
      triangle_right := t₂ }, hm⟩

end Canon
