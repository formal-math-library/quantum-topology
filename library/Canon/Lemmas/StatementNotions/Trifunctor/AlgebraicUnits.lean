/-
The axiom (HTA2) of a trifunctor, for a source in algebraic form.
-/
import Canon.Lemmas.StatementNotions.Trifunctor.AlgebraicSource

/-!
# The axiom (HTA2) of a trifunctor, for a source in algebraic form

The units of a trifunctor's source in Segal form are strict: a string of arrows with an identity has
the composite of the string without it. A monoidal homomorphism has a source `S` in algebraic form,
with unitors and a middle unit cell of its own. Two objects `X`, `Y` of `S` are a string of arrows;
the unitors of `S` compare `X ⊗ 1` and `1 ⊗ Y` with `X` and `Y`, and its middle unit cell is a part
of the cell of the face `0112`.

* `StatementNotions.AlgebraicSource.hta2_iff`: for every monoidal bicategory `S`, the axiom (HTA2) of
  a monoidal homomorphism is that of a trifunctor, at these strings.
-/

universe w₂ v₂ u₂ w₁ v₁ u₁ w v u u₀

open CategoryTheory Bicategory TensorComparison Supplements.CompositeCells
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions.AlgebraicSource

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u} [Bicategory.{w, v} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- The image of a relation between mates. -/
theorem map₂_mate (F : A ⥤ᵖ B) {a b e f : A} {r' : a ⟶ b} {r : b ⟶ a} {p : a ⟶ e} {j : e ⟶ f}
    {x : f ⟶ b} {q : e ⟶ a} (d : r' ⟶ p ≫ j ≫ x) (δ : j ≫ x ≫ r ⟶ q) (c' : p ≫ q ⟶ 𝟙 a)
    (c : r' ≫ r ⟶ 𝟙 a) (h : d ▷ r ≫ (α_ _ _ _).hom ≫ p ◁ ((α_ _ _ _).hom ≫ δ) ≫ c' = c) :
    (F.map₂ d ≫ (F.mapComp p (j ≫ x)).hom ≫ F.map p ◁ (F.mapComp j x).hom) ▷ F.map r ≫
        (α_ _ _ _).hom ≫ F.map p ◁ ((α_ _ _ _).hom ≫ F.map j ◁ (F.mapComp x r).inv ≫
          (F.mapComp j (x ≫ r)).inv ≫ F.map₂ δ) ≫ (F.mapComp p q).inv ≫ F.map₂ c' =
      (F.mapComp r' r).inv ≫ F.map₂ c := by
  subst h
  simp [F.map₂_whisker_right, F.map₂_whisker_left, F.map₂_associator]

/-- The image of a 2-morphism `c : f ≫ g ⟶ 𝟙 a` under a composite of pseudofunctors. -/
theorem comp_counit (P : A ⥤ᵖ B) (T : B ⥤ᵖ C) {a b : A} {f : a ⟶ b} {g : b ⟶ a}
    (c : f ≫ g ⟶ 𝟙 a) :
    ((P.comp T).mapComp f g).inv ≫ (P.comp T).map₂ c ≫ ((P.comp T).mapId a).hom =
      (T.mapComp _ _).inv ≫ T.map₂ ((P.mapComp f g).inv ≫ P.map₂ c ≫ (P.mapId a).hom) ≫
        (T.mapId _).hom := by
  change ((T.mapComp _ _).inv ≫ T.map₂ (P.mapComp f g).inv) ≫ T.map₂ (P.map₂ c) ≫
    T.map₂ (P.mapId a).hom ≫ (T.mapId _).hom = _
  simp

theorem whisker_comp_counit (P : A ⥤ᵖ B) (T : B ⥤ᵖ C) {a b : A} {f : a ⟶ b} {g : b ⟶ a}
    (c : f ≫ g ⟶ 𝟙 a) {x : P.obj a ⟶ P.obj b} {y : P.obj b ⟶ P.obj a} (ζ : x ⟶ P.map f)
    (θ : y ⟶ P.map g) (η : x ≫ y ⟶ 𝟙 (P.obj a))
    (h : ζ ▷ y ≫ P.map f ◁ θ ≫ (P.mapComp f g).inv ≫ P.map₂ c ≫ (P.mapId a).hom = η) :
    T.map₂ ζ ▷ T.map y ≫ T.map (P.map f) ◁ T.map₂ θ ≫ ((P.comp T).mapComp f g).inv ≫
        (P.comp T).map₂ c ≫ ((P.comp T).mapId a).hom =
      (T.mapComp x y).inv ≫ T.map₂ η ≫ (T.mapId _).hom := by
  subst h
  refine (congrArg (fun t => T.map₂ ζ ▷ T.map y ≫ T.map (P.map f) ◁ T.map₂ θ ≫ t)
    (comp_counit P T c)).trans ?_
  simp [T.map₂_whisker_left, T.map₂_whisker_right]
  rfl

/-- Naturality at a composite `f ≫ g` with a 2-morphism `c : f ≫ g ⟶ 𝟙 a`. -/
theorem naturality_counit {F G : A ⥤ᵖ B} (χ : F ⟶ G) {a b : A} {f : a ⟶ b} {g : b ⟶ a}
    (c : f ≫ g ⟶ 𝟙 a) {x : F.obj a ⟶ F.obj b} {y : F.obj b ⟶ F.obj a} (ζ : x ⟶ F.map f)
    (θ : y ⟶ F.map g) :
    x ◁ (θ ▷ χ.app a ≫ (χ.naturality g).hom) ≫ (α_ _ _ _).inv ≫
        (ζ ▷ χ.app b ≫ (χ.naturality f).hom) ▷ G.map g ≫
        (α_ _ _ _).hom ≫ χ.app a ◁ ((G.mapComp f g).inv ≫ G.map₂ c ≫ (G.mapId a).hom) =
      (α_ _ _ _).inv ≫ (ζ ▷ y ≫ F.map f ◁ θ ≫ (F.mapComp f g).inv ≫ F.map₂ c ≫ (F.mapId a).hom) ▷
        χ.app a ≫ (λ_ _).hom ≫ (ρ_ _).inv := by
  have h : F.map f ◁ (χ.naturality g).hom ≫ (α_ _ _ _).inv ≫ (χ.naturality f).hom ▷ G.map g ≫
      (α_ _ _ _).hom = (α_ _ _ _).inv ≫ (F.mapComp f g).inv ▷ χ.app a ≫
        (χ.naturality (f ≫ g)).hom ≫ χ.app a ◁ (G.mapComp f g).hom := by
    rw [χ.naturality_comp f g]
    simp
  have h' : x ◁ (θ ▷ χ.app a ≫ (χ.naturality g).hom) ≫ (α_ _ _ _).inv ≫
      (ζ ▷ χ.app b ≫ (χ.naturality f).hom) ▷ G.map g ≫ (α_ _ _ _).hom =
      (α_ _ _ _).inv ≫ ζ ▷ y ▷ χ.app a ≫ (F.map f ◁ θ) ▷ χ.app a ≫ (α_ _ _ _).hom ≫
        F.map f ◁ (χ.naturality g).hom ≫ (α_ _ _ _).inv ≫ (χ.naturality f).hom ▷ G.map g ≫
        (α_ _ _ _).hom := by
    calc
      _ = (x ◁ (θ ▷ χ.app a ≫ (χ.naturality g).hom) ≫ ζ ▷ (χ.app b ≫ G.map g)) ≫
          (α_ _ _ _).inv ≫ (χ.naturality f).hom ▷ G.map g ≫ (α_ _ _ _).hom := by simp
      _ = _ := by
        rw [whisker_exchange]
        simp
  rw [h] at h'
  simp only [Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc] at h' ⊢
  rw [reassoc_of% h', whiskerLeft_hom_inv_assoc, ← χ.naturality_naturality_assoc c,
    χ.naturality_id a]
  simp

/-- The mate of an invertible 2-morphism under two equivalences, pasted with the 2-morphism. -/
theorem counit_mate {a a₁ e f : B} {R' : a ⟶ a₁} {R : a₁ ⟶ a} {P : a ⟶ e} {J : e ⟶ f}
    {X : f ⟶ a₁} {Q : e ⟶ a} (E : J ≫ X ≫ R ≅ Q) (K' : P ≫ Q ≅ 𝟙 a) (K : R' ≫ R ⟶ 𝟙 a)
    (V : R ≫ R' ≅ 𝟙 a₁) (h : leftZigzag V.inv K = (λ_ R).hom ≫ (ρ_ R).inv) :
    ((λ_ R').symm ≪≫ whiskerRightIso K'.symm R' ≪≫ α_ P Q R' ≪≫ whiskerLeftIso P
        (whiskerRightIso E.symm R' ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso J
          (α_ _ _ _ ≪≫ whiskerLeftIso X V ≪≫ ρ_ X))).hom ▷ R ≫ (α_ _ _ _).hom ≫
        P ◁ ((α_ _ _ _).hom ≫ E.hom) ≫ K'.hom = K := by
  have h' : V.hom ▷ R = (α_ _ _ _).hom ≫ R ◁ K ≫ (ρ_ R).hom ≫ (λ_ R).inv := by
    have h₁ := congrArg (fun t => V.hom ▷ R ≫ t ≫ (ρ_ R).hom ≫ (λ_ R).inv) h
    simp [leftZigzag, bicategoricalComp] at h₁
    exact h₁.symm
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ K'.inv ▷ (R' ≫ R) ⊗≫ P ◁ E.inv ▷ (R' ≫ R) ⊗≫ (P ≫ J ≫ X) ◁ V.hom ▷ R ⊗≫
          P ◁ E.hom ⊗≫ K'.hom := by bicategory
    _ = 𝟙 _ ⊗≫ K'.inv ▷ (R' ≫ R) ⊗≫ P ◁ (E.inv ▷ (R' ≫ R) ≫ (J ≫ X ≫ R) ◁ K) ⊗≫
          P ◁ E.hom ⊗≫ K'.hom := by
      rw [h']
      bicategory
    _ = 𝟙 _ ⊗≫ (K'.inv ▷ (R' ≫ R) ≫ (P ≫ Q) ◁ K) ⊗≫ P ◁ (E.inv ≫ E.hom) ⊗≫ K'.hom := by
      rw [← whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ K ⊗≫ (K'.inv ≫ K'.hom) := by
      rw [← whisker_exchange, Iso.inv_hom_id]
      bicategory
    _ = _ := by
      rw [Iso.inv_hom_id]
      bicategory
/-- The mate of a naturality square, in the form in which the axiom (HTA2) uses it. -/
theorem mate_core {a a₁ b z₁ z₂ e f : B} {R' : a ⟶ a₁} {R : a₁ ⟶ a} {χ : a ⟶ b} {ξ : a₁ ⟶ z₁}
    {τ₁ : b ⟶ z₁} {τ₂ : z₁ ⟶ z₂} {τ₃ : z₂ ⟶ b} {τ₄ : z₁ ⟶ b} {P : a ⟶ e} {J : e ⟶ f} {X : f ⟶ a₁}
    {Q : e ⟶ a} (D : R' ⟶ P ≫ J ≫ X) (E : J ≫ X ≫ R ≅ Q) (K' : P ≫ Q ≅ 𝟙 a) (K : R' ≫ R ≅ 𝟙 a)
    (e₁ : R' ≫ ξ ≅ χ ≫ τ₁) (e₄ : R ≫ χ ≅ ξ ≫ τ₄) (e₃ : τ₂ ≫ τ₃ ≅ τ₄) (c : τ₁ ≫ τ₄ ⟶ 𝟙 b)
    (h₁ : R' ◁ e₄.hom ≫ (α_ _ _ _).inv ≫ e₁.hom ▷ τ₄ ≫ (α_ _ _ _).hom ≫ χ ◁ c =
      (α_ _ _ _).inv ≫ K.hom ▷ χ ≫ (λ_ _).hom ≫ (ρ_ _).inv)
    (h₂ : D ▷ R ≫ (α_ _ _ _).hom ≫ P ◁ ((α_ _ _ _).hom ≫ E.hom) ≫ K'.hom = K.hom) :
    𝟙 (χ ≫ τ₁ ≫ τ₂ ≫ τ₃) ⊗≫ χ ◁ (τ₁ ◁ e₃.hom ≫ c) ⊗≫ K'.inv ▷ χ ⊗≫ P ◁ E.inv ▷ χ ⊗≫
        (P ≫ J ≫ X) ◁ e₄.hom ⊗≫ (P ≫ J ≫ X ≫ ξ) ◁ e₃.inv =
      𝟙 (χ ≫ τ₁ ≫ τ₂ ≫ τ₃) ⊗≫ e₁.inv ▷ (τ₂ ≫ τ₃) ⊗≫ D ▷ (ξ ≫ τ₂ ≫ τ₃) ⊗≫
        𝟙 ((P ≫ J ≫ X ≫ ξ) ≫ τ₂ ≫ τ₃) := by
  have h₃ : χ ◁ c = (α_ _ _ _).inv ≫ e₁.inv ▷ τ₄ ≫ (α_ _ _ _).hom ≫ R' ◁ e₄.inv ≫
      (α_ _ _ _).inv ≫ K.hom ▷ χ ≫ (λ_ _).hom ≫ (ρ_ _).inv := by
    rw [← h₁]
    simp
  have h₄ : K.hom ≫ K'.inv = D ▷ R ≫ (α_ _ _ _).hom ≫ P ◁ ((α_ _ _ _).hom ≫ E.hom) := by
    rw [← h₂]
    simp
  calc
    _ = 𝟙 _ ⊗≫ (χ ≫ τ₁) ◁ e₃.hom ⊗≫ χ ◁ c ⊗≫ K'.inv ▷ χ ⊗≫ P ◁ E.inv ▷ χ ⊗≫
          (P ≫ J ≫ X) ◁ e₄.hom ⊗≫ (P ≫ J ≫ X ≫ ξ) ◁ e₃.inv := by bicategory
    _ = 𝟙 _ ⊗≫ ((χ ≫ τ₁) ◁ e₃.hom ≫ e₁.inv ▷ τ₄) ⊗≫ R' ◁ e₄.inv ⊗≫ (K.hom ≫ K'.inv) ▷ χ ⊗≫
          P ◁ E.inv ▷ χ ⊗≫ (P ≫ J ≫ X) ◁ e₄.hom ⊗≫ (P ≫ J ≫ X ≫ ξ) ◁ e₃.inv := by
      rw [h₃]
      bicategory
    _ = 𝟙 _ ⊗≫ e₁.inv ▷ (τ₂ ≫ τ₃) ⊗≫ R' ◁ (ξ ◁ e₃.hom ≫ e₄.inv) ⊗≫ D ▷ (R ≫ χ) ⊗≫
          P ◁ (E.hom ≫ E.inv) ▷ χ ⊗≫ (P ≫ J ≫ X) ◁ e₄.hom ⊗≫ (P ≫ J ≫ X ≫ ξ) ◁ e₃.inv := by
      rw [h₄, whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ e₁.inv ▷ (τ₂ ≫ τ₃) ⊗≫ (R' ◁ (ξ ◁ e₃.hom ≫ e₄.inv) ≫ D ▷ (R ≫ χ)) ⊗≫
          (P ≫ J ≫ X) ◁ e₄.hom ⊗≫ (P ≫ J ≫ X ≫ ξ) ◁ e₃.inv := by
      rw [Iso.hom_inv_id]
      bicategory
    _ = 𝟙 _ ⊗≫ e₁.inv ▷ (τ₂ ≫ τ₃) ⊗≫ D ▷ (ξ ≫ τ₂ ≫ τ₃) ⊗≫ (P ≫ J ≫ X ≫ ξ) ◁ e₃.hom ⊗≫
          (P ≫ J ≫ X) ◁ (e₄.inv ≫ e₄.hom) ⊗≫ (P ≫ J ≫ X ≫ ξ) ◁ e₃.inv := by
      rw [whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ e₁.inv ▷ (τ₂ ≫ τ₃) ⊗≫ D ▷ (ξ ≫ τ₂ ≫ τ₃) ⊗≫
          (P ≫ J ≫ X ≫ ξ) ◁ (e₃.hom ≫ e₃.inv) := by
      rw [Iso.inv_hom_id]
      bicategory
    _ = _ := by
      rw [Iso.hom_inv_id]
      bicategory

/-- Two invertible 2-morphisms agree if the 2-morphism between their pastings with an equivalence is
the identity. -/
theorem cancel_unit {a b c : B} {P : a ⟶ b} {Q : b ⟶ a} (K : P ≫ Q ≅ 𝟙 a) (ε : Q ≫ P ≅ 𝟙 b)
    {t : a ⟶ c} {v : b ⟶ c} (U V : v ≅ Q ≫ t) {s : c ⟶ c} (g : s ⟶ 𝟙 c) [IsIso g] :
    𝟙 (t ≫ s) ⊗≫ t ◁ g ⊗≫ K.inv ▷ t ⊗≫ P ◁ (V.inv ≫ U.hom) ⊗≫ K.hom ▷ t ⊗≫ 𝟙 t =
      𝟙 (t ≫ s) ⊗≫ t ◁ g ⊗≫ 𝟙 t ↔ U = V := by
  have h : 𝟙 (t ≫ s) ⊗≫ t ◁ g ⊗≫ 𝟙 t =
      𝟙 (t ≫ s) ⊗≫ t ◁ g ⊗≫ K.inv ▷ t ⊗≫ P ◁ 𝟙 (Q ≫ t) ⊗≫ K.hom ▷ t ⊗≫ 𝟙 t := by
    calc
      _ = 𝟙 (t ≫ s) ⊗≫ t ◁ g ⊗≫ (K.inv ≫ K.hom) ▷ t ⊗≫ 𝟙 t := by
        rw [Iso.inv_hom_id]
        bicategory
      _ = _ := by bicategory
  rw [h]
  simp only [bicategoricalComp, Category.id_comp, Category.comp_id, cancel_epi, cancel_mono]
  exact ⟨fun h => Iso.ext ((Iso.inv_comp_eq_id _).1
    ((precompEquivalenceOfIso K.symm ε c).functor.map_injective h)),
    fun h => by rw [h, Iso.inv_hom_id]⟩

section Tensor

variable (T : TensorAssociator B) {a b c d e : B}

theorem tensorIso13_left {x : a ⟶ b} {y : b ⟶ c} {z : c ⟶ d} {t : a ⟶ d} (γ : x ≫ y ≫ z ≅ t) :
    (T.tensorIso13 (λ_ (𝟙 e ≫ 𝟙 e) ≪≫ λ_ (𝟙 e)).symm γ.symm).inv =
      T.tensorHom (𝟙 e) x ◁ (idTensorComp T e y z).inv ≫
        (tensorator T.tensor (𝟙 e) (𝟙 e) x (y ≫ z) ≪≫ T.tensorHomIso (λ_ (𝟙 e)) γ).hom := by
  let θ : (𝟙 e ×ₘ y) ≫ (𝟙 e ×ₘ z) ⟶ (𝟙 e ×ₘ y ≫ z) := ((λ_ (𝟙 e)).hom ×ₘ 𝟙 (y ≫ z))
  let η : (𝟙 e ×ₘ x) ≫ (𝟙 e ×ₘ y ≫ z) ⟶ (𝟙 e ×ₘ t) := ((λ_ (𝟙 e)).hom ×ₘ γ.hom)
  have h := map₂_whiskerLeft_comp T.tensor θ η
  have h' : (𝟙 e ×ₘ x) ◁ θ ≫ η = ((λ_ (𝟙 e ≫ 𝟙 e)).hom ≫ (λ_ (𝟙 e)).hom ×ₘ γ.hom) :=
    Prod.ext (show 𝟙 e ◁ (λ_ (𝟙 e)).hom ≫ (λ_ (𝟙 e)).hom =
      (λ_ (𝟙 e ≫ 𝟙 e)).hom ≫ (λ_ (𝟙 e)).hom by bicategory)
      (show x ◁ 𝟙 (y ≫ z) ≫ γ.hom = γ.hom by simp)
  rw [h'] at h
  refine Eq.trans ?_ ((congrArg (T.tensorHom (𝟙 e) x ◁ (T.tensor.mapComp (𝟙 e ×ₘ y)
    (𝟙 e ×ₘ z)).inv ≫ ·) h.symm).trans ?_)
  · exact Category.assoc _ _ _
  · simp only [idTensorComp, Iso.trans_inv, Iso.symm_inv, Bicategory.whiskerLeft_comp,
      Category.assoc]
    rfl

variable {x y : B} {r' : x ⟶ y} {r : y ⟶ x} {p : x ⟶ a} {j : a ⟶ b} {χ : b ⟶ y} {q : a ⟶ x}

/-- The counit of a pair of 1-morphisms, tensored with an identity. -/
def counitTensor (e : B) (c : r' ≫ r ≅ 𝟙 x) : T.tensorHom r' (𝟙 e) ≫ T.tensorHom r (𝟙 e) ≅
    T.tensorHom (𝟙 x) (𝟙 e) :=
  tensorator T.tensor r' r (𝟙 e) (𝟙 e) ≪≫ T.tensorHomIso c (λ_ (𝟙 e))

theorem counitTensor_mate (d : r' ≅ p ≫ j ≫ χ) (δ : j ≫ χ ≫ r ≅ q) (c' : p ≫ q ≅ 𝟙 x)
    (c : r' ≫ r ≅ 𝟙 x)
    (h : d.hom ▷ r ≫ (α_ _ _ _).hom ≫ p ◁ ((α_ _ _ _).hom ≫ δ.hom) ≫ c'.hom = c.hom) :
    (T.tensorIso13 d (λ_ (𝟙 e ≫ 𝟙 e) ≪≫ λ_ (𝟙 e)).symm).hom ▷ T.tensorHom r (𝟙 e) ≫
        (α_ _ _ _).hom ≫ T.tensorHom p (𝟙 e) ◁ ((α_ _ _ _).hom ≫
          T.tensorHom j (𝟙 e) ◁ (compTensorId T χ r e).inv ≫
          (tensorator T.tensor j (χ ≫ r) (𝟙 e) (𝟙 e) ≪≫ T.tensorHomIso δ (λ_ (𝟙 e))).hom) ≫
        (counitTensor T e c').hom = (counitTensor T e c).hom := by
  have h₁ := map₂_mate T.tensor (r' := r' ×ₘ 𝟙 e) (r := r ×ₘ 𝟙 e) (p := p ×ₘ 𝟙 e)
    (j := j ×ₘ 𝟙 e) (x := χ ×ₘ 𝟙 e) (q := q ×ₘ 𝟙 e)
    (d.hom ×ₘ (λ_ (𝟙 e)).inv ≫ (λ_ (𝟙 e ≫ 𝟙 e)).inv)
    (δ.hom ×ₘ (λ_ (𝟙 e ≫ 𝟙 e)).hom ≫ (λ_ (𝟙 e)).hom) (c'.hom ×ₘ (λ_ (𝟙 e)).hom)
    (c.hom ×ₘ (λ_ (𝟙 e)).hom) (Prod.ext h
      (show ((λ_ (𝟙 e)).inv ≫ (λ_ (𝟙 e ≫ 𝟙 e)).inv) ▷ 𝟙 e ≫ (α_ _ _ _).hom ≫
        𝟙 e ◁ ((α_ _ _ _).hom ≫ (λ_ (𝟙 e ≫ 𝟙 e)).hom ≫ (λ_ (𝟙 e)).hom) ≫ (λ_ (𝟙 e)).hom =
          (λ_ (𝟙 e)).hom by bicategory))
  let θ : (χ ×ₘ 𝟙 e) ≫ (r ×ₘ 𝟙 e) ⟶ (χ ≫ r ×ₘ 𝟙 e) := (𝟙 (χ ≫ r) ×ₘ (λ_ (𝟙 e)).hom)
  let η : (j ×ₘ 𝟙 e) ≫ (χ ≫ r ×ₘ 𝟙 e) ⟶ (q ×ₘ 𝟙 e) := (δ.hom ×ₘ (λ_ (𝟙 e)).hom)
  have h₂ := map₂_whiskerLeft_comp T.tensor θ η
  have h' : (j ×ₘ 𝟙 e) ◁ θ ≫ η = (δ.hom ×ₘ (λ_ (𝟙 e ≫ 𝟙 e)).hom ≫ (λ_ (𝟙 e)).hom) :=
    Prod.ext (show j ◁ 𝟙 (χ ≫ r) ≫ δ.hom = δ.hom by simp)
      (show 𝟙 e ◁ (λ_ (𝟙 e)).hom ≫ (λ_ (𝟙 e)).hom =
        (λ_ (𝟙 e ≫ 𝟙 e)).hom ≫ (λ_ (𝟙 e)).hom by bicategory)
  rw [h'] at h₂
  have h₃ : T.tensorHom j (𝟙 e) ◁ (compTensorId T χ r e).inv ≫
      (tensorator T.tensor j (χ ≫ r) (𝟙 e) (𝟙 e) ≪≫ T.tensorHomIso δ (λ_ (𝟙 e))).hom =
      T.tensorHom j (𝟙 e) ◁ (T.tensor.mapComp (χ ×ₘ 𝟙 e) (r ×ₘ 𝟙 e)).inv ≫
        (T.tensor.mapComp (j ×ₘ 𝟙 e) ((χ ×ₘ 𝟙 e) ≫ (r ×ₘ 𝟙 e))).inv ≫
          T.tensor.map₂ (f := (j ×ₘ 𝟙 e) ≫ (χ ×ₘ 𝟙 e) ≫ (r ×ₘ 𝟙 e)) (g := (q ×ₘ 𝟙 e))
            (δ.hom ×ₘ (λ_ (𝟙 e ≫ 𝟙 e)).hom ≫ (λ_ (𝟙 e)).hom) := by
    rw [← h₂]
    simp only [compTensorId, Iso.trans_inv, Iso.symm_inv, Bicategory.whiskerLeft_comp,
      Category.assoc]
    rfl
  rw [h₃]
  exact h₁

end Tensor

section Unit

variable (M : MonoidalBicategory B) {x₁ x₂ i x₁₂ y₁ y₂ z₁ z₂ : B} {j : M.tensorUnit.unit ⟶ i}
  {χ₀₁₂ : M.tensorObj x₁ x₂ ⟶ x₁₂} {χ₀₁₁ : M.tensorObj x₁ i ⟶ y₁} {χ₁₁₂ : M.tensorObj i x₂ ⟶ y₂}
  {ξ : M.tensorObj y₁ x₂ ⟶ z₁} {ζ : M.tensorObj x₁ y₂ ⟶ z₂} {r' : x₁ ⟶ y₁} {r : y₁ ⟶ x₁}
  {l : y₂ ⟶ x₂} {τ₁ : x₁₂ ⟶ z₁} {τ₂ : z₁ ⟶ z₂} {τ₃ : z₂ ⟶ x₁₂} {τ₄ : z₁ ⟶ x₁₂}
  (e₁ : M.tensorHom r' (𝟙 x₂) ≫ ξ ≅ χ₀₁₂ ≫ τ₁) (e₂ : M.tensorHom (𝟙 x₁) l ≫ χ₀₁₂ ≅ ζ ≫ τ₃)
  (e₄ : M.tensorHom r (𝟙 x₂) ≫ χ₀₁₂ ≅ ξ ≫ τ₄) (e₃ : τ₂ ≫ τ₃ ≅ τ₄)
  (μ : M.assocApp x₁ i x₂ ≫ M.tensorHom (𝟙 x₁) χ₁₁₂ ≫ ζ ≅ M.tensorHom χ₀₁₁ (𝟙 x₂) ≫ ξ ≫ τ₂)
  (γ : M.tensorHom j (𝟙 x₂) ≫ χ₁₁₂ ≫ l ≅ M.tensorUnit.lApp x₂)
  (δ : M.tensorHom (𝟙 x₁) j ≫ χ₀₁₁ ≫ r ≅ M.tensorUnit.rApp x₁)

/-- The cell of the degenerate face `0112`, from a cell with a unit in the middle and from the
middle unit cell of the source. -/
def face₀₁₁₂ : M.assocApp x₁ i x₂ ≫ M.tensorHom (𝟙 x₁) (χ₁₁₂ ≫ l) ≫ χ₀₁₂ ≅
    M.tensorHom (χ₀₁₁ ≫ r) (𝟙 x₂) ≫ χ₀₁₂ :=
  whiskerLeftIso (M.assocApp x₁ i x₂)
      (whiskerRightIso (idTensorComp M.toTensorAssociator x₁ χ₁₁₂ l) χ₀₁₂) ≪⊗≫
    whiskerLeftIso (M.assocApp x₁ i x₂ ≫ M.tensorHom (𝟙 x₁) χ₁₁₂) e₂ ≪⊗≫
    whiskerRightIso μ τ₃ ≪⊗≫ whiskerLeftIso (M.tensorHom χ₀₁₁ (𝟙 x₂) ≫ ξ) e₃ ≪⊗≫
    whiskerLeftIso (M.tensorHom χ₀₁₁ (𝟙 x₂)) e₄.symm ≪⊗≫
    whiskerRightIso (compTensorId M.toTensorAssociator χ₀₁₁ r x₂).symm χ₀₁₂

/-- The side of the axiom (HTA2) of a monoidal homomorphism with the cells `γ`, `δ` and `ω`, in
terms of the sides of the axiom of a trifunctor. -/
theorem unit_eq (c : τ₁ ≫ τ₄ ⟶ 𝟙 x₁₂) (k : r' ≫ r ≅ 𝟙 x₁)
    (d : r' ≅ M.tensorUnit.rInvApp x₁ ≫ M.tensorHom (𝟙 x₁) j ≫ χ₀₁₁)
    (h₁ : M.tensorHom r' (𝟙 x₂) ◁ e₄.hom ≫ (α_ _ _ _).inv ≫ e₁.hom ▷ τ₄ ≫ (α_ _ _ _).hom ≫
        χ₀₁₂ ◁ c = (α_ _ _ _).inv ≫ (counitTensor M.toTensorAssociator x₂ k ≪≫
          M.tensorIdIso x₁ x₂).hom ▷ χ₀₁₂ ≫ (λ_ _).hom ≫ (ρ_ _).inv)
    (h₂ : d.hom ▷ r ≫ (α_ _ _ _).hom ≫ M.tensorUnit.rInvApp x₁ ◁ ((α_ _ _ _).hom ≫ δ.hom) ≫
      (M.tensorUnit.rCounitIso x₁).hom = k.hom) :
    𝟙 (χ₀₁₂ ≫ τ₁ ≫ τ₂ ≫ τ₃) ⊗≫ e₁.inv ▷ (τ₂ ≫ τ₃) ⊗≫
      (M.tensorIso13 d (λ_ (𝟙 x₂ ≫ 𝟙 x₂) ≪≫ λ_ (𝟙 x₂)).symm).hom ▷ (ξ ≫ τ₂ ≫ τ₃) ⊗≫
      (M.tensorHom (M.tensorUnit.rInvApp x₁) (𝟙 x₂) ≫
        M.tensorHom (M.tensorHom (𝟙 x₁) j) (𝟙 x₂)) ◁ μ.inv ▷ τ₃ ⊗≫
      M.tensorHom (M.tensorUnit.rInvApp x₁) (𝟙 x₂) ◁ (M.assocNat (𝟙 x₁) j (𝟙 x₂)).hom ▷
        (M.tensorHom (𝟙 x₁) χ₁₁₂ ≫ ζ ≫ τ₃) ⊗≫
      (M.tensorHom (M.tensorUnit.rInvApp x₁) (𝟙 x₂) ≫ M.assocApp x₁ M.tensorUnit.unit x₂ ≫
        M.tensorHom (𝟙 x₁) (M.tensorHom j (𝟙 x₂)) ≫ M.tensorHom (𝟙 x₁) χ₁₁₂) ◁ e₂.inv ⊗≫
      (M.tensorHom (M.tensorUnit.rInvApp x₁) (𝟙 x₂) ≫ M.assocApp x₁ M.tensorUnit.unit x₂) ◁
        (M.tensorIso13 (λ_ (𝟙 x₁ ≫ 𝟙 x₁) ≪≫ λ_ (𝟙 x₁)).symm γ.symm).inv ▷ χ₀₁₂ ⊗≫
      (M.twoUnitors.μFig x₁ x₂).hom ▷ χ₀₁₂ ⊗≫ 𝟙 χ₀₁₂ =
    𝟙 (χ₀₁₂ ≫ τ₁ ≫ τ₂ ≫ τ₃) ⊗≫ χ₀₁₂ ◁ (τ₁ ◁ e₃.hom ≫ c) ⊗≫
      (unitCounit M x₁ x₂ ≪≫ M.tensorIdIso x₁ x₂).inv ▷ χ₀₁₂ ⊗≫
      M.tensorHom (M.tensorUnit.rInvApp x₁) (𝟙 x₂) ◁
        ((unitRight M (face₀₁₁₂ M e₂ e₄ e₃ μ) δ).inv ≫ (unitLeft M γ).hom) ⊗≫
      (unitCounit M x₁ x₂ ≪≫ M.tensorIdIso x₁ x₂).hom ▷ χ₀₁₂ ⊗≫ 𝟙 χ₀₁₂ := by
  have hμ : (M.twoUnitors.μFig x₁ x₂).hom = M.tensorHom (M.tensorUnit.rInvApp x₁) (𝟙 x₂) ◁
      (M.twoUnitors.middleApp x₁ x₂).hom ≫ (unitCounit M x₁ x₂ ≪≫ M.tensorIdIso x₁ x₂).hom := by
    simp [TwoUnitors.μFig, unitCounit]
  have hm := counitTensor_mate M.toTensorAssociator (e := x₂) d δ (M.tensorUnit.rCounitIso x₁) k h₂
  let E : M.tensorHom (M.tensorHom (𝟙 x₁) j) (𝟙 x₂) ≫ M.tensorHom χ₀₁₁ (𝟙 x₂) ≫
      M.tensorHom r (𝟙 x₂) ≅ M.tensorHom (M.tensorUnit.rApp x₁) (𝟙 x₂) :=
    whiskerLeftIso _ (compTensorId M.toTensorAssociator χ₀₁₁ r x₂).symm ≪≫
      tensorator M.tensor (M.tensorHom (𝟙 x₁) j) (χ₀₁₁ ≫ r) (𝟙 x₂) (𝟙 x₂) ≪≫
      M.tensorHomIso δ (λ_ (𝟙 x₂))
  have hc := mate_core (M.tensorIso13 d (λ_ (𝟙 x₂ ≫ 𝟙 x₂) ≪≫ λ_ (𝟙 x₂)).symm).hom E
    (unitCounit M x₁ x₂ ≪≫ M.tensorIdIso x₁ x₂)
    (counitTensor M.toTensorAssociator x₂ k ≪≫ M.tensorIdIso x₁ x₂) e₁ e₄ e₃ c h₁ (by
      have h := congrArg (· ≫ (M.tensorIdIso x₁ x₂).hom) hm
      simp only [Category.assoc] at h
      exact h)
  have hE : E.inv = (tensorator M.tensor (M.tensorHom (𝟙 x₁) j) (χ₀₁₁ ≫ r) (𝟙 x₂) (𝟙 x₂) ≪≫
      M.tensorHomIso δ (λ_ (𝟙 x₂))).inv ≫ M.tensorHom (M.tensorHom (𝟙 x₁) j) (𝟙 x₂) ◁
        (compTensorId M.toTensorAssociator χ₀₁₁ r x₂).hom := rfl
  rw [hE] at hc
  rw [tensorIso13_left, hμ]
  unfold unitLeft unitRight face₀₁₁₂
  clear hE hm h₁ h₂ hμ
  clear_value E
  generalize unitCounit M x₁ x₂ ≪≫ M.tensorIdIso x₁ x₂ = K at hc ⊢
  generalize tensorator M.tensor (M.tensorHom (𝟙 x₁) j) (χ₀₁₁ ≫ r) (𝟙 x₂) (𝟙 x₂) ≪≫
    M.tensorHomIso δ (λ_ (𝟙 x₂)) = u at hc ⊢
  generalize tensorator M.tensor (𝟙 x₁) (𝟙 x₁) (M.tensorHom j (𝟙 x₂)) (χ₁₁₂ ≫ l) ≪≫
    M.tensorHomIso (λ_ (𝟙 x₁)) γ = t
  generalize (M.tensorIso13 d (λ_ (𝟙 x₂ ≫ 𝟙 x₂) ≪≫ λ_ (𝟙 x₂)).symm).hom = D at hc ⊢
  generalize compTensorId M.toTensorAssociator χ₀₁₁ r x₂ = s₁ at hc ⊢
  generalize idTensorComp M.toTensorAssociator x₁ χ₁₁₂ l = s₂
  simp only [bicategoricalIsoComp, Iso.trans_inv, Iso.trans_hom, whiskerRightIso_inv,
    whiskerLeftIso_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_inv]
  let θ : M.tensorHom (𝟙 x₁) χ₁₁₂ ≫ ζ ≫ τ₃ ⟶ M.tensorHom (𝟙 x₁) (χ₁₁₂ ≫ l) ≫ χ₀₁₂ :=
    M.tensorHom (𝟙 x₁) χ₁₁₂ ◁ e₂.inv ≫ (α_ _ _ _).inv ≫ s₂.inv ▷ χ₀₁₂
  calc
    _ = (𝟙 (χ₀₁₂ ≫ τ₁ ≫ τ₂ ≫ τ₃) ⊗≫ e₁.inv ▷ (τ₂ ≫ τ₃) ⊗≫ D ▷ (ξ ≫ τ₂ ≫ τ₃) ⊗≫
            𝟙 ((M.tensorHom (M.tensorUnit.rInvApp x₁) (𝟙 x₂) ≫
              M.tensorHom (M.tensorHom (𝟙 x₁) j) (𝟙 x₂) ≫ M.tensorHom χ₀₁₁ (𝟙 x₂) ≫ ξ) ≫
                τ₂ ≫ τ₃)) ⊗≫
          (M.tensorHom (M.tensorUnit.rInvApp x₁) (𝟙 x₂) ≫
            M.tensorHom (M.tensorHom (𝟙 x₁) j) (𝟙 x₂)) ◁ μ.inv ▷ τ₃ ⊗≫
          M.tensorHom (M.tensorUnit.rInvApp x₁) (𝟙 x₂) ◁
            ((M.assocNat (𝟙 x₁) j (𝟙 x₂)).hom ▷ (M.tensorHom (𝟙 x₁) χ₁₁₂ ≫ ζ ≫ τ₃) ≫
              (M.assocApp x₁ M.tensorUnit.unit x₂ ≫
                M.tensorHom (𝟙 x₁) (M.tensorHom j (𝟙 x₂))) ◁ θ) ⊗≫
          (M.tensorHom (M.tensorUnit.rInvApp x₁) (𝟙 x₂) ≫ M.assocApp x₁ M.tensorUnit.unit x₂) ◁
            t.hom ▷ χ₀₁₂ ⊗≫
          M.tensorHom (M.tensorUnit.rInvApp x₁) (𝟙 x₂) ◁
            (M.twoUnitors.middleApp x₁ x₂).hom ▷ χ₀₁₂ ⊗≫ K.hom ▷ χ₀₁₂ ⊗≫ 𝟙 χ₀₁₂ := by
      simp only [θ]
      bicategory
    _ = _ := by
      rw [← hc, ← whisker_exchange]
      simp only [θ]
      bicategory

end Unit

section Homomorphism

variable {S : MonoidalBicategory A} {M : MonoidalBicategory B} {F : A ⥤ᵖ B}
  (χ : (F.prod F).comp M.tensor ⟶ S.tensor.comp F)

/-- The naturality cells of the comparison `χ` at an equivalence tensored with an identity. -/
theorem natTensorId_counit {X X' : A} (Y : A) {f : X ⟶ X'} {g : X' ⟶ X} (θ : f ≫ g ≅ 𝟙 X) :
    M.tensorHom (F.map f) (𝟙 (F.obj Y)) ◁ (natTensorId χ g Y).hom ≫ (α_ _ _ _).inv ≫
        (natTensorId χ f Y).hom ▷ F.map (S.tensorHom g (𝟙 Y)) ≫ (α_ _ _ _).hom ≫
        χApp χ X Y ◁ ((F.mapComp _ _).inv ≫ F.map₂ (counitTensor S.toTensorAssociator Y θ ≪≫
          S.tensorIdIso X Y).hom ≫ (F.mapId _).hom) =
      (α_ _ _ _).inv ≫ (counitTensor M.toTensorAssociator (F.obj Y)
        ((F.mapComp f g).symm ≪≫ F.map₂Iso θ ≪≫ F.mapId X) ≪≫ M.tensorIdIso _ _).hom ▷
          χApp χ X Y ≫ (λ_ _).hom ≫ (ρ_ _).inv := by
  let c : (f ×ₘ 𝟙 Y) ≫ (g ×ₘ 𝟙 Y) ⟶ 𝟙 (X, Y) := (θ.hom ×ₘ (λ_ (𝟙 Y)).hom)
  let ζ : (F.map f ×ₘ 𝟙 (F.obj Y)) ⟶ (F.prod F).map (f ×ₘ 𝟙 Y) := (𝟙 (F.map f) ×ₘ (F.mapId Y).inv)
  let ζ' : (F.map g ×ₘ 𝟙 (F.obj Y)) ⟶ (F.prod F).map (g ×ₘ 𝟙 Y) :=
    (𝟙 (F.map g) ×ₘ (F.mapId Y).inv)
  let k := (F.mapComp f g).symm ≪≫ F.map₂Iso θ ≪≫ F.mapId X
  have h₁ := whisker_comp_counit (F.prod F) M.tensor c ζ ζ' (k.hom ×ₘ (λ_ (𝟙 (F.obj Y))).hom)
    (Prod.ext (show 𝟙 (F.map f) ▷ F.map g ≫ F.map f ◁ 𝟙 (F.map g) ≫ k.hom = k.hom by simp)
      (show (F.mapId Y).inv ▷ 𝟙 (F.obj Y) ≫ F.map (𝟙 Y) ◁ (F.mapId Y).inv ≫
        (F.mapComp (𝟙 Y) (𝟙 Y)).inv ≫ F.map₂ (λ_ (𝟙 Y)).hom ≫ (F.mapId Y).hom =
          (λ_ (𝟙 (F.obj Y))).hom by simp))
  have h₂ := naturality_counit χ c (M.tensor.map₂ ζ) (M.tensor.map₂ ζ')
  have h₃ := comp_counit S.tensor F c
  have e₁ : (counitTensor S.toTensorAssociator Y θ ≪≫ S.tensorIdIso X Y).hom =
      (S.tensor.mapComp (f ×ₘ 𝟙 Y) (g ×ₘ 𝟙 Y)).inv ≫ S.tensor.map₂ c ≫
        (S.tensor.mapId (X, Y)).hom :=
    Category.assoc _ _ _
  have e₂ : (counitTensor M.toTensorAssociator (F.obj Y) k ≪≫ M.tensorIdIso _ _).hom =
      (M.tensor.mapComp (F.map f ×ₘ 𝟙 (F.obj Y)) (F.map g ×ₘ 𝟙 (F.obj Y))).inv ≫
        M.tensor.map₂ (f := (F.map f ×ₘ 𝟙 (F.obj Y)) ≫ (F.map g ×ₘ 𝟙 (F.obj Y)))
          (g := 𝟙 (F.obj X, F.obj Y)) (k.hom ×ₘ (λ_ (𝟙 (F.obj Y))).hom) ≫
        (M.tensor.mapId (F.obj X, F.obj Y)).hom :=
    Category.assoc _ _ _
  rw [e₁, e₂]
  refine Eq.trans ?_ (h₂.trans (congrArg (fun t => (α_ _ _ _).inv ≫ t ▷ χApp χ X Y ≫
    (λ_ _).hom ≫ (ρ_ _).inv) h₁))
  exact congrArg (fun t => M.tensorHom (F.map f) (𝟙 (F.obj Y)) ◁ (natTensorId χ g Y).hom ≫
    (α_ _ _ _).inv ≫ (natTensorId χ f Y).hom ▷ F.map (S.tensorHom g (𝟙 Y)) ≫ (α_ _ _ _).hom ≫
      χApp χ X Y ◁ t) h₃.symm

variable (i : M.tensorUnit.unit ⟶ F.obj S.tensorUnit.unit)

/-- The right unit cells `δFig` and `δ` are mates. -/
theorem δFig_counit (δ : ∀ X, RightUnitCell χ i X) (X : A) :
    (δFig χ i δ X).hom ▷ F.map (S.tensorUnit.rApp X) ≫ (α_ _ _ _).hom ≫
        M.tensorUnit.rInvApp (F.obj X) ◁ ((α_ _ _ _).hom ≫ (δ X).hom) ≫
        (M.tensorUnit.rCounitIso (F.obj X)).hom =
      ((F.mapComp _ _).symm ≪≫ F.map₂Iso (S.tensorUnit.rCounitIso X) ≪≫ F.mapId X).hom :=
  counit_mate (δ X) (M.tensorUnit.rCounitIso (F.obj X)) _ ((F.mapComp _ _).symm ≪≫
    F.map₂Iso (S.tensorUnit.rUnitIso X) ≪≫ F.mapId _)
    ((congrArg (leftZigzag · _) (Category.assoc _ _ _)).trans
      (F.mapAdjunction (Equivalence.appAdjunction S.tensorUnit.rightUnitor X)).left_triangle)

/-- The image of the middle unit cell of the source. -/
theorem μFig_counit (X Y : A) :
    (F.mapComp₃ _ _ _).inv ≫ F.map₂ (S.twoUnitors.μFig X Y).hom ≫
        (F.mapId (S.tensorObj X Y)).hom =
      F.map (S.tensorHom (S.tensorUnit.rInvApp X) (𝟙 Y)) ◁
          ((F.mapComp _ _).symm ≪≫ F.map₂Iso (S.twoUnitors.middleApp X Y)).hom ≫
        (F.mapComp _ _).inv ≫ F.map₂ (counitTensor S.toTensorAssociator Y
          (S.tensorUnit.rCounitIso X) ≪≫ S.tensorIdIso X Y).hom ≫
        (F.mapId (S.tensorObj X Y)).hom := by
  have h : (S.twoUnitors.μFig X Y).hom = S.tensorHom (S.tensorUnit.rInvApp X) (𝟙 Y) ◁
      (S.twoUnitors.middleApp X Y).hom ≫ (counitTensor S.toTensorAssociator Y
        (S.tensorUnit.rCounitIso X) ≪≫ S.tensorIdIso X Y).hom := by
    simp [TwoUnitors.μFig, counitTensor]
  have h' := map₂_whiskerLeft_comp F (x := S.tensorHom (S.tensorUnit.rInvApp X) (𝟙 Y))
    (S.twoUnitors.middleApp X Y).hom (counitTensor S.toTensorAssociator Y
      (S.tensorUnit.rCounitIso X) ≪≫ S.tensorIdIso X Y).hom
  rw [h]
  refine Eq.trans ?_ ((congrArg (fun t => F.map (S.tensorHom (S.tensorUnit.rInvApp X) (𝟙 Y)) ◁
    (F.mapComp _ _).inv ≫ t ≫ (F.mapId (S.tensorObj X Y)).hom) h'.symm).trans ?_)
  · simp only [Pseudofunctor.mapComp₃, Iso.trans_inv, whiskerLeftIso_inv, Category.assoc]
  · simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeft_comp, Category.assoc]
    rfl

variable (ω : ∀ X Y Z, AssocCell χ X Y Z) (γ : ∀ X, LeftUnitCell χ i X)
  (δ : ∀ X, RightUnitCell χ i X) {ι : Type u₀} (p : (indiscreteTricategory ι M).Obj) (X Y : A)

/-- The cell of the face `0112` of the string `X`, `Y` of arrows of `S`. It contains the image of
the middle unit cell of `S`. -/
def ω₀₁₁₂ : Trifunctor.AssocCell (𝒯 := indiscreteTricategory ι M) (a := p) (b := p) (c := p)
    (d := p) (χApp χ X S.tensorUnit.unit ≫ F.map (S.tensorUnit.rApp X)) (χApp χ X Y)
    (χApp χ S.tensorUnit.unit Y ≫ F.map (S.tensorUnit.lApp Y)) (χApp χ X Y) :=
  face₀₁₁₂ M (natIdTensor χ X (S.tensorUnit.lApp Y)) (natTensorId χ (S.tensorUnit.rApp X) Y)
    ((F.mapComp _ _).symm ≪≫ F.map₂Iso (S.twoUnitors.middleApp X Y))
    (ωFig χ ω X S.tensorUnit.unit Y)

/-- **The axiom (HTA2) of a monoidal homomorphism is that of a trifunctor**, for every monoidal
bicategory `S` as its source: it is the equation of the axiom of a trifunctor at all strings of two
arrows of `S`. -/
theorem hta2_iff :
    TensorComparison.HTA2 χ i ω γ δ S.twoUnitors M.twoUnitors ↔ ∀ X Y : A,
      Trifunctor.hta2Left (𝒯 := indiscreteTricategory ι M) (a := p) (b := p) (c := p)
          (χApp χ X Y) (γFig χ i γ Y) =
        Trifunctor.hta2Right (𝒯 := indiscreteTricategory ι M) (a := p) (b := p) (c := p)
          (ω₀₁₁₂ χ ω p X Y) (δ X) (Iso.refl (𝟙 (F.obj (S.tensorObj X Y)))) := by
  refine forall₂_congr fun X Y => Iff.trans (Eq.congr
    (unit_eq M (natTensorId χ (S.tensorUnit.rInvApp X) Y) (natIdTensor χ X (S.tensorUnit.lApp Y))
      (natTensorId χ (S.tensorUnit.rApp X) Y)
      ((F.mapComp _ _).symm ≪≫ F.map₂Iso (S.twoUnitors.middleApp X Y))
      (ωFig χ ω X S.tensorUnit.unit Y) (γFig χ i γ Y) (δ X) _ _ (δFig χ i δ X)
      (natTensorId_counit χ Y (S.tensorUnit.rCounitIso X)) (δFig_counit χ i δ X))
    (congrArg (fun t => 𝟙 _ ⊗≫ χApp χ X Y ◁ t ⊗≫ 𝟙 _) (μFig_counit X Y))) ?_
  refine Iff.trans (cancel_unit (unitCounit M (F.obj X) (F.obj Y) ≪≫ M.tensorIdIso _ _)
    (tensorator M.tensor (M.tensorUnit.rApp (F.obj X)) (M.tensorUnit.rInvApp (F.obj X)) (𝟙 _)
      (𝟙 _) ≪≫ M.tensorHomIso (M.tensorUnit.rUnitIso (F.obj X)) (λ_ _) ≪≫ M.tensorIdIso _ _)
    _ _ _) (StatementNotions.hta2_iff M p _ _ _).symm

end Homomorphism

end StatementNotions.AlgebraicSource
