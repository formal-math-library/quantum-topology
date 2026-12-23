import Canon.Other.Proofs.Category.Center.Dual
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.CompositeExtension

/-!
# The balancing of a pairing of central functors

When the middle isomorphism of a monoidal functor on pairs crosses pairs by half-braidings, the
balancing it induces is the middle isomorphism tensored with a pair, up to a unitor and a
half-braiding. Hence it commutes with tensoring by objects of the outer factors.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.6.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄ w

section

variable {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
  {T : Type u₃} [Category.{v₃} T] [MonoidalCategory T] {ι : Type w} {l r : ι → X}
  (Φ : X ⥤ T) [Φ.Monoidal] (θ : ∀ i, Φ.obj (l i) ⟶ Φ.obj (r i))

/-- A whiskered middle morphism moved to an isomorphic whiskering object. -/
theorem whiskeredMiddle_congr {z z' : X} (e : z ⟶ z') (e' : z' ⟶ z) (h : e ≫ e' = 𝟙 z) (i : ι) :
    whiskeredMiddle Φ θ z i =
      Φ.map (e ▷ l i) ≫ whiskeredMiddle Φ θ z' i ≫ Φ.map (e' ▷ r i) := by
  rw [whiskeredMiddle_naturality_assoc, ← Φ.map_comp, ← comp_whiskerRight, h]
  simp

/-- Tensoring a conjugate by images on the left. -/
theorem whiskerLeft_conj (u : X) {x₁ x₂ x₃ x₄ : X} (f : x₁ ⟶ x₂) (m : Φ.obj x₂ ⟶ Φ.obj x₃)
    (g : x₃ ⟶ x₄) :
    δ Φ u x₁ ≫ Φ.obj u ◁ (Φ.map f ≫ m ≫ Φ.map g) ≫ μ Φ u x₄ =
      Φ.map (u ◁ f) ≫ (δ Φ u x₂ ≫ Φ.obj u ◁ m ≫ μ Φ u x₃) ≫ Φ.map (u ◁ g) := by
  simp

/-- Tensoring a conjugate by images on the right. -/
theorem whiskerRight_conj (u : X) {x₁ x₂ x₃ x₄ : X} (f : x₁ ⟶ x₂) (m : Φ.obj x₂ ⟶ Φ.obj x₃)
    (g : x₃ ⟶ x₄) :
    δ Φ x₁ u ≫ (Φ.map f ≫ m ≫ Φ.map g) ▷ Φ.obj u ≫ μ Φ x₄ u =
      Φ.map (f ▷ u) ≫ (δ Φ x₂ u ≫ m ▷ Φ.obj u ≫ μ Φ x₃ u) ≫ Φ.map (g ▷ u) := by
  simp

omit [MonoidalCategory X] [MonoidalCategory T] [Φ.Monoidal] in
/-- Two conjugates by images agree if the morphisms conjugated by agree. -/
theorem map_conj_congr {x x₁ x₂ x₂' y y₁ y₂ y₂' a b : X} {m : Φ.obj a ⟶ Φ.obj b}
    {f₁ : x ⟶ x₁} {f₂ : x₁ ⟶ x₂} {f₃ : x₂ ⟶ a} {g₃ : b ⟶ y₂} {g₂ : y₂ ⟶ y₁} {g₁ : y₁ ⟶ y}
    {f' : x ⟶ x₂'} {f'' : x₂' ⟶ a} {g'' : b ⟶ y₂'} {g' : y₂' ⟶ y}
    (hf : f₁ ≫ f₂ ≫ f₃ = f' ≫ f'') (hg : g₃ ≫ g₂ ≫ g₁ = g'' ≫ g') :
    Φ.map f₁ ≫ (Φ.map f₂ ≫ (Φ.map f₃ ≫ m ≫ Φ.map g₃) ≫ Φ.map g₂) ≫ Φ.map g₁ =
      Φ.map f' ≫ (Φ.map f'' ≫ m ≫ Φ.map g'') ≫ Φ.map g' := by
  simp only [Category.assoc]
  rw [← Φ.map_comp, ← Φ.map_comp, ← Φ.map_comp_assoc f₂, ← Φ.map_comp_assoc, hf, hg]
  simp

end

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {T : Type u₃} [Category.{v₃} T] [MonoidalCategory T]
  {B : Type u₄} [Category.{v₄} B] [MonoidalCategory B]
  {P : C × D ⥤ T} [P.Monoidal]
  {F : B ⥤ DrinfeldCenter C} {G : B ⥤ DrinfeldCenter D}
  (θ : (F ⋙ DrinfeldCenter.forget C) ⋙ inclLeft C D ⋙ P ≅
    (G ⋙ DrinfeldCenter.forget D) ⋙ inclRight C D ⋙ P)

/-- The middle isomorphisms cross pairs by the half-braidings, as a condition on a pairing of
central functors. -/
def MiddleCrosses : Prop :=
  ∀ b (y : C × D), δ P ((F.obj b).1, 𝟙_ D) y ≫ θ.hom.app b ▷ P.obj y ≫
      μ P (𝟙_ C, (G.obj b).1) y =
    P.map (((F.obj b).2.β y.1).hom ×ₘ ((𝟙_ (DrinfeldCenter D)).2.β y.2).hom) ≫
      whiskeredMiddle (l := fun b ↦ ((F.obj b).1, 𝟙_ D)) (r := fun b ↦ (𝟙_ C, (G.obj b).1)) P
        (fun b ↦ θ.hom.app b) y b ≫
      P.map (((𝟙_ (DrinfeldCenter C)).2.β y.1).inv ×ₘ ((G.obj b).2.β y.2).inv)

variable {θ}

omit [MonoidalCategory B] in
/-- The balancing is the middle isomorphism tensored with the pair, up to a unitor and a
half-braiding. -/
theorem middleBalance_eq_whiskeredMiddle (h : MiddleCrosses θ) (c : C) (b : B) (d : D) :
    (middleBalance θ c b d).hom = P.map (𝟙 (c ⊗ (F.obj b).1) ×ₘ (ρ_ d).inv) ≫
      whiskeredMiddle (l := fun b ↦ ((F.obj b).1, 𝟙_ D)) (r := fun b ↦ (𝟙_ C, (G.obj b).1)) P
        (fun b ↦ θ.hom.app b) (c, d) b ≫
      P.map ((ρ_ c).hom ×ₘ ((G.obj b).2.β d).inv) := by
  rw [middleBalance_eq θ
    (fun b y ↦ ((F.obj b).2.β y.1).hom ×ₘ ((𝟙_ (DrinfeldCenter D)).2.β y.2).hom)
    (fun b y ↦ ((𝟙_ (DrinfeldCenter C)).2.β y.1).inv ×ₘ ((G.obj b).2.β y.2).inv) h c b d]
  congr 1
  · refine congrArg P.map (Prod.ext ?_ ?_)
    · change (c ◁ (ρ_ _).inv) ≫ c ◁ ((F.obj b).2.β (𝟙_ C)).hom ≫ (α_ _ _ _).inv ≫
        (ρ_ c).hom ▷ _ = 𝟙 _
      simp [DrinfeldCenter.halfBraiding_unit]
    · change ((λ_ d).inv ≫ (λ_ _).inv) ≫ 𝟙_ D ◁ ((λ_ d).hom ≫ (ρ_ d).inv) ≫ (α_ _ _ _).inv ≫
        (λ_ d).hom ▷ _ = (ρ_ d).inv
      monoidal
  · congr 1
    refine congrArg P.map (Prod.ext ?_ ?_)
    · change (ρ_ c).inv ▷ 𝟙_ C ≫ (α_ _ _ _).hom ≫ c ◁ ((ρ_ (𝟙_ C)).hom ≫ (λ_ _).inv) ≫
        c ◁ (λ_ (𝟙_ C)).hom ≫ (ρ_ c).hom = (ρ_ c).hom
      monoidal
    · change (λ_ d).inv ▷ _ ≫ (α_ _ _ _).hom ≫ 𝟙_ D ◁ ((G.obj b).2.β d).inv ≫ (λ_ _).hom =
        ((G.obj b).2.β d).inv
      rw [leftUnitor_naturality]
      have e : (λ_ d).inv ▷ (G.obj b).1 ≫ (α_ _ _ _).hom ≫ (λ_ _).hom = 𝟙 _ := by monoidal
      exact (congrArg (· ≫ _) e).trans (Category.id_comp _) |> (Eq.trans (by simp) ·)

omit [MonoidalCategory B] in
/-- The balancing commutes with tensoring by an object of the first factor on the left. -/
theorem whiskerLeft_middleBalance (h : MiddleCrosses θ) (x c : C) (b : B) (d : D) :
    δ P (x, 𝟙_ D) (c ⊗ (F.obj b).1, d) ≫ P.obj (x, 𝟙_ D) ◁ (middleBalance θ c b d).hom ≫
        μ P (x, 𝟙_ D) (c, (G.obj b).1 ⊗ d) =
      P.map ((α_ x c (F.obj b).1).inv ×ₘ (λ_ d).hom) ≫ (middleBalance θ (x ⊗ c) b d).hom ≫
        P.map (𝟙 (x ⊗ c) ×ₘ (λ_ ((G.obj b).1 ⊗ d)).inv) := by
  let l : B → C × D := fun b ↦ ((F.obj b).1, 𝟙_ D)
  let r : B → C × D := fun b ↦ (𝟙_ C, (G.obj b).1)
  let w := fun z : C × D ↦ whiskeredMiddle (l := l) (r := r) P (fun b ↦ θ.hom.app b) z b
  let u : C × D := (x, 𝟙_ D)
  let z : C × D := (c, d)
  let e : u ⊗ z ⟶ (x ⊗ c, d) := 𝟙 (x ⊗ c) ×ₘ (λ_ d).hom
  let e' : (x ⊗ c, d) ⟶ u ⊗ z := 𝟙 (x ⊗ c) ×ₘ (λ_ d).inv
  have hee : e ≫ e' = 𝟙 _ := Prod.ext (Category.comp_id _) (λ_ d).hom_inv_id
  have hw : w (u ⊗ z) = P.map (e ▷ l b) ≫ w (x ⊗ c, d) ≫ P.map (e' ▷ r b) :=
    whiskeredMiddle_congr (l := l) (r := r) P (fun b ↦ θ.hom.app b) e e' hee b
  have hu := whiskerLeft_whiskeredMiddle (l := l) (r := r) P (fun b ↦ θ.hom.app b) u z b
  rw [middleBalance_eq_whiskeredMiddle h, middleBalance_eq_whiskeredMiddle h]
  refine (whiskerLeft_conj P u (x₂ := z ⊗ l b) (x₃ := z ⊗ r b) _ (w z) _).trans ?_
  rw [hu]
  change _ ≫ (_ ≫ w (u ⊗ z) ≫ _) ≫ _ =
    _ ≫ (_ ≫ w (x ⊗ c, d) ≫ _) ≫ _
  rw [hw]
  refine map_conj_congr P ?_ ?_
  · refine Prod.ext ?_ ?_
    · change x ◁ 𝟙 _ ≫ (α_ x c _).inv ≫ 𝟙 _ ▷ _ = (α_ x c _).inv ≫ 𝟙 _
      simp
    · change 𝟙_ D ◁ (ρ_ d).inv ≫ (α_ _ d _).inv ≫ (λ_ d).hom ▷ _ = (λ_ d).hom ≫ (ρ_ d).inv
      monoidal
  · refine Prod.ext ?_ ?_
    · change 𝟙 _ ▷ _ ≫ (α_ x c _).hom ≫ x ◁ (ρ_ c).hom = (ρ_ _).hom ≫ 𝟙 _
      simp
    · change (λ_ d).inv ▷ _ ≫ (α_ _ d _).hom ≫ 𝟙_ D ◁ ((G.obj b).2.β d).inv =
        ((G.obj b).2.β d).inv ≫ (λ_ _).inv
      have e₁ : ∀ {a a' : D} (f : d ⊗ a ⟶ a'),
          (λ_ d).inv ▷ a ≫ (α_ _ d a).hom ≫ 𝟙_ D ◁ f = f ≫ (λ_ a').inv := fun f ↦ by simp
      exact e₁ _

omit [MonoidalCategory B] in
/-- The balancing commutes with tensoring by an object of the second factor on the right. -/
theorem middleBalance_whiskerRight (h : MiddleCrosses θ) (c : C) (b : B) (d y : D) :
    δ P (c ⊗ (F.obj b).1, d) (𝟙_ C, y) ≫ (middleBalance θ c b d).hom ▷ P.obj (𝟙_ C, y) ≫
        μ P (c, (G.obj b).1 ⊗ d) (𝟙_ C, y) =
      P.map ((ρ_ (c ⊗ (F.obj b).1)).hom ×ₘ 𝟙 (d ⊗ y)) ≫ (middleBalance θ c b (d ⊗ y)).hom ≫
        P.map ((ρ_ c).inv ×ₘ (α_ (G.obj b).1 d y).inv) := by
  let l : B → C × D := fun b ↦ ((F.obj b).1, 𝟙_ D)
  let r : B → C × D := fun b ↦ (𝟙_ C, (G.obj b).1)
  let w := fun z : C × D ↦ whiskeredMiddle (l := l) (r := r) P (fun b ↦ θ.hom.app b) z b
  let u : C × D := (𝟙_ C, y)
  let z : C × D := (c, d)
  let e : z ⊗ u ⟶ (c, d ⊗ y) := (ρ_ c).hom ×ₘ 𝟙 (d ⊗ y)
  let e' : (c, d ⊗ y) ⟶ z ⊗ u := (ρ_ c).inv ×ₘ 𝟙 (d ⊗ y)
  have hee : e ≫ e' = 𝟙 _ := Prod.ext (ρ_ c).hom_inv_id (Category.comp_id _)
  have hw : w (z ⊗ u) = P.map (e ▷ l b) ≫ w (c, d ⊗ y) ≫ P.map (e' ▷ r b) :=
    whiskeredMiddle_congr (l := l) (r := r) P (fun b ↦ θ.hom.app b) e e' hee b
  have hu := whiskerRight_whiskeredMiddle (l := l) (r := r)
    (κ := fun b y ↦ ((F.obj b).2.β y.1).hom ×ₘ ((𝟙_ (DrinfeldCenter D)).2.β y.2).hom)
    (κ' := fun b y ↦ ((𝟙_ (DrinfeldCenter C)).2.β y.1).inv ×ₘ ((G.obj b).2.β y.2).inv) h z b u
  rw [middleBalance_eq_whiskeredMiddle h, middleBalance_eq_whiskeredMiddle h]
  refine (whiskerRight_conj P u (x₂ := z ⊗ l b) (x₃ := z ⊗ r b) _ (w z) _).trans ?_
  rw [hu]
  change _ ≫ (_ ≫ w (z ⊗ u) ≫ _) ≫ _ =
    _ ≫ (_ ≫ w (c, d ⊗ y) ≫ _) ≫ _
  rw [hw]
  refine map_conj_congr P ?_ ?_
  · refine Prod.ext ?_ ?_
    · change 𝟙 _ ▷ _ ≫ ((α_ c _ _).hom ≫ c ◁ ((F.obj b).2.β (𝟙_ C)).hom ≫ (α_ c _ _).inv) ≫
        (ρ_ c).hom ▷ _ = (ρ_ _).hom ≫ 𝟙 _
      rw [DrinfeldCenter.halfBraiding_unit]
      monoidal
    · change (ρ_ d).inv ▷ y ≫ ((α_ d _ y).hom ≫ d ◁ ((λ_ y).hom ≫ (ρ_ y).inv) ≫ (α_ d y _).inv) ≫
        𝟙 _ ▷ _ = 𝟙 _ ≫ (ρ_ _).inv
      monoidal
  · refine Prod.ext ?_ ?_
    · change (ρ_ c).inv ▷ _ ≫ ((α_ c _ _).hom ≫ c ◁ ((ρ_ (𝟙_ C)).hom ≫ (λ_ _).inv) ≫
        (α_ c _ _).inv) ≫ (ρ_ c).hom ▷ _ = (ρ_ c).hom ≫ (ρ_ c).inv
      monoidal
    · change 𝟙 _ ▷ _ ≫ ((α_ d y _).hom ≫ d ◁ ((G.obj b).2.β y).inv ≫ (α_ d _ y).inv) ≫
        ((G.obj b).2.β d).inv ▷ y = ((G.obj b).2.β (d ⊗ y)).inv ≫ (α_ _ d y).inv
      rw [id_whiskerRight, Category.id_comp, ← cancel_epi ((G.obj b).2.β (d ⊗ y)).hom,
        Iso.hom_inv_id_assoc, HalfBraiding.monoidal]
      simp

end Canon
