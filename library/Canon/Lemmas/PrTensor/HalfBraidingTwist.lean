/-
Families of isomorphisms `F (p) ⊗ m ≅ m ⊗ F (p)` that satisfy the axioms of a centered
structure, for a monoidal functor `F` to the Drinfeld centre of a monoidal category.
-/
import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Centered structures on a monoidal category over itself

Let `C` be a monoidal category and `F : P ⥤ Center C` a monoidal functor to its Drinfeld
centre, so that every object `F (p)` has a half-braiding `F (p) ⊗ m ≅ m ⊗ F (p)`. A family of
isomorphisms `e p m : F (p) ⊗ m ≅ m ⊗ F (p)`, natural in both variables, that satisfies the
three axioms of a centered structure on `C` as a bimodule category over itself,

1. `e p (c ⊗ m)` is the half-braiding of `F (p)` with `c` followed by `c ⊗ e p m`,
2. `e p (m ⊗ d)` is `e p m ⊗ d` followed by the half-braiding of `F (p)` with `d`,
3. `e (p ⊗ q) m` is `F (p) ⊗ e q m` followed by `e p m ⊗ F (q)`,

is the family of half-braidings precomposed with a unique monoidal natural automorphism `θ`
of `F`: `e p m = (θ_p ⊗ m) ≫ β_{F (p), m}`, where `θ_p` is `e p 𝟙` between the unit
isomorphisms `F (p) ≅ F (p) ⊗ 𝟙` and `𝟙 ⊗ F (p) ≅ F (p)`.

## Main results

* `PrTensorLemmas.eq_whiskerRight_comp_halfBraiding`,
  `PrTensorLemmas.eq_halfBraiding_comp_whiskerLeft`: axioms (2) and (1) determine the family
  at one object of the centre from its value at the unit object.
* `PrTensorLemmas.centerEndOfCentering`: the resulting endomorphism in the centre.
* `PrTensorLemmas.unit_comp_app_of_tensor`: a natural endomorphism of a monoidal functor
  that is invertible at the unit and compatible with the tensorator there is compatible with
  the unit.
* `PrTensorLemmas.exists_iso_eq_whiskerRight_comp_halfBraiding`: the classification.
* `PrTensorLemmas.natTrans_ext_of_whiskerRight_comp_halfBraiding`: the automorphism is
  unique.
-/

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe v₁ v₂ u₁ u₂

section Single

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] (X : Center C)
  (e : ∀ m : C, X.1 ⊗ m ⟶ m ⊗ X.1)

/-- A family of morphisms `e m : X ⊗ m ⟶ m ⊗ X`, for an object `X` of the centre, that is
natural in `m` and satisfies axiom (2) of a centered structure is the half-braiding of `X`
precomposed with the endomorphism `ρ⁻¹ ≫ e 𝟙 ≫ λ` of `X`. -/
theorem eq_whiskerRight_comp_halfBraiding
    (hnat : ∀ {m m' : C} (g : m ⟶ m'), (X.1 ◁ g) ≫ e m' = e m ≫ (g ▷ X.1))
    (hright : ∀ m d : C, e (m ⊗ d) = (α_ X.1 m d).inv ≫ (e m ▷ d) ≫ (α_ m X.1 d).hom ≫
      (m ◁ (X.2.β d).hom) ≫ (α_ m d X.1).inv) (m : C) :
    e m = (((ρ_ X.1).inv ≫ e (𝟙_ C) ≫ (λ_ X.1).hom) ▷ m) ≫ (X.2.β m).hom := by
  have h1 := hnat (λ_ m).inv
  have h2 := hright (𝟙_ C) m
  have h3 : e m = (X.1 ◁ (λ_ m).inv) ≫ e (𝟙_ C ⊗ m) ≫ ((λ_ m).hom ▷ X.1) := by
    rw [reassoc_of% h1, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, Category.comp_id]
  rw [h3, h2]
  simp

/-- A family of morphisms `e m : X ⊗ m ⟶ m ⊗ X`, for an object `X` of the centre, that is
natural in `m` and satisfies axiom (1) of a centered structure is the half-braiding of `X`
followed by the endomorphism `ρ⁻¹ ≫ e 𝟙 ≫ λ` of `X`. -/
theorem eq_halfBraiding_comp_whiskerLeft
    (hnat : ∀ {m m' : C} (g : m ⟶ m'), (X.1 ◁ g) ≫ e m' = e m ≫ (g ▷ X.1))
    (hleft : ∀ c m : C, e (c ⊗ m) = (α_ X.1 c m).inv ≫ ((X.2.β c).hom ▷ m) ≫
      (α_ c X.1 m).hom ≫ (c ◁ e m) ≫ (α_ c m X.1).inv) (c : C) :
    e c = (X.2.β c).hom ≫ (c ◁ ((ρ_ X.1).inv ≫ e (𝟙_ C) ≫ (λ_ X.1).hom)) := by
  have h1 := hnat (ρ_ c).inv
  have h2 := hleft c (𝟙_ C)
  have h3 : e c = (X.1 ◁ (ρ_ c).inv) ≫ e (c ⊗ 𝟙_ C) ≫ ((ρ_ c).hom ▷ X.1) := by
    rw [reassoc_of% h1, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, Category.comp_id]
  rw [h3, h2]
  simp

/-- The endomorphism `ρ⁻¹ ≫ e 𝟙 ≫ λ` of an object `X` of the centre, for a family of
morphisms `e m : X ⊗ m ⟶ m ⊗ X` that is natural in `m` and satisfies axioms (1) and (2) of a
centered structure: it commutes with the half-braiding of `X`. -/
def centerEndOfCentering
    (hnat : ∀ {m m' : C} (g : m ⟶ m'), (X.1 ◁ g) ≫ e m' = e m ≫ (g ▷ X.1))
    (hleft : ∀ c m : C, e (c ⊗ m) = (α_ X.1 c m).inv ≫ ((X.2.β c).hom ▷ m) ≫
      (α_ c X.1 m).hom ≫ (c ◁ e m) ≫ (α_ c m X.1).inv)
    (hright : ∀ m d : C, e (m ⊗ d) = (α_ X.1 m d).inv ≫ (e m ▷ d) ≫ (α_ m X.1 d).hom ≫
      (m ◁ (X.2.β d).hom) ≫ (α_ m d X.1).inv) : X ⟶ X where
  f := (ρ_ X.1).inv ≫ e (𝟙_ C) ≫ (λ_ X.1).hom
  comm U := by
    rw [← eq_whiskerRight_comp_halfBraiding X e hnat hright U,
      ← eq_halfBraiding_comp_whiskerLeft X e hnat hleft U]

end Single

section UnitOfTensor

variable {P : Type u₂} [Category.{v₂} P] [MonoidalCategory P] {D : Type u₁} [Category.{v₁} D]
  [MonoidalCategory D] (F : P ⥤ D) [F.Monoidal]

/-- A natural endomorphism of a monoidal functor that is invertible at the unit and
compatible with the tensorator at the unit is compatible with the unit morphism. -/
theorem unit_comp_app_of_tensor (θ : F ⟶ F) [IsIso (θ.app (𝟙_ P))]
    (h : μ F (𝟙_ P) (𝟙_ P) ≫ θ.app (𝟙_ P ⊗ 𝟙_ P) =
      (θ.app (𝟙_ P) ⊗ₘ θ.app (𝟙_ P)) ≫ μ F (𝟙_ P) (𝟙_ P)) :
    ε F ≫ θ.app (𝟙_ P) = ε F := by
  have h1 := Functor.LaxMonoidal.left_unitality F (𝟙_ P)
  have h2 := θ.naturality (λ_ (𝟙_ P)).hom
  have h3 := leftUnitor_naturality (θ.app (𝟙_ P))
  -- the two composites agree after whiskering with `F 𝟙`
  have key : (𝟙_ D ◁ θ.app (𝟙_ P)) ≫ ((ε F ≫ θ.app (𝟙_ P)) ▷ F.obj (𝟙_ P)) ≫
      μ F (𝟙_ P) (𝟙_ P) ≫ F.map (λ_ (𝟙_ P)).hom =
      (𝟙_ D ◁ θ.app (𝟙_ P)) ≫ (ε F ▷ F.obj (𝟙_ P)) ≫ μ F (𝟙_ P) (𝟙_ P) ≫
        F.map (λ_ (𝟙_ P)).hom := by
    have k0 : (𝟙_ D ◁ θ.app (𝟙_ P)) ≫ ((ε F ≫ θ.app (𝟙_ P)) ▷ F.obj (𝟙_ P)) =
        (ε F ▷ F.obj (𝟙_ P)) ≫ (θ.app (𝟙_ P) ⊗ₘ θ.app (𝟙_ P)) := by
      rw [whisker_exchange, tensorHom_def, comp_whiskerRight, Category.assoc]
    rw [reassoc_of% k0, ← reassoc_of% h, ← h2, ← h1, h3, h1]
    simp only [Category.assoc]
  have key2 : (ε F ≫ θ.app (𝟙_ P)) ▷ F.obj (𝟙_ P) = ε F ▷ F.obj (𝟙_ P) := by
    have hiso : IsIso (μ F (𝟙_ P) (𝟙_ P) ≫ F.map (λ_ (𝟙_ P)).hom) := inferInstance
    have k1 := (cancel_epi (𝟙_ D ◁ θ.app (𝟙_ P))).1 key
    exact (cancel_mono (μ F (𝟙_ P) (𝟙_ P) ≫ F.map (λ_ (𝟙_ P)).hom)).1 (by simpa using k1)
  -- whiskering with `F 𝟙 ≅ 𝟙` is faithful
  have e1 := whisker_exchange (ε F ≫ θ.app (𝟙_ P)) (η F)
  have e2 := whisker_exchange (ε F) (η F)
  rw [key2] at e1
  have e3 : (ε F ≫ θ.app (𝟙_ P)) ▷ 𝟙_ D = ε F ▷ 𝟙_ D := by
    exact (cancel_epi (𝟙_ D ◁ η F)).1 (e1.trans e2.symm)
  have r1 := rightUnitor_naturality (ε F ≫ θ.app (𝟙_ P))
  have r2 := rightUnitor_naturality (ε F)
  rw [e3] at r1
  exact (cancel_epi (ρ_ (𝟙_ D)).hom).1 (r1.symm.trans r2)

end UnitOfTensor

section Functor

variable {P : Type u₂} [Category.{v₂} P] [MonoidalCategory P] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] (F : P ⥤ Center C) [F.Monoidal]

omit [MonoidalCategory P] [F.Monoidal] [MonoidalCategory C] in
/-- Conjugating an endomorphism `s` by a morphism `d` with a retraction `mu`: the conjugate
`d ≫ s ≫ mu` is intertwined with `s` by `d` and by `mu`. -/
theorem comp_comp_comp_of_section {x y : C} (d : x ⟶ y) (mu : y ⟶ x) (h : mu ≫ d = 𝟙 y)
    (s : y ⟶ y) : (d ≫ s ≫ mu) ≫ d = d ≫ s ∧ mu ≫ d ≫ s ≫ mu = s ≫ mu := by
  constructor
  · rw [Category.assoc, Category.assoc, h, Category.comp_id]
  · rw [reassoc_of% h]

omit [MonoidalCategory P] [F.Monoidal] in
/-- Whiskering with the unit object is faithful. -/
theorem eq_of_whiskerRight_tensorUnit_eq {x y : C} {f g : x ⟶ y}
    (h : f ▷ 𝟙_ C = g ▷ 𝟙_ C) : f = g := by
  simpa using h

omit [MonoidalCategory P] [F.Monoidal] in
/-- Two natural endomorphisms of a functor to the centre that twist the half-braidings with
the unit object in the same way are equal. -/
theorem natTrans_ext_of_whiskerRight_comp_halfBraiding (θ θ' : F ⟶ F)
    (h : ∀ p : P, ((θ.app p).f ▷ 𝟙_ C) ≫ ((F.obj p).2.β (𝟙_ C)).hom =
      ((θ'.app p).f ▷ 𝟙_ C) ≫ ((F.obj p).2.β (𝟙_ C)).hom) : θ = θ' := by
  ext p
  exact eq_of_whiskerRight_tensorUnit_eq ((cancel_mono ((F.obj p).2.β (𝟙_ C)).hom).1 (h p))

omit [MonoidalCategory P] [F.Monoidal] in
/-- Precomposing the composite of axiom (3) of a centered structure with an endomorphism
`θ₁₂` that a morphism `d : x ⟶ y₁ ⊗ y₂` intertwines with `θ₁ ⊗ θ₂` is precomposing its two
inner morphisms with `θ₂` and `θ₁`. -/
theorem whiskerRight_comp_tensor_composite {x y₁ y₂ z m n₁ n₂ : C} (d : x ⟶ y₁ ⊗ y₂)
    (θ₁₂ : x ⟶ x) (θ₁ : y₁ ⟶ y₁) (θ₂ : y₂ ⟶ y₂) (h : θ₁₂ ≫ d = d ≫ (θ₁ ⊗ₘ θ₂))
    (e₂ : y₂ ⊗ m ⟶ m ⊗ z) (e₁ : y₁ ⊗ m ⟶ n₁) (r : n₁ ⊗ z ⟶ n₂) :
    (θ₁₂ ▷ m) ≫ (d ▷ m) ≫ (α_ y₁ y₂ m).hom ≫ (y₁ ◁ e₂) ≫ (α_ y₁ m z).inv ≫ (e₁ ▷ z) ≫ r =
      (d ▷ m) ≫ (α_ y₁ y₂ m).hom ≫ (y₁ ◁ ((θ₂ ▷ m) ≫ e₂)) ≫ (α_ y₁ m z).inv ≫
        (((θ₁ ▷ m) ≫ e₁) ▷ z) ≫ r := by
  have a1 : ((θ₁ ⊗ₘ θ₂) ▷ m) ≫ (α_ y₁ y₂ m).hom =
      (α_ y₁ y₂ m).hom ≫ (θ₁ ▷ (y₂ ⊗ m)) ≫ (y₁ ◁ (θ₂ ▷ m)) := by
    simp [tensorHom_def]
  have a2 : (θ₁ ▷ (y₂ ⊗ m)) ≫ (y₁ ◁ ((θ₂ ▷ m) ≫ e₂)) =
      (y₁ ◁ ((θ₂ ▷ m) ≫ e₂)) ≫ (θ₁ ▷ (m ⊗ z)) :=
    (whisker_exchange θ₁ ((θ₂ ▷ m) ≫ e₂)).symm
  have a3 : (θ₁ ▷ (m ⊗ z)) ≫ (α_ y₁ m z).inv = (α_ y₁ m z).inv ≫ ((θ₁ ▷ m) ▷ z) := by
    simp
  rw [← comp_whiskerRight_assoc, h, comp_whiskerRight_assoc, reassoc_of% a1,
    ← whiskerLeft_comp_assoc, reassoc_of% a2, reassoc_of% a3, ← comp_whiskerRight_assoc]

/-- The half-braiding of the image of a tensor product under a monoidal functor to the
centre, through the half-braidings of the images of the factors. -/
theorem halfBraiding_tensor_eq (p q : P) (m : C) :
    ((F.obj (p ⊗ q)).2.β m).hom =
      ((δ F p q).f ▷ m) ≫ (α_ (F.obj p).1 (F.obj q).1 m).hom ≫
        ((F.obj p).1 ◁ ((F.obj q).2.β m).hom) ≫ (α_ (F.obj p).1 m (F.obj q).1).inv ≫
          (((F.obj p).2.β m).hom ▷ (F.obj q).1) ≫ (α_ m (F.obj p).1 (F.obj q).1).hom ≫
            (m ◁ (μ F p q).f) := by
  have h := (δ F p q).comm m
  have hμ : (δ F p q).f ≫ (μ F p q).f = 𝟙 _ := by
    rw [← Center.comp_f, Functor.Monoidal.δ_μ]
    rfl
  calc ((F.obj (p ⊗ q)).2.β m).hom
      = ((F.obj (p ⊗ q)).2.β m).hom ≫ (m ◁ (δ F p q).f) ≫ (m ◁ (μ F p q).f) := by
        rw [← MonoidalCategory.whiskerLeft_comp, hμ]
        simp
    _ = ((δ F p q).f ▷ m) ≫ ((F.obj p ⊗ F.obj q).2.β m).hom ≫ (m ◁ (μ F p q).f) := by
        rw [← Category.assoc, ← h, Category.assoc]
    _ = _ := by
        simp [Center.tensor_β]

/-- Classification of the centered structures relative to a monoidal functor `F` to the
centre of a monoidal category `C`: a family of isomorphisms `F (p) ⊗ m ≅ m ⊗ F (p)` that is
natural in both variables and satisfies the three axioms of a centered structure on `C` as a
bimodule category over itself is the family of half-braidings of `F`, precomposed with a
monoidal natural automorphism of `F`. -/
theorem exists_iso_eq_whiskerRight_comp_halfBraiding
    (e : ∀ (p : P) (m : C), (F.obj p).1 ⊗ m ≅ m ⊗ (F.obj p).1)
    (hnat : ∀ {p p' : P} {m m' : C} (f : p ⟶ p') (g : m ⟶ m'),
      ((F.map f).f ⊗ₘ g) ≫ (e p' m').hom = (e p m).hom ≫ (g ⊗ₘ (F.map f).f))
    (hleft : ∀ (p : P) (c m : C), (e p (c ⊗ m)).hom =
      (α_ (F.obj p).1 c m).inv ≫ (((F.obj p).2.β c).hom ▷ m) ≫ (α_ c (F.obj p).1 m).hom ≫
        (c ◁ (e p m).hom) ≫ (α_ c m (F.obj p).1).inv)
    (hright : ∀ (p : P) (m d : C), (e p (m ⊗ d)).hom =
      (α_ (F.obj p).1 m d).inv ≫ ((e p m).hom ▷ d) ≫ (α_ m (F.obj p).1 d).hom ≫
        (m ◁ ((F.obj p).2.β d).hom) ≫ (α_ m d (F.obj p).1).inv)
    (htensor : ∀ (p q : P) (m : C), (e (p ⊗ q) m).hom =
      ((δ F p q).f ▷ m) ≫ (α_ (F.obj p).1 (F.obj q).1 m).hom ≫
        ((F.obj p).1 ◁ (e q m).hom) ≫ (α_ (F.obj p).1 m (F.obj q).1).inv ≫
          ((e p m).hom ▷ (F.obj q).1) ≫ (α_ m (F.obj p).1 (F.obj q).1).hom ≫
            (m ◁ (μ F p q).f)) :
    ∃ θ : F ≅ F, NatTrans.IsMonoidal θ.hom ∧ ∀ (p : P) (m : C),
      (e p m).hom = ((θ.hom.app p).f ▷ m) ≫ ((F.obj p).2.β m).hom := by
  have hnat_m : ∀ (p : P) {m m' : C} (g : m ⟶ m'),
      ((F.obj p).1 ◁ g) ≫ (e p m').hom = (e p m).hom ≫ (g ▷ (F.obj p).1) := by
    intro p m m' g
    have h := hnat (𝟙 p) g
    rw [CategoryTheory.Functor.map_id] at h
    simpa using h
  have hnat_p : ∀ {p p' : P} (f : p ⟶ p') (m : C),
      ((F.map f).f ▷ m) ≫ (e p' m).hom = (e p m).hom ≫ (m ◁ (F.map f).f) := by
    intro p p' f m
    simpa using hnat f (𝟙 m)
  obtain ⟨t, ht, htf⟩ : ∃ t : ∀ p : P, F.obj p ⟶ F.obj p,
      (∀ (p : P) (m : C), (e p m).hom = ((t p).f ▷ m) ≫ ((F.obj p).2.β m).hom) ∧
        ∀ p : P, (t p).f = (ρ_ (F.obj p).1).inv ≫ (e p (𝟙_ C)).hom ≫ (λ_ (F.obj p).1).hom :=
    ⟨fun p => centerEndOfCentering (F.obj p) (fun m => (e p m).hom) (hnat_m p) (hleft p)
        (hright p),
      fun p m => eq_whiskerRight_comp_halfBraiding (F.obj p) (fun m => (e p m).hom) (hnat_m p)
        (hright p) m,
      fun p => rfl⟩
  have hiso : ∀ p : P, IsIso (t p).f := by
    intro p
    rw [htf]
    infer_instance
  have hnatθ : ∀ {p p' : P} (f : p ⟶ p'), F.map f ≫ t p' = t p ≫ F.map f := by
    intro p p' f
    ext
    have h := hnat_p f (𝟙_ C)
    rw [Center.comp_f, Center.comp_f, htf, htf, rightUnitor_inv_naturality_assoc,
      reassoc_of% h, leftUnitor_naturality]
    simp only [Category.assoc]
  have htens : ∀ p q : P, μ F p q ≫ t (p ⊗ q) = (t p ⊗ₘ t q) ≫ μ F p q := by
    intro p q
    have hμδ : (μ F p q).f ≫ (δ F p q).f = 𝟙 _ := by
      rw [← Center.comp_f, Functor.Monoidal.μ_δ]
      rfl
    obtain ⟨θ', hθ'⟩ : ∃ θ' : (F.obj (p ⊗ q)).1 ⟶ (F.obj (p ⊗ q)).1,
        θ' = (δ F p q).f ≫ ((t p).f ⊗ₘ (t q).f) ≫ (μ F p q).f := ⟨_, rfl⟩
    have hconj := comp_comp_comp_of_section (δ F p q).f (μ F p q).f hμδ ((t p).f ⊗ₘ (t q).f)
    have hθ'δ : θ' ≫ (δ F p q).f = (δ F p q).f ≫ ((t p).f ⊗ₘ (t q).f) := by
      rw [hθ']
      exact hconj.1
    have claim : ∀ m : C, (θ' ▷ m) ≫ ((F.obj (p ⊗ q)).2.β m).hom = (e (p ⊗ q) m).hom := by
      intro m
      rw [halfBraiding_tensor_eq F p q m, htensor p q m, ht p m, ht q m]
      exact whiskerRight_comp_tensor_composite (δ F p q).f θ' (t p).f (t q).f hθ'δ _ _ _
    have hθ'eq : (t (p ⊗ q)).f = θ' := by
      have h1 := (claim (𝟙_ C)).trans (ht (p ⊗ q) (𝟙_ C))
      exact (eq_of_whiskerRight_tensorUnit_eq
        ((cancel_mono ((F.obj (p ⊗ q)).2.β (𝟙_ C)).hom).1 h1)).symm
    have h2 : (μ F p q).f ≫ θ' = ((t p).f ⊗ₘ (t q).f) ≫ (μ F p q).f := by
      rw [hθ']
      exact hconj.2
    rw [← hθ'eq] at h2
    ext
    exact h2
  let θ : F ≅ F := NatIso.ofComponents (fun p => Center.isoMk (t p)) (fun f => hnatθ f)
  refine ⟨θ, ?_, fun p m => ht p m⟩
  have hθiso : IsIso (θ.hom.app (𝟙_ P)) := inferInstance
  exact { unit := unit_comp_app_of_tensor F θ.hom (htens (𝟙_ P) (𝟙_ P))
          tensor := htens }

end Functor

end PrTensorLemmas
