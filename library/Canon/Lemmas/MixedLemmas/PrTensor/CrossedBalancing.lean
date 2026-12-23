/-
The balancing of a functor of two variables with the variables exchanged.
-/
import Mathlib.CategoryTheory.Monoidal.Center

/-!
# Balancings with the variables exchanged

Let `F : A ⥤ Z(C)` and `G : A ⥤ Z(D)` be monoidal functors to Drinfeld centres. A balancing of
a functor `B` of two variables along `F` and `G` moves the objects of `A` from the right side of
the first variable to the left side of the second,
`B (c ⊗ F a, d) ≅ B (c, G a ⊗ d)`, naturally and compatibly with the tensor product of `A`
(`MixedLemmas.PrTensor.IsBalancing`).

With the variables exchanged, the objects of `A` have to move from the right side of `d` to the
left side of `c`. They do so by crossing `d` with the inverse half-braiding, moving back with the
inverse balancing, and crossing `c` with the inverse half-braiding
(`MixedLemmas.PrTensor.crossBalancing`). This is a balancing again when `F` and `G` are braided for
opposite braidings of `A` (`MixedLemmas.PrTensor.IsBalancing.crossed`), and doing it twice gives
the first balancing back (`MixedLemmas.PrTensor.crossBalancing_crossBalancing`).
-/

namespace MixedLemmas.PrTensor

open CategoryTheory MonoidalCategory

open Functor.OplaxMonoidal

universe v₁ v₂ v₃ v₄ v₅ u₁ u₂ u₃ u₄ u₅

section Centre

variable {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C]

/-- The inverse half-braiding commutes with the morphisms of the centre. -/
theorem halfBraiding_inv_comm {X X' : Center C} (u : X ⟶ X') (c : C) :
    (X.2.β c).inv ≫ u.f ▷ c = c ◁ u.f ≫ (X'.2.β c).inv := by
  rw [Iso.inv_comp_eq, ← reassoc_of% (u.comm c), Iso.hom_inv_id, Category.comp_id]

/-- The inverse half-braiding is natural in both objects. -/
theorem halfBraiding_inv_naturality {X X' : Center C} (u : X ⟶ X') {c c' : C} (f : c ⟶ c') :
    (f ▷ X.1 ≫ c' ◁ u.f) ≫ (X'.2.β c').inv = (X.2.β c).inv ≫ u.f ▷ c ≫ X'.1 ◁ f := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, Category.assoc, X'.2.naturality,
    reassoc_of% (u.comm c), ← whisker_exchange]

/-- Two half-braided objects `x`, `x'` cross `d` backwards one after the other, `x'` also over
`x`: this is crossing `d` with both at once. -/
theorem halfBraiding_cross_outer {x x' t : C} (b : HalfBraiding x) (b' : HalfBraiding x')
    {d : C} {bt : t ⊗ d ≅ d ⊗ t} {z : t ⟶ x ⊗ x'} {w : t ⟶ x' ⊗ x} (h : z = w ≫ (b'.β x).hom)
    (hw : w ▷ d ≫ (α_ x' x d).hom ≫ x' ◁ (b.β d).hom ≫ (α_ x' d x).inv ≫ (b'.β d).hom ▷ x ≫
      (α_ d x' x).hom = bt.hom ≫ d ◁ w) :
    d ◁ z ≫ (α_ d x x').inv ≫ (b'.β (d ⊗ x)).inv ≫ x' ◁ (b.β d).inv =
      bt.inv ≫ w ▷ d ≫ (α_ x' x d).hom := by
  have h₁ : w ▷ d ≫ (α_ x' x d).hom ≫ x' ◁ (b.β d).hom ≫ (b'.β (d ⊗ x)).hom ≫
      (α_ d x x').hom = bt.hom ≫ d ◁ z := by
    rw [b'.monoidal, h, MonoidalCategory.whiskerLeft_comp, ← reassoc_of% hw]
    simp
  rw [Iso.eq_inv_comp, ← reassoc_of% h₁]
  simp [-HalfBraiding.monoidal]

/-- Two half-braided objects `y'`, `y` cross `c` backwards one after the other, `y` also over
`y'`: this is crossing `c` with both at once. -/
theorem halfBraiding_cross_inner {y y' u : C} (b : HalfBraiding y) (b' : HalfBraiding y')
    {c : C} {bu : u ⊗ c ≅ c ⊗ u} {z : u ⟶ y' ⊗ y} {w : u ⟶ y ⊗ y'} (h : z = w ≫ (b.β y').hom)
    (hw : w ▷ c ≫ (α_ y y' c).hom ≫ y ◁ (b'.β c).hom ≫ (α_ y c y').inv ≫ (b.β c).hom ▷ y' ≫
      (α_ c y y').hom = bu.hom ≫ c ◁ w) :
    c ◁ z ≫ (α_ c y' y).inv ≫ (b'.β c).inv ▷ y ≫ (b.β (y' ⊗ c)).inv =
      bu.inv ≫ w ▷ c ≫ (α_ y y' c).hom := by
  have h₁ : w ▷ c ≫ (α_ y y' c).hom ≫ (b.β (y' ⊗ c)).hom ≫ (b'.β c).hom ▷ y ≫
      (α_ c y' y).hom = bu.hom ≫ c ◁ z := by
    rw [← b.naturality_assoc, b.monoidal, h, MonoidalCategory.whiskerLeft_comp, ← reassoc_of% hw]
    simp
  rw [Iso.eq_inv_comp, ← reassoc_of% h₁]
  simp [-HalfBraiding.monoidal, -HalfBraiding.naturality]

end Centre

variable {A : Type u₁} [Category.{v₁} A] {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C]
  {D : Type u₃} [Category.{v₃} D] [MonoidalCategory D] {L : Type u₄} [Category.{v₄} L]

section Central

variable [MonoidalCategory A]

/-- The inverse tensorator of a functor to the Drinfeld centre, between objects of the category. -/
def centralδ (F : A ⥤ Center C) [F.Monoidal] (a a' : A) :
    (F.obj (a ⊗ a')).1 ⟶ (F.obj a).1 ⊗ (F.obj a').1 :=
  (δ F a a').f

/-- The inverse unit constraint of a functor to the Drinfeld centre, between objects of the
category. -/
def centralη (F : A ⥤ Center C) [F.Monoidal] : (F.obj (𝟙_ A)).1 ⟶ 𝟙_ C :=
  (η F).f

/-- Crossing `d` backwards with `F a'` after `F a` is crossing it with `F (a ⊗ a')`, when `F`
carries `b` to the inverse of the braiding of `F a'` and `F a`. -/
theorem centralδ_cross_outer (F : A ⥤ Center C) [F.Monoidal] {a a' : A} (b : a ⊗ a' ⟶ a' ⊗ a)
    (hb : δ F a a' = F.map b ≫ δ F a' a ≫ (β_ (F.obj a') (F.obj a)).hom) (d : C) :
    d ◁ centralδ F a a' ≫ (α_ d (F.obj a).1 (F.obj a').1).inv ≫
        ((F.obj a').2.β (d ⊗ (F.obj a).1)).inv ≫ (F.obj a').1 ◁ ((F.obj a).2.β d).inv =
      ((F.obj (a ⊗ a')).2.β d).inv ≫ (F.map b).f ▷ d ≫ centralδ F a' a ▷ d ≫
        (α_ (F.obj a').1 (F.obj a).1 d).hom := by
  rw [← comp_whiskerRight_assoc]
  refine halfBraiding_cross_outer (F.obj a).2 (F.obj a').2 ?_ ?_
  · rw [Category.assoc]
    exact congrArg Center.Hom.f hb
  · exact (F.map b ≫ δ F a' a).comm d

/-- Crossing `c` backwards with `F a'` and then `F a` is crossing it with `F (a' ⊗ a)`, when `F`
carries `b` to the inverse of the braiding of `F a` and `F a'`. -/
theorem centralδ_cross_inner (F : A ⥤ Center C) [F.Monoidal] {a a' : A} (b : a' ⊗ a ⟶ a ⊗ a')
    (hb : δ F a' a = F.map b ≫ δ F a a' ≫ (β_ (F.obj a) (F.obj a')).hom) (c : C) :
    c ◁ centralδ F a' a ≫ (α_ c (F.obj a').1 (F.obj a).1).inv ≫
        ((F.obj a').2.β c).inv ▷ (F.obj a).1 ≫ ((F.obj a).2.β ((F.obj a').1 ⊗ c)).inv =
      ((F.obj (a' ⊗ a)).2.β c).inv ≫ (F.map b).f ▷ c ≫ centralδ F a a' ▷ c ≫
        (α_ (F.obj a).1 (F.obj a').1 c).hom := by
  rw [← comp_whiskerRight_assoc]
  refine halfBraiding_cross_inner (F.obj a).2 (F.obj a').2 ?_ ?_
  · rw [Category.assoc]
    exact congrArg Center.Hom.f hb
  · exact (F.map b ≫ δ F a a').comm c

/-- Crossing `c` backwards with the unit object. -/
theorem centralη_cross (F : A ⥤ Center C) [F.Monoidal] (c : C) :
    ((F.obj (𝟙_ A)).2.β c).inv ≫ centralη F ▷ c ≫ (λ_ c).hom = c ◁ centralη F ≫ (ρ_ c).hom := by
  have h : centralη F ▷ c ≫ (λ_ c).hom ≫ (ρ_ c).inv =
      ((F.obj (𝟙_ A)).2.β c).hom ≫ c ◁ centralη F :=
    (η F).comm c
  rw [Iso.inv_comp_eq, ← reassoc_of% h, Iso.inv_hom_id, Category.comp_id]

/-- The isomorphisms `e : B (c ⊗ F a, d) ≅ B (c, G a ⊗ d)` are a balancing of the functor `B` of
two variables along the monoidal functors `F` and `G` to the Drinfeld centres: they are natural
and compatible with the tensor product and the unit object of `A`. -/
structure IsBalancing (F : A ⥤ Center C) [F.Monoidal] (G : A ⥤ Center D) [G.Monoidal]
    (B : C ⥤ D ⥤ L)
    (e : ∀ (c : C) (a : A) (d : D),
      (B.obj (c ⊗ (F.obj a).1)).obj d ≅ (B.obj c).obj ((G.obj a).1 ⊗ d)) : Prop where
  /-- The isomorphisms are natural in the three variables. -/
  naturality {c c' : C} {a a' : A} {d d' : D} (f : c ⟶ c') (g : a ⟶ a') (h : d ⟶ d') :
    (B.map (f ▷ (F.obj a).1 ≫ c' ◁ (F.map g).f)).app d ≫
        (B.obj (c' ⊗ (F.obj a').1)).map h ≫ (e c' a' d').hom =
      (e c a d).hom ≫ (B.map f).app ((G.obj a).1 ⊗ d) ≫
        (B.obj c').map ((G.map g).f ▷ d ≫ (G.obj a').1 ◁ h)
  /-- Moving `a ⊗ a'` is moving `a'` and then `a`. -/
  pentagon (c : C) (a a' : A) (d : D) :
    (B.map (c ◁ centralδ F a a' ≫ (α_ c (F.obj a).1 (F.obj a').1).inv)).app d ≫
        (e (c ⊗ (F.obj a).1) a' d).hom ≫ (e c a ((G.obj a').1 ⊗ d)).hom =
      (e c (a ⊗ a') d).hom ≫
        (B.obj c).map (centralδ G a a' ▷ d ≫ (α_ (G.obj a).1 (G.obj a').1 d).hom)
  /-- Moving the unit object does nothing. -/
  triangle (c : C) (d : D) :
    (e c (𝟙_ A) d).hom ≫ (B.obj c).map (centralη G ▷ d ≫ (λ_ d).hom) =
      (B.map (c ◁ centralη F ≫ (ρ_ c).hom)).app d

end Central

variable {F : A ⥤ Center C} {G : A ⥤ Center D} {B : C ⥤ D ⥤ L}

/-- The isomorphisms `B (c, d ⊗ G a) ≅ B (F a ⊗ c, d)` out of `B (c ⊗ F a, d) ≅ B (c, G a ⊗ d)`:
`a` crosses `d`, moves to `c` and crosses `c`. -/
def crossBalancing (e : ∀ (c : C) (a : A) (d : D),
      (B.obj (c ⊗ (F.obj a).1)).obj d ≅ (B.obj c).obj ((G.obj a).1 ⊗ d)) (d : D) (a : A) (c : C) :
    (B.flip.obj (d ⊗ (G.obj a).1)).obj c ≅ (B.flip.obj d).obj ((F.obj a).1 ⊗ c) :=
  (B.obj c).mapIso ((G.obj a).2.β d).symm ≪≫ (e c a d).symm ≪≫
    (B.mapIso ((F.obj a).2.β c).symm).app d

/-- The crossed isomorphism, written out. -/
theorem crossBalancing_hom (e : ∀ (c : C) (a : A) (d : D),
      (B.obj (c ⊗ (F.obj a).1)).obj d ≅ (B.obj c).obj ((G.obj a).1 ⊗ d)) (d : D) (a : A) (c : C) :
    (crossBalancing e d a c).hom = (B.obj c).map ((G.obj a).2.β d).inv ≫ (e c a d).inv ≫
      (B.map ((F.obj a).2.β c).inv).app d :=
  rfl

/-- Exchanging the variables twice gives the first isomorphisms back. -/
theorem crossBalancing_crossBalancing (e : ∀ (c : C) (a : A) (d : D),
      (B.obj (c ⊗ (F.obj a).1)).obj d ≅ (B.obj c).obj ((G.obj a).1 ⊗ d)) (c : C) (a : A) (d : D) :
    crossBalancing (B := B.flip) (crossBalancing e) c a d = e c a d := by
  ext
  simp [crossBalancing]

/-- Exchanging the variables commutes with composition with a functor. -/
theorem crossBalancing_mapIso {L' : Type u₅} [Category.{v₅} L'] (H : L ⥤ L')
    (e : ∀ (c : C) (a : A) (d : D),
      (B.obj (c ⊗ (F.obj a).1)).obj d ≅ (B.obj c).obj ((G.obj a).1 ⊗ d)) (d : D) (a : A) (c : C) :
    crossBalancing (B := B ⋙ (Functor.whiskeringRight D L L').obj H)
      (fun c a d => H.mapIso (e c a d)) d a c = H.mapIso (crossBalancing e d a c) := by
  ext
  simp [crossBalancing]

/-- A transformation that commutes with two families of isomorphisms commutes with the families
of the exchanged variables. -/
theorem crossBalancing_comm {B' : C ⥤ D ⥤ L} {e : ∀ (c : C) (a : A) (d : D),
      (B.obj (c ⊗ (F.obj a).1)).obj d ≅ (B.obj c).obj ((G.obj a).1 ⊗ d)}
    {e' : ∀ (c : C) (a : A) (d : D),
      (B'.obj (c ⊗ (F.obj a).1)).obj d ≅ (B'.obj c).obj ((G.obj a).1 ⊗ d)} (θ : B ⟶ B')
    (h : ∀ (c : C) (a : A) (d : D), (e c a d).hom ≫ (θ.app c).app ((G.obj a).1 ⊗ d) =
      (θ.app (c ⊗ (F.obj a).1)).app d ≫ (e' c a d).hom) (d : D) (a : A) (c : C) :
    (crossBalancing e d a c).hom ≫ (θ.app ((F.obj a).1 ⊗ c)).app d =
      (θ.app c).app (d ⊗ (G.obj a).1) ≫ (crossBalancing e' d a c).hom := by
  have h' : (e c a d).inv ≫ (θ.app (c ⊗ (F.obj a).1)).app d =
      (θ.app c).app ((G.obj a).1 ⊗ d) ≫ (e' c a d).inv := by
    rw [Iso.inv_comp_eq, reassoc_of% h, Iso.hom_inv_id, Category.comp_id]
  rw [crossBalancing_hom, crossBalancing_hom, Category.assoc, Category.assoc,
    ← NatTrans.comp_app, θ.naturality, NatTrans.comp_app, reassoc_of% h',
    NatTrans.naturality_assoc]

namespace IsBalancing

variable [MonoidalCategory A] [F.Monoidal] [G.Monoidal] {e : ∀ (c : C) (a : A) (d : D),
  (B.obj (c ⊗ (F.obj a).1)).obj d ≅ (B.obj c).obj ((G.obj a).1 ⊗ d)} (he : IsBalancing F G B e)

include he

/-- The inverse balancing is natural in the first variable. -/
theorem inv_left {c c' : C} (f : c ⟶ c') (a : A) (d : D) :
    (e c a d).inv ≫ (B.map (f ▷ (F.obj a).1)).app d =
      (B.map f).app ((G.obj a).1 ⊗ d) ≫ (e c' a d).inv := by
  have h := he.naturality f (𝟙 a) (𝟙 d)
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  simpa using h

/-- The inverse balancing is natural in the object that moves. -/
theorem inv_middle (c : C) {a a' : A} (g : a ⟶ a') (d : D) :
    (e c a d).inv ≫ (B.map (c ◁ (F.map g).f)).app d =
      (B.obj c).map ((G.map g).f ▷ d) ≫ (e c a' d).inv := by
  have h := he.naturality (𝟙 c) g (𝟙 d)
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  simpa using h

/-- The inverse balancing is natural in the second variable. -/
theorem inv_right (c : C) (a : A) {d d' : D} (h : d ⟶ d') :
    (e c a d).inv ≫ (B.obj (c ⊗ (F.obj a).1)).map h =
      (B.obj c).map ((G.obj a).1 ◁ h) ≫ (e c a d').inv := by
  have h := he.naturality (𝟙 c) (𝟙 a) h
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  simpa using h

/-- The isomorphisms of the exchanged variables are natural. -/
theorem crossed_naturality {d d' : D} {a a' : A} {c c' : C} (f : d ⟶ d') (g : a ⟶ a')
    (h : c ⟶ c') :
    (B.flip.map (f ▷ (G.obj a).1 ≫ d' ◁ (G.map g).f)).app c ≫
        (B.flip.obj (d' ⊗ (G.obj a').1)).map h ≫ (crossBalancing e d' a' c').hom =
      (crossBalancing e d a c).hom ≫ (B.flip.map f).app ((F.obj a).1 ⊗ c) ≫
        (B.flip.obj d').map ((F.map g).f ▷ c ≫ (F.obj a').1 ◁ h) := by
  have h₁ := he.naturality h g f
  have h₂ : (B.map h).app ((G.obj a).1 ⊗ d) ≫
      (B.obj c').map ((G.map g).f ▷ d ≫ (G.obj a').1 ◁ f) ≫ (e c' a' d').inv =
      (e c a d).inv ≫ (B.map (h ▷ (F.obj a).1 ≫ c' ◁ (F.map g).f)).app d ≫
        (B.obj (c' ⊗ (F.obj a').1)).map f := by
    rw [Iso.eq_inv_comp, ← reassoc_of% h₁, Iso.hom_inv_id, Category.comp_id]
  rw [crossBalancing_hom, crossBalancing_hom]
  change (B.obj c).map (f ▷ (G.obj a).1 ≫ d' ◁ (G.map g).f) ≫ (B.map h).app _ ≫
      (B.obj c').map ((G.obj a').2.β d').inv ≫ (e c' a' d').inv ≫
        (B.map ((F.obj a').2.β c').inv).app d' =
    ((B.obj c).map ((G.obj a).2.β d).inv ≫ (e c a d).inv ≫ (B.map ((F.obj a).2.β c).inv).app d) ≫
      (B.obj ((F.obj a).1 ⊗ c)).map f ≫ (B.map ((F.map g).f ▷ c ≫ (F.obj a').1 ◁ h)).app d'
  rw [← NatTrans.naturality_assoc, ← Functor.map_comp_assoc, halfBraiding_inv_naturality,
    Functor.map_comp_assoc, NatTrans.naturality_assoc, reassoc_of% h₂, NatTrans.naturality,
    ← NatTrans.comp_app_assoc, ← Functor.map_comp, halfBraiding_inv_naturality, Functor.map_comp,
    NatTrans.comp_app]
  simp only [Category.assoc]
  rw [← NatTrans.naturality]

/-- The isomorphisms of the exchanged variables are compatible with the tensor product. -/
theorem crossed_pentagon {a a' : A} (b : a ⊗ a' ≅ a' ⊗ a)
    (hG : δ G a a' = G.map b.hom ≫ δ G a' a ≫ (β_ (G.obj a') (G.obj a)).hom)
    (hF : δ F a' a = F.map b.inv ≫ δ F a a' ≫ (β_ (F.obj a) (F.obj a')).hom) (d : D) (c : C) :
    (B.flip.map (d ◁ centralδ G a a' ≫ (α_ d (G.obj a).1 (G.obj a').1).inv)).app c ≫
        (crossBalancing e (d ⊗ (G.obj a).1) a' c).hom ≫
          (crossBalancing e d a ((F.obj a').1 ⊗ c)).hom =
      (crossBalancing e d (a ⊗ a') c).hom ≫
        (B.flip.obj d).map (centralδ F a a' ▷ c ≫ (α_ (F.obj a).1 (F.obj a').1 c).hom) := by
  have hp : (B.obj c).map (centralδ G a' a ▷ d ≫ (α_ (G.obj a').1 (G.obj a).1 d).hom) ≫
      (e c a' ((G.obj a).1 ⊗ d)).inv ≫ (e (c ⊗ (F.obj a').1) a d).inv =
        (e c (a' ⊗ a) d).inv ≫
          (B.map (c ◁ centralδ F a' a ≫ (α_ c (F.obj a').1 (F.obj a).1).inv)).app d := by
    have h := he.pentagon c a' a d
    rw [Iso.eq_inv_comp, ← reassoc_of% h]
    simp
  rw [crossBalancing_hom, crossBalancing_hom, crossBalancing_hom]
  change (B.obj c).map (d ◁ centralδ G a a' ≫ (α_ d (G.obj a).1 (G.obj a').1).inv) ≫
      ((B.obj c).map ((G.obj a').2.β (d ⊗ (G.obj a).1)).inv ≫ (e c a' (d ⊗ (G.obj a).1)).inv ≫
        (B.map ((F.obj a').2.β c).inv).app (d ⊗ (G.obj a).1)) ≫
        (B.obj ((F.obj a').1 ⊗ c)).map ((G.obj a).2.β d).inv ≫ (e ((F.obj a').1 ⊗ c) a d).inv ≫
          (B.map ((F.obj a).2.β ((F.obj a').1 ⊗ c)).inv).app d =
    ((B.obj c).map ((G.obj (a ⊗ a')).2.β d).inv ≫ (e c (a ⊗ a') d).inv ≫
      (B.map ((F.obj (a ⊗ a')).2.β c).inv).app d) ≫
        (B.map (centralδ F a a' ▷ c ≫ (α_ (F.obj a).1 (F.obj a').1 c).hom)).app d
  simp only [Category.assoc]
  rw [← NatTrans.naturality_assoc, reassoc_of% he.inv_right c a' ((G.obj a).2.β d).inv,
    ← reassoc_of% he.inv_left ((F.obj a').2.β c).inv a d]
  simp only [← Functor.map_comp_assoc, ← NatTrans.comp_app, ← Functor.map_comp, Category.assoc]
  rw [centralδ_cross_outer G b.hom hG d, Functor.map_comp_assoc, Functor.map_comp_assoc,
    reassoc_of% hp, ← reassoc_of% he.inv_middle c b.hom d]
  simp only [← NatTrans.comp_app, ← Functor.map_comp, Category.assoc]
  rw [centralδ_cross_inner F b.inv hF c, ← reassoc_of% halfBraiding_inv_comm (F.map b.hom) c,
    ← comp_whiskerRight_assoc, ← Center.comp_f, ← Functor.map_comp, Iso.hom_inv_id]
  simp

/-- The isomorphisms of the exchanged variables are compatible with the unit object. -/
theorem crossed_triangle (d : D) (c : C) :
    (crossBalancing e d (𝟙_ A) c).hom ≫ (B.flip.obj d).map (centralη F ▷ c ≫ (λ_ c).hom) =
      (B.flip.map (d ◁ centralη G ≫ (ρ_ d).hom)).app c := by
  rw [crossBalancing_hom]
  change ((B.obj c).map ((G.obj (𝟙_ A)).2.β d).inv ≫ (e c (𝟙_ A) d).inv ≫
      (B.map ((F.obj (𝟙_ A)).2.β c).inv).app d) ≫
        (B.map (centralη F ▷ c ≫ (λ_ c).hom)).app d =
    (B.obj c).map (d ◁ centralη G ≫ (ρ_ d).hom)
  rw [Category.assoc, Category.assoc, ← NatTrans.comp_app, ← Functor.map_comp, centralη_cross,
    ← he.triangle, Iso.inv_hom_id_assoc, ← Functor.map_comp, centralη_cross]

/-- A balancing along `F` and `G` gives a balancing along `G` and `F` of the functor with the
variables exchanged, when `F` and `G` are braided for opposite braidings of `A`. -/
theorem crossed (b : ∀ a a' : A, a ⊗ a' ≅ a' ⊗ a)
    (hG : ∀ a a', δ G a a' = G.map (b a a').hom ≫ δ G a' a ≫ (β_ (G.obj a') (G.obj a)).hom)
    (hF : ∀ a a', δ F a' a = F.map (b a a').inv ≫ δ F a a' ≫ (β_ (F.obj a) (F.obj a')).hom) :
    IsBalancing G F B.flip (crossBalancing e) where
  naturality := he.crossed_naturality
  pentagon d a a' c := he.crossed_pentagon (b a a') (hG a a') (hF a a') d c
  triangle := he.crossed_triangle

end IsBalancing

end MixedLemmas.PrTensor
