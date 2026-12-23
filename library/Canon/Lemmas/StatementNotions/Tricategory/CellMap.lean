/-
Pseudofunctors to the double delooping of an abelian group.
-/
import Canon.Lemmas.Bicategory.DoubleDeloop

/-!
# Pseudofunctors to the double delooping of an abelian group

* `StatementNotions.CellMap X A`: functions from the 2-cells of a bicategory `X` to an abelian group
  `A` that take all compositions to sums.
* `StatementNotions.CellMap.toPseudofunctor`: such a function as a strict pseudofunctor to `B²A`.
* `StatementNotions.ext_of_val`, `StatementNotions.heq_of_val`: pseudofunctors to `B²A`, and their
  transformations, are determined by their values in `A`.
* `StatementNotions.isoOf_heq`, `StatementNotions.val_of_heq`: so are the 2-cells of `B²A`.
-/

universe w v u a

open CategoryTheory Bicategory Bicategory.DoubleDeloop
open scoped Pseudofunctor.StrongTrans

namespace StatementNotions

variable {X : Type u} [Bicategory.{w, v} X] {A : Type a} [AddCommGroup A]

/-- Pseudofunctors to `B²A` are equal if their values in `A` are. -/
theorem ext_of_val {F G : X ⥤ᵖ DoubleDeloop A}
    (h : ∀ {x y : X} {f g : x ⟶ y} (η : f ⟶ g), val A (F.map₂ η) = val A (G.map₂ η))
    (h₀ : ∀ x, val A (F.mapId x).hom = val A (G.mapId x).hom)
    (h₁ : ∀ {x y z : X} (f : x ⟶ y) (g : y ⟶ z),
      val A (F.mapComp f g).hom = val A (G.mapComp f g).hom) : F = G := by
  rcases F with ⟨⟨⟨⟨F, F'⟩, F₂⟩, _, _⟩, F₀, F₁⟩
  rcases G with ⟨⟨⟨⟨G, G'⟩, G₂⟩, _, _⟩, G₀, G₁⟩
  obtain rfl : F = G := funext fun _ => rfl
  obtain rfl : @F' = @G' := by
    funext
    rfl
  obtain rfl : @F₂ = @G₂ := by
    funext _ _ _ _ η
    exact h η
  obtain rfl : F₀ = G₀ := funext fun x => Iso.ext (h₀ x)
  obtain rfl : @F₁ = @G₁ := by
    funext _ _ _ f g
    exact Iso.ext (h₁ f g)
  rfl

/-- Transformations of pseudofunctors to `B²A` are equal if their values in `A` are. -/
theorem heq_of_val {F G F' G' : X ⥤ᵖ DoubleDeloop A} (hF : F = F') (hG : G = G')
    {η : Pseudofunctor.StrongTrans F G} {θ : Pseudofunctor.StrongTrans F' G'}
    (h : ∀ {x y : X} (f : x ⟶ y), val A (η.naturality f).hom = val A (θ.naturality f).hom) :
    η ≍ θ := by
  subst hF
  subst hG
  rcases η with ⟨η₀, η₁⟩
  rcases θ with ⟨θ₀, θ₁⟩
  obtain rfl : η₀ = θ₀ := funext fun _ => rfl
  obtain rfl : @η₁ = @θ₁ := by
    funext _ _ f
    exact Iso.ext (h f)
  rfl

/-- Adjoint equivalences of pseudofunctors to `B²A` are equal if the values in `A` of their
transformations, units and counits are. -/
theorem equivalence_heq_of_val {F G F' G' : X ⥤ᵖ DoubleDeloop A} (hF : F = F') (hG : G = G')
    {e : Bicategory.Equivalence F G} {e' : Bicategory.Equivalence F' G'}
    (h : ∀ {x y : X} (f : x ⟶ y),
      val A (e.hom.naturality f).hom = val A (e'.hom.naturality f).hom)
    (h' : ∀ {x y : X} (f : x ⟶ y),
      val A (e.inv.naturality f).hom = val A (e'.inv.naturality f).hom)
    (hu : ∀ x, val A (e.unit.hom.as.app x) = val A (e'.unit.hom.as.app x))
    (hc : ∀ x, val A (e.counit.hom.as.app x) = val A (e'.counit.hom.as.app x)) : e ≍ e' := by
  subst hF hG
  obtain ⟨f, g, u, c, _⟩ := e
  obtain ⟨f', g', u', c', _⟩ := e'
  obtain rfl : f = f' := eq_of_heq (heq_of_val rfl rfl h)
  obtain rfl : g = g' := eq_of_heq (heq_of_val rfl rfl h')
  obtain rfl : u = u' := Iso.ext (Pseudofunctor.StrongTrans.homCategory.ext hu)
  obtain rfl : c = c' := Iso.ext (Pseudofunctor.StrongTrans.homCategory.ext hc)
  rfl

@[simp] theorem val_equiv_hom_naturality {F G : X ⥤ᵖ DoubleDeloop A} (n : ∀ {x y : X}, (x ⟶ y) → A)
    (h₁ h₂ h₃) (e : A) {x y : X} (f : x ⟶ y) :
    val A ((equiv (F := F) (G := G) n h₁ h₂ h₃ e).hom.naturality f).hom = n f := rfl

section HEq

variable {x y x' y' : DoubleDeloop A} {f g : x ⟶ y} {f' g' : x' ⟶ y'}

/-- The 2-cells of equal elements are equal. -/
theorem isoOf_heq {b c : A} (h : b = c) : (isoOf b : f ≅ g) ≍ (isoOf c : f' ≅ g') := by
  cases h
  rfl

/-- Equal 2-cells have equal values. -/
theorem val_of_heq {e : f ≅ g} {e' : f' ≅ g'} (h : e ≍ e') : val A e.hom = val A e'.hom := by
  cases h
  rfl

end HEq

variable (X A) in
/-- A function from the 2-cells of a bicategory to an abelian group that takes vertical composites
to sums and does not see whiskering, associators and unitors. -/
structure CellMap where
  /-- The value of a 2-cell. -/
  toFun {x y : X} {f g : x ⟶ y} (η : f ⟶ g) : A
  map_comp {x y : X} {f g h : x ⟶ y} (η : f ⟶ g) (θ : g ⟶ h) : toFun (η ≫ θ) = toFun η + toFun θ
  map_whiskerLeft {x y z : X} (f : x ⟶ y) {g h : y ⟶ z} (η : g ⟶ h) : toFun (f ◁ η) = toFun η
  map_whiskerRight {x y z : X} {f g : x ⟶ y} (η : f ⟶ g) (h : y ⟶ z) : toFun (η ▷ h) = toFun η
  map_associator {x y z t : X} (f : x ⟶ y) (g : y ⟶ z) (h : z ⟶ t) : toFun (α_ f g h).hom = 0
  map_leftUnitor {x y : X} (f : x ⟶ y) : toFun (λ_ f).hom = 0
  map_rightUnitor {x y : X} (f : x ⟶ y) : toFun (ρ_ f).hom = 0

namespace CellMap

instance : Zero (CellMap X A) :=
  ⟨fun _ => 0, by simp, by simp, by simp, by simp, by simp, by simp⟩

variable (c : CellMap X A)

theorem map_id {x y : X} (f : x ⟶ y) : c.toFun (𝟙 f) = 0 := by
  simpa using c.map_comp (𝟙 f) (𝟙 f)

/-- The strict pseudofunctor to `B²A`. -/
def toPseudofunctor : X ⥤ᵖ DoubleDeloop A where
  obj _ := ⟨⟩
  map _ := ⟨⟩
  map₂ η := cell _ _ (c.toFun η)
  map₂_id := c.map_id
  map₂_comp := c.map_comp
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left f _ _ η := val_injective (by simp [c.map_whiskerLeft])
  map₂_whisker_right η h := val_injective (by simp [c.map_whiskerRight])
  map₂_associator f g h := val_injective (by simp [c.map_associator])
  map₂_left_unitor f := val_injective (by simp [c.map_leftUnitor])
  map₂_right_unitor f := val_injective (by simp [c.map_rightUnitor])

@[simp] theorem val_map₂ {x y : X} {f g : x ⟶ y} (η : f ⟶ g) :
    val A (c.toPseudofunctor.map₂ η) = c.toFun η := rfl

@[simp] theorem val_mapId (x : X) : val A (c.toPseudofunctor.mapId x).hom = 0 := rfl

@[simp] theorem val_mapComp {x y z : X} (f : x ⟶ y) (g : y ⟶ z) :
    val A (c.toPseudofunctor.mapComp f g).hom = 0 := rfl

end CellMap

end StatementNotions
