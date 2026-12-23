/-
A monoidal structure on a right exact functor from its values on monoidal generators.
-/
import Canon.Lemmas.TensorCat.Dual.RexDense
import Canon.Lemmas.TensorCat.Finite.DeligneExistence
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Monoidal structures on right exact functors, determined on generators

Let `X`, `P` and `W` be monoidal categories, `U : X ⥤ P` and `V : X ⥤ W` monoidal functors,
`Φ : P ⥤ W` a functor and `ι : U ⋙ Φ ≅ V` a natural isomorphism. Suppose that `P` and `W` are
linear over a field, with tensor products right exact linear in each variable, that `Φ` is
right exact linear and that `U` is dense for right exact functors. Then `Φ` has a monoidal
structure for which `ι` is an isomorphism of monoidal functors
(`IsRexDense.exists_coreMonoidal`): the tensorator `Φ p ⊗ Φ q ≅ Φ (p ⊗ q)` is the extension
of the one of `V` on the objects `U x`, and the laws of a monoidal functor hold on these
objects because they hold for `U` and `V`, and on all objects because both sides are natural
and the objects `U x` generate.

* `tensorator_associativity_of_epi₁`, `tensorator_associativity_of_epi₂`,
  `tensorator_associativity_of_epi₃`, `tensorator_left_unitality_of_epi`,
  `tensorator_right_unitality_of_epi`: the laws of a monoidal functor pass to quotients of
  the objects.
* `tensorator_associativity_app`, `tensorator_left_unitality_app`,
  `tensorator_right_unitality_app`: they hold on the objects `U x`.
* `IsRexDense.exists_coreMonoidal`: the monoidal structure on `Φ`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v v₁ u₁ u

section Quotient

variable {P : Type u} [Category.{v} P] [MonoidalCategory P]
variable {W : Type u} [Category.{v} W] [MonoidalCategory W]
variable {Φ : P ⥤ W} {m : ∀ p q : P, Φ.obj p ⊗ Φ.obj q ⟶ Φ.obj (p ⊗ q)}

/-- The associativity law of a tensorator `m` of a functor `Φ`, natural in its first
variable, passes to a quotient of the first object. -/
theorem tensorator_associativity_of_epi₁
    (hl : ∀ {p p' : P} (f : p ⟶ p') (q : P),
      Φ.map f ▷ Φ.obj q ≫ m p' q = m p q ≫ Φ.map (f ▷ q))
    {p p' : P} (π : p ⟶ p') (q r : P) [Epi ((Φ.map π ▷ Φ.obj q) ▷ Φ.obj r)]
    (h : m p q ▷ Φ.obj r ≫ m (p ⊗ q) r ≫ Φ.map (α_ p q r).hom =
      (α_ (Φ.obj p) (Φ.obj q) (Φ.obj r)).hom ≫ Φ.obj p ◁ m q r ≫ m p (q ⊗ r)) :
    m p' q ▷ Φ.obj r ≫ m (p' ⊗ q) r ≫ Φ.map (α_ p' q r).hom =
      (α_ (Φ.obj p') (Φ.obj q) (Φ.obj r)).hom ≫ Φ.obj p' ◁ m q r ≫ m p' (q ⊗ r) := by
  rw [← cancel_epi ((Φ.map π ▷ Φ.obj q) ▷ Φ.obj r)]
  calc (Φ.map π ▷ Φ.obj q) ▷ Φ.obj r ≫ m p' q ▷ Φ.obj r ≫ m (p' ⊗ q) r ≫
        Φ.map (α_ p' q r).hom
      = (m p q ▷ Φ.obj r ≫ m (p ⊗ q) r ≫ Φ.map (α_ p q r).hom) ≫ Φ.map (π ▷ (q ⊗ r)) := by
        rw [← comp_whiskerRight_assoc, hl, comp_whiskerRight_assoc, reassoc_of% (hl (π ▷ q) r),
          ← Φ.map_comp, associator_naturality_left, Φ.map_comp, Category.assoc, Category.assoc]
    _ = ((α_ (Φ.obj p) (Φ.obj q) (Φ.obj r)).hom ≫ Φ.obj p ◁ m q r ≫ m p (q ⊗ r)) ≫
          Φ.map (π ▷ (q ⊗ r)) := by rw [h]
    _ = (Φ.map π ▷ Φ.obj q) ▷ Φ.obj r ≫ (α_ (Φ.obj p') (Φ.obj q) (Φ.obj r)).hom ≫
          Φ.obj p' ◁ m q r ≫ m p' (q ⊗ r) := by
        rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, hl, Category.assoc,
          Category.assoc]

/-- The associativity law of a tensorator `m` of a functor `Φ`, natural in each variable,
passes to a quotient of the second object. -/
theorem tensorator_associativity_of_epi₂
    (hl : ∀ {p p' : P} (f : p ⟶ p') (q : P),
      Φ.map f ▷ Φ.obj q ≫ m p' q = m p q ≫ Φ.map (f ▷ q))
    (hr : ∀ (p : P) {q q' : P} (g : q ⟶ q'),
      Φ.obj p ◁ Φ.map g ≫ m p q' = m p q ≫ Φ.map (p ◁ g))
    (p : P) {q q' : P} (π : q ⟶ q') (r : P) [Epi ((Φ.obj p ◁ Φ.map π) ▷ Φ.obj r)]
    (h : m p q ▷ Φ.obj r ≫ m (p ⊗ q) r ≫ Φ.map (α_ p q r).hom =
      (α_ (Φ.obj p) (Φ.obj q) (Φ.obj r)).hom ≫ Φ.obj p ◁ m q r ≫ m p (q ⊗ r)) :
    m p q' ▷ Φ.obj r ≫ m (p ⊗ q') r ≫ Φ.map (α_ p q' r).hom =
      (α_ (Φ.obj p) (Φ.obj q') (Φ.obj r)).hom ≫ Φ.obj p ◁ m q' r ≫ m p (q' ⊗ r) := by
  rw [← cancel_epi ((Φ.obj p ◁ Φ.map π) ▷ Φ.obj r)]
  calc (Φ.obj p ◁ Φ.map π) ▷ Φ.obj r ≫ m p q' ▷ Φ.obj r ≫ m (p ⊗ q') r ≫
        Φ.map (α_ p q' r).hom
      = (m p q ▷ Φ.obj r ≫ m (p ⊗ q) r ≫ Φ.map (α_ p q r).hom) ≫ Φ.map (p ◁ (π ▷ r)) := by
        rw [← comp_whiskerRight_assoc, hr, comp_whiskerRight_assoc, reassoc_of% (hl (p ◁ π) r),
          ← Φ.map_comp, associator_naturality_middle, Φ.map_comp, Category.assoc,
          Category.assoc]
    _ = ((α_ (Φ.obj p) (Φ.obj q) (Φ.obj r)).hom ≫ Φ.obj p ◁ m q r ≫ m p (q ⊗ r)) ≫
          Φ.map (p ◁ (π ▷ r)) := by rw [h]
    _ = (Φ.obj p ◁ Φ.map π) ▷ Φ.obj r ≫ (α_ (Φ.obj p) (Φ.obj q') (Φ.obj r)).hom ≫
          Φ.obj p ◁ m q' r ≫ m p (q' ⊗ r) := by
        rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, hl,
          whiskerLeft_comp_assoc, hr, Category.assoc, Category.assoc]

/-- The associativity law of a tensorator `m` of a functor `Φ`, natural in its second
variable, passes to a quotient of the third object. -/
theorem tensorator_associativity_of_epi₃
    (hr : ∀ (p : P) {q q' : P} (g : q ⟶ q'),
      Φ.obj p ◁ Φ.map g ≫ m p q' = m p q ≫ Φ.map (p ◁ g))
    (p q : P) {r r' : P} (π : r ⟶ r') [Epi ((Φ.obj p ⊗ Φ.obj q) ◁ Φ.map π)]
    (h : m p q ▷ Φ.obj r ≫ m (p ⊗ q) r ≫ Φ.map (α_ p q r).hom =
      (α_ (Φ.obj p) (Φ.obj q) (Φ.obj r)).hom ≫ Φ.obj p ◁ m q r ≫ m p (q ⊗ r)) :
    m p q ▷ Φ.obj r' ≫ m (p ⊗ q) r' ≫ Φ.map (α_ p q r').hom =
      (α_ (Φ.obj p) (Φ.obj q) (Φ.obj r')).hom ≫ Φ.obj p ◁ m q r' ≫ m p (q ⊗ r') := by
  rw [← cancel_epi ((Φ.obj p ⊗ Φ.obj q) ◁ Φ.map π)]
  calc (Φ.obj p ⊗ Φ.obj q) ◁ Φ.map π ≫ m p q ▷ Φ.obj r' ≫ m (p ⊗ q) r' ≫
        Φ.map (α_ p q r').hom
      = (m p q ▷ Φ.obj r ≫ m (p ⊗ q) r ≫ Φ.map (α_ p q r).hom) ≫ Φ.map (p ◁ (q ◁ π)) := by
        rw [whisker_exchange_assoc, reassoc_of% (hr (p ⊗ q) π), ← Φ.map_comp,
          associator_naturality_right, Φ.map_comp, Category.assoc, Category.assoc]
    _ = ((α_ (Φ.obj p) (Φ.obj q) (Φ.obj r)).hom ≫ Φ.obj p ◁ m q r ≫ m p (q ⊗ r)) ≫
          Φ.map (p ◁ (q ◁ π)) := by rw [h]
    _ = (Φ.obj p ⊗ Φ.obj q) ◁ Φ.map π ≫ (α_ (Φ.obj p) (Φ.obj q) (Φ.obj r')).hom ≫
          Φ.obj p ◁ m q r' ≫ m p (q ⊗ r') := by
        rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, hr,
          whiskerLeft_comp_assoc, hr, Category.assoc, Category.assoc]

/-- The left unit law of a tensorator `m` and a unit morphism `e` of a functor `Φ` passes to
a quotient of the object. -/
theorem tensorator_left_unitality_of_epi
    (hr : ∀ (p : P) {q q' : P} (g : q ⟶ q'),
      Φ.obj p ◁ Φ.map g ≫ m p q' = m p q ≫ Φ.map (p ◁ g))
    (e : 𝟙_ W ⟶ Φ.obj (𝟙_ P)) {p p' : P} (π : p ⟶ p') [Epi (𝟙_ W ◁ Φ.map π)]
    (h : (λ_ (Φ.obj p)).hom = e ▷ Φ.obj p ≫ m (𝟙_ P) p ≫ Φ.map (λ_ p).hom) :
    (λ_ (Φ.obj p')).hom = e ▷ Φ.obj p' ≫ m (𝟙_ P) p' ≫ Φ.map (λ_ p').hom := by
  rw [← cancel_epi (𝟙_ W ◁ Φ.map π), leftUnitor_naturality, h, whisker_exchange_assoc,
    reassoc_of% (hr (𝟙_ P) π), ← Φ.map_comp, leftUnitor_naturality, Φ.map_comp, Category.assoc,
    Category.assoc]

/-- The right unit law of a tensorator `m` and a unit morphism `e` of a functor `Φ` passes
to a quotient of the object. -/
theorem tensorator_right_unitality_of_epi
    (hl : ∀ {p p' : P} (f : p ⟶ p') (q : P),
      Φ.map f ▷ Φ.obj q ≫ m p' q = m p q ≫ Φ.map (f ▷ q))
    (e : 𝟙_ W ⟶ Φ.obj (𝟙_ P)) {p p' : P} (π : p ⟶ p') [Epi (Φ.map π ▷ 𝟙_ W)]
    (h : (ρ_ (Φ.obj p)).hom = Φ.obj p ◁ e ≫ m p (𝟙_ P) ≫ Φ.map (ρ_ p).hom) :
    (ρ_ (Φ.obj p')).hom = Φ.obj p' ◁ e ≫ m p' (𝟙_ P) ≫ Φ.map (ρ_ p').hom := by
  rw [← cancel_epi (Φ.map π ▷ 𝟙_ W), rightUnitor_naturality, h, ← whisker_exchange_assoc,
    reassoc_of% (hl π (𝟙_ P)), ← Φ.map_comp, rightUnitor_naturality, Φ.map_comp, Category.assoc,
    Category.assoc]

end Quotient

section Generators

variable {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
variable {P : Type u} [Category.{v} P] [MonoidalCategory P]
variable {W : Type u} [Category.{v} W] [MonoidalCategory W]
variable {U : X ⥤ P} [U.Monoidal] {V : X ⥤ W} [V.Monoidal] {Φ : P ⥤ W}
variable {m : ∀ p q : P, Φ.obj p ⊗ Φ.obj q ⟶ Φ.obj (p ⊗ q)}

/-- The tensorator of `V` transported to the objects `Φ (U x)` along a natural isomorphism
`ι : U ⋙ Φ ≅ V` of functors out of a monoidal category, `U` and `V` being monoidal. -/
def generatorTensorator (ι : U ⋙ Φ ≅ V) (x y : X) :
    Φ.obj (U.obj x) ⊗ Φ.obj (U.obj y) ≅ Φ.obj (U.obj x ⊗ U.obj y) :=
  tensorIso (ι.app x) (ι.app y) ≪≫ Functor.Monoidal.μIso V x y ≪≫ (ι.app (x ⊗ y)).symm ≪≫
    Φ.mapIso (Functor.Monoidal.μIso U x y).symm

/-- The transported tensorator on the objects `Φ (U x)` is natural in its first variable. -/
theorem generatorTensorator_natural_left (ι : U ⋙ Φ ≅ V) {x x' : X} (f : x ⟶ x') (y : X) :
    Φ.map (U.map f) ▷ Φ.obj (U.obj y) ≫ (generatorTensorator ι x' y).hom =
      (generatorTensorator ι x y).hom ≫ Φ.map (U.map f ▷ U.obj y) := by
  have h₁ : Φ.map (U.map f) ≫ ι.hom.app x' = ι.hom.app x ≫ V.map f := ι.hom.naturality f
  have h₂ : V.map (f ▷ y) ≫ ι.inv.app (x' ⊗ y) = ι.inv.app (x ⊗ y) ≫ Φ.map (U.map (f ▷ y)) :=
    ι.inv.naturality (f ▷ y)
  simp only [generatorTensorator, Iso.trans_hom, tensorIso_hom, Iso.app_hom, Iso.symm_hom,
    Iso.app_inv, Functor.mapIso_hom, Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv,
    Category.assoc]
  rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, h₁, Category.id_comp,
    ← Category.comp_id (ι.hom.app y), ← tensorHom_comp_tensorHom_assoc, tensorHom_id,
    Category.comp_id, μ_natural_left_assoc, reassoc_of% h₂, ← Φ.map_comp, ← Φ.map_comp,
    δ_natural_left]

/-- The transported tensorator on the objects `Φ (U x)` is natural in its second variable. -/
theorem generatorTensorator_natural_right (ι : U ⋙ Φ ≅ V) (x : X) {y y' : X} (g : y ⟶ y') :
    Φ.obj (U.obj x) ◁ Φ.map (U.map g) ≫ (generatorTensorator ι x y').hom =
      (generatorTensorator ι x y).hom ≫ Φ.map (U.obj x ◁ U.map g) := by
  have h₁ : Φ.map (U.map g) ≫ ι.hom.app y' = ι.hom.app y ≫ V.map g := ι.hom.naturality g
  have h₂ : V.map (x ◁ g) ≫ ι.inv.app (x ⊗ y') = ι.inv.app (x ⊗ y) ≫ Φ.map (U.map (x ◁ g)) :=
    ι.inv.naturality (x ◁ g)
  simp only [generatorTensorator, Iso.trans_hom, tensorIso_hom, Iso.app_hom, Iso.symm_hom,
    Iso.app_inv, Functor.mapIso_hom, Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv,
    Category.assoc]
  rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, h₁, Category.id_comp,
    ← Category.comp_id (ι.hom.app x), ← tensorHom_comp_tensorHom_assoc, id_tensorHom,
    Category.comp_id, μ_natural_right_assoc, reassoc_of% h₂, ← Φ.map_comp, ← Φ.map_comp,
    δ_natural_right]

/-- The transported tensorator on the objects `Φ (U x)` makes `ι` compatible with the
tensorators of `U` and `V`. -/
theorem generatorTensorator_hom_comp (ι : U ⋙ Φ ≅ V) (x y : X) :
    (generatorTensorator ι x y).hom ≫ Φ.map (μ U x y) ≫ ι.hom.app (x ⊗ y) =
      (ι.hom.app x ⊗ₘ ι.hom.app y) ≫ μ V x y := by
  simp only [generatorTensorator, Iso.trans_hom, tensorIso_hom, Iso.app_hom, Iso.symm_hom,
    Iso.app_inv, Functor.mapIso_hom, Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv,
    Category.assoc]
  rw [← Φ.map_comp_assoc, Functor.Monoidal.δ_μ, Φ.map_id, Category.id_comp]
  exact congrArg (fun t => (ι.hom.app x ⊗ₘ ι.hom.app y) ≫ μ V x y ≫ t)
    (ι.inv_hom_id_app (x ⊗ y)) |>.trans (by rw [Category.comp_id])

/-- The associativity law of a tensorator `m` of `Φ`, natural in each variable and
compatible with the tensorators of monoidal functors `U` and `V` through `ι : U ⋙ Φ ≅ V`,
holds on the objects `U x`, as the image of the associativity laws of `U` and `V`. -/
theorem tensorator_associativity_app (ι : U ⋙ Φ ≅ V)
    (hl : ∀ {p p' : P} (f : p ⟶ p') (q : P),
      Φ.map f ▷ Φ.obj q ≫ m p' q = m p q ≫ Φ.map (f ▷ q))
    (hr : ∀ (p : P) {q q' : P} (g : q ⟶ q'),
      Φ.obj p ◁ Φ.map g ≫ m p q' = m p q ≫ Φ.map (p ◁ g))
    (hm : ∀ x y, m (U.obj x) (U.obj y) ≫ Φ.map (μ U x y) ≫ ι.hom.app (x ⊗ y) =
      (ι.hom.app x ⊗ₘ ι.hom.app y) ≫ μ V x y) (x y z : X) :
    m (U.obj x) (U.obj y) ▷ Φ.obj (U.obj z) ≫ m (U.obj x ⊗ U.obj y) (U.obj z) ≫
        Φ.map (α_ (U.obj x) (U.obj y) (U.obj z)).hom =
      (α_ (Φ.obj (U.obj x)) (Φ.obj (U.obj y)) (Φ.obj (U.obj z))).hom ≫
        Φ.obj (U.obj x) ◁ m (U.obj y) (U.obj z) ≫ m (U.obj x) (U.obj y ⊗ U.obj z) := by
  have hι : Φ.map (U.map (α_ x y z).hom) ≫ ι.hom.app (x ⊗ y ⊗ z) =
      ι.hom.app ((x ⊗ y) ⊗ z) ≫ V.map (α_ x y z).hom := ι.hom.naturality (α_ x y z).hom
  let Ψ : Φ.obj (U.obj x ⊗ U.obj y ⊗ U.obj z) ≅ V.obj (x ⊗ y ⊗ z) :=
    Φ.mapIso (whiskerLeftIso (U.obj x) (Functor.Monoidal.μIso U y z)) ≪≫
      Φ.mapIso (Functor.Monoidal.μIso U x (y ⊗ z)) ≪≫ ι.app (x ⊗ y ⊗ z)
  rw [← cancel_mono Ψ.hom]
  have hL : (m (U.obj x) (U.obj y) ▷ Φ.obj (U.obj z) ≫ m (U.obj x ⊗ U.obj y) (U.obj z) ≫
        Φ.map (α_ (U.obj x) (U.obj y) (U.obj z)).hom) ≫ Ψ.hom =
      ((ι.hom.app x ⊗ₘ ι.hom.app y) ⊗ₘ ι.hom.app z) ≫ μ V x y ▷ V.obj z ≫ μ V (x ⊗ y) z ≫
        V.map (α_ x y z).hom := by
    have e₁ : Φ.map (α_ (U.obj x) (U.obj y) (U.obj z)).hom ≫ Φ.map (U.obj x ◁ μ U y z) ≫
        Φ.map (μ U x (y ⊗ z)) =
        Φ.map (μ U x y ▷ U.obj z) ≫ Φ.map (μ U (x ⊗ y) z) ≫ Φ.map (U.map (α_ x y z).hom) := by
      rw [← Φ.map_comp, ← Φ.map_comp, ← Φ.map_comp, ← Φ.map_comp,
        Functor.LaxMonoidal.associativity]
    simp only [Ψ, Iso.trans_hom, Functor.mapIso_hom, whiskerLeftIso_hom,
      Functor.Monoidal.μIso_hom, Iso.app_hom, Category.assoc]
    rw [reassoc_of% e₁, ← reassoc_of% (hl (μ U x y) (U.obj z)), hι, reassoc_of% (hm (x ⊗ y) z),
      ← comp_whiskerRight_assoc, ← tensorHom_id (m (U.obj x) (U.obj y) ≫ Φ.map (μ U x y)),
      tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.assoc, hm,
      ← tensorHom_id (μ V x y), tensorHom_comp_tensorHom_assoc, Category.comp_id]
  have hR : ((α_ (Φ.obj (U.obj x)) (Φ.obj (U.obj y)) (Φ.obj (U.obj z))).hom ≫
        Φ.obj (U.obj x) ◁ m (U.obj y) (U.obj z) ≫ m (U.obj x) (U.obj y ⊗ U.obj z)) ≫ Ψ.hom =
      ((ι.hom.app x ⊗ₘ ι.hom.app y) ⊗ₘ ι.hom.app z) ≫ (α_ (V.obj x) (V.obj y) (V.obj z)).hom ≫
        V.obj x ◁ μ V y z ≫ μ V x (y ⊗ z) := by
    simp only [Ψ, Iso.trans_hom, Functor.mapIso_hom, whiskerLeftIso_hom,
      Functor.Monoidal.μIso_hom, Iso.app_hom, Category.assoc]
    rw [← reassoc_of% (hr (U.obj x) (μ U y z)), hm, ← whiskerLeft_comp_assoc,
      ← id_tensorHom (Φ.obj (U.obj x)), tensorHom_comp_tensorHom_assoc, Category.id_comp,
      Category.assoc, hm, associator_naturality_assoc, ← id_tensorHom (V.obj x),
      tensorHom_comp_tensorHom_assoc, Category.comp_id]
    rfl
  rw [hL, hR, Functor.LaxMonoidal.associativity]

/-- The left unit law of a tensorator `m` and a unit morphism `e` of `Φ`, compatible with
those of monoidal functors `U` and `V` through `ι : U ⋙ Φ ≅ V`, holds on the objects `U x`,
as the image of the left unit laws of `U` and `V`. -/
theorem tensorator_left_unitality_app (ι : U ⋙ Φ ≅ V)
    (hl : ∀ {p p' : P} (f : p ⟶ p') (q : P),
      Φ.map f ▷ Φ.obj q ≫ m p' q = m p q ≫ Φ.map (f ▷ q))
    (hm : ∀ x y, m (U.obj x) (U.obj y) ≫ Φ.map (μ U x y) ≫ ι.hom.app (x ⊗ y) =
      (ι.hom.app x ⊗ₘ ι.hom.app y) ≫ μ V x y)
    (e : 𝟙_ W ⟶ Φ.obj (𝟙_ P)) (he : e ≫ Φ.map (ε U) ≫ ι.hom.app (𝟙_ X) = ε V) (x : X) :
    (λ_ (Φ.obj (U.obj x))).hom =
      e ▷ Φ.obj (U.obj x) ≫ m (𝟙_ P) (U.obj x) ≫ Φ.map (λ_ (U.obj x)).hom := by
  have hι : Φ.map (U.map (λ_ x).hom) ≫ ι.hom.app x =
      ι.hom.app (𝟙_ X ⊗ x) ≫ V.map (λ_ x).hom := ι.hom.naturality (λ_ x).hom
  rw [← cancel_mono (ι.hom.app x), Functor.LaxMonoidal.left_unitality U x, Φ.map_comp,
    Φ.map_comp]
  simp only [Category.assoc]
  rw [← reassoc_of% (hl (ε U) (U.obj x)), hι, reassoc_of% (hm (𝟙_ X) x), ← tensorHom_id,
    ← tensorHom_id, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
    Category.id_comp, Category.id_comp, Category.assoc, he]
  exact (leftUnitor_naturality (ι.hom.app x)).symm.trans
    (tensorUnit_whiskerLeft_comp_leftUnitor_hom V (ι.hom.app x))

/-- The right unit law of a tensorator `m` and a unit morphism `e` of `Φ`, compatible with
those of monoidal functors `U` and `V` through `ι : U ⋙ Φ ≅ V`, holds on the objects `U x`,
as the image of the right unit laws of `U` and `V`. -/
theorem tensorator_right_unitality_app (ι : U ⋙ Φ ≅ V)
    (hr : ∀ (p : P) {q q' : P} (g : q ⟶ q'),
      Φ.obj p ◁ Φ.map g ≫ m p q' = m p q ≫ Φ.map (p ◁ g))
    (hm : ∀ x y, m (U.obj x) (U.obj y) ≫ Φ.map (μ U x y) ≫ ι.hom.app (x ⊗ y) =
      (ι.hom.app x ⊗ₘ ι.hom.app y) ≫ μ V x y)
    (e : 𝟙_ W ⟶ Φ.obj (𝟙_ P)) (he : e ≫ Φ.map (ε U) ≫ ι.hom.app (𝟙_ X) = ε V) (x : X) :
    (ρ_ (Φ.obj (U.obj x))).hom =
      Φ.obj (U.obj x) ◁ e ≫ m (U.obj x) (𝟙_ P) ≫ Φ.map (ρ_ (U.obj x)).hom := by
  have hι : Φ.map (U.map (ρ_ x).hom) ≫ ι.hom.app x =
      ι.hom.app (x ⊗ 𝟙_ X) ≫ V.map (ρ_ x).hom := ι.hom.naturality (ρ_ x).hom
  rw [← cancel_mono (ι.hom.app x), Functor.LaxMonoidal.right_unitality U x, Φ.map_comp,
    Φ.map_comp]
  simp only [Category.assoc]
  rw [← reassoc_of% (hr (U.obj x) (ε U)), hι, reassoc_of% (hm x (𝟙_ X)), ← id_tensorHom,
    ← id_tensorHom, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
    Category.id_comp, Category.id_comp, Category.assoc, he]
  exact (rightUnitor_naturality (ι.hom.app x)).symm.trans
    (whiskerRight_tensorUnit_comp_rightUnitor_hom V (ι.hom.app x))

end Generators

section Existence

variable {k : Type w} [Field k]
variable {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
variable {W : Type u} [Category.{v} W] [Preadditive W] [Linear k W] [MonoidalCategory W]
variable {U : X ⥤ P} [U.Monoidal] {V : X ⥤ W} [V.Monoidal] {Φ : P ⥤ W}

/-- Let `U : X ⥤ P` and `V : X ⥤ W` be monoidal functors, with `U` dense for right exact
functors, and let `Φ : P ⥤ W` be a right exact linear functor with a natural isomorphism
`ι : U ⋙ Φ ≅ V`, the tensor products of `P` and `W` being right exact linear in each
variable. Then `Φ` has a monoidal structure for which `ι` is compatible with the tensorators
and the unit morphisms of `U ⋙ Φ` and of `V`. -/
theorem IsRexDense.exists_coreMonoidal (hU : IsRexDense k U)
    (hW : ∃ a : Abelian W, a.toPreadditive = ‹Preadditive W›)
    (hP : IsRightExactBilinear k (curriedTensor P))
    (hWt : IsRightExactBilinear k (curriedTensor W)) (hΦ : IsRightExactLinear k Φ)
    (ι : U ⋙ Φ ≅ V) :
    ∃ c : Φ.CoreMonoidal,
      (∀ x y, (c.μIso (U.obj x) (U.obj y)).hom ≫ Φ.map (μ U x y) ≫ ι.hom.app (x ⊗ y) =
        (ι.hom.app x ⊗ₘ ι.hom.app y) ≫ μ V x y) ∧
      c.εIso.hom ≫ Φ.map (ε U) ≫ ι.hom.app (𝟙_ X) = ε V := by
  let F₁ : P ⥤ P ⥤ W := Φ ⋙ curriedTensor W ⋙ (Functor.whiskeringLeft P W W).obj Φ
  let F₂ : P ⥤ P ⥤ W := curriedTensor P ⋙ (Functor.whiskeringRight P P W).obj Φ
  have hF₁ : IsRightExactBilinear k F₁ := hWt.precomp hΦ hΦ
  have hF₂ : IsRightExactBilinear k F₂ := hP.postcomp hΦ
  obtain ⟨γ, hγ⟩ := hU.exists_natIso₂ hU hW hF₁ hF₂ (generatorTensorator ι)
    (fun f y => generatorTensorator_natural_left ι f y)
    (fun x _ _ g => generatorTensorator_natural_right ι x g)
  let m : ∀ p q : P, Φ.obj p ⊗ Φ.obj q ⟶ Φ.obj (p ⊗ q) := fun p q => (γ.hom.app p).app q
  have hl : ∀ {p p' : P} (f : p ⟶ p') (q : P),
      Φ.map f ▷ Φ.obj q ≫ m p' q = m p q ≫ Φ.map (f ▷ q) :=
    fun f q => congrArg (fun t => t.app q) (γ.hom.naturality f)
  have hr : ∀ (p : P) {q q' : P} (g : q ⟶ q'),
      Φ.obj p ◁ Φ.map g ≫ m p q' = m p q ≫ Φ.map (p ◁ g) :=
    fun p _ _ g => (γ.hom.app p).naturality g
  have hm : ∀ x y, m (U.obj x) (U.obj y) ≫ Φ.map (μ U x y) ≫ ι.hom.app (x ⊗ y) =
      (ι.hom.app x ⊗ₘ ι.hom.app y) ≫ μ V x y := fun x y => by
    change (γ.hom.app (U.obj x)).app (U.obj y) ≫ _ = _
    rw [hγ]
    exact generatorTensorator_hom_comp ι x y
  let e : 𝟙_ W ≅ Φ.obj (𝟙_ P) :=
    Functor.Monoidal.εIso V ≪≫ (ι.app (𝟙_ X)).symm ≪≫ Φ.mapIso (Functor.Monoidal.εIso U).symm
  have he : e.hom ≫ Φ.map (ε U) ≫ ι.hom.app (𝟙_ X) = ε V := by
    simp only [e, Iso.trans_hom, Functor.Monoidal.εIso_hom, Iso.symm_hom, Iso.app_inv,
      Functor.mapIso_hom, Functor.Monoidal.εIso_inv, Category.assoc]
    rw [← Φ.map_comp_assoc, Functor.Monoidal.η_ε, Φ.map_id, Category.id_comp]
    exact congrArg (fun t => ε V ≫ t) (ι.inv_hom_id_app (𝟙_ X)) |>.trans (Category.comp_id _)
  have hΦe := hΦ.preservesEpimorphisms
  have epiL : ∀ (a : W) {b b' : W} (g : b ⟶ b'), Epi g → Epi (a ◁ g) := fun a _ _ g hg => by
    have := (hWt.1 a).preservesEpimorphisms
    exact ((curriedTensor W).obj a).map_epi g
  have epiR : ∀ {a a' : W} (f : a ⟶ a'), Epi f → ∀ b : W, Epi (f ▷ b) := fun f hf b => by
    have := (hWt.2 b).preservesEpimorphisms
    exact ((curriedTensor W).flip.obj b).map_epi f
  refine ⟨{ εIso := e
            μIso := fun p q => (γ.app p).app q
            μIso_hom_natural_left := fun f q => hl f q
            μIso_hom_natural_right := fun p f => hr p f
            associativity := fun p q r => ?_
            left_unitality := fun p => ?_
            right_unitality := fun p => ?_ }, hm, he⟩
  · obtain ⟨x, π₁, h₁⟩ := hU.1 p
    obtain ⟨y, π₂, h₂⟩ := hU.1 q
    obtain ⟨z, π₃, h₃⟩ := hU.1 r
    have e₁ : Epi ((Φ.map π₁ ▷ Φ.obj (U.obj y)) ▷ Φ.obj (U.obj z)) :=
      epiR _ (epiR _ (Φ.map_epi π₁) _) _
    have e₂ : Epi ((Φ.obj p ◁ Φ.map π₂) ▷ Φ.obj (U.obj z)) :=
      epiR _ (epiL _ _ (Φ.map_epi π₂)) _
    have e₃ : Epi ((Φ.obj p ⊗ Φ.obj q) ◁ Φ.map π₃) := epiL _ _ (Φ.map_epi π₃)
    exact tensorator_associativity_of_epi₃ hr p q π₃
      (tensorator_associativity_of_epi₂ hl hr p π₂ (U.obj z)
        (tensorator_associativity_of_epi₁ hl π₁ (U.obj y) (U.obj z)
          (tensorator_associativity_app ι hl hr hm x y z)))
  · obtain ⟨x, π, h⟩ := hU.1 p
    have e₁ : Epi (𝟙_ W ◁ Φ.map π) := epiL _ _ (Φ.map_epi π)
    exact tensorator_left_unitality_of_epi hr e.hom π
      (tensorator_left_unitality_app ι hl hm e.hom he x)
  · obtain ⟨x, π, h⟩ := hU.1 p
    have e₁ : Epi (Φ.map π ▷ 𝟙_ W) := epiR _ (Φ.map_epi π) _
    exact tensorator_right_unitality_of_epi hl e.hom π
      (tensorator_right_unitality_app ι hr hm e.hom he x)

end Existence

end TensorCat
