/-
Functors between graded extensions with a tensorator that is coherent up to a twist.
-/
import Canon.TensorCat.GradedExtension.Realisation

/-!
# Tensorators coherent up to a twist

* `TensorCat.GradedExtension.Tensorator ω E E'`: a linear functor with natural isomorphisms
  `F x ⊗ F y ≅ F (x ⊗ y)` coherent for the associators up to `ω`, such as the part of a twisted
  equivalence that does not involve the identifications with `C`.
* `TensorCat.RealisedExtension.TwistEquiv.toTensorator`: that of a twisted equivalence.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w t v₁ u₁

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}

namespace GradedExtension

variable {G : Type t} [Group G]

/-- A linear functor between graded extensions with a tensorator that is coherent for the
associators up to `ω` on homogeneous objects. -/
structure Tensorator (ω : G → G → G → kˣ) (E E' : GradedExtension C G) where
  /-- The functor. -/
  functor : E.total.carrier ⥤ E'.total.carrier
  /-- It is linear and right exact. -/
  isRightExactLinear : IsRightExactLinear k functor
  /-- The tensorator. -/
  tensorIso (x y : E.total.carrier) :
    functor.obj x ⊗ functor.obj y ≅ functor.obj (x ⊗ y)
  /-- It is natural. -/
  tensorIso_naturality {x x' y y' : E.total.carrier} (f : x ⟶ x') (f' : y ⟶ y') :
    (functor.map f ⊗ₘ functor.map f') ≫ (tensorIso x' y').hom =
      (tensorIso x y).hom ≫ functor.map (f ⊗ₘ f')
  /-- It is coherent up to `ω`. -/
  tensorIso_assoc {g h l : G} {x y z : E.total.carrier} :
    E.grading.component g x → E.grading.component h y →
      E.grading.component l z →
        (tensorIso x y).hom ▷ functor.obj z ≫ (tensorIso (x ⊗ y) z).hom ≫
            functor.map ((ω g h l : k) • (α_ x y z).hom) =
          (α_ (functor.obj x) (functor.obj y) (functor.obj z)).hom ≫
            functor.obj x ◁ (tensorIso y z).hom ≫ (tensorIso x (y ⊗ z)).hom

namespace Tensorator

variable {E E' : GradedExtension C G} {ω : G → G → G → kˣ} (t : Tensorator ω E E')

/-- The tensorators commute with the associators up to the twist, read through their inverses. -/
theorem tensorIso_assoc_inv {g h l : G} {x y z : E.total.carrier}
    (hx : E.grading.component g x) (hy : E.grading.component h y)
    (hz : E.grading.component l z) :
    (ω g h l : k) • (t.functor.map (α_ x y z).hom ≫ (t.tensorIso x (y ⊗ z)).inv ≫
        t.functor.obj x ◁ (t.tensorIso y z).inv) =
      (t.tensorIso (x ⊗ y) z).inv ≫ (t.tensorIso x y).inv ▷ t.functor.obj z ≫
        (α_ (t.functor.obj x) (t.functor.obj y) (t.functor.obj z)).hom := by
  obtain ⟨_, _, -⟩ := t.isRightExactLinear
  rw [← cancel_epi (t.tensorIso (x ⊗ y) z).hom, Iso.hom_inv_id_assoc,
    ← cancel_epi ((t.tensorIso x y).hom ▷ t.functor.obj z), hom_inv_whiskerRight_assoc,
    Linear.comp_smul, Linear.comp_smul, ← cancel_mono (t.functor.obj x ◁ (t.tensorIso y z).hom),
    ← cancel_mono (t.tensorIso x (y ⊗ z)).hom, Category.assoc (α_ _ _ _).hom,
    ← t.tensorIso_assoc hx hy hz]
  simp [Functor.map_smul]

/-- Where the twist is `1` the tensorators commute with the associators. -/
theorem map_associator_inv_tensorIso {g h l : G} {x y z : E.total.carrier}
    (hx : E.grading.component g x) (hy : E.grading.component h y)
    (hz : E.grading.component l z) (hω : ω g h l = 1) :
    t.functor.map (α_ x y z).hom ≫ (t.tensorIso x (y ⊗ z)).inv ≫
        t.functor.obj x ◁ (t.tensorIso y z).inv =
      (t.tensorIso (x ⊗ y) z).inv ≫ (t.tensorIso x y).inv ▷ t.functor.obj z ≫
        (α_ (t.functor.obj x) (t.functor.obj y) (t.functor.obj z)).hom := by
  rw [← t.tensorIso_assoc_inv hx hy hz, hω, Units.val_one, one_smul]

/-- The inverse of the tensorator is natural. -/
theorem tensorIso_inv_naturality {x x' y y' : E.total.carrier} (f : x ⟶ x')
    (f' : y ⟶ y') :
    t.functor.map (f ⊗ₘ f') ≫ (t.tensorIso x' y').inv =
      (t.tensorIso x y).inv ≫ (t.functor.map f ⊗ₘ t.functor.map f') := by
  rw [Iso.eq_inv_comp, ← Category.assoc, ← t.tensorIso_naturality, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

theorem tensorIso_inv_comp_whiskerLeft {x y y' : E.total.carrier}
    {x' z' : E'.total.carrier} (a : t.functor.obj x ⟶ x') (f : y ⟶ y')
    (b : t.functor.obj y' ⟶ z') :
    (t.tensorIso x y).inv ≫ (a ⊗ₘ t.functor.map f ≫ b) =
      t.functor.map (x ◁ f) ≫ (t.tensorIso x y').inv ≫ (a ⊗ₘ b) := by
  rw [← id_tensorHom, reassoc_of% t.tensorIso_inv_naturality, CategoryTheory.Functor.map_id,
    tensorHom_comp_tensorHom, Category.id_comp]

theorem tensorIso_inv_comp_whiskerRight {x x₁ y : E.total.carrier}
    {x' z' : E'.total.carrier} (a : t.functor.obj y ⟶ x') (f : x ⟶ x₁)
    (b : t.functor.obj x₁ ⟶ z') :
    (t.tensorIso x y).inv ≫ (t.functor.map f ≫ b ⊗ₘ a) =
      t.functor.map (f ▷ y) ≫ (t.tensorIso x₁ y).inv ≫ (b ⊗ₘ a) := by
  rw [← tensorHom_id, reassoc_of% t.tensorIso_inv_naturality, CategoryTheory.Functor.map_id,
    tensorHom_comp_tensorHom, Category.id_comp]

theorem map_associator_tensorHom {g h l : G} {x y z : E.total.carrier}
    (hx : E.grading.component g x) (hy : E.grading.component h y)
    (hz : E.grading.component l z) (hω : ω g h l = 1)
    {x' y' z' : E'.total.carrier} (a : t.functor.obj x ⟶ x')
    (b : t.functor.obj y ⟶ y') (c : t.functor.obj z ⟶ z') :
    t.functor.map (α_ x y z).hom ≫ (t.tensorIso x (y ⊗ z)).inv ≫
        (a ⊗ₘ (t.tensorIso y z).inv ≫ (b ⊗ₘ c)) =
      (t.tensorIso (x ⊗ y) z).inv ≫ ((t.tensorIso x y).inv ≫ (a ⊗ₘ b) ⊗ₘ c) ≫
        (α_ x' y' z').hom := by
  rw [← whiskerLeft_comp_tensorHom, reassoc_of% t.map_associator_inv_tensorIso hx hy hz hω,
    ← associator_naturality, whiskerRight_comp_tensorHom_assoc]

theorem map_associator_inv_tensorHom {g h l : G} {x y z : E.total.carrier}
    (hx : E.grading.component g x) (hy : E.grading.component h y)
    (hz : E.grading.component l z) (hω : ω g h l = 1)
    {x' y' z' : E'.total.carrier} (a : t.functor.obj x ⟶ x')
    (b : t.functor.obj y ⟶ y') (c : t.functor.obj z ⟶ z') :
    t.functor.map (α_ x y z).inv ≫ (t.tensorIso (x ⊗ y) z).inv ≫
        ((t.tensorIso x y).inv ≫ (a ⊗ₘ b) ⊗ₘ c) =
      (t.tensorIso x (y ⊗ z)).inv ≫ (a ⊗ₘ (t.tensorIso y z).inv ≫ (b ⊗ₘ c)) ≫
        (α_ x' y' z').inv := by
  rw [← cancel_epi (t.functor.map (α_ x y z).hom), ← Functor.map_comp_assoc, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp,
    reassoc_of% t.map_associator_tensorHom hx hy hz hω, Iso.hom_inv_id, Category.comp_id]

end Tensorator

end GradedExtension

variable {G : Type w} [Group G] {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P]
  {S : BrauerPicardPresentation k C P} {T : MonoidalFunctor (Discrete G) P}

/-- The tensorator of a twisted equivalence. -/
abbrev RealisedExtension.TwistEquiv.toTensorator {ω : G → G → G → kˣ}
    {R R' : RealisedExtension S T} (t : TwistEquiv ω R R') :
    GradedExtension.Tensorator ω R.extension R'.extension where
  functor := t.functor
  isRightExactLinear := t.isRightExactLinear
  tensorIso := t.tensorIso
  tensorIso_naturality := t.tensorIso_naturality
  tensorIso_assoc := t.tensorIso_assoc

end TensorCat

end
