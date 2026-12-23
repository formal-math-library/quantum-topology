/-
The unit constraints of an associative product of categories indexed by a monoid.
-/
import Canon.Lemmas.Published5.FamilyUnit

/-!
# Unit constraints in every degree

* `Published5.FamilyTensor.Unit.leftUnitor`, `rightUnitor`: the unit constraints `e ⊗ x ≅ x` and
  `x ⊗ e ≅ x` that a unit `e` with `e ⊗ e ≅ e` determines.
* `Published5.FamilyTensor.Unit.triangle`: the triangle identity.
-/

namespace Published5.FamilyTensor.Unit

open CategoryTheory

universe t v u

variable {G : Type t} [Monoid G] {M : G → Type u} [∀ g, Category.{v} (M g)]
  [∀ g, Preadditive (M g)] {T : FamilyTensor M} (e : T.Unit)

/-- The left unit constraint `l`, determined by `e ⊗ l_x = (e ⊗ (e ⊗ x) ≅ (e ⊗ e) ⊗ x ≅ e ⊗ x)`. -/
def leftUnitor {g : G} (x : M g) : ((T.mul (one_mul g)).obj e.obj).obj x ≅ x :=
  (e.left g).preimageIso ((T.assoc (one_mul 1) (one_mul g) (one_mul g) (one_mul g) e.obj e.obj x).symm
    ≪≫ ((T.mul (one_mul g)).mapIso e.iso).app x)

/-- The right unit constraint `r`, determined by `r_x ⊗ e = ((x ⊗ e) ⊗ e ≅ x ⊗ (e ⊗ e) ≅ x ⊗ e)`. -/
def rightUnitor {g : G} (x : M g) : ((T.mul (mul_one g)).obj x).obj e.obj ≅ x :=
  (e.right g).preimageIso (T.assoc (mul_one g) (mul_one g) (one_mul 1) (mul_one g) x e.obj e.obj ≪≫
    ((T.mul (mul_one g)).obj x).mapIso e.iso)

theorem map_leftUnitor {g : G} (x : M g) :
    ((T.mul (one_mul g)).obj e.obj).map (e.leftUnitor x).hom =
      (T.assoc (one_mul 1) (one_mul g) (one_mul g) (one_mul g) e.obj e.obj x).inv ≫
        ((T.mul (one_mul g)).map e.iso.hom).app x :=
  (e.left g).map_preimage _

theorem map_rightUnitor {g : G} (x : M g) :
    ((T.mul (mul_one g)).map (e.rightUnitor x).hom).app e.obj =
      (T.assoc (mul_one g) (mul_one g) (one_mul 1) (mul_one g) x e.obj e.obj).hom ≫
        ((T.mul (mul_one g)).obj x).map e.iso.hom :=
  (e.right g).map_preimage _

@[reassoc]
theorem leftUnitor_naturality {g : G} {x y : M g} (f : x ⟶ y) :
    ((T.mul (one_mul g)).obj e.obj).map f ≫ (e.leftUnitor y).hom = (e.leftUnitor x).hom ≫ f := by
  apply (e.left g).map_injective
  simp only [Functor.map_comp, map_leftUnitor, Category.assoc]
  rw [← cancel_epi (T.assoc (one_mul 1) (one_mul g) (one_mul g) (one_mul g) e.obj e.obj x).hom,
    Iso.hom_inv_id_assoc, ← assoc_right_assoc, Iso.hom_inv_id_assoc, NatTrans.naturality]

@[reassoc]
theorem rightUnitor_naturality {g : G} {x y : M g} (f : x ⟶ y) :
    ((T.mul (mul_one g)).map f).app e.obj ≫ (e.rightUnitor y).hom = (e.rightUnitor x).hom ≫ f := by
  apply (e.right g).map_injective
  simp only [Functor.flip_obj_map, Functor.map_comp, NatTrans.comp_app, map_rightUnitor,
    Category.assoc]
  rw [← Category.assoc, assoc_left, Category.assoc, ← NatTrans.naturality]

theorem leftUnitor_mul_unit {g : G} (x : M g) :
    (e.leftUnitor (((T.mul (one_mul g)).obj e.obj).obj x)).hom =
      ((T.mul (one_mul g)).obj e.obj).map (e.leftUnitor x).hom := by
  rw [← cancel_mono (e.leftUnitor x).hom, leftUnitor_naturality]

/-- The triangle identity when the second object is a multiple of the unit. -/
theorem triangle_unit {g h m : G} (p : g * h = m) (x : M g) (y : M h) :
    (T.assoc (mul_one g) p (one_mul h) p x e.obj (((T.mul (one_mul h)).obj e.obj).obj y)).hom ≫
        ((T.mul p).obj x).map (e.leftUnitor (((T.mul (one_mul h)).obj e.obj).obj y)).hom =
      ((T.mul p).map (e.rightUnitor x).hom).app (((T.mul (one_mul h)).obj e.obj).obj y) := by
  have H := T.pentagon (mul_one g) (one_mul 1) (one_mul h) (mul_one g) (mul_one g) (one_mul h)
    (one_mul h) p p p x e.obj e.obj y
  rw [← cancel_epi (T.assoc (mul_one g) p (one_mul h) p (((T.mul (mul_one g)).obj x).obj e.obj)
      e.obj y).hom, ← assoc_left,
    map_rightUnitor, leftUnitor_mul_unit, map_leftUnitor, Functor.map_comp, ← Category.assoc,
    ← H, Functor.map_comp, NatTrans.comp_app]
  simp only [Category.assoc]
  rw [← ((T.mul p).obj x).map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
    Category.id_comp, ← assoc_middle]

/-- The triangle identity. -/
@[reassoc]
theorem triangle {g h m : G} (p : g * h = m) (x : M g) (y : M h) :
    (T.assoc (mul_one g) p (one_mul h) p x e.obj y).hom ≫
        ((T.mul p).obj x).map (e.leftUnitor y).hom =
      ((T.mul p).map (e.rightUnitor x).hom).app y := by
  rw [← cancel_epi (((T.mul p).obj (((T.mul (mul_one g)).obj x).obj e.obj)).map
      (e.leftUnitor y).hom), ← Category.assoc, assoc_right, ← leftUnitor_mul_unit, Category.assoc,
    NatTrans.naturality, ← triangle_unit, Category.assoc]

/-- The right unit constraint of the unit is its idempotency. -/
theorem rightUnitor_unit : (e.rightUnitor e.obj).hom = e.iso.hom := by
  apply (e.right 1).map_injective
  have h := e.triangle (one_mul 1) e.obj e.obj
  rw [map_leftUnitor, Iso.hom_inv_id_assoc] at h
  exact h.symm

end Published5.FamilyTensor.Unit
