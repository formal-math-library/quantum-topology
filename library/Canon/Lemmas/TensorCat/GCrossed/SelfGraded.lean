/-
The self-graded pointed category of a commutative group and braidings of its equivariantization.
-/
import Canon.Lemmas.TensorCat.PointedSkelGCrossed
import Canon.TensorCat.Equivariantization.Monoidal
import Mathlib.Tactic.Ring

/-!
# The equivariantization of the self-graded pointed category

For a commutative group `G` the pointed category `PointedSkel k G`, graded by `G` itself, with
the trivial action and scalars `1`, is braided `G`-crossed. Its equivariantization has the
braiding in which the label of the first factor acts on the second, the reversed braiding of
this one, and the braiding with all scalars `1`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w u

namespace BraidedGCrossed

namespace SelfGraded

/-- The functors of the action of a braided `G`-crossed category are additive. -/
local instance (priority := 900) {k : Type w} [Field k] {G : Type u} [Group G] {C : Type u}
    [Category C] [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C)
    (g : G) : (S.action.F g).Additive :=
  ⟨fun {_ _ f f'} => S.map_add g f f'⟩

variable (k : Type w) [Field k] (G : Type u) [CommGroup G]

/-- The pointed category of a commutative group graded by itself, with the trivial action and
all scalars `1`. -/
def selfGraded : BraidedGCrossed k G (PointedSkel k G) :=
  PointedSkel.crossed (MonoidHom.id G) 1 (fun _ _ => 1)
    (fun g a => by simp [mul_comm g a])
    (fun a b => by simp [mul_comm a b])
    (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => rfl)

variable {k G}


/-- The structure isomorphisms of an equivariant object of this category compose like the
elements of the group. -/
theorem u_val_mul (X : Equivariant (selfGraded k G).action) (g h : G) :
    (X.u h).hom.1 * (X.u g).hom.1 = (X.u (g * h)).hom.1 := by
  have e := congrArg Subtype.val (X.comm g h)
  simpa [selfGraded, PointedSkel.crossed] using e

/-- The isomorphism exchanging `X` and `Y` with a given scalar. -/
def swapIso (X Y : Equivariant (selfGraded k G).action) (a : kˣ) : X ⊗ Y ≅ Y ⊗ X :=
  Equivariant.isoMk (PointedSkel.scalarIso (mul_comm X.obj.as Y.obj.as) a) (fun g => by
    refine PointedSkel.hom_ext ?_
    change (a : k) * ((Functor.OplaxMonoidal.δ ((PointedSkel.action k 1).F g) Y.obj X.obj).1 *
        ((Y.u g).hom.1 * (X.u g).hom.1)) =
      ((Functor.OplaxMonoidal.δ ((PointedSkel.action k 1).F g) X.obj Y.obj).1 *
        ((X.u g).hom.1 * (Y.u g).hom.1)) * (a : k)
    rw [PointedSkel.action_δ_val, PointedSkel.action_δ_val]
    ring)

/-- The braiding of the equivariant objects with all scalars `1`. -/
@[implicit_reducible]
def plainBraided : BraidedCategory (Equivariant (selfGraded k G).action) where
  braiding X Y := swapIso X Y 1
  braiding_naturality_right X {_ _} f := Equivariant.hom_ext (PointedSkel.hom_ext (by
    change f.1.1 * (1 : k) = (1 : k) * f.1.1
    ring))
  braiding_naturality_left {_ _} f Z := Equivariant.hom_ext (PointedSkel.hom_ext (by
    change f.1.1 * (1 : k) = (1 : k) * f.1.1
    ring))
  hexagon_forward X Y Z := Equivariant.hom_ext (PointedSkel.hom_ext (by
    change (1 : k) * ((1 : k) * 1) = (1 : k) * ((1 : k) * 1)
    ring))
  hexagon_reverse X Y Z := Equivariant.hom_ext (PointedSkel.hom_ext (by
    change ((1⁻¹ : kˣ) : k) * ((1 : k) * ((1⁻¹ : kˣ) : k)) =
      (1 : k) * (((1⁻¹ : kˣ) : k) * 1)
    simp))

/-- An object of label `1` on which the group acts by a character. -/
def ofChar (χ : G →* kˣ) : Equivariant (selfGraded k G).action where
  obj := ⟨1⟩
  u g := PointedSkel.scalarIso (by simp [selfGraded, PointedSkel.crossed]) (χ g)
  comm g h := PointedSkel.hom_ext (by
    change (χ h : k) * (χ g : k) = (1 : k) * (χ (g * h) : k)
    simp [mul_comm])

/-- The object of label `a` with the trivial equivariant structure. -/
def ofLabel (a : G) : Equivariant (selfGraded k G).action where
  obj := ⟨a⟩
  u g := PointedSkel.scalarIso (by simp [selfGraded, PointedSkel.crossed]) 1
  comm g h := PointedSkel.hom_ext (by
    change ((1 : kˣ) : k) * ((1 : kˣ) : k) = (1 : k) * ((1 : kˣ) : k)
    simp)

/-- The braiding by which the label of the first factor acts on the second. -/
@[implicit_reducible]
noncomputable def actingBraided : BraidedCategory (Equivariant (selfGraded k G).action) where
  braiding X Y := swapIso X Y (Units.mk0 (Y.u X.obj.as).hom.1
    (PointedSkel.iso_hom_val_ne_zero _))
  braiding_naturality_right X {Y Z} f := Equivariant.hom_ext (PointedSkel.hom_ext (by
    have h := congrArg Subtype.val (f.2 X.obj.as)
    simp [selfGraded, PointedSkel.crossed] at h
    change f.1.1 * (Z.u X.obj.as).hom.1 = (Y.u X.obj.as).hom.1 * f.1.1
    exact h))
  braiding_naturality_left {X Y} f Z := Equivariant.hom_ext (PointedSkel.hom_ext (by
    change f.1.1 * (Z.u Y.obj.as).hom.1 = (Z.u X.obj.as).hom.1 * f.1.1
    by_cases h : X.obj.as = Y.obj.as
    · rw [h, mul_comm]
    · rw [f.1.2 h, zero_mul, mul_zero]))
  hexagon_forward X Y Z := Equivariant.hom_ext (PointedSkel.hom_ext (by
    change (1 : k) * (((Y ⊗ Z).u X.obj.as).hom.1 * (1 : k)) =
      (Y.u X.obj.as).hom.1 * ((1 : k) * (Z.u X.obj.as).hom.1)
    have : ((Y ⊗ Z).u X.obj.as).hom.1 = (Y.u X.obj.as).hom.1 * (Z.u X.obj.as).hom.1 := by
      change (Functor.OplaxMonoidal.δ ((PointedSkel.action k 1).F X.obj.as) Y.obj Z.obj).1 *
        ((Y.u X.obj.as).hom.1 * (Z.u X.obj.as).hom.1) = _
      rw [PointedSkel.action_δ_val, one_mul]
    rw [this]
    ring))
  hexagon_reverse X Y Z := Equivariant.hom_ext (PointedSkel.hom_ext (by
    change ((1⁻¹ : kˣ) : k) * ((Z.u (X.obj.as * Y.obj.as)).hom.1 * ((1⁻¹ : kˣ) : k)) =
      (Z.u Y.obj.as).hom.1 * (((1⁻¹ : kˣ) : k) * (Z.u X.obj.as).hom.1)
    rw [← u_val_mul]
    simp))

/-- The braiding by which the inverse of the label of the second factor acts on the first: the
reverse of `actingBraided`. -/
@[implicit_reducible]
noncomputable def reversedBraided : BraidedCategory (Equivariant (selfGraded k G).action) where
  braiding X Y := swapIso X Y (Units.mk0 (X.u Y.obj.as).hom.1
    (PointedSkel.iso_hom_val_ne_zero _))⁻¹
  braiding_naturality_right X {Y Z} f := Equivariant.hom_ext (PointedSkel.hom_ext (by
    change f.1.1 * ((X.u Z.obj.as).hom.1)⁻¹ = ((X.u Y.obj.as).hom.1)⁻¹ * f.1.1
    by_cases h : Y.obj.as = Z.obj.as
    · rw [h, mul_comm]
    · rw [f.1.2 h, zero_mul, mul_zero]))
  braiding_naturality_left {X Y} f Z := Equivariant.hom_ext (PointedSkel.hom_ext (by
    have h := congrArg Subtype.val (f.2 Z.obj.as)
    simp [selfGraded, PointedSkel.crossed] at h
    change f.1.1 * ((Y.u Z.obj.as).hom.1)⁻¹ = ((X.u Z.obj.as).hom.1)⁻¹ * f.1.1
    rw [eq_inv_mul_iff_mul_eq₀ (PointedSkel.iso_hom_val_ne_zero _), ← mul_assoc, ← h,
      mul_assoc, mul_inv_cancel₀ (PointedSkel.iso_hom_val_ne_zero _), mul_one]))
  hexagon_forward X Y Z := Equivariant.hom_ext (PointedSkel.hom_ext (by
    change (1 : k) * (((X.u (Y.obj.as * Z.obj.as)).hom.1)⁻¹ * (1 : k)) =
      ((X.u Y.obj.as).hom.1)⁻¹ * ((1 : k) * ((X.u Z.obj.as).hom.1)⁻¹)
    rw [← u_val_mul, mul_inv]
    ring))
  hexagon_reverse X Y Z := Equivariant.hom_ext (PointedSkel.hom_ext (by
    change ((1⁻¹ : kˣ) : k) * ((((X ⊗ Y).u Z.obj.as).hom.1)⁻¹ * ((1⁻¹ : kˣ) : k)) =
      ((Y.u Z.obj.as).hom.1)⁻¹ * (((1⁻¹ : kˣ) : k) * ((X.u Z.obj.as).hom.1)⁻¹)
    have : ((X ⊗ Y).u Z.obj.as).hom.1 = (X.u Z.obj.as).hom.1 * (Y.u Z.obj.as).hom.1 := by
      change (Functor.OplaxMonoidal.δ ((PointedSkel.action k 1).F Z.obj.as) X.obj Y.obj).1 *
        ((X.u Z.obj.as).hom.1 * (Y.u Z.obj.as).hom.1) = _
      rw [PointedSkel.action_δ_val, one_mul]
    rw [this, mul_inv]
    simp [mul_comm]))

end SelfGraded

end BraidedGCrossed

end TensorCat
