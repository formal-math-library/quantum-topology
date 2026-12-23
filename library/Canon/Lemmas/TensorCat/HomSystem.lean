import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# The category of a system of morphism spaces in a commutative algebra

Let `S` be a commutative algebra over a commutative ring `k` and `A` an additive monoid. A
system of morphism spaces (`TensorCat.HomSystem k S A`) gives a `k`-submodule `hom a b` of `S`
for every two elements of `A`, with `1 ∈ hom a a`, `hom a b * hom b c ⊆ hom a c` and
`hom a b * hom c d ⊆ hom (a + c) (b + d)`. Its category `H.Cat` has one object for each element
of `A`; the morphisms from `a` to `b` are the elements of `hom a b`; composition and tensor
product of morphisms are both multiplication in `S`, and the tensor product of objects is
addition in `A`. Every equation between morphisms is an equation in `S`
(`TensorCat.HomSystem.hom_ext`), so these categories are convenient small models of linear
monoidal categories. When `A` is a group the category is right rigid: the dual of `a` is `-a`.

Three families of systems are given.

* `TensorCat.HomSystem.discrete k S A`: `hom a a` is all of `S` and `hom a b` is zero for
  `a ≠ b`.
* `TensorCat.HomSystem.ofLE k S A`, for a preordered monoid `A`: `hom a b` is all of `S` when
  `a ≤ b` and zero otherwise. For `S = k` this is the linear category of the preorder, with
  the monoidal structure of the monoid.
* `TensorCat.HomSystem.cone k S`, on the integers: `hom a b` is zero for `b < a`, the scalars
  `k · 1` for `b = a`, and all of `S` for `a < b`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe u₁ u₂ u₃

/-- A system of morphism spaces in the commutative `k`-algebra `S`, indexed by the pairs of
elements of the additive monoid `A`: submodules `hom a b` of `S` containing `1` on the diagonal
and stable under the products that compose and tensor morphisms. -/
structure HomSystem (k : Type u₁) [CommRing k] (S : Type u₂) [CommRing S] [Algebra k S]
    (A : Type u₃) [AddMonoid A] where
  /-- The morphisms from `a` to `b`, as a submodule of `S`. -/
  hom : A → A → Submodule k S
  /-- Identities. -/
  one_mem (a : A) : (1 : S) ∈ hom a a
  /-- Composition is multiplication. -/
  mul_mem {a b c : A} {x y : S} : x ∈ hom a b → y ∈ hom b c → x * y ∈ hom a c
  /-- The tensor product of morphisms is multiplication. -/
  mul_mem_add {a b c d : A} {x y : S} : x ∈ hom a b → y ∈ hom c d → x * y ∈ hom (a + c) (b + d)

namespace HomSystem

variable {k : Type u₁} [CommRing k] {S : Type u₂} [CommRing S] [Algebra k S]

section Monoid

variable {A : Type u₃} [AddMonoid A]

/-- The objects of the category of a system of morphism spaces: one for each element of `A`. -/
structure Cat (H : HomSystem k S A) where
  /-- The element of `A` labelling the object. -/
  as : A

variable (H : HomSystem k S A)

instance : CategoryStruct.{u₂} H.Cat where
  Hom X Y := H.hom X.as Y.as
  id X := ⟨1, H.one_mem X.as⟩
  comp f g := ⟨f.1 * g.1, H.mul_mem f.2 g.2⟩

variable {H}

theorem hom_ext {X Y : H.Cat} {f g : X ⟶ Y} (h : f.1 = g.1) : f = g :=
  Subtype.ext h

/-- The morphism given by an element of its morphism space. -/
def homMk {X Y : H.Cat} (x : S) (hx : x ∈ H.hom X.as Y.as) : X ⟶ Y :=
  ⟨x, hx⟩

@[simp] theorem homMk_val {X Y : H.Cat} (x : S) (hx : x ∈ H.hom X.as Y.as) :
    (homMk x hx : X ⟶ Y).1 = x := rfl

theorem val_mem {X Y : H.Cat} (f : X ⟶ Y) : f.1 ∈ H.hom X.as Y.as := f.2

@[simp] theorem id_val (X : H.Cat) : (𝟙 X : X ⟶ X).1 = 1 := rfl

@[simp] theorem comp_val {X Y Z : H.Cat} (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).1 = f.1 * g.1 := rfl

instance : Category.{u₂} H.Cat where
  id_comp f := hom_ext (by simp)
  comp_id f := hom_ext (by simp)
  assoc f g h := hom_ext (by simp [mul_assoc])

/-- The isomorphism, with value `1`, between two objects with the same label. -/
def isoOfEq {X Y : H.Cat} (h : X.as = Y.as) : X ≅ Y where
  hom := ⟨1, h ▸ H.one_mem X.as⟩
  inv := ⟨1, h ▸ H.one_mem X.as⟩
  hom_inv_id := hom_ext (by simp)
  inv_hom_id := hom_ext (by simp)

@[simp] theorem isoOfEq_hom_val {X Y : H.Cat} (h : X.as = Y.as) : (isoOfEq h).hom.1 = 1 := rfl

@[simp] theorem isoOfEq_inv_val {X Y : H.Cat} (h : X.as = Y.as) : (isoOfEq h).inv.1 = 1 := rfl

@[simp] theorem eqToHom_val {X Y : H.Cat} (h : X = Y) : (eqToHom h : X ⟶ Y).1 = 1 := by
  subst h; rfl

instance : Preadditive H.Cat where
  homGroup X Y := inferInstanceAs (AddCommGroup (H.hom X.as Y.as))
  add_comp _ _ _ f f' g := hom_ext (by
    change (f.1 + f'.1) * g.1 = f.1 * g.1 + f'.1 * g.1; rw [add_mul])
  comp_add _ _ _ f g g' := hom_ext (by
    change f.1 * (g.1 + g'.1) = f.1 * g.1 + f.1 * g'.1; rw [mul_add])

@[simp] theorem add_val {X Y : H.Cat} (f g : X ⟶ Y) : (f + g).1 = f.1 + g.1 := rfl

@[simp] theorem zero_val {X Y : H.Cat} : (0 : X ⟶ Y).1 = 0 := rfl

@[simp] theorem neg_val {X Y : H.Cat} (f : X ⟶ Y) : (-f).1 = -f.1 := rfl

@[simp] theorem sub_val {X Y : H.Cat} (f g : X ⟶ Y) : (f - g).1 = f.1 - g.1 := rfl

instance : Linear k H.Cat where
  homModule X Y := inferInstanceAs (Module k (H.hom X.as Y.as))
  smul_comp _ _ _ r f g := hom_ext (by
    change (r • f.1) * g.1 = r • (f.1 * g.1); rw [smul_mul_assoc])
  comp_smul _ _ _ f r g := hom_ext (by
    change f.1 * (r • g.1) = r • (f.1 * g.1); rw [mul_smul_comm])

@[simp] theorem smul_val {X Y : H.Cat} (r : k) (f : X ⟶ Y) : (r • f).1 = r • f.1 := rfl

/-- The value of a morphism, as a `k`-linear map into `S`. -/
def valHom (X Y : H.Cat) : (X ⟶ Y) →ₗ[k] S :=
  (H.hom X.as Y.as).subtype

@[simp] theorem valHom_apply {X Y : H.Cat} (f : X ⟶ Y) : valHom X Y f = f.1 := rfl

theorem valHom_injective (X Y : H.Cat) : Function.Injective (valHom X Y) :=
  Subtype.val_injective

instance : MonoidalCategoryStruct H.Cat where
  tensorObj X Y := ⟨X.as + Y.as⟩
  whiskerLeft X {Y₁ Y₂} f := ⟨f.1, by
    have := H.mul_mem_add (H.one_mem X.as) f.2
    rwa [one_mul] at this⟩
  whiskerRight {X₁ X₂} f Y := ⟨f.1, by
    have := H.mul_mem_add f.2 (H.one_mem Y.as)
    rwa [mul_one] at this⟩
  tensorHom f g := ⟨f.1 * g.1, H.mul_mem_add f.2 g.2⟩
  tensorUnit := ⟨0⟩
  associator X Y Z := isoOfEq (add_assoc X.as Y.as Z.as)
  leftUnitor X := isoOfEq (zero_add X.as)
  rightUnitor X := isoOfEq (add_zero X.as)

@[simp] theorem tensorObj_as (X Y : H.Cat) : (X ⊗ Y).as = X.as + Y.as := rfl

@[simp] theorem tensorUnit_as : (𝟙_ H.Cat).as = 0 := rfl

@[simp] theorem whiskerLeft_val (X : H.Cat) {Y₁ Y₂ : H.Cat} (f : Y₁ ⟶ Y₂) : (X ◁ f).1 = f.1 := rfl

@[simp] theorem whiskerRight_val {X₁ X₂ : H.Cat} (f : X₁ ⟶ X₂) (Y : H.Cat) : (f ▷ Y).1 = f.1 := rfl

@[simp] theorem tensorHom_val {X₁ Y₁ X₂ Y₂ : H.Cat} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g).1 = f.1 * g.1 := rfl

@[simp] theorem associator_hom_val (X Y Z : H.Cat) : (α_ X Y Z).hom.1 = 1 := rfl

@[simp] theorem associator_inv_val (X Y Z : H.Cat) : (α_ X Y Z).inv.1 = 1 := rfl

@[simp] theorem leftUnitor_hom_val (X : H.Cat) : (λ_ X).hom.1 = 1 := rfl

@[simp] theorem leftUnitor_inv_val (X : H.Cat) : (λ_ X).inv.1 = 1 := rfl

@[simp] theorem rightUnitor_hom_val (X : H.Cat) : (ρ_ X).hom.1 = 1 := rfl

@[simp] theorem rightUnitor_inv_val (X : H.Cat) : (ρ_ X).inv.1 = 1 := rfl

instance : MonoidalCategory H.Cat where
  tensorHom_def f g := hom_ext (by simp)
  id_tensorHom_id X Y := hom_ext (by simp)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := hom_ext (by simp [mul_mul_mul_comm])
  whiskerLeft_id X Y := hom_ext (by simp)
  id_whiskerRight X Y := hom_ext (by simp)
  associator_naturality f₁ f₂ f₃ := hom_ext (by simp [mul_assoc])
  leftUnitor_naturality f := hom_ext (by simp)
  rightUnitor_naturality f := hom_ext (by simp)
  pentagon W X Y Z := hom_ext (by simp)
  triangle X Y := hom_ext (by simp)

instance : MonoidalPreadditive H.Cat where
  whiskerLeft_zero := hom_ext (by simp)
  zero_whiskerRight := hom_ext (by simp)
  whiskerLeft_add _ _ := hom_ext (by simp)
  add_whiskerRight _ _ := hom_ext (by simp)

instance : MonoidalLinear k H.Cat where
  whiskerLeft_smul X _ _ r f := hom_ext (by simp)
  smul_whiskerRight r _ _ f X := hom_ext (by simp)

/-- The scalars act on the unit object through the algebra map. -/
theorem algebraMap_end_val (c : k) (X : H.Cat) :
    (algebraMap k (End X) c : X ⟶ X).1 = algebraMap k S c := by
  change (c • (𝟙 X : X ⟶ X)).1 = _
  rw [smul_val, id_val, Algebra.algebraMap_eq_smul_one]

end Monoid

section Group

variable {A : Type u₃} [AddGroup A] {H : HomSystem k S A}

/-- The object labelled by the opposite element is a right dual: evaluation and coevaluation
have value `1`. -/
instance exactPairing (X : H.Cat) : ExactPairing X (⟨-X.as⟩ : H.Cat) where
  coevaluation' := ⟨1, by
    change (1 : S) ∈ H.hom 0 (X.as + -X.as)
    rw [add_neg_cancel]
    exact H.one_mem 0⟩
  evaluation' := ⟨1, by
    change (1 : S) ∈ H.hom (-X.as + X.as) 0
    rw [neg_add_cancel]
    exact H.one_mem 0⟩
  coevaluation_evaluation' := hom_ext (by simp)
  evaluation_coevaluation' := hom_ext (by simp)

/-- The category of a system of morphism spaces indexed by a group has right duals: the dual
of the object `a` is the object `-a`. -/
instance : RightRigidCategory H.Cat where
  rightDual X := { rightDual := ⟨-X.as⟩ }

@[simp] theorem rightDual_as (X : H.Cat) : (Xᘁ : H.Cat).as = -X.as := rfl

@[simp] theorem coevaluation_val (X : H.Cat) : (η_ X (Xᘁ : H.Cat)).1 = 1 := rfl

@[simp] theorem evaluation_val (X : H.Cat) : (ε_ X (Xᘁ : H.Cat)).1 = 1 := rfl

/-- The dual of a morphism has the same value. -/
@[simp] theorem rightAdjointMate_val {X Y : H.Cat} (f : X ⟶ Y) : (fᘁ).1 = f.1 := by
  simp [rightAdjointMate]

end Group

/-! ### The discrete system -/

section Discrete

variable (k S) (A : Type u₃) [AddMonoid A]

/-- The discrete system of an additive monoid: all of `S` from `a` to `a`, and zero between
different elements. Its category is the skeletal category of `A`-graded modules of rank one. -/
def discrete : HomSystem k S A where
  hom a b :=
    { carrier := {x | a ≠ b → x = 0}
      add_mem' := fun ha hb h => by rw [ha h, hb h, add_zero]
      zero_mem' := fun _ => rfl
      smul_mem' := fun c _ hx h => by rw [hx h, smul_zero] }
  one_mem a := fun h => absurd rfl h
  mul_mem {a b c x y} hx hy := fun h => by
    by_cases hab : a = b
    · rw [hy (fun hbc => h (hab.trans hbc)), mul_zero]
    · rw [hx hab, zero_mul]
  mul_mem_add {a b c d x y} hx hy := fun h => by
    by_cases hab : a = b
    · rw [hy (fun hcd => h (by rw [hab, hcd])), mul_zero]
    · rw [hx hab, zero_mul]

variable {k S A}

theorem mem_discrete_iff {a b : A} {x : S} : x ∈ (discrete k S A).hom a b ↔ (a ≠ b → x = 0) :=
  Iff.rfl

/-- A morphism of the discrete category between different objects is zero. -/
theorem eq_zero_of_ne {X Y : (discrete k S A).Cat} (f : X ⟶ Y) (h : X.as ≠ Y.as) : f = 0 :=
  hom_ext (f.2 h)

end Discrete

/-! ### Systems given by a preorder -/

section Order

variable (k S) (A : Type u₃) [AddMonoid A] [Preorder A] [AddLeftMono A] [AddRightMono A]

/-- The system of a preordered monoid: all of `S` from `a` to `b` when `a ≤ b`, and zero
otherwise. -/
def ofLE : HomSystem k S A where
  hom a b :=
    { carrier := {x | ¬ a ≤ b → x = 0}
      add_mem' := fun ha hb h => by rw [ha h, hb h, add_zero]
      zero_mem' := fun _ => rfl
      smul_mem' := fun c _ hx h => by rw [hx h, smul_zero] }
  one_mem a := fun h => absurd le_rfl h
  mul_mem {a b c x y} hx hy := fun h => by
    by_cases hab : a ≤ b
    · rw [hy (fun hbc => h (hab.trans hbc)), mul_zero]
    · rw [hx hab, zero_mul]
  mul_mem_add {a b c d x y} hx hy := fun h => by
    by_cases hab : a ≤ b
    · rw [hy (fun hcd => h (add_le_add hab hcd)), mul_zero]
    · rw [hx hab, zero_mul]

variable {k S A}

theorem mem_ofLE_iff {a b : A} {x : S} : x ∈ (ofLE k S A).hom a b ↔ (¬ a ≤ b → x = 0) :=
  Iff.rfl

theorem mem_ofLE_of_le {a b : A} (h : a ≤ b) (x : S) : x ∈ (ofLE k S A).hom a b :=
  fun h' => absurd h h'

/-- A morphism of the category of a preordered monoid against the order is zero. -/
theorem eq_zero_of_not_le {X Y : (ofLE k S A).Cat} (f : X ⟶ Y) (h : ¬ X.as ≤ Y.as) : f = 0 :=
  hom_ext (f.2 h)

end Order

/-! ### The cone system on the integers -/

section Cone

variable (k S)

/-- The cone system on the integers: from `a` to `b` there is nothing but zero when `b < a`,
the scalars `k · 1` when `b = a`, and all of `S` when `a < b`. -/
def cone : HomSystem k S ℤ where
  hom a b :=
    { carrier := {x | (b < a → x = 0) ∧ (b ≤ a → x ∈ (⊥ : Subalgebra k S))}
      add_mem' := fun ha hb =>
        ⟨fun h => by rw [ha.1 h, hb.1 h, add_zero], fun h => add_mem (ha.2 h) (hb.2 h)⟩
      zero_mem' := ⟨fun _ => rfl, fun _ => zero_mem _⟩
      smul_mem' := fun c _ hx =>
        ⟨fun h => by rw [hx.1 h, smul_zero], fun h => Subalgebra.smul_mem _ (hx.2 h) c⟩ }
  one_mem a := ⟨fun h => absurd h (lt_irrefl a), fun _ => Subalgebra.one_mem _⟩
  mul_mem {a b c x y} hx hy := by
    by_cases hab : b < a
    · rw [hx.1 hab, zero_mul]
      exact ⟨fun _ => rfl, fun _ => zero_mem _⟩
    by_cases hbc : c < b
    · rw [hy.1 hbc, mul_zero]
      exact ⟨fun _ => rfl, fun _ => zero_mem _⟩
    exact ⟨fun h => by omega, fun h => Subalgebra.mul_mem _ (hx.2 (by omega)) (hy.2 (by omega))⟩
  mul_mem_add {a b c d x y} hx hy := by
    by_cases hab : b < a
    · rw [hx.1 hab, zero_mul]
      exact ⟨fun _ => rfl, fun _ => zero_mem _⟩
    by_cases hcd : d < c
    · rw [hy.1 hcd, mul_zero]
      exact ⟨fun _ => rfl, fun _ => zero_mem _⟩
    exact ⟨fun h => by omega, fun h => Subalgebra.mul_mem _ (hx.2 (by omega)) (hy.2 (by omega))⟩

variable {k S}

theorem mem_cone_iff {a b : ℤ} {x : S} :
    x ∈ (cone k S).hom a b ↔ (b < a → x = 0) ∧ (b ≤ a → x ∈ (⊥ : Subalgebra k S)) :=
  Iff.rfl

end Cone

end HomSystem

end TensorCat
