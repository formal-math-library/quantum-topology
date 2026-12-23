import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Group families of simple objects in a linear monoidal category

A `GroupFamily` in a `k`-linear monoidal category `D` is a family of objects `obj g` indexed by a
group `G`, together with isomorphisms `obj a ⊗ obj b ≅ obj (a * b)` and `𝟙_ D ≅ obj 1`, such that
every endomorphism of `obj g` is a scalar multiple of the identity and no `obj g` is zero. A
pointed fusion category carries such a family, indexed by the group of classes of its simple
objects.

The associativity constraint of `D`, read through the chosen isomorphisms, is a scalar
`ω a b c`; the pentagon identity makes `ω` a 3-cocycle (`GroupFamily.ω_cocycle`).

The computations are organised around the product `pt` of two points: for `s : obj a ⟶ X` and
`t : obj b ⟶ Y` it is the morphism `obj (a * b) ⟶ X ⊗ Y` obtained from `s ⊗ₘ t`.
-/

open CategoryTheory MonoidalCategory

namespace PointedCenter

universe w v u u₁

/-- A family of objects of a `k`-linear monoidal category indexed by a group `G`, multiplicative
up to chosen isomorphisms, whose members are non-zero and have only scalar endomorphisms. -/
structure GroupFamily (k : Type u₁) [Field k] (D : Type u) [Category.{v} D] [MonoidalCategory D]
    [Preadditive D] [Linear k D] (G : Type w) [Group G] where
  /-- The object attached to a group element. -/
  obj : G → D
  /-- The chosen isomorphism from the tensor product of two members to the member of the
  product. -/
  mulIso : ∀ a b : G, obj a ⊗ obj b ≅ obj (a * b)
  /-- The chosen isomorphism from the unit object to the member of the neutral element. -/
  unitIso : 𝟙_ D ≅ obj 1
  /-- Every endomorphism of a member is a scalar multiple of the identity. -/
  exists_smul : ∀ (a : G) (f : obj a ⟶ obj a), ∃ c : k, f = c • 𝟙 (obj a)
  /-- No member is a zero object. -/
  id_ne_zero : ∀ a : G, 𝟙 (obj a) ≠ 0

namespace GroupFamily

variable {k : Type u₁} [Field k] {D : Type u} [Category.{v} D] [MonoidalCategory D]
  [Preadditive D] [Linear k D] {G : Type w} [Group G] (P : GroupFamily k D G)

/-- The chosen isomorphism `obj a ⊗ obj b ≅ obj c` for `a * b = c`. -/
def mIso {a b c : G} (h : a * b = c) : P.obj a ⊗ P.obj b ≅ P.obj c :=
  P.mulIso a b ≪≫ eqToIso (congrArg P.obj h)

/-- Scalar multiples of the identity of a member determine the scalar. -/
theorem smul_id_injective (a : G) {c c' : k} (h : c • 𝟙 (P.obj a) = c' • 𝟙 (P.obj a)) :
    c = c' := by
  by_contra hne
  have h0 : (c - c') • 𝟙 (P.obj a) = 0 := by rw [sub_smul, h, sub_self]
  have h1 : 𝟙 (P.obj a) = 0 := by
    have := congrArg (fun f => (c - c')⁻¹ • f) h0
    simpa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hne)] using this
  exact P.id_ne_zero a h1

/-- A morphism from a member to an object isomorphic to it is a scalar multiple of the
isomorphism. -/
theorem exists_smul_iso {a : G} {Y : D} (g : P.obj a ≅ Y) (f : P.obj a ⟶ Y) :
    ∃ c : k, f = c • g.hom := by
  obtain ⟨c, hc⟩ := P.exists_smul a (f ≫ g.inv)
  refine ⟨c, ?_⟩
  have := congrArg (fun x => x ≫ g.hom) hc
  simpa using this

/-- An isomorphism from a member to an object is a unit multiple of any other one. -/
theorem exists_units_smul_iso {a : G} {Y : D} (g f : P.obj a ≅ Y) :
    ∃ c : kˣ, f.hom = (c : k) • g.hom := by
  obtain ⟨c, hc⟩ := P.exists_smul_iso g f.hom
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    apply P.id_ne_zero a
    rw [← f.hom_inv_id, hc, Limits.zero_comp]
  exact ⟨Units.mk0 c hc0, hc⟩

/-- Two scalar multiples of an isomorphism out of a member agree only for equal scalars. -/
theorem smul_iso_injective {a : G} {Y : D} (g : P.obj a ≅ Y) {c c' : k}
    (h : c • g.hom = c' • g.hom) : c = c' := by
  apply P.smul_id_injective a
  have := congrArg (fun x => x ≫ g.inv) h
  simpa using this

/-- The product of two points: from `s : obj a ⟶ X` and `t : obj b ⟶ Y` the morphism
`obj c ⟶ X ⊗ Y`, where `a * b = c`, obtained by composing the chosen isomorphism with
`s ⊗ₘ t`. -/
def pt {a b c : G} (h : a * b = c) {X Y : D} (s : P.obj a ⟶ X) (t : P.obj b ⟶ Y) :
    P.obj c ⟶ X ⊗ Y :=
  (P.mIso h).inv ≫ (s ⊗ₘ t)

section pt

variable {a b c : G} (h : a * b = c) {X Y X' Y' : D}

@[reassoc]
theorem pt_comp_tensorHom (s : P.obj a ⟶ X) (t : P.obj b ⟶ Y) (f : X ⟶ X') (g : Y ⟶ Y') :
    P.pt h s t ≫ (f ⊗ₘ g) = P.pt h (s ≫ f) (t ≫ g) := by
  simp [pt]

@[reassoc]
theorem pt_comp_whiskerRight (s : P.obj a ⟶ X) (t : P.obj b ⟶ Y) (f : X ⟶ X') :
    P.pt h s t ≫ (f ▷ Y) = P.pt h (s ≫ f) t := by
  simp [pt, ← tensorHom_id]

@[reassoc]
theorem pt_comp_whiskerLeft (s : P.obj a ⟶ X) (t : P.obj b ⟶ Y) (g : Y ⟶ Y') :
    P.pt h s t ≫ (X ◁ g) = P.pt h s (t ≫ g) := by
  simp [pt, ← id_tensorHom]

theorem pt_id_id : P.pt h (𝟙 (P.obj a)) (𝟙 (P.obj b)) = (P.mIso h).inv := by
  simp [pt]

/-- The product of the identity points, as an isomorphism. -/
def ptIso : P.obj c ≅ P.obj a ⊗ P.obj b := (P.mIso h).symm

theorem ptIso_hom : (P.ptIso h).hom = P.pt h (𝟙 (P.obj a)) (𝟙 (P.obj b)) := by
  simp [ptIso, pt]

variable [MonoidalPreadditive D] [MonoidalLinear k D]

theorem smul_pt (r : k) (s : P.obj a ⟶ X) (t : P.obj b ⟶ Y) :
    P.pt h (r • s) t = r • P.pt h s t := by
  simp [pt, tensorHom_def]

theorem pt_smul (r : k) (s : P.obj a ⟶ X) (t : P.obj b ⟶ Y) :
    P.pt h s (r • t) = r • P.pt h s t := by
  simp [pt, tensorHom_def]

end pt

section assoc

/-- The two bracketings of the triple product of identity points differ by a unit. -/
theorem exists_assoc_units (a b c : G) :
    ∃ r : kˣ, P.pt (rfl : a * b * c = a * b * c) (P.pt (rfl : a * b = a * b) (𝟙 _) (𝟙 _)) (𝟙 _) ≫
        (α_ (P.obj a) (P.obj b) (P.obj c)).hom =
      (r : k) • P.pt (mul_assoc a b c).symm (𝟙 _) (P.pt (rfl : b * c = b * c) (𝟙 _) (𝟙 _)) := by
  let e₁ : P.obj (a * b * c) ≅ P.obj a ⊗ (P.obj b ⊗ P.obj c) :=
    P.ptIso (mul_assoc a b c).symm ≪≫ whiskerLeftIso _ (P.ptIso rfl)
  let e₂ : P.obj (a * b * c) ≅ P.obj a ⊗ (P.obj b ⊗ P.obj c) :=
    P.ptIso rfl ≪≫ whiskerRightIso (P.ptIso rfl) _ ≪≫ α_ _ _ _
  obtain ⟨r, hr⟩ := P.exists_units_smul_iso e₁ e₂
  refine ⟨r, ?_⟩
  simpa [e₁, e₂, ptIso_hom, pt_comp_whiskerLeft, pt_comp_whiskerRight_assoc] using hr

/-- The associativity scalar of a group family: the unit by which the two bracketings of the
triple product of identity points differ. -/
noncomputable def ω (a b c : G) : kˣ :=
  Classical.choose (P.exists_assoc_units a b c)

/-- Re-bracketing a triple product of points costs the associativity scalar. -/
theorem pt_assoc {a b c ab bc abc : G} (h₁ : a * b = ab) (h₂ : b * c = bc) (h₃ : ab * c = abc)
    (h₄ : a * bc = abc) {X Y Z : D} (s : P.obj a ⟶ X) (t : P.obj b ⟶ Y) (r : P.obj c ⟶ Z) :
    P.pt h₃ (P.pt h₁ s t) r ≫ (α_ X Y Z).hom = (P.ω a b c : k) • P.pt h₄ s (P.pt h₂ t r) := by
  subst h₁ h₂ h₃
  have key := Classical.choose_spec (P.exists_assoc_units a b c)
  calc P.pt rfl (P.pt rfl s t) r ≫ (α_ X Y Z).hom
      = (P.pt rfl (P.pt rfl (𝟙 _) (𝟙 _)) (𝟙 _) ≫ (α_ _ _ _).hom) ≫ (s ⊗ₘ (t ⊗ₘ r)) := by
        rw [Category.assoc, ← associator_naturality, ← Category.assoc, pt_comp_tensorHom,
          pt_comp_tensorHom]
        simp
    _ = (P.ω a b c : k) • P.pt h₄ s (P.pt rfl t r) := by
        rw [key, Linear.smul_comp, pt_comp_tensorHom, ← P.pt_comp_whiskerLeft,
          ← id_tensorHom, pt_comp_tensorHom, ← P.pt_comp_whiskerLeft]
        simp [ω, pt_comp_whiskerLeft, pt_comp_tensorHom]

/-- Re-bracketing a triple product of points in the other direction costs the inverse of the
associativity scalar. -/
theorem pt_assoc_inv {a b c ab bc abc : G} (h₁ : a * b = ab) (h₂ : b * c = bc)
    (h₃ : ab * c = abc) (h₄ : a * bc = abc) {X Y Z : D} (s : P.obj a ⟶ X) (t : P.obj b ⟶ Y)
    (r : P.obj c ⟶ Z) :
    P.pt h₄ s (P.pt h₂ t r) ≫ (α_ X Y Z).inv =
      (((P.ω a b c)⁻¹ : kˣ) : k) • P.pt h₃ (P.pt h₁ s t) r := by
  have h := P.pt_assoc h₁ h₂ h₃ h₄ s t r
  rw [← cancel_mono (α_ X Y Z).hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Linear.smul_comp, h, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

/-- Scalar multiples of a right-bracketed triple product of identity points agree only for equal
scalars. -/
theorem smul_pt_pt_injective {a b c bc abc : G} (h₂ : b * c = bc) (h₄ : a * bc = abc) {r r' : k}
    (h : r • P.pt h₄ (𝟙 (P.obj a)) (P.pt h₂ (𝟙 (P.obj b)) (𝟙 (P.obj c))) =
      r' • P.pt h₄ (𝟙 (P.obj a)) (P.pt h₂ (𝟙 (P.obj b)) (𝟙 (P.obj c)))) : r = r' := by
  refine P.smul_iso_injective (P.ptIso h₄ ≪≫ whiskerLeftIso _ (P.ptIso h₂)) ?_
  simpa [ptIso_hom, pt_comp_whiskerLeft] using h

variable [MonoidalPreadditive D] [MonoidalLinear k D]

/-- The associativity scalars of a group family satisfy the 3-cocycle identity; this is the
pentagon identity of the ambient category. -/
theorem ω_cocycle (a b c d : G) :
    P.ω a b c * P.ω a (b * c) d * P.ω b c d = P.ω (a * b) c d * P.ω a b (c * d) := by
  have hbcd : b * (c * d) = b * c * d := (mul_assoc b c d).symm
  have habcd : a * (b * c * d) = a * b * c * d := by simp only [mul_assoc]
  have habcd' : a * b * (c * d) = a * b * c * d := by simp only [mul_assoc]
  have habc : a * (b * c) = a * b * c := (mul_assoc a b c).symm
  -- the fully right-bracketed product of four identity points is an isomorphism
  let R : P.obj (a * b * c * d) ≅ P.obj a ⊗ (P.obj b ⊗ (P.obj c ⊗ P.obj d)) :=
    P.ptIso habcd ≪≫ whiskerLeftIso _ (P.ptIso hbcd ≪≫ whiskerLeftIso _ (P.ptIso rfl))
  have hR : R.hom = P.pt habcd (𝟙 _) (P.pt hbcd (𝟙 _)
      (P.pt (rfl : c * d = c * d) (𝟙 _) (𝟙 _))) := by
    simp [R, ptIso_hom, pt_comp_whiskerLeft, pt_comp_whiskerLeft_assoc]
  -- the fully left-bracketed product
  let Q : P.obj (a * b * c * d) ⟶ ((P.obj a ⊗ P.obj b) ⊗ P.obj c) ⊗ P.obj d :=
    P.pt (rfl : a * b * c * d = a * b * c * d) (P.pt (rfl : a * b * c = a * b * c)
      (P.pt (rfl : a * b = a * b) (𝟙 _) (𝟙 _)) (𝟙 _)) (𝟙 _)
  have h₁ : Q ≫ (α_ _ _ _).hom ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ (α_ _ _ _).hom =
      ((P.ω a b c * P.ω a (b * c) d * P.ω b c d : kˣ) : k) • R.hom := by
    have e₁ : Q ≫ (α_ _ _ _).hom ▷ _ = (P.ω a b c : k) •
        P.pt (rfl : a * b * c * d = a * b * c * d) (P.pt habc (𝟙 _)
          (P.pt (rfl : b * c = b * c) (𝟙 _) (𝟙 _))) (𝟙 _) := by
      rw [P.pt_comp_whiskerRight, P.pt_assoc rfl rfl rfl habc, P.smul_pt]
    have e₂ : P.pt (rfl : a * b * c * d = a * b * c * d) (P.pt habc (𝟙 (P.obj a))
          (P.pt (rfl : b * c = b * c) (𝟙 (P.obj b)) (𝟙 (P.obj c)))) (𝟙 (P.obj d)) ≫
          (α_ _ _ _).hom = (P.ω a (b * c) d : k) • P.pt habcd (𝟙 _)
          (P.pt (rfl : b * c * d = b * c * d) (P.pt (rfl : b * c = b * c) (𝟙 _) (𝟙 _)) (𝟙 _)) :=
      P.pt_assoc habc rfl rfl habcd _ _ _
    have e₃ : P.pt habcd (𝟙 (P.obj a)) (P.pt (rfl : b * c * d = b * c * d)
          (P.pt (rfl : b * c = b * c) (𝟙 (P.obj b)) (𝟙 (P.obj c))) (𝟙 (P.obj d))) ≫
          _ ◁ (α_ _ _ _).hom = (P.ω b c d : k) • R.hom := by
      rw [hR, P.pt_comp_whiskerLeft, P.pt_assoc rfl rfl rfl hbcd, P.pt_smul]
    rw [← Category.assoc, e₁, Linear.smul_comp, ← Category.assoc, e₂, Linear.smul_comp, e₃,
      smul_smul, smul_smul]
    simp
  have h₂ : Q ≫ (α_ _ _ _).hom ≫ (α_ _ _ _).hom =
      ((P.ω (a * b) c d * P.ω a b (c * d) : kˣ) : k) • R.hom := by
    have e₁ : Q ≫ (α_ _ _ _).hom = (P.ω (a * b) c d : k) • P.pt habcd'
        (P.pt (rfl : a * b = a * b) (𝟙 _) (𝟙 _)) (P.pt (rfl : c * d = c * d) (𝟙 _) (𝟙 _)) :=
      P.pt_assoc rfl rfl rfl habcd' _ _ _
    have e₂ : P.pt habcd' (P.pt (rfl : a * b = a * b) (𝟙 (P.obj a)) (𝟙 (P.obj b)))
          (P.pt (rfl : c * d = c * d) (𝟙 (P.obj c)) (𝟙 (P.obj d))) ≫ (α_ _ _ _).hom =
        (P.ω a b (c * d) : k) • R.hom := by
      rw [hR]
      exact P.pt_assoc rfl hbcd habcd' habcd _ _ _
    rw [← Category.assoc, e₁, Linear.smul_comp, e₂, smul_smul]
    simp
  have h₃ := P.smul_iso_injective R ((h₁.symm.trans (by rw [pentagon])).trans h₂)
  exact Units.ext h₃

end assoc

end GroupFamily

end PointedCenter

/-!
# Rescaling a group family to a torsion cocycle

The class of a 3-cocycle on a finite group `G` with values in a commutative group is killed by
the order of `G`. When the group of values is divisible, the cocycle is therefore cohomologous
to one whose values have order dividing the order of `G`
(`PointedCenter.exists_torsion_of_cocycle`). For a group family over an algebraically closed
field this gives chosen isomorphisms whose associativity scalars are roots of unity
(`PointedCenter.GroupFamily.exists_rescale_torsion`).
-/

open CategoryTheory MonoidalCategory

namespace PointedCenter

/-- A 3-cocycle on a finite group `G` with values in a commutative group in which every element
has a root of order `|G|` becomes, after multiplication by a coboundary, a cocycle whose values
have order dividing `|G|`. -/
theorem exists_torsion_of_cocycle {G : Type*} [Group G] [Fintype G] {A : Type*} [CommGroup A]
    (ω : G → G → G → A)
    (hω : ∀ a b c d, ω a b c * ω a (b * c) d * ω b c d = ω (a * b) c d * ω a b (c * d))
    (hroot : ∀ x : A, ∃ y : A, y ^ Fintype.card G = x) :
    ∃ η : G → G → A, ∀ a b c,
      (ω a b c * η b c * η a (b * c) * (η a b)⁻¹ * (η (a * b) c)⁻¹) ^ Fintype.card G = 1 := by
  classical
  set ν : G → G → A := fun x y => ∏ d, ω x y d with hν
  have key : ∀ a b c, ω a b c ^ Fintype.card G * ν a (b * c) * ν b c = ν (a * b) c * ν a b := by
    intro a b c
    have h := Finset.prod_congr (rfl : (Finset.univ : Finset G) = Finset.univ)
      (fun d _ => hω a b c d)
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Finset.prod_mul_distrib] at h
    rw [hν]
    dsimp only
    rw [h]
    congr 1
    exact Fintype.prod_equiv (Equiv.mulLeft c) _ _ (fun _ => rfl)
  choose η hη using fun x y => hroot (ν x y)
  refine ⟨η, fun a b c => ?_⟩
  rw [mul_pow, mul_pow, mul_pow, mul_pow, inv_pow, inv_pow, hη, hη, hη, hη]
  have h := key a b c
  calc ω a b c ^ Fintype.card G * ν b c * ν a (b * c) * (ν a b)⁻¹ * (ν (a * b) c)⁻¹
      = (ω a b c ^ Fintype.card G * ν a (b * c) * ν b c) * (ν a b)⁻¹ * (ν (a * b) c)⁻¹ := by
        rw [mul_right_comm (ω a b c ^ Fintype.card G)]
    _ = 1 := by rw [h]; simp

namespace GroupFamily

universe w v u u₁

variable {k : Type u₁} [Field k] {D : Type u} [Category.{v} D] [MonoidalCategory D]
  [Preadditive D] [Linear k D] {G : Type w} [Group G] (P : GroupFamily k D G)

/-- The group family with the same objects whose chosen isomorphisms are multiplied by the units
`η a b`. -/
@[reducible]
def rescale (η : G → G → kˣ) : GroupFamily k D G where
  obj := P.obj
  mulIso a b :=
    { hom := (η a b : k) • (P.mulIso a b).hom
      inv := (((η a b)⁻¹ : kˣ) : k) • (P.mulIso a b).inv
      hom_inv_id := by simp [Linear.smul_comp, Linear.comp_smul, smul_smul]
      inv_hom_id := by simp [Linear.smul_comp, Linear.comp_smul, smul_smul] }
  unitIso := P.unitIso
  exists_smul := P.exists_smul
  id_ne_zero := P.id_ne_zero

@[simp]
theorem rescale_obj (η : G → G → kˣ) : (P.rescale η).obj = P.obj := rfl

/-- The product of two points in a rescaled family. -/
theorem rescale_pt (η : G → G → kˣ) {a b c : G} (h : a * b = c) {X Y : D} (s : P.obj a ⟶ X)
    (t : P.obj b ⟶ Y) :
    (P.rescale η).pt h s t = (((η a b)⁻¹ : kˣ) : k) • P.pt h s t := by
  subst h
  change ((P.rescale η).mulIso a b ≪≫ eqToIso rfl).inv ≫ (s ⊗ₘ t) =
    (((η a b)⁻¹ : kˣ) : k) • ((P.mulIso a b ≪≫ eqToIso rfl).inv ≫ (s ⊗ₘ t))
  change (𝟙 _ ≫ ((((η a b)⁻¹ : kˣ) : k) • (P.mulIso a b).inv)) ≫ (s ⊗ₘ t) =
    (((η a b)⁻¹ : kˣ) : k) • ((𝟙 _ ≫ (P.mulIso a b).inv) ≫ (s ⊗ₘ t))
  rw [Category.id_comp, Category.id_comp, Linear.smul_comp]

variable [MonoidalPreadditive D] [MonoidalLinear k D]

/-- The associativity scalar of a rescaled family is the old one times a coboundary. -/
theorem rescale_ω (η : G → G → kˣ) (a b c : G) :
    (P.rescale η).ω a b c = P.ω a b c * η b c * η a (b * c) * (η a b)⁻¹ * (η (a * b) c)⁻¹ := by
  have habc : a * (b * c) = a * b * c := (mul_assoc a b c).symm
  have h : (P.rescale η).pt (rfl : a * b * c = a * b * c)
        ((P.rescale η).pt (rfl : a * b = a * b) (𝟙 (P.obj a)) (𝟙 (P.obj b))) (𝟙 (P.obj c)) ≫
        (α_ (P.obj a) (P.obj b) (P.obj c)).hom =
      (((P.rescale η).ω a b c : kˣ) : k) • (P.rescale η).pt habc (𝟙 (P.obj a))
        ((P.rescale η).pt (rfl : b * c = b * c) (𝟙 (P.obj b)) (𝟙 (P.obj c))) :=
    (P.rescale η).pt_assoc rfl rfl rfl habc (𝟙 _) (𝟙 _) (𝟙 _)
  have h' := P.pt_assoc (rfl : a * b = a * b) (rfl : b * c = b * c)
    (rfl : a * b * c = a * b * c) habc (𝟙 _) (𝟙 _) (𝟙 _)
  rw [rescale_pt, rescale_pt, rescale_pt, rescale_pt, P.smul_pt, P.pt_smul, Linear.smul_comp,
    Linear.smul_comp, h', smul_smul, smul_smul, smul_smul, smul_smul] at h
  have h₂ := P.smul_pt_pt_injective rfl habc h
  apply Units.ext
  have h₃ : ((η a b : kˣ) : k) ≠ 0 := (η a b).ne_zero
  have h₄ : ((η (a * b) c : kˣ) : k) ≠ 0 := (η (a * b) c).ne_zero
  have h₅ : ((η b c : kˣ) : k) ≠ 0 := (η b c).ne_zero
  have h₆ : ((η a (b * c) : kˣ) : k) ≠ 0 := (η a (b * c)).ne_zero
  simp only [Units.val_mul, Units.val_inv_eq_inv_val] at h₂ ⊢
  field_simp at h₂ ⊢
  linear_combination -h₂

/-- Over a field in which every unit has a root of order `|G|`, the chosen isomorphisms of a
group family on a finite group can be rescaled so that all associativity scalars have order
dividing `|G|`. -/
theorem exists_rescale_torsion [Fintype G]
    (hroot : ∀ x : kˣ, ∃ y : kˣ, y ^ Fintype.card G = x) :
    ∃ η : G → G → kˣ, ∀ a b c, (P.rescale η).ω a b c ^ Fintype.card G = 1 := by
  obtain ⟨η, hη⟩ := exists_torsion_of_cocycle P.ω P.ω_cocycle hroot
  exact ⟨η, fun a b c => by rw [rescale_ω]; exact hη a b c⟩

end GroupFamily

/-- In an algebraically closed field every unit has roots of every positive order. -/
theorem exists_units_pow_eq {k : Type*} [Field k] [IsAlgClosed k] {n : ℕ} (hn : 0 < n)
    (x : kˣ) : ∃ y : kˣ, y ^ n = x := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x : k) hn
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hz
    exact x.ne_zero hz.symm
  exact ⟨Units.mk0 z hz0, Units.ext (by simpa using hz)⟩

end PointedCenter
