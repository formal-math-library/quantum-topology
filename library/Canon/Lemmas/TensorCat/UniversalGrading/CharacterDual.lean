/-
The universal grading group of a non-degenerate braided fusion category as the dual of the
group of invertible objects.
-/
import Canon.Lemmas.TensorCat.MugerCenterSimple
import Canon.Lemmas.TensorCat.NilpotentSubcategory
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.Lemmas.TensorCat.UniversalGrading.MonodromyScalar
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Gradings whose trivial degree is the centralizer of the invertible objects

Let `C` be a braided fusion category with trivial Müger centre over an algebraically closed
field of characteristic zero, `d` a surjective multiplicative degree on its simple classes with
values in a group `U`, such that a class has degree `1` exactly when it centralizes every
invertible object, and `o` a realisation of an abelian group `A` as the group of isomorphism
classes of invertible objects.  The monodromy scalar gives a pairing of `U` and `A` which is
perfect, so `U` is isomorphic to the character group of `A`.

* `TensorCat.bijective_of_bilinear`: a pairing of two finite groups, the second
  abelian, with values in the units of a field with enough roots of unity and with no kernel on
  either side, is perfect.
* `TensorCat.exists_simple_hom_ne_zero_tensor`: a tensor product of two simple objects has a
  simple constituent.
* `TensorCat.eq_unit_of_forall_centralize_simple`: with trivial Müger centre, a simple object
  centralizing all simple objects is isomorphic to the unit object.
* `TensorCat.exists_mulEquiv_monoidHom_of_degree`: the isomorphism of `U` with the character
  group of `A` given by the monodromy scalars.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace TensorCat

/-- A pairing of a finite group `U` and a finite abelian group `A` with values in the units of
an algebraically closed field of characteristic zero whose kernels on both sides are trivial
identifies `U` with the character group of `A`. -/
theorem bijective_of_bilinear {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {U A : Type*} [Group U] [Finite U] [CommGroup A] [Finite A] (B : U →* A →* kˣ)
    (hU : ∀ u, (∀ a, B u a = 1) → u = 1) (hA : ∀ a, (∀ u, B u a = 1) → a = 1) :
    Function.Bijective B := by
  have hinj : Function.Injective B :=
    (injective_iff_map_eq_one B).2 fun u hu => hU u fun a => by rw [hu]; rfl
  let : CommGroup U :=
    { ‹Group U› with mul_comm := fun a b => hinj (by rw [map_mul, map_mul]; exact mul_comm (B a) (B b)) }
  have : NeZero (Monoid.exponent A : k) := ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  have : NeZero (Monoid.exponent U : k) := ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  have hB' : Function.Injective (B.flip : A →* U →* kˣ) :=
    (injective_iff_map_eq_one (B.flip : A →* U →* kˣ)).2 fun a ha => hA a fun u =>
      DFunLike.congr_fun ha u
  have hcU := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity U k
  have hcA := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity A k
  have : Finite (U →* kˣ) := Nat.finite_of_card_ne_zero (by rw [hcU]; exact Nat.card_pos.ne')
  have : Finite (A →* kˣ) := Nat.finite_of_card_ne_zero (by rw [hcA]; exact Nat.card_pos.ne')
  have hcard : Nat.card U = Nat.card (A →* kˣ) := by
    refine le_antisymm (Nat.card_le_card_of_injective B hinj) ?_
    rw [hcA, ← hcU]
    exact Nat.card_le_card_of_injective B.flip hB'
  exact (Nat.bijective_iff_injective_and_card B).2 ⟨hinj, hcard⟩

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C]

variable (k) in
include k in
/-- The tensor product of two simple objects of a fusion category has a simple constituent. -/
theorem exists_simple_hom_ne_zero_tensor (X Y : C) [Simple X] [Simple Y] :
    ∃ (Z : SimpleClass C) (f : Z.out ⟶ X ⊗ Y), f ≠ 0 := by
  obtain ⟨S, hS, i, p, hip⟩ := (IsSemisimple.isSemisimpleObject (X ⊗ Y)).exists_simple_retract
    (not_isZero_tensor_of_isFusion k (Simple.not_isZero X) (Simple.not_isZero Y))
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso S
  refine ⟨SimpleClass.mk S, e.hom ≫ i, fun h0 => id_nonzero S ?_⟩
  rw [← hip, ← Category.id_comp i, ← e.inv_hom_id, Category.assoc e.inv, h0, comp_zero, zero_comp]

variable [BraidedCategory C]

variable (k) in
include k in
/-- An object that centralizes every simple object is transparent. -/
theorem mugerCenter_of_forall_centralize_simple (X : C)
    (hX : ∀ Z : SimpleClass C, Centralize X Z.out) : mugerCenter C X := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  rw [mugerCenter_iff]
  intro Y
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k Y
  have h1 : ∀ j, Centralize (S j) X := fun j => by
    have := hS j
    obtain ⟨f⟩ := SimpleClass.nonempty_out_mk_iso (S j)
    exact ((hX _).of_iso_right f).symm
  exact ((Centralize.of_isBilimit hb h1).of_iso_left e.symm).symm

variable (k) in
include k in
/-- With trivial Müger centre, a simple object centralizing every simple object is isomorphic
to the unit object. -/
theorem eq_unit_of_forall_centralize_simple (hC : HasTrivialMugerCenter C) (X : C) [Simple X]
    (hX : ∀ Z : SimpleClass C, Centralize X Z.out) : Nonempty (X ≅ 𝟙_ C) :=
  have := IsFusion.simple_unit k C
  (hasTrivialMugerCenter_iff_forall_simple k).1 hC X ‹_›
    (mugerCenter_of_forall_centralize_simple k X hX)

variable [IsAlgClosed k] [CharZero k]

/-- **The universal grading group is dual to the group of invertible objects.**  Let `d` be a
surjective degree on the simple classes of a braided fusion category with trivial Müger centre,
multiplicative along constituents of tensor products, such that the classes of degree `1` are
those centralizing every invertible object, and let `o` realise the abelian group `A` as the
group of classes of invertible objects.  Then `U` is isomorphic to the character group of `A` by
the scalars of the double braidings. -/
theorem exists_mulEquiv_monoidHom_of_degree {U : Type*} [Group U] {A : Type*} [CommGroup A]
    (hC : HasTrivialMugerCenter C) (d : SimpleClass C → U) (hd : Function.Surjective d)
    (hmul : ∀ (a b c : SimpleClass C) (f : c.out ⟶ a.out ⊗ b.out), f ≠ 0 → d c = d a * d b)
    (hone : ∀ a : SimpleClass C,
      d a = 1 ↔ ∀ g : C, IsInvertible g → Centralize g a.out)
    (o : A → C) (ho : ∀ x, IsInvertible (o x))
    (homul : ∀ x y, Nonempty (o (x * y) ≅ o x ⊗ o y))
    (hoone : ∀ x, Nonempty (o x ≅ 𝟙_ C) → x = 1)
    (hosurj : ∀ g : C, IsInvertible g → ∃ x, Nonempty (g ≅ o x)) :
    ∃ e : U ≃* (A →* kˣ), ∀ (a : SimpleClass C) (x : A),
      ((e (d a) x : kˣ) : k) = monodromyScalar k (o x) a.out := by
  have hsimple : ∀ x, Simple (o x) := fun x => by
    have := IsFusion.simple_unit k C
    have := (ho x).simple_tensor_left k (𝟙_ C)
    exact Simple.of_iso (ρ_ (o x)).symm
  have hA1 : Nonempty (o (1 : A) ≅ 𝟙_ C) := by
    obtain ⟨x, ⟨e⟩⟩ := hosurj (𝟙_ C) IsInvertible.unit
    obtain rfl := hoone x ⟨e.symm⟩
    exact ⟨e.symm⟩
  have hoinj : ∀ x y : A, Nonempty (o x ≅ o y) → x = y := fun x y ⟨e⟩ => by
    obtain ⟨i⟩ := homul x y⁻¹
    obtain ⟨j⟩ := homul y y⁻¹
    obtain ⟨l⟩ := hA1
    rw [mul_inv_cancel] at j
    exact mul_inv_eq_one.1 (hoone _ ⟨i ≪≫ whiskerRightIso e _ ≪≫ j.symm ≪≫ l⟩)
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : Finite U := Finite.of_surjective d hd
  have : Finite A := Finite.of_injective (fun x => @SimpleClass.mk C _ _ (o x) (hsimple x))
    fun x y h => hoinj x y ((@SimpleClass.mk_eq_mk_iff C _ _ _ _ (hsimple x) (hsimple y)).1 h)
  -- the scalar pairing, as a function of a class and of an element of `A`
  let χ : SimpleClass C → A → k := fun a x => monodromyScalar k (o x) a.out
  have hχne : ∀ a x, χ a x ≠ 0 := fun a x => monodromyScalar_ne_zero (ho x) a.out
  have hχhom : ∀ a b c (f : c.out ⟶ a.out ⊗ b.out), f ≠ 0 → ∀ x, χ c x = χ a x * χ b x :=
    fun a b c f hf x => monodromyScalar_eq_mul_of_hom (ho x) f hf
  have hχone : ∀ a, d a = 1 → ∀ x, χ a x = 1 := fun a ha x =>
    (monodromyScalar_eq_one_iff (ho x) _).2 ((hone a).1 ha _ (ho x))
  -- classes of the same degree have the same scalars
  have hχeq : ∀ a b, d a = d b → ∀ x, χ a x = χ b x := fun a b hab x => by
    obtain ⟨c, hc⟩ := hd (d b)⁻¹
    obtain ⟨z, f, hf⟩ := exists_simple_hom_ne_zero_tensor k a.out c.out
    obtain ⟨z', f', hf'⟩ := exists_simple_hom_ne_zero_tensor k b.out c.out
    have h := hχone z (by rw [hmul _ _ _ f hf, hab, hc, mul_inv_cancel]) x
    have h' := hχone z' (by rw [hmul _ _ _ f' hf', hc, mul_inv_cancel]) x
    rw [hχhom _ _ _ f hf x] at h
    rw [hχhom _ _ _ f' hf' x] at h'
    exact mul_right_cancel₀ (hχne c x) (h.trans h'.symm)
  choose s hs using hd
  have hχs : ∀ a x, χ a x = χ (s (d a)) x := fun a => hχeq a _ (hs _).symm
  let φ : U → A →* kˣ := fun u => MonoidHom.mk' (fun x => Units.mk0 (χ (s u) x) (hχne _ _))
    fun x y => Units.ext (by
      obtain ⟨i⟩ := homul x y
      exact (monodromyScalar_congr_left i ((ho x).tensor (ho y)) _).trans
        (monodromyScalar_tensor_left (ho x) (ho y) _))
  let B : U →* A →* kˣ := MonoidHom.mk' φ fun u v => MonoidHom.ext fun x => Units.ext (by
    obtain ⟨z, f, hf⟩ := exists_simple_hom_ne_zero_tensor k (s u).out (s v).out
    change χ (s (u * v)) x = χ (s u) x * χ (s v) x
    rw [← hχhom _ _ _ f hf x, hχs z x, hmul _ _ _ f hf, hs, hs])
  refine ⟨MulEquiv.ofBijective B (bijective_of_bilinear B (fun u hu => ?_)
    (fun x hx => hoone x ?_)), fun a x => (hχs a x).symm⟩
  · rw [← hs u, hone]
    intro g hg
    obtain ⟨x, ⟨e⟩⟩ := hosurj g hg
    refine ((monodromyScalar_eq_one_iff (k := k) (ho x) _).1 ?_).of_iso_left e.symm
    exact congrArg Units.val (hu x)
  · have := hsimple x
    refine eq_unit_of_forall_centralize_simple k hC (o x) fun Z =>
      (monodromyScalar_eq_one_iff (k := k) (ho x) _).1 ?_
    exact (hχs Z x).trans (congrArg Units.val (hx (d Z)))

end TensorCat
