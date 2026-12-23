import Canon.Lemmas.BraidRep.CenterMap
import Canon.Lemmas.PointedCenter.Retracts
import Canon.Lemmas.TensorCat.BosonHalves
import Canon.Lemmas.TensorCat.Orbit.Center
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Lemmas.TensorCat.SimpleUnit
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Finite braid group images on the tensor powers of `hat χ X`

Let `b` be a boson of a braided fusion category `C`, not isomorphic to the unit object, and `X`
an object whose double braiding with the boson is a sign `χ (-1)` and such that `X ⊗ X` is a sum
of the unit object and of simple objects fixed by the boson.  The object
`TensorCat.hat χ X` of the centre of the category of objects with an action of `ℤˣ` lifts to
the centre of the idempotent completion of the orbit category of the boson, where its
underlying object is a sum of objects with a tensor inverse; hence the braid groups act on its
tensor powers through finite groups.

* `TensorCat.Boson.imgFamily`: the images of the simple objects under the functors `b.img 1`
  and `b.img χ`, with the properties needed by
  `PointedCenter.finite_range_rep_center_of_retracts`.
* `TensorCat.Boson.exists_sum_invertible_retracts`: the image of `X ⊗ X` is a sum of objects
  with a tensor inverse.
* `TensorCat.finite_range_rep_of_lift`: finiteness passes from the lift of an object of the
  centre to the idempotent-completed orbit category back to the object.
* `TensorCat.finite_range_rep_hat`: the braid groups have finite images on the tensor powers of
  `hat χ X`.
-/

open CategoryTheory MonoidalCategory CategoryTheory.Limits

universe w v u

attribute [local instance] CategoryTheory.Idempotents.Karoubi.monoidalCategoryStruct
  CategoryTheory.Idempotents.Karoubi.monoidalCategory

namespace TensorCat

open CategoryTheory.Idempotents

attribute [local instance] CategoryTheory.Idempotents.Karoubi.linear

section Family

/-- The identity of a direct sum of finitely many simple objects, seen through an additive
functor, is a finite sum of morphisms through the images of the members of a family that
contains every simple object up to isomorphism. -/
theorem IsSemisimpleObject.exists_sum_map_eq_id {C : Type u} [Category.{v} C] [Preadditive C]
    {D : Type*} [Category D] [Preadditive D] (F : C ⥤ D) [F.Additive] {m : ℕ} (S : Fin m → C)
    (hS : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)) {V : C}
    (hV : ∃ (n : ℕ) (S' : Fin n → C) (b : Bicone S'),
      (∀ i, Simple (S' i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (V ≅ b.pt)) :
    ∃ (T : Type) (_ : Fintype T) (l : T → Fin m) (a : ∀ t, F.obj V ⟶ F.obj (S (l t)))
      (b : ∀ t, F.obj (S (l t)) ⟶ F.obj V), ∑ t, a t ≫ b t = 𝟙 (F.obj V) := by
  obtain ⟨n, S', bc, hS', ⟨hb⟩, ⟨e⟩⟩ := hV
  choose l hl using fun t => hS (S' t) (hS' t)
  have φ : ∀ t, S' t ≅ S (l t) := fun t => (hl t).some
  refine ⟨Fin n, inferInstance, l, fun t => F.map (e.hom ≫ bc.π t ≫ (φ t).hom),
    fun t => F.map ((φ t).inv ≫ bc.ι t ≫ e.inv), ?_⟩
  simp only [← F.map_comp, ← F.map_sum, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← F.map_id]
  congr 1
  have h1 : ∀ t, e.hom ≫ bc.π t ≫ bc.ι t ≫ e.inv = e.hom ≫ (bc.π t ≫ bc.ι t) ≫ e.inv := by
    intro t; simp
  rw [Finset.sum_congr rfl fun t _ => h1 t, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
    IsBilimit.total hb, Category.id_comp, e.hom_inv_id]

end Family

section BosonFamily

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- A character of `ℤˣ` squares to the trivial character. -/
theorem units_int_char_mul_self (χ : ℤˣ →* k) : χ * χ = 1 := by
  ext g
  rw [MonoidHom.mul_apply, ← map_mul, Int.units_mul_self, map_one, MonoidHom.one_apply]

/-- The images of the members of a family of objects under the two functors `b.img 1` and
`b.img χ`, indexed by the member and a Boolean (`true` for the character `χ`). -/
def Boson.imgFamily (b : Boson C) (χ : ℤˣ →* k) {m : ℕ} (S : Fin m → C) :
    Fin m × Bool → Karoubi (Orbit b.involution) :=
  fun j => (b.img (cond j.2 χ 1)).obj (S j.1)

/-- The product of two of the characters `1`, `χ` of `ℤˣ` is again one of them. -/
theorem cond_char_mul_cond_char (χ : ℤˣ →* k) (c c' : Bool) :
    cond c χ 1 * cond c' χ 1 = cond (xor c c') χ 1 := by
  cases c <;> cases c' <;> simp [units_int_char_mul_self]

/-- In a semisimple locally finite category whose simple objects are, up to isomorphism, the
members of a finite family `S`, the identity of the tensor product of two members of the family
of images of `S` is a finite sum of morphisms through members of that family. -/
theorem Boson.exists_sum_imgFamily_tensor [IsLocallyFinite k C] [IsSemisimple C] (b : Boson C)
    (χ : ℤˣ →* k) {m : ℕ}
    (S : Fin m → C) (hS : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)) (i j : Fin m × Bool) :
    ∃ (T : Type) (_ : Fintype T) (l : T → Fin m × Bool)
      (a : ∀ t, b.imgFamily χ S i ⊗ b.imgFamily χ S j ⟶ b.imgFamily χ S (l t))
      (b' : ∀ t, b.imgFamily χ S (l t) ⟶ b.imgFamily χ S i ⊗ b.imgFamily χ S j),
      ∑ t, a t ≫ b' t = 𝟙 (b.imgFamily χ S i ⊗ b.imgFamily χ S j) := by
  obtain ⟨T, hT, l, a, b', hab⟩ :=
    IsSemisimpleObject.exists_sum_map_eq_id (b.img (cond (xor i.2 j.2) χ 1)) S hS
      (exists_bicone_simple k (S i.1 ⊗ S j.1))
  let e : b.imgFamily χ S i ⊗ b.imgFamily χ S j ≅
      (b.img (cond (xor i.2 j.2) χ 1)).obj (S i.1 ⊗ S j.1) :=
    b.imgTensorIso (cond i.2 χ 1) (cond j.2 χ 1) (S i.1) (S j.1) ≪≫
      eqToIso (by rw [cond_char_mul_cond_char])
  refine ⟨T, hT, fun t => (l t, xor i.2 j.2), fun t => e.hom ≫ a t, fun t => b' t ≫ e.inv, ?_⟩
  change ∑ t, (e.hom ≫ a t) ≫ b' t ≫ e.inv = _
  have h1 : ∀ t, (e.hom ≫ a t) ≫ b' t ≫ e.inv = e.hom ≫ (a t ≫ b' t) ≫ e.inv := by
    intro t; simp
  rw [Finset.sum_congr rfl fun t _ => h1 t, ← Preadditive.comp_sum, ← Preadditive.sum_comp, hab,
    Category.id_comp, e.hom_inv_id]

omit [MonoidalLinear k C] in
/-- The unit object of the idempotent-completed orbit category is a retract of a member of the
family of images of a family that contains the unit object up to isomorphism. -/
theorem Boson.exists_retract_unit_imgFamily (b : Boson C) (χ : ℤˣ →* k) {m : ℕ} (S : Fin m → C)
    (j₀ : Fin m) (e : 𝟙_ C ≅ S j₀) :
    ∃ j, Nonempty (Retract (𝟙_ (Karoubi (Orbit b.involution))) (b.imgFamily χ S j)) :=
  ⟨(j₀, false), ⟨Retract.ofIso (b.imgUnitIso ≪≫ (b.img (1 : ℤˣ →* k)).mapIso e)⟩⟩

/-- Each member of the family of images of a family of simple objects has finitely many
idempotent endomorphisms. -/
theorem Boson.finite_idempotents_imgFamily [IsAlgClosed k] [IsFusion k C] (b : Boson C)
    (χ : ℤˣ →* k) {m : ℕ} (S : Fin m → C) (hS : ∀ i, Simple (S i)) (j : Fin m × Bool) :
    {e : b.imgFamily χ S j ⟶ b.imgFamily χ S j | e ≫ e = e}.Finite :=
  haveI := hS j.1
  b.finite_idempotents_img (cond j.2 χ 1) (S j.1)

/-- The image of the unit object under `b.img χ` is its own two-sided tensor inverse. -/
theorem Boson.exists_inverse_img_unit (b : Boson C) (χ : ℤˣ →* k) :
    ∃ S' : Karoubi (Orbit b.involution),
      Nonempty ((b.img χ).obj (𝟙_ C) ⊗ S' ≅ 𝟙_ _) ∧
        Nonempty (S' ⊗ (b.img χ).obj (𝟙_ C) ≅ 𝟙_ _) := by
  have e : (b.img χ).obj (𝟙_ C) ⊗ (b.img χ).obj (𝟙_ C) ≅ 𝟙_ (Karoubi (Orbit b.involution)) :=
    b.imgTensorIso χ χ (𝟙_ C) (𝟙_ C) ≪≫ eqToIso (by rw [units_int_char_mul_self]) ≪≫
      (b.img (1 : ℤˣ →* k)).mapIso (λ_ (𝟙_ C)) ≪≫ b.imgUnitIso.symm
  exact ⟨_, ⟨e⟩, ⟨e⟩⟩

/-- Let `X ⊗ X` be a sum of the unit object and of simple objects `Y i` fixed by a boson `b`,
with `Hom(𝟙, Y i ⊗ Y i)` of dimension one and `End(Y i ⊗ Y i)` of dimension at most three.
Then the identity of the image of `X ⊗ X` under `b.img χ` (and of any object isomorphic to it)
is a finite sum of morphisms through objects that have a two-sided tensor inverse and are
retracts of members of the family of images of the simple objects. -/
theorem Boson.exists_sum_invertible_retracts [IsAlgClosed k] [IsFusion k C] (h2 : (2 : k) ≠ 0)
    (b : Boson C) (hb : ∀ f : 𝟙_ C ⟶ b.Z, f = 0) (χ : ℤˣ →* k) (X : C) {r : ℕ} (Y : Fin r → C)
    (hY : ∀ i, Simple (Y i)) (hYZ : ∀ i, Nonempty (Y i ⊗ b.Z ≅ Y i))
    (hY1 : ∀ i, Module.finrank k (𝟙_ C ⟶ Y i ⊗ Y i) = 1)
    (hY3 : ∀ i, Module.finrank k (Y i ⊗ Y i ⟶ Y i ⊗ Y i) ≤ 3)
    (p₀ : X ⊗ X ⟶ 𝟙_ C) (q₀ : 𝟙_ C ⟶ X ⊗ X) (p : ∀ i, X ⊗ X ⟶ Y i) (q : ∀ i, Y i ⟶ X ⊗ X)
    (hXX : p₀ ≫ q₀ + ∑ i, p i ≫ q i = 𝟙 (X ⊗ X)) {m : ℕ} (S : Fin m → C)
    (hall : ∀ V : C, Simple V → ∃ i, Nonempty (V ≅ S i))
    (W : Karoubi (Orbit b.involution)) (e : W ≅ (b.img χ).obj (X ⊗ X)) :
    ∃ (ι : Type) (_ : Fintype ι) (P : ι → Karoubi (Orbit b.involution)) (r' : ∀ i, W ⟶ P i)
      (p' : ∀ i, P i ⟶ W),
      (∀ i, (∃ S' : Karoubi (Orbit b.involution),
          Nonempty (P i ⊗ S' ≅ 𝟙_ _) ∧ Nonempty (S' ⊗ P i ≅ 𝟙_ _)) ∧
        ∃ j, Nonempty (Retract (P i) (b.imgFamily χ S j))) ∧ ∑ i, r' i ≫ p' i = 𝟙 W := by
  obtain ⟨j₀, ⟨e₀⟩⟩ := hall (𝟙_ C) (IsFusion.simple_unit k C)
  choose jY hjY using fun i => hall (Y i) (hY i)
  have φ : ∀ i, Y i ≅ S (jY i) := fun i => (hjY i).some
  choose P₁ P₂ r₁ p₁ r₂ p₂ h₁ h₂ hsum hinv₁ hinv₂ using fun i =>
    haveI := hY i
    b.exists_invertible_halves_img h2 hb χ (Y i) (hYZ i) (hY1 i) (hY3 i)
  let F := b.img χ
  have hR₁ : ∀ i, Retract (P₁ i) (F.obj (S (jY i))) := fun i =>
    ⟨p₁ i ≫ F.map (φ i).hom, F.map (φ i).inv ≫ r₁ i, by
      rw [Category.assoc, ← F.map_comp_assoc, Iso.hom_inv_id, F.map_id, Category.id_comp, h₁]⟩
  have hR₂ : ∀ i, Retract (P₂ i) (F.obj (S (jY i))) := fun i =>
    ⟨p₂ i ≫ F.map (φ i).hom, F.map (φ i).inv ≫ r₂ i, by
      rw [Category.assoc, ← F.map_comp_assoc, Iso.hom_inv_id, F.map_id, Category.id_comp, h₂]⟩
  let P : Option (Fin r × Bool) → Karoubi (Orbit b.involution) := fun o =>
    match o with
    | none => F.obj (𝟙_ C)
    | some (i, false) => P₁ i
    | some (i, true) => P₂ i
  let r' : ∀ o, W ⟶ P o := fun o =>
    match o with
    | none => e.hom ≫ F.map p₀
    | some (i, false) => e.hom ≫ F.map (p i) ≫ r₁ i
    | some (i, true) => e.hom ≫ F.map (p i) ≫ r₂ i
  let p' : ∀ o, P o ⟶ W := fun o =>
    match o with
    | none => F.map q₀ ≫ e.inv
    | some (i, false) => p₁ i ≫ F.map (q i) ≫ e.inv
    | some (i, true) => p₂ i ≫ F.map (q i) ≫ e.inv
  refine ⟨Option (Fin r × Bool), inferInstance, P, r', p', ?_, ?_⟩
  · rintro (_ | ⟨i, _ | _⟩)
    · exact ⟨b.exists_inverse_img_unit χ, (j₀, true), ⟨Retract.ofIso (F.mapIso e₀)⟩⟩
    · exact ⟨hinv₁ i, (jY i, true), ⟨hR₁ i⟩⟩
    · exact ⟨hinv₂ i, (jY i, true), ⟨hR₂ i⟩⟩
  · rw [Fintype.sum_option, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    change (e.hom ≫ F.map p₀) ≫ F.map q₀ ≫ e.inv +
      ∑ i, ((e.hom ≫ F.map (p i) ≫ r₂ i) ≫ p₂ i ≫ F.map (q i) ≫ e.inv +
        (e.hom ≫ F.map (p i) ≫ r₁ i) ≫ p₁ i ≫ F.map (q i) ≫ e.inv) = 𝟙 W
    have h3 : ∀ i, (e.hom ≫ F.map (p i) ≫ r₂ i) ≫ p₂ i ≫ F.map (q i) ≫ e.inv +
        (e.hom ≫ F.map (p i) ≫ r₁ i) ≫ p₁ i ≫ F.map (q i) ≫ e.inv =
        e.hom ≫ F.map (p i ≫ q i) ≫ e.inv := by
      intro i
      have h4 : F.map (p i ≫ q i) = F.map (p i) ≫ (r₁ i ≫ p₁ i + r₂ i ≫ p₂ i) ≫ F.map (q i) := by
        rw [hsum i, Category.id_comp, F.map_comp]
      rw [h4]
      simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
      rw [add_comm]
    rw [Finset.sum_congr rfl fun i _ => h3 i, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
      ← F.map_sum]
    have h5 : (e.hom ≫ F.map p₀) ≫ F.map q₀ ≫ e.inv = e.hom ≫ F.map (p₀ ≫ q₀) ≫ e.inv := by
      rw [F.map_comp]; simp only [Category.assoc]
    rw [h5, ← Preadditive.comp_add, ← Preadditive.add_comp, ← F.map_add, hXX, F.map_id,
      Category.id_comp, e.hom_inv_id]

end BosonFamily

section Main

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C]

/-- Finiteness of the braid group images on the tensor powers of an object of the centre that
centralises a central involution follows from that of its lift to the centre of the
idempotent-completed orbit category. -/
theorem finite_range_rep_of_lift {𝒜 : Type*} [Category 𝒜] [MonoidalCategory 𝒜] [Preadditive 𝒜]
    [MonoidalPreadditive 𝒜] (B : CentralInvolution 𝒜) (T : Center 𝒜)
    (hT : (T.2.β B.Z.1).hom ≫ (B.Z.2.β T.1).hom = 𝟙 (T.1 ⊗ B.Z.1)) (n : ℕ)
    (h : (Set.range (BraidRep.rep (Karoubi.centerObj (Orbit.centerObj B T hT)) n)).Finite) :
    (Set.range (BraidRep.rep T n)).Finite := by
  have h1 : (Set.range (BraidRep.rep (Orbit.centerObj B T hT) n)).Finite := by
    refine BraidRep.finite_range_rep_center_of_map (toKaroubi (Orbit B)) (Orbit.centerObj B T hT)
      (Karoubi.centerObj (Orbit.centerObj B T hT)) (Iso.refl _) ?_ n h
    apply Karoubi.Hom.ext
    change ((Orbit.centerObj B T hT).1 ◁ 𝟙 (Orbit.centerObj B T hT).1 ≫
        ((Orbit.centerObj B T hT).2.β (Orbit.centerObj B T hT).1).hom) ≫
        (𝟙 (Orbit.centerObj B T hT).1 ⊗ₘ 𝟙 (Orbit.centerObj B T hT).1) ≫ 𝟙 _ =
      (𝟙 (Orbit.centerObj B T hT).1 ⊗ₘ 𝟙 (Orbit.centerObj B T hT).1) ≫ 𝟙 _ ≫
        ((Orbit.centerObj B T hT).2.β (Orbit.centerObj B T hT).1).hom
    simp only [id_tensorHom_id, MonoidalCategory.whiskerLeft_id, Category.comp_id,
      Category.id_comp]
  refine BraidRep.finite_range_rep_center_of_map (Orbit.functor B) T (Orbit.centerObj B T hT)
    (Iso.refl _) ?_ n h1
  simp only [Iso.refl_hom, Orbit.functor_μ, Orbit.centerObj_β]
  change (Orbit.incIso (T.2.β T.1)).hom ≫ (𝟙 (Orbit.of T.1) ⊗ₘ 𝟙 (Orbit.of T.1)) ≫
      𝟙 (Orbit.of T.1 ⊗ Orbit.of T.1) =
    (𝟙 (Orbit.of T.1) ⊗ₘ 𝟙 (Orbit.of T.1)) ≫ 𝟙 (Orbit.of T.1 ⊗ Orbit.of T.1) ≫
      Orbit.inc (T.2.β T.1).hom
  rw [id_tensorHom_id]
  change Orbit.inc (T.2.β T.1).hom ≫ 𝟙 (Orbit.of (T.1 ⊗ T.1)) ≫ 𝟙 (Orbit.of (T.1 ⊗ T.1)) =
    𝟙 (Orbit.of (T.1 ⊗ T.1)) ≫ 𝟙 (Orbit.of (T.1 ⊗ T.1)) ≫ Orbit.inc (T.2.β T.1).hom
  rw [Category.comp_id, Category.comp_id, Category.id_comp, Category.id_comp]

/-- Let `b` be a boson, not isomorphic to the unit object, of a braided fusion category, and `X`
an object whose double braiding with the boson is the scalar `χ (-1)` and such that `X ⊗ X` is a
sum of the unit object and of simple objects `Y i` fixed by the boson, with `Hom(𝟙, Y i ⊗ Y i)`
of dimension one and `End(Y i ⊗ Y i)` of dimension at most three.  Then the braid groups have
finite images on the tensor powers of `hat χ X`. -/
theorem finite_range_rep_hat (h2 : (2 : k) ≠ 0) (b : Boson C) (hb : ∀ f : 𝟙_ C ⟶ b.Z, f = 0)
    (χ : ℤˣ →* k) (X : C) (hmon : (β_ b.Z X).hom ≫ (β_ X b.Z).hom = χ (-1) • 𝟙 (b.Z ⊗ X))
    {r : ℕ} (Y : Fin r → C) (hY : ∀ i, Simple (Y i)) (hYZ : ∀ i, Nonempty (Y i ⊗ b.Z ≅ Y i))
    (hY1 : ∀ i, Module.finrank k (𝟙_ C ⟶ Y i ⊗ Y i) = 1)
    (hY3 : ∀ i, Module.finrank k (Y i ⊗ Y i ⟶ Y i ⊗ Y i) ≤ 3)
    (p₀ : X ⊗ X ⟶ 𝟙_ C) (q₀ : 𝟙_ C ⟶ X ⊗ X) (p : ∀ i, X ⊗ X ⟶ Y i) (q : ∀ i, Y i ⟶ X ⊗ X)
    (hXX : p₀ ≫ q₀ + ∑ i, p i ≫ q i = 𝟙 (X ⊗ X)) (n : ℕ) :
    (Set.range (BraidRep.rep (hat χ X) n)).Finite := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have : IsSemisimple C := IsMultifusion.toIsSemisimple (k := k)
  have := Karoubi.monoidalLinear k (C := Orbit b.involution)
  refine finite_range_rep_of_lift b.involution (hat χ X) (hat_centralizes b χ X hmon) n ?_
  obtain ⟨m, S, hS, hall⟩ := IsMultifusion.finite_simples (k := k) (C := C)
  obtain ⟨j₀, ⟨e₀⟩⟩ := hall (𝟙_ C) (IsFusion.simple_unit k C)
  have h1 : 𝟙 (𝟙_ C) ≠ 0 := by
    have := IsFusion.simple_unit k C
    exact id_nonzero _
  have hsc : IsScalarAction χ (scalarAction χ X ⊗ (⟨X, 1⟩ : Action C ℤˣ)) := by
    have h := (isScalarAction_scalarAction χ X).tensor (isScalarAction_one (k := k) X)
    rwa [mul_one] at h
  let e' : scalarAction χ X ⊗ (⟨X, 1⟩ : Action C ℤˣ) ≅ scalarAction χ (X ⊗ X) :=
    { hom := (homEquivOfIsScalarAction hsc (isScalarAction_scalarAction χ (X ⊗ X))).symm (𝟙 _)
      inv := (homEquivOfIsScalarAction (isScalarAction_scalarAction χ (X ⊗ X)) hsc).symm (𝟙 _)
      hom_inv_id := by
        apply Action.Hom.ext
        exact Category.id_comp _
      inv_hom_id := by
        apply Action.Hom.ext
        exact Category.id_comp _ }
  let e : (Karoubi.centerObj (Orbit.centerObj b.involution (hat χ X)
      (hat_centralizes b χ X hmon))).1 ≅ (b.img χ).obj (X ⊗ X) :=
    (toKaroubi (Orbit b.involution)).mapIso ((Orbit.functor b.involution).mapIso e')
  exact PointedCenter.finite_range_rep_center_of_retracts (k := k)
    (fun f => b.exists_smul_of_end_unit hb f) (b.id_unit_ne_zero h1)
    (b.imgFamily χ S) (fun j => b.finite_idempotents_imgFamily χ S hS j)
    (b.exists_retract_unit_imgFamily χ S j₀ e₀)
    (fun i j => b.exists_sum_imgFamily_tensor χ S hall i j) _
    (b.exists_sum_invertible_retracts h2 hb χ X Y hY hYZ hY1 hY3 p₀ q₀ p q hXX S hall _ e) n

end Main

end TensorCat
