import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Simple

/-!
# Families of simple objects indexed by a group

Let `X : G → C` be a family of simple objects of a monoidal category, indexed by a group, such
that every simple object is isomorphic to `X g` for exactly one `g` and `X g ⊗ X h` is
isomorphic to `X (g * h)`.

* `TensorCat.exists_mulEquiv_of_simple_families`: two such families differ by an isomorphism
  of the groups.
* `TensorCat.nonempty_unit_iso_of_simple_family`: if the unit object is simple, it is
  isomorphic to `X 1`.
* `TensorCat.braiding_self_eq_smul_of_iso`, `TensorCat.app_eq_smul_of_iso`: a scalar
  self-braiding and a scalar component of a natural endomorphism of the identity functor pass
  to isomorphic objects.
* `TensorCat.smul_id_injective_of_simple`: on a simple object distinct scalars give distinct
  multiples of the identity.
-/

universe w v u x x'

namespace TensorCat

open CategoryTheory MonoidalCategory

section Family

variable {C : Type u} [Category.{v} C] [Limits.HasZeroMorphisms C] [MonoidalCategory C]
  {G : Type x} [Group G] {G' : Type x'} [Group G']

omit [MonoidalCategory C] [Group G] in
/-- In a family that represents every class of simple objects once, isomorphic members have
the same index. -/
theorem eq_of_iso_of_simple_family {X : G → C} (hs : ∀ g, Simple (X g))
    (hu : ∀ S : C, Simple S → ∃! g, Nonempty (S ≅ X g)) {a b : G} (h : Nonempty (X a ≅ X b)) :
    a = b := by
  obtain ⟨g, -, hg⟩ := hu (X a) (hs a)
  exact (hg a ⟨Iso.refl _⟩).trans (hg b h).symm

/-- Two multiplicative families of simple objects indexed by groups, each representing every
class of simple objects exactly once, differ by an isomorphism of the groups. -/
theorem exists_mulEquiv_of_simple_families {X : G → C} {X' : G' → C}
    (hs : ∀ g, Simple (X g)) (hu : ∀ S : C, Simple S → ∃! g, Nonempty (S ≅ X g))
    (hm : ∀ g h, Nonempty (X g ⊗ X h ≅ X (g * h)))
    (hs' : ∀ g, Simple (X' g)) (hu' : ∀ S : C, Simple S → ∃! g, Nonempty (S ≅ X' g))
    (hm' : ∀ g h, Nonempty (X' g ⊗ X' h ≅ X' (g * h))) :
    ∃ φ : G' ≃* G, ∀ g, Nonempty (X' g ≅ X (φ g)) := by
  choose φ hφ _ using fun g => hu (X' g) (hs' g)
  choose ψ hψ _ using fun g => hu' (X g) (hs g)
  have h1 : ∀ g, ψ (φ g) = g := fun g => by
    obtain ⟨e⟩ := hφ g
    obtain ⟨e'⟩ := hψ (φ g)
    exact (eq_of_iso_of_simple_family hs' hu' ⟨e ≪≫ e'⟩).symm
  have h2 : ∀ g, φ (ψ g) = g := fun g => by
    obtain ⟨e⟩ := hψ g
    obtain ⟨e'⟩ := hφ (ψ g)
    exact (eq_of_iso_of_simple_family hs hu ⟨e ≪≫ e'⟩).symm
  have hmul : ∀ a b, φ (a * b) = φ a * φ b := fun a b => by
    obtain ⟨e⟩ := hφ (a * b)
    obtain ⟨ea⟩ := hφ a
    obtain ⟨eb⟩ := hφ b
    obtain ⟨m'⟩ := hm' a b
    obtain ⟨m⟩ := hm (φ a) (φ b)
    exact eq_of_iso_of_simple_family hs hu ⟨e.symm ≪≫ m'.symm ≪≫ tensorIso ea eb ≪≫ m⟩
  exact ⟨⟨⟨φ, ψ, h1, h2⟩, hmul⟩, hφ⟩

/-- If the unit object is simple, it is the member of index `1` of a multiplicative family
that represents every class of simple objects once. -/
theorem nonempty_unit_iso_of_simple_family {X : G → C}
    (hu : ∀ S : C, Simple S → ∃! g, Nonempty (S ≅ X g))
    (hm : ∀ g h, Nonempty (X g ⊗ X h ≅ X (g * h))) (h1 : Simple (𝟙_ C)) :
    Nonempty (𝟙_ C ≅ X 1) := by
  obtain ⟨e, ⟨i⟩, he⟩ := hu (𝟙_ C) h1
  obtain ⟨m⟩ := hm e e
  have h := he (e * e) ⟨(λ_ (𝟙_ C)).symm ≪≫ tensorIso i i ≪≫ m⟩
  have h' : e = 1 := mul_left_cancel (h.trans (mul_one e).symm)
  rw [← h']
  exact ⟨i⟩

end Family

section Scalars

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- If the self-braiding of an object is a scalar, the self-braiding of an isomorphic object
is the same scalar. -/
theorem braiding_self_eq_smul_of_iso [MonoidalCategory C] [BraidedCategory C] {A B : C}
    (e : A ≅ B) {a : k} (h : (β_ A A).hom = a • 𝟙 (A ⊗ A)) :
    (β_ B B).hom = a • 𝟙 (B ⊗ B) := by
  have nat := BraidedCategory.braiding_naturality e.hom e.hom
  have h1 : (e.inv ⊗ₘ e.inv) ≫ (e.hom ⊗ₘ e.hom) = 𝟙 (B ⊗ B) := by
    rw [tensorHom_comp_tensorHom, e.inv_hom_id, tensorHom_id, id_whiskerRight]
  calc (β_ B B).hom = ((e.inv ⊗ₘ e.inv) ≫ (e.hom ⊗ₘ e.hom)) ≫ (β_ B B).hom := by
        rw [h1, Category.id_comp]
    _ = (e.inv ⊗ₘ e.inv) ≫ (β_ A A).hom ≫ (e.hom ⊗ₘ e.hom) := by
        rw [Category.assoc, nat]
    _ = a • 𝟙 (B ⊗ B) := by
        rw [h, Linear.smul_comp, Linear.comp_smul, Category.id_comp, h1]

/-- If the component at an object of a natural endomorphism of the identity functor is a
scalar, its component at an isomorphic object is the same scalar. -/
theorem app_eq_smul_of_iso (θ : 𝟭 C ≅ 𝟭 C) {A B : C} (e : A ≅ B) {a : k}
    (h : θ.hom.app A = a • 𝟙 A) : θ.hom.app B = a • 𝟙 B := by
  have nat : e.hom ≫ θ.hom.app B = θ.hom.app A ≫ e.hom := θ.hom.naturality e.hom
  calc θ.hom.app B = (e.inv ≫ e.hom) ≫ θ.hom.app B := by rw [e.inv_hom_id, Category.id_comp]
    _ = e.inv ≫ θ.hom.app A ≫ e.hom := by rw [Category.assoc, nat]
    _ = a • 𝟙 B := by
        rw [h, Linear.smul_comp, Linear.comp_smul, Category.id_comp, e.inv_hom_id]

/-- On a simple object two scalars with the same multiple of the identity are equal. -/
theorem smul_id_injective_of_simple (A : C) [Simple A] {a b : k} (h : a • 𝟙 A = b • 𝟙 A) :
    a = b := by
  by_contra hab
  have h1 : (a - b) • 𝟙 A = 0 := by rw [sub_smul, h, sub_self]
  have h2 : 𝟙 A = 0 := by
    have h3 := congrArg (fun f => (a - b)⁻¹ • f) h1
    simpa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hab)] using h3
  exact id_nonzero A h2

end Scalars

end TensorCat
