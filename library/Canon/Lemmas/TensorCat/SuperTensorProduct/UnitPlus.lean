import Canon.Lemmas.TensorCat.Subcategory
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Algebras that are the sum of the unit and an object of square one

An algebra `E = 𝟙 ⊕ X` in a linear monoidal category that multiplies `X` with itself by an
isomorphism `X ⊗ X ≅ 𝟙`.

## Main definitions

* `TensorCat.UnitPlus X E`: the projections and inclusions of such an algebra `E`.

## Main results

* `TensorCat.UnitPlus.exists_iso`: over an algebraically closed field `E` is determined by `X`.
* `TensorCat.UnitPlus.nonempty_iff`: such a structure in terms of a direct sum of `𝟙` and `X`.
* `TensorCat.UnitPlus.map`: monoidal functors preserve it.
-/

universe w v u v₁ u₁

open CategoryTheory MonoidalCategory MonObj Limits

namespace TensorCat

/-- The algebra `E` is the sum of the unit object and `X`, with an isomorphism `X ⊗ X ≅ 𝟙` as
product of `X` with itself. -/
structure UnitPlus {P : Type u} [Category.{v} P] [Preadditive P] [MonoidalCategory P] (X E : P)
    [MonObj E] where
  /-- The projection to the unit. -/
  fst : E ⟶ 𝟙_ P
  /-- The projection to `X`. -/
  snd : E ⟶ X
  /-- The inclusion of `X`. -/
  inr : X ⟶ E
  /-- The product of `X` with itself. -/
  square : X ⊗ X ≅ 𝟙_ P
  one_fst : η[E] ≫ fst = 𝟙 _
  one_snd : η[E] ≫ snd = 0
  inr_fst : inr ≫ fst = 0
  inr_snd : inr ≫ snd = 𝟙 X
  total : fst ≫ η[E] + snd ≫ inr = 𝟙 E
  mul_inr : (inr ⊗ₘ inr) ≫ μ[E] = square.hom ≫ η[E]

namespace UnitPlus

variable {P : Type u} [Category.{v} P] [Preadditive P] [MonoidalCategory P] {X X' E E' : P}
  [MonObj E] [MonObj E']

attribute [reassoc (attr := simp)] one_fst one_snd inr_fst inr_snd mul_inr

/-- Morphisms from `E ⊗ E` are equal if they agree with the unit in one factor and on `X ⊗ X`. -/
theorem hom_ext [MonoidalPreadditive P] (s : UnitPlus X E) {W : P} {f g : E ⊗ E ⟶ W}
    (h₁ : η[E] ▷ E ≫ f = η[E] ▷ E ≫ g) (h₂ : E ◁ η[E] ≫ f = E ◁ η[E] ≫ g)
    (h₃ : (s.inr ⊗ₘ s.inr) ≫ f = (s.inr ⊗ₘ s.inr) ≫ g) : f = g := by
  have h (f : X ⊗ E ⟶ W) : f = X ◁ s.fst ≫ X ◁ η[E] ≫ f + X ◁ s.snd ≫ X ◁ s.inr ≫ f := by
    simp only [← Category.assoc, ← whiskerLeft_comp, ← Preadditive.add_comp,
      ← MonoidalPreadditive.whiskerLeft_add, s.total, whiskerLeft_id, Category.id_comp]
  have h' (f : E ⊗ E ⟶ W) : f = s.fst ▷ E ≫ η[E] ▷ E ≫ f + s.snd ▷ E ≫ s.inr ▷ E ≫ f := by
    simp only [← Category.assoc, ← comp_whiskerRight, ← Preadditive.add_comp,
      ← MonoidalPreadditive.add_whiskerRight, s.total, id_whiskerRight, Category.id_comp]
  have h₄ : X ◁ η[E] ≫ s.inr ▷ E ≫ f = X ◁ η[E] ≫ s.inr ▷ E ≫ g := by
    rw [whisker_exchange_assoc, h₂, whisker_exchange_assoc]
  have h₅ : X ◁ s.inr ≫ s.inr ▷ E ≫ f = X ◁ s.inr ≫ s.inr ▷ E ≫ g := by
    rwa [tensorHom_def', Category.assoc, Category.assoc] at h₃
  have h'' : s.inr ▷ E ≫ f = s.inr ▷ E ≫ g := by
    rw [h (s.inr ▷ E ≫ f), h (s.inr ▷ E ≫ g), h₄, h₅]
  rw [h' f, h' g, h₁, h'']

/-- Two such algebras are isomorphic by an isomorphism of the second summands that respects the
products. -/
theorem exists_iso_of_square [MonoidalPreadditive P] (s : UnitPlus X E) (s' : UnitPlus X' E')
    (x : X' ≅ X) (h : (x.hom ⊗ₘ x.hom) ≫ s.square.hom = s'.square.hom) :
    ∃ f : E' ≅ E, IsMonHom f.hom := by
  let f : E' ≅ E :=
    { hom := s'.fst ≫ η[E] + s'.snd ≫ x.hom ≫ s.inr
      inv := s.fst ≫ η[E'] + s.snd ≫ x.inv ≫ s'.inr
      hom_inv_id := by simp [s'.total]
      inv_hom_id := by simp [s.total] }
  have h₁ : η[E'] ≫ f.hom = η[E] := by simp [f]
  have h₂ : s'.inr ≫ f.hom = x.hom ≫ s.inr := by simp [f]
  refine ⟨f, h₁, s'.hom_ext ?_ ?_ ?_⟩
  · rw [MonObj.one_mul_assoc, tensorHom_def, Category.assoc, ← comp_whiskerRight_assoc, h₁,
      ← whisker_exchange_assoc, MonObj.one_mul, leftUnitor_naturality]
  · rw [MonObj.mul_one_assoc, tensorHom_def', Category.assoc, ← whiskerLeft_comp_assoc, h₁,
      whisker_exchange_assoc, MonObj.mul_one, rightUnitor_naturality]
  · rw [s'.mul_inr_assoc, h₁, tensorHom_comp_tensorHom_assoc, h₂, ← tensorHom_comp_tensorHom_assoc,
      s.mul_inr, reassoc_of% h]

/-- The second summand may be replaced by an isomorphic one. -/
def ofIso (s : UnitPlus X E) (x : X ≅ X') : UnitPlus X' E where
  fst := s.fst
  snd := s.snd ≫ x.hom
  inr := x.inv ≫ s.inr
  square := (x ⊗ᵢ x).symm ≪≫ s.square
  one_fst := s.one_fst
  one_snd := by simp
  inr_fst := by simp
  inr_snd := by simp
  total := by simp [s.total]
  mul_inr := by
    rw [← tensorHom_comp_tensorHom, Category.assoc, s.mul_inr]
    simp

/-- The algebra may be replaced by an isomorphic one. -/
def ofAlgebraIso (s : UnitPlus X E) (f : E ≅ E') [IsMonHom f.hom] : UnitPlus X E' where
  fst := f.inv ≫ s.fst
  snd := f.inv ≫ s.snd
  inr := s.inr ≫ f.hom
  square := s.square
  one_fst := by rw [← IsMonHom.one_hom f.hom]; simp
  one_snd := by rw [← IsMonHom.one_hom f.hom]; simp
  inr_fst := by simp
  inr_snd := by simp
  total := by
    rw [← IsMonHom.one_hom f.hom, ← cancel_epi f.hom, ← cancel_mono f.inv]
    simp [s.total]
  mul_inr := by
    rw [← IsMonHom.one_hom f.hom, ← tensorHom_comp_tensorHom, Category.assoc, ← IsMonHom.mul_hom,
      s.mul_inr_assoc]

/-- The direct sum in the definition of a tensor product over super vector spaces. -/
theorem nonempty_iff : Nonempty (UnitPlus X E) ↔ ∃ (b : BinaryBicone (𝟙_ P) X) (i : E ≅ b.pt),
    Nonempty b.IsBilimit ∧ η[E] ≫ i.hom = b.inl ∧ ∃ φ : X ⊗ X ≅ 𝟙_ P,
      ((b.inr ≫ i.inv) ⊗ₘ (b.inr ≫ i.inv)) ≫ μ[E] = φ.hom ≫ η[E] := by
  constructor
  · rintro ⟨s⟩
    let b : BinaryBicone (𝟙_ P) X :=
      { pt := E
        fst := s.fst
        snd := s.snd
        inl := η[E]
        inr := s.inr
        inl_fst := s.one_fst
        inl_snd := s.one_snd
        inr_fst := s.inr_fst
        inr_snd := s.inr_snd }
    refine ⟨b, Iso.refl E, ⟨isBinaryBilimitOfTotal b s.total⟩, Category.comp_id _, s.square, ?_⟩
    change ((s.inr ≫ 𝟙 E) ⊗ₘ (s.inr ≫ 𝟙 E)) ≫ _ = _
    rw [Category.comp_id, s.mul_inr]
  · rintro ⟨b, i, ⟨hb⟩, hη, φ, hφ⟩
    have hη' : η[E] = b.inl ≫ i.inv := by rw [← hη, Category.assoc, i.hom_inv_id, Category.comp_id]
    refine ⟨⟨i.hom ≫ b.fst, i.hom ≫ b.snd, b.inr ≫ i.inv, φ, ?_, ?_, ?_, ?_, ?_, hφ⟩⟩
    · rw [reassoc_of% hη, b.inl_fst]
    · rw [reassoc_of% hη, b.inl_snd]
    · simp
    · simp
    · have := IsBilimit.binary_total hb
      rw [hη', ← cancel_epi i.inv, ← cancel_mono i.hom]
      simpa using this

section

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [MonoidalCategory C] {V A : C} [MonObj A]

open scoped Obj

/-- The image under a monoidal functor. -/
def map (s : UnitPlus V A) (F : C ⥤ P) [F.Monoidal] [F.Additive] :
    UnitPlus (F.obj V) (F.obj A) where
  fst := F.map s.fst ≫ Functor.OplaxMonoidal.η F
  snd := F.map s.snd
  inr := F.map s.inr
  square := Functor.Monoidal.μIso F V V ≪≫ F.mapIso s.square ≪≫ (Functor.Monoidal.εIso F).symm
  one_fst := by
    rw [Functor.obj.η_def, Category.assoc, ← F.map_comp_assoc, s.one_fst, F.map_id,
      Category.id_comp, Functor.Monoidal.ε_η]
  one_snd := by
    rw [Functor.obj.η_def, Category.assoc, ← F.map_comp, s.one_snd, F.map_zero, comp_zero]
  inr_fst := by rw [← F.map_comp_assoc, s.inr_fst, F.map_zero, zero_comp]
  inr_snd := by rw [← F.map_comp, s.inr_snd, F.map_id]
  total := by
    rw [Functor.obj.η_def, Category.assoc, Functor.Monoidal.η_ε_assoc, ← F.map_comp, ← F.map_comp,
      ← F.map_add, s.total, F.map_id]
  mul_inr := by
    rw [Functor.obj.μ_def, Functor.obj.η_def, Functor.LaxMonoidal.μ_natural_assoc, ← F.map_comp,
      s.mul_inr, F.map_comp]
    simp

end

variable {k : Type w} [Field k] [IsAlgClosed k] [Linear k P] [MonoidalPreadditive P]
  [MonoidalLinear k P]

/-- Two such algebras are isomorphic if their second summands are. -/
theorem exists_iso (hk : ∀ f : 𝟙_ P ⟶ 𝟙_ P, ∃ c : k, f = c • 𝟙 _) (h1 : 𝟙 (𝟙_ P) ≠ 0)
    (s : UnitPlus X E) (s' : UnitPlus X' E') (x : X' ≅ X) : ∃ f : E' ≅ E, IsMonHom f.hom := by
  obtain ⟨c, hc⟩ := hk (s'.square.inv ≫ (x.hom ⊗ₘ x.hom) ≫ s.square.hom)
  have hc' : (x.hom ⊗ₘ x.hom) ≫ s.square.hom = c • s'.square.hom := by
    rw [← cancel_epi s'.square.inv, hc, Linear.comp_smul, Iso.inv_hom_id]
  have hc0 : c ≠ 0 := by
    rintro rfl
    refine h1 ?_
    rw [← Iso.inv_hom_id s.square, ← Category.id_comp s.square.hom, ← (x ⊗ᵢ x).inv_hom_id,
      Category.assoc]
    change _ ≫ _ ≫ (x.hom ⊗ₘ x.hom) ≫ _ = 0
    rw [hc', zero_smul, comp_zero, comp_zero]
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c⁻¹ two_pos
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact inv_ne_zero hc0 (by rw [← hd, zero_pow two_ne_zero])
  refine s.exists_iso_of_square s' ⟨d • x.hom, d⁻¹ • x.inv, ?_, ?_⟩ ?_
  · rw [Linear.smul_comp, Linear.comp_smul, smul_smul, mul_inv_cancel₀ hd0, one_smul, x.hom_inv_id]
  · rw [Linear.smul_comp, Linear.comp_smul, smul_smul, inv_mul_cancel₀ hd0, one_smul, x.inv_hom_id]
  · rw [tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp, Linear.comp_smul, smul_smul, ← tensorHom_def, Linear.smul_comp, hc',
      smul_smul, ← pow_two, hd, inv_mul_cancel₀ hc0, one_smul]

end UnitPlus

end TensorCat
