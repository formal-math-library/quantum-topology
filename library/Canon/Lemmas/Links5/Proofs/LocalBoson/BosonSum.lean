/-
The algebra of a boson is determined by the boson, and preserved by additive monoidal functors.
-/
import Canon.Lemmas.TensorCat.Unitary.BosonAlgebra
import Canon.Published5.BosonAlgebra

/-!
# Algebras that are the sum of their unit and a boson

An object `X` with an isomorphism `ε : X ⊗ X ≅ 𝟙` determines the algebra `𝟙 ⊕ X` in which the
square of `X` is the unit along `ε`: two such algebras are isomorphic when the objects are, by an
isomorphism that respects `ε`.  An additive monoidal functor carries one such algebra to another.
-/

universe v u v' u'

open CategoryTheory MonoidalCategory MonObj Limits TensorCat
open scoped CategoryTheory.Obj

namespace Links5

variable {Z : Type u} [Category.{v} Z] [Preadditive Z] [MonoidalCategory Z]

/-- Two commutative algebras that are the sums of their units and of isomorphic bosons are
isomorphic, if the isomorphism of the bosons respects the isomorphisms of their squares with the
unit object. -/
theorem nonempty_iso_of_isBosonSum [BraidedCategory Z] [MonoidalPreadditive Z] {A A' : CommMon Z}
    {X X' : Z} {r : X ⟶ A.X} {p : A.X ⟶ 𝟙_ Z} {q : A.X ⟶ X} {ε : X ⊗ X ≅ 𝟙_ Z}
    {r' : X' ⟶ A'.X} {p' : A'.X ⟶ 𝟙_ Z} {q' : A'.X ⟶ X'} {ε' : X' ⊗ X' ≅ 𝟙_ Z}
    (h : IsBosonSum A.X r p q ε) (h' : IsBosonSum A'.X r' p' q' ε') (θ : X ≅ X')
    (hθ : (θ.hom ⊗ₘ θ.hom) ≫ ε'.hom = ε.hom) : Nonempty (A ≅ A') := by
  let f : A.X ⟶ A'.X := p ≫ η[A'.X] + q ≫ θ.hom ≫ r'
  let g : A'.X ⟶ A.X := p' ≫ η[A.X] + q' ≫ θ.inv ≫ r
  have h1 : η[A.X] ≫ f = η[A'.X] := by
    simp [f, reassoc_of% h.one_comp_p, reassoc_of% h.one_comp_q]
  have h2 : r ≫ f = θ.hom ≫ r' := by
    simp [f, reassoc_of% h.r_comp_p, reassoc_of% h.r_comp_q]
  have h3 : η[A'.X] ≫ g = η[A.X] := by
    simp [g, reassoc_of% h'.one_comp_p, reassoc_of% h'.one_comp_q]
  have h4 : r' ≫ g = θ.inv ≫ r := by
    simp [g, reassoc_of% h'.r_comp_p, reassoc_of% h'.r_comp_q]
  have h5 : μ[A.X] ≫ f = (f ⊗ₘ f) ≫ μ[A'.X] := by
    refine h.hom_ext ?_ ?_ ?_ ?_ <;> rw [tensorHom_comp_tensorHom_assoc]
    · rw [h1, reassoc_of% (IsBosonSum.one_tensorHom_one_comp_mul A.X), h1,
        IsBosonSum.one_tensorHom_one_comp_mul]
    · rw [h1, h2, reassoc_of% (IsBosonSum.one_tensorHom_comp_mul r), h2,
        IsBosonSum.one_tensorHom_comp_mul]
    · rw [h1, h2, reassoc_of% (IsBosonSum.tensorHom_one_comp_mul r), h2,
        IsBosonSum.tensorHom_one_comp_mul]
    · rw [h2, reassoc_of% h.mul, h1, ← tensorHom_comp_tensorHom_assoc, h'.mul, reassoc_of% hθ]
  exact ⟨CommMon.mkIso (M := A) (N := A')
    ⟨f, g, by simp [f, h3, h4, h.total], by simp [g, h1, h2, h'.total]⟩ h1 h5⟩

/-- The published algebra of a boson is the sum of its unit and the boson. -/
theorem isBosonSum_bosonAlgebra [BraidedCategory Z] [MonoidalPreadditive Z] [HasBinaryBiproducts Z]
    {X : Z} (ε : X ⊗ X ≅ 𝟙_ Z) (h : (β_ X X).hom = 𝟙 (X ⊗ X)) :
    IsBosonSum (Published5.bosonAlgebra X ε h).X (biprod.inr : X ⟶ 𝟙_ Z ⊞ X)
      (biprod.fst : 𝟙_ Z ⊞ X ⟶ 𝟙_ Z) (biprod.snd : 𝟙_ Z ⊞ X ⟶ X) ε :=
  ⟨biprod.inl_fst, biprod.inr_snd, biprod.inl_snd, biprod.inr_fst, biprod.total,
    Published5.BosonAlgebra.inr_inr_mul ε.hom⟩

variable {Z' : Type u'} [Category.{v'} Z'] [Preadditive Z'] [MonoidalCategory Z']
  (G : Z ⥤ Z') [G.Monoidal] [G.Additive]

/-- An additive monoidal functor carries an algebra that is the sum of its unit and a boson to an
algebra of the same kind. -/
theorem isBosonSum_obj {A : Z} [MonObj A] {X : Z} {r : X ⟶ A} {p : A ⟶ 𝟙_ Z} {q : A ⟶ X}
    {ε : X ⊗ X ≅ 𝟙_ Z} (h : IsBosonSum A r p q ε) :
    IsBosonSum (G.obj A) (G.map r) (G.map p ≫ Functor.OplaxMonoidal.η G) (G.map q)
      (Functor.Monoidal.μIso G X X ≪≫ G.mapIso ε ≪≫ (Functor.Monoidal.εIso G).symm) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Functor.obj.η_def, Category.assoc, ← G.map_comp_assoc, h.one_comp_p, G.map_id,
      Category.id_comp, Functor.Monoidal.ε_η]
  · rw [← G.map_comp, h.r_comp_q, G.map_id]
  · rw [Functor.obj.η_def, Category.assoc, ← G.map_comp, h.one_comp_q, G.map_zero, comp_zero]
  · rw [← G.map_comp_assoc, h.r_comp_p, G.map_zero, zero_comp]
  · rw [Functor.obj.η_def, Category.assoc, Functor.Monoidal.η_ε_assoc, ← G.map_comp, ← G.map_comp,
      ← G.map_add, h.total, G.map_id]
  · rw [Functor.obj.η_def, Functor.obj.μ_def, Functor.LaxMonoidal.μ_natural_assoc, ← G.map_comp,
      h.mul, G.map_comp]
    simp

end Links5
