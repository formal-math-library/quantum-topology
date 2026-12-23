import Canon.Lemmas.FurtherTheory.FusionTwo.TransparentTannakian
import Canon.Lemmas.TensorCat.PointedBraided.Classification
import Canon.Lemmas.TensorCat.PointedBraided.Correspondence
import Canon.Lemmas.TensorCat.SuperTensorProduct.OrderTwo

/-!
# Braided fusion categories with a sole boson

A braided fusion category whose simple objects are the unit and an object that is its own inverse
and braids trivially with itself is unique up to braided equivalence. The representations of a group
of order two are an example.

* `TensorCat.IsSoleBoson`: the object.
* `TensorCat.IsSoleBoson.isBraidedEquivalent`: uniqueness.
* `TensorCat.isSoleBoson_characterLine`: the sign representation.
-/

universe w v v' u u'

open CategoryTheory MonoidalCategory TensorProduct

namespace TensorCat

/-- The unit and `p` are the simple objects, `p` is its own inverse and its braiding with itself is
the identity. -/
structure IsSoleBoson {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
    [BraidedCategory C] (p : C) : Prop where
  simple : Simple p
  isEmpty_iso : IsEmpty (p ≅ 𝟙_ C)
  square : Nonempty (p ⊗ p ≅ 𝟙_ C)
  braiding : (β_ p p).hom = 𝟙 (p ⊗ p)
  iso_of_simple (X : C) : Simple X → Nonempty (X ≅ 𝟙_ C) ∨ Nonempty (X ≅ p)

/-- The unit and `p`, indexed by the signs. -/
def signFamily {C : Type u} [Category.{v} C] [MonoidalCategory C] (p : C) (s : ℤˣ) : C :=
  if s = 1 then 𝟙_ C else p

theorem signFamily_neg_one {C : Type u} [Category.{v} C] [MonoidalCategory C] (p : C) :
    signFamily p (-1) = p :=
  if_neg (by decide)

namespace IsSoleBoson

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [BraidedCategory C]
  {p : C}

/-- The group of simple objects has order two. -/
theorem isGroupOfSimples (h : IsSoleBoson p) (h1 : Simple (𝟙_ C)) :
    IsGroupOfSimples (signFamily p) := by
  refine .of_simple_unit h1 (fun s => ?_) (fun X hX => ?_) fun s t => ?_
  · obtain rfl | rfl := Int.units_eq_one_or s
    exacts [h1, h.simple]
  · obtain i | i := h.iso_of_simple X hX
    · refine ⟨1, i, fun s hs => (Int.units_eq_one_or s).resolve_right ?_⟩
      rintro rfl
      exact i.elim fun i => hs.elim fun j => h.isEmpty_iso.false (j.symm ≪≫ i)
    · refine ⟨-1, signFamily_neg_one p ▸ i, fun s hs => (Int.units_eq_one_or s).resolve_left ?_⟩
      rintro rfl
      exact i.elim fun i => hs.elim fun j => h.isEmpty_iso.false (i.symm ≪≫ j)
  · obtain rfl | rfl := Int.units_eq_one_or s
    · exact ⟨λ_ _ ≪≫ eqToIso (by rw [one_mul])⟩
    · obtain rfl | rfl := Int.units_eq_one_or t
      exacts [⟨ρ_ _⟩, h.square]

theorem braiding_signFamily {k : Type w} [Field k] [Linear k C] (h : IsSoleBoson p) (s : ℤˣ) :
    (β_ (signFamily p s) (signFamily p s)).hom =
      ((1 : kˣ) : k) • 𝟙 (signFamily p s ⊗ signFamily p s) := by
  rw [Units.val_one, one_smul]
  obtain rfl | rfl := Int.units_eq_one_or s
  · change (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 (𝟙_ C ⊗ 𝟙_ C)
    rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]
  · exact h.braiding

variable {k : Type w} [Field k] [IsAlgClosed k] [Linear k C] [IsFusion k C]

/-- A braided fusion category with a sole boson is unique up to braided equivalence. -/
theorem isBraidedEquivalent {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D]
    [MonoidalCategory D] [BraidedCategory D] [IsFusion k D] {q : D} (h : IsSoleBoson p)
    (h' : IsSoleBoson q) : IsBraidedEquivalent k C D := by
  have hp := h.isGroupOfSimples (IsFusion.simple_unit k C)
  have hq := h'.isGroupOfSimples (IsFusion.simple_unit k D)
  obtain ⟨ζ, F, _, hF, hF'⟩ := hp.exists_isBraidedEquivalence_to_vecG (k := k)
  obtain ⟨ζ', G, _, hG, hG'⟩ := hq.exists_isBraidedEquivalence_to_vecG (k := k)
  exact (isBraidedEquivalent_iff_exists_mulEquiv_of_models hp hq h.braiding_signFamily
    h'.braiding_signFamily hF hF' hG hG').2 ⟨.refl _, fun _ => rfl⟩

end IsSoleBoson

open GroupTheoretical in
/-- The sign representation of a group of order two. -/
theorem isSoleBoson_characterLine {k : Type w} [Field k] (h2 : (2 : k) ≠ 0) {K : Type w} [Group K]
    (e : K ≃* ℤˣ) : IsSoleBoson (characterLine (orderTwoSign k e)) where
  simple := characterLine_simple _
  isEmpty_iso := by
    obtain ⟨j⟩ := characterLine_one_iso (K := k) (G := K)
    refine ⟨fun i => intUnitsSign_ne_one k h2 (MonoidHom.ext fun s => ?_)⟩
    have := DFunLike.congr_fun (eq_of_characterLine_iso (i ≪≫ j.symm)) (e.symm s)
    simpa [orderTwoSign] using this
  square := ⟨signSquare e⟩
  braiding := repHom_ext_tmul fun (x y : k) => by
    change (y ⊗ₜ[k] x : k ⊗[k] k) = x ⊗ₜ y
    rw [← mul_one y, ← smul_eq_mul, TensorProduct.smul_tmul, smul_eq_mul, mul_comm, ← smul_eq_mul,
      ← TensorProduct.smul_tmul, smul_eq_mul, mul_one, smul_eq_mul, mul_one]
  iso_of_simple X _ := by
    let _ : CommGroup K :=
      { (inferInstance : Group K) with
        mul_comm := fun a b => e.injective (by rw [map_mul, map_mul, mul_comm]) }
    obtain ⟨χ, hχ⟩ := exists_iso_characterLine_of_simple (K := k) (G := K)
      (fun g => e.injective (by rw [map_mul, Int.units_mul_self, map_one])) X
    have hχ' : χ = (χ.comp e.symm.toMonoidHom).comp e.toMonoidHom := by ext; simp
    obtain h | h := monoidHom_intUnits_eq k (χ.comp e.symm.toMonoidHom)
    · obtain ⟨j⟩ := characterLine_one_iso (K := k) (G := K)
      rw [hχ', h] at hχ
      exact .inl (hχ.map fun i => i ≪≫ j)
    · rw [hχ', h] at hχ
      exact .inr hχ

end TensorCat
