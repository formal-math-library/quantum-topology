import Canon.TensorCat.Invertible
import Canon.Lemmas.LowRank.Invertible
import Canon.Lemmas.TensorCat.FPdimNat
import Canon.Lemmas.TensorCat.FPdimValues
import Canon.Lemmas.TensorCat.InvertibleIso
import Canon.Lemmas.TensorCat.SimpleClassDual

/-!
# Invertible and self-dual labels of the fusion rule of a fusion category

For a fusion category `C` over `ℂ` whose fusion rule on the classes of simple objects is part of
congruence data, the conditions on labels used in the classification in low rank are conditions
on simple objects:

* `TensorCat.isInvertibleLabel_iff_isInvertible`: a class is an invertible label if and only if
  its representative is an invertible object;
* `TensorCat.isPointed_iff_forall_isInvertibleLabel`: the category is pointed if and only if
  every label is invertible;
* `TensorCat.exists_ne_unit_isInvertibleLabel_iff`: there is an invertible label other than the
  unit if and only if some invertible simple object is not isomorphic to the unit object;
* `TensorCat.SimpleClass.dual_eq_self_iff`: a class is its own dual if and only if its
  representative is isomorphic to its dual;
* `TensorCat.SimpleClass.forall_dual_eq_self_iff`: every class is its own dual if and only if
  every simple object is isomorphic to its dual.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory ModularData

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C]

section Invertible

variable [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]
  {S : Matrix (SimpleClass C) (SimpleClass C) ℂ} {d t : SimpleClass C → ℂ} {D γ : ℂ}

/-- For congruence data on the fusion rule of a fusion category, the Frobenius–Perron dimension
of a label is the Frobenius–Perron dimension of its representative. -/
theorem fpdim_eq_FPdim_out
    (h : IsCongruenceData (fun x y z : SimpleClass C => fusionCoeff ℂ x.out y.out z.out)
      (SimpleClass.dual ℂ) (SimpleClass.unit ℂ C) S d t D γ) (x : SimpleClass C) :
    h.fpdim x = FPdim x.out := by
  have hf : (fun x : SimpleClass C => FPdim x.out) = h.fpdim :=
    h.eq_fpdim (fun x => zero_lt_one.trans_le
      (FrobeniusPerron.one_le_FPdim ℂ x.out (Simple.not_isZero _)))
      (fun x y => FrobeniusPerron.FPdim_out_mul_out ℂ x y)
  exact (congrFun hf x).symm

/-- A class of simple objects is an invertible label of the fusion rule if and only if its
representative is an invertible object. -/
theorem isInvertibleLabel_iff_isInvertible
    (h : IsCongruenceData (fun x y z : SimpleClass C => fusionCoeff ℂ x.out y.out z.out)
      (SimpleClass.dual ℂ) (SimpleClass.unit ℂ C) S d t D γ) (x : SimpleClass C) :
    IsInvertibleLabel (fun x y z : SimpleClass C => fusionCoeff ℂ x.out y.out z.out)
      (SimpleClass.dual ℂ) (SimpleClass.unit ℂ C) x ↔ IsInvertible x.out := by
  rw [h.isInvertibleLabel_iff_fpdim_eq_one, fpdim_eq_FPdim_out h,
    FrobeniusPerron.isInvertible_iff_FPdim_eq_one ℂ]

/-- A fusion category is pointed if and only if every label of its fusion rule is
invertible. -/
theorem isPointed_iff_forall_isInvertibleLabel
    (h : IsCongruenceData (fun x y z : SimpleClass C => fusionCoeff ℂ x.out y.out z.out)
      (SimpleClass.dual ℂ) (SimpleClass.unit ℂ C) S d t D γ) :
    IsPointed C ↔ ∀ x : SimpleClass C,
      IsInvertibleLabel (fun x y z : SimpleClass C => fusionCoeff ℂ x.out y.out z.out)
        (SimpleClass.dual ℂ) (SimpleClass.unit ℂ C) x := by
  constructor
  · intro hp x
    exact (isInvertibleLabel_iff_isInvertible h x).mpr (hp x.out inferInstance)
  · intro hx X hX
    obtain ⟨e⟩ := @SimpleClass.nonempty_out_mk_iso C _ _ X hX
    exact ((isInvertibleLabel_iff_isInvertible h _).mp (hx (@SimpleClass.mk C _ _ X hX))).of_iso e

/-- There is an invertible label other than the unit label if and only if some invertible
simple object is not isomorphic to the unit object. -/
theorem exists_ne_unit_isInvertibleLabel_iff
    (h : IsCongruenceData (fun x y z : SimpleClass C => fusionCoeff ℂ x.out y.out z.out)
      (SimpleClass.dual ℂ) (SimpleClass.unit ℂ C) S d t D γ) :
    (∃ x : SimpleClass C, x ≠ SimpleClass.unit ℂ C ∧
      IsInvertibleLabel (fun x y z : SimpleClass C => fusionCoeff ℂ x.out y.out z.out)
        (SimpleClass.dual ℂ) (SimpleClass.unit ℂ C) x) ↔
      ∃ X : C, Simple X ∧ IsInvertible X ∧ IsEmpty (X ≅ 𝟙_ C) := by
  constructor
  · rintro ⟨x, hx1, hx⟩
    refine ⟨x.out, inferInstance, (isInvertibleLabel_iff_isInvertible h x).mp hx, ⟨fun e => ?_⟩⟩
    obtain ⟨e'⟩ := SimpleClass.nonempty_unit_out_iso ℂ (C := C)
    exact hx1 (SimpleClass.eq_of_nonempty_out_iso ⟨e ≪≫ e'.symm⟩)
  · rintro ⟨X, hX, hinv, hne⟩
    obtain ⟨e⟩ := @SimpleClass.nonempty_out_mk_iso C _ _ X hX
    refine ⟨@SimpleClass.mk C _ _ X hX, fun h1 => ?_,
      (isInvertibleLabel_iff_isInvertible h _).mpr (hinv.of_iso e.symm)⟩
    obtain ⟨e'⟩ := SimpleClass.nonempty_unit_out_iso ℂ (C := C)
    rw [h1] at e
    exact hne.false (e.symm ≪≫ e')

end Invertible

/-- A class of simple objects of a fusion category with right duals is its own dual if and only
if its representative is isomorphic to its right dual. -/
theorem SimpleClass.dual_eq_self_iff [RightRigidCategory C] (x : SimpleClass C) :
    SimpleClass.dual ℂ x = x ↔ Nonempty (x.out ≅ (x.out)ᘁ) := by
  have hs : Simple (x.out)ᘁ := IsMultitensor.simple_of_exactPairing ℂ x.out (x.out)ᘁ
  have h1 : SimpleClass.dual ℂ x = SimpleClass.mk (x.out)ᘁ := by
    have := SimpleClass.dual_mk ℂ x.out (x.out)ᘁ
    rwa [SimpleClass.mk_out] at this
  rw [h1]
  constructor
  · intro h2
    have h3 : SimpleClass.mk (x.out)ᘁ = SimpleClass.mk x.out := by rw [h2, SimpleClass.mk_out]
    obtain ⟨e⟩ := (SimpleClass.mk_eq_mk_iff _ _).mp h3
    exact ⟨e.symm⟩
  · rintro ⟨e⟩
    have h3 : SimpleClass.mk (x.out)ᘁ = SimpleClass.mk x.out :=
      (SimpleClass.mk_eq_mk_iff _ _).mpr ⟨e.symm⟩
    rw [h3, SimpleClass.mk_out]

/-- In a fusion category with right duals every class of simple objects is its own dual if and
only if every simple object is isomorphic to its right dual. -/
theorem SimpleClass.forall_dual_eq_self_iff [RightRigidCategory C] :
    (∀ x : SimpleClass C, SimpleClass.dual ℂ x = x) ↔
      ∀ X : C, Simple X → Nonempty (X ≅ Xᘁ) := by
  constructor
  · intro h X hX
    have hs : Simple Xᘁ := IsMultitensor.simple_of_exactPairing ℂ X Xᘁ
    have h1 : SimpleClass.mk Xᘁ = SimpleClass.mk X := by
      rw [← SimpleClass.dual_mk ℂ X Xᘁ, h]
    obtain ⟨e⟩ := (SimpleClass.mk_eq_mk_iff _ _).mp h1
    exact ⟨e.symm⟩
  · intro h x
    exact (SimpleClass.dual_eq_self_iff x).mpr (h x.out inferInstance)

end TensorCat
