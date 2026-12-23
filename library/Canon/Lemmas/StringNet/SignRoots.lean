import Canon.Lemmas.StringNet.Weights
import Canon.Lemmas.TensorCat.FusionRules
import Canon.Lemmas.TensorCat.SimpleClassDual
import Canon.Lemmas.TensorCat.VecG.SignSpherical
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Square roots of the dimensions for a category with a simple object of dimension `-1`

The Turaev–Viro state sum is written with fixed square roots of the dimensions of the simple
objects: the square root of the dimension of the unit object is `1`, and a simple object and its
dual have the same square root. Over the complex numbers the spherical fusion category with two
classes of simple objects, of dimensions `1` and `-1`, has such square roots: `1` and `i`. They
separate the weights of a state sum, since the sum of the dimensions is `0`, the sum of their
squares is `2`, and the sum of the dimensions times their square roots is `1 - i`.

## Main statements

* `StringNet.exists_sphericalFusion_roots`: the category, its two classes and the square roots.
-/

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat PivotalCategoryB

/-- Over the complex numbers there is a spherical fusion category with exactly two classes of
simple objects, the class `a` of the unit object, of dimension `1`, and a class `b` of dimension
`-1`, with square roots `r` of the dimensions that are `1` at the unit object and agree on dual
classes: `r a = 1` and `r b = i`. -/
theorem exists_sphericalFusion_roots :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C) (_ : Linear ℂ C)
      (_ : MonoidalCategory C) (_ : MonoidalPreadditive C) (_ : MonoidalLinear ℂ C)
      (_ : RigidCategory C) (_ : PivotalCategoryB C) (_ : IsSpherical C) (_ : IsFusion ℂ C)
      (a b : SimpleClass C)
      (r : {r : SimpleClass C → ℂ // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = dim i.out) ∧
        r (SimpleClass.unit ℂ C) = 1 ∧ ∀ i, r (SimpleClass.dual ℂ i) = r i}),
      a ≠ b ∧ (∀ i, i = a ∨ i = b) ∧ Nonempty (a.out ≅ 𝟙_ C) ∧ scalarDim ℂ a.out = 1 ∧
        scalarDim ℂ b.out = -1 ∧ r.1 a = 1 ∧ r.1 b = Complex.I := by
  obtain ⟨C, _, _, _, _, _, _, _, _, _, _, a, b, hab, hall, ha1, hda, hdb⟩ :=
    VecG.exists_sphericalFusion_scalarDim_eq_neg_one ℂ
  classical
  have hau : SimpleClass.unit ℂ C = a := SimpleClass.eq_of_nonempty_out_iso
    ⟨(SimpleClass.nonempty_unit_out_iso ℂ).some ≪≫ ha1.some.symm⟩
  have hdb' : SimpleClass.dual ℂ b = b := by
    rcases hall (SimpleClass.dual ℂ b) with h | h
    · exact absurd (by rw [← SimpleClass.dual_dual ℂ b, h, ← hau, SimpleClass.dual_unit]) hab
    · exact h
  let r : SimpleClass C → ℂ := fun i => if i = a then 1 else Complex.I
  have hra : r a = 1 := if_pos rfl
  have hrb : r b = Complex.I := if_neg (Ne.symm hab)
  have hr : ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = dim i.out := fun i => by
    rcases hall i with rfl | rfl
    · rw [hra, one_pow, ← hda]
      exact scalarDim_smul_id ℂ _
    · rw [hrb, Complex.I_sq, ← hdb]
      exact scalarDim_smul_id ℂ _
  refine ⟨C, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, a, b,
    ⟨r, hr, by rw [hau, hra], fun i => ?_⟩, hab, hall, ha1, hda, hdb, hra, hrb⟩
  rcases hall i with rfl | rfl
  · rw [← hau, SimpleClass.dual_unit]
  · rw [hdb']

end StringNet
