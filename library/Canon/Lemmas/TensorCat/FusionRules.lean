import Canon.Lemmas.TensorCat.SimpleClass
import Canon.Lemmas.TensorCat.SimpleClassDual

/-!
# Symmetries of the fusion multiplicities

For a semisimple multitensor category over an algebraically closed field `k` (for instance a
fusion category) the fusion multiplicities `TensorCat.fusionCoeff k X Y Z = dim Hom(Z, X ⊗ Y)`
are invariant under isomorphisms, satisfy `N_{Y Y*}^𝟙 = 1` for `Y` simple and, when the
category is braided, are symmetric (`N_{XY}^Z = N_{YX}^Z`) and satisfy Frobenius reciprocity
(`N_{XY}^Z = N_{Z Y*}^X`). On the isomorphism classes of simple objects, a map sending each
class to the class of a dual is an involution; the last section states these facts for the unit
class `TensorCat.SimpleClass.unit` and the dual class `TensorCat.SimpleClass.dual`.

These are the hypotheses on the structure constants used by `Canon.Lemmas.ModularData`.
-/

open CategoryTheory CategoryTheory.Limits Module MonoidalCategory

universe w v u

namespace TensorCat

section FusionRules

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsMultitensor k C] [IsSemisimple C]

omit [IsAlgClosed k] [IsMultitensor k C] [IsSemisimple C] in
/-- Fusion multiplicities only depend on the isomorphism classes of the three objects. -/
theorem fusionCoeff_congr {X X' Y Y' Z Z' : C} (eX : X ≅ X') (eY : Y ≅ Y') (eZ : Z ≅ Z') :
    fusionCoeff k X Y Z = fusionCoeff k X' Y' Z' :=
  (Linear.homCongr k eZ (eX ⊗ᵢ eY)).finrank_eq

omit [IsAlgClosed k] [IsMultitensor k C] [IsSemisimple C] in
/-- In a braided linear monoidal category the fusion multiplicities are symmetric in the two
factors. -/
theorem fusionCoeff_comm [BraidedCategory C] (X Y Z : C) :
    fusionCoeff k X Y Z = fusionCoeff k Y X Z :=
  finrank_hom_tensor_comm k X Y Z

/-- The unit occurs exactly once in the product of a simple object and a dual of it. -/
theorem fusionCoeff_dual_unit (Y Y' U : C) [Simple Y] [ExactPairing Y Y'] (eU : U ≅ 𝟙_ C) :
    fusionCoeff k Y Y' U = 1 := by
  rw [fusionCoeff_congr k (Iso.refl Y) (Iso.refl Y') eU]
  exact finrank_unit_hom_tensor_dual k Y Y'

/-- Frobenius reciprocity for fusion multiplicities in a braided semisimple multitensor
category: `N_{XY}^Z = N_{ZY'}^X` for `X` simple and `Y'` a right dual of `Y`. -/
theorem fusionCoeff_frobenius [BraidedCategory C] (X Y Y' Z : C) [Simple X] [ExactPairing Y Y'] :
    fusionCoeff k X Y Z = fusionCoeff k Z Y' X :=
  finrank_hom_tensor_eq_finrank_hom_tensor_rightDual k X Y Y' Z

end FusionRules

section Duality

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

end Duality

section Classes

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsMultitensor k C] [IsSemisimple C]
  (one : SimpleClass C) (dual : SimpleClass C → SimpleClass C) (D : SimpleClass C → C)
  [∀ a : SimpleClass C, ExactPairing a.out (D a)]

/-- On classes of simple objects: the unit class occurs exactly once in the product of a class
and its dual class. -/
theorem SimpleClass.fusionCoeff_dual_one (hone : Nonempty (one.out ≅ 𝟙_ C))
    (hdual : ∀ a, Nonempty ((dual a).out ≅ D a)) (y : SimpleClass C) :
    fusionCoeff k y.out (dual y).out one.out = 1 := by
  obtain ⟨e⟩ := hdual y
  obtain ⟨e₁⟩ := hone
  rw [fusionCoeff_congr k (Iso.refl y.out) e (Iso.refl one.out)]
  exact fusionCoeff_dual_unit k y.out (D y) one.out e₁

/-- On classes of simple objects of a braided category: Frobenius reciprocity
`N_{xy}^z = N_{z ȳ}^x`. -/
theorem SimpleClass.fusionCoeff_frobenius [BraidedCategory C]
    (hdual : ∀ a, Nonempty ((dual a).out ≅ D a)) (x y z : SimpleClass C) :
    fusionCoeff k x.out y.out z.out = fusionCoeff k z.out (dual y).out x.out := by
  obtain ⟨e⟩ := hdual y
  rw [fusionCoeff_congr k (Iso.refl z.out) e (Iso.refl x.out)]
  exact TensorCat.fusionCoeff_frobenius k x.out y.out (D y) z.out

end Classes

section Labels

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C]

omit [IsAlgClosed k] in
/-- The chosen representative of the unit class of a fusion category is isomorphic to the unit
object. -/
theorem SimpleClass.nonempty_unit_out_iso [IsFusion k C] :
    Nonempty ((SimpleClass.unit k C).out ≅ 𝟙_ C) :=
  have := IsFusion.simple_unit k C
  SimpleClass.nonempty_out_mk_iso (𝟙_ C)

omit [IsAlgClosed k] in
/-- The chosen representative of the dual class of a class of simple objects is isomorphic to
any right dual of the chosen representative of the class. -/
theorem SimpleClass.nonempty_dual_out_iso [IsMultifusion k C] (a : SimpleClass C) (Y : C)
    [ExactPairing a.out Y] : Nonempty ((SimpleClass.dual k a).out ≅ Y) := by
  have := IsMultitensor.simple_of_exactPairing k a.out Y
  have h : SimpleClass.dual k a = SimpleClass.mk Y := by
    conv_lhs => rw [← SimpleClass.mk_out a]
    exact SimpleClass.dual_mk k a.out Y
  rw [h]
  exact SimpleClass.nonempty_out_mk_iso Y

/-- In a fusion category over an algebraically closed field, the unit class occurs exactly
once in the product of a class of simple objects and its dual class: `N_{y ȳ}^1 = 1`. -/
theorem SimpleClass.fusionCoeff_dual_unit [IsFusion k C] (y : SimpleClass C) :
    fusionCoeff k y.out (SimpleClass.dual k y).out (SimpleClass.unit k C).out = 1 := by
  let _ := IsMultitensor.rigidCategory k C
  exact SimpleClass.fusionCoeff_dual_one k (SimpleClass.unit k C) (SimpleClass.dual k)
    (fun a : SimpleClass C => ((a.out)ᘁ : C)) (SimpleClass.nonempty_unit_out_iso k)
    (fun a => SimpleClass.nonempty_dual_out_iso k a _) y

/-- In a braided fusion category over an algebraically closed field, Frobenius reciprocity on
classes of simple objects: `N_{xy}^z = N_{z ȳ}^x`. -/
theorem SimpleClass.fusionCoeff_dual_frobenius [BraidedCategory C] [IsFusion k C]
    (x y z : SimpleClass C) :
    fusionCoeff k x.out y.out z.out = fusionCoeff k z.out (SimpleClass.dual k y).out x.out := by
  let _ := IsMultitensor.rigidCategory k C
  exact SimpleClass.fusionCoeff_frobenius k (SimpleClass.dual k)
    (fun a : SimpleClass C => ((a.out)ᘁ : C)) (fun a => SimpleClass.nonempty_dual_out_iso k a _)
    x y z

end Labels

end TensorCat
