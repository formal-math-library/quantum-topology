/-
The unit class and the dual class among the isomorphism classes of simple objects.
-/
import Canon.Lemmas.TensorCat.LeftRightDual
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.TensorCat.Simples

/-!
# Unit and dual classes of simple objects

* `TensorCat.SimpleClass.exists_rep`: every class is the class of a simple object.
* `TensorCat.SimpleClass.unit_eq_mk`: the unit class is the class of the unit object.
* `TensorCat.SimpleClass.nonempty_exactPairing_out_dual`: the representative of the dual
  class is a right dual of the representative of the class.
* `TensorCat.SimpleClass.dual_mk`: the dual class is the class of any right dual.
* `TensorCat.SimpleClass.dual_mk_of_leftDual`: it is also the class of any left dual.
* `TensorCat.SimpleClass.dual_dual`, `dual_involutive`: the dual of the dual class is the
  class itself.
* `TensorCat.SimpleClass.dual_unit`: the class of the unit object is its own dual.
-/

namespace TensorCat

namespace SimpleClass

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

/-- Every class is the class of a simple object. -/
theorem exists_rep {C : Type u} [Category.{v} C] [HasZeroMorphisms C] (a : SimpleClass C) :
    ∃ (X : C) (h : Simple X), a = @mk C _ _ X h :=
  ⟨a.out, inferInstance, (Quotient.out_eq a).symm⟩

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- The class of the unit object of a fusion category is the class of `𝟙_ C`, for any
proof that it is simple. -/
theorem unit_eq_mk [IsFusion k C] [Simple (𝟙_ C)] : unit k C = mk (𝟙_ C) :=
  rfl

/-- In a multifusion category, the chosen representative of every class of simple objects
has a right dual which is the chosen representative of a class. -/
theorem exists_exactPairing_out [IsMultifusion k C] (a : SimpleClass C) :
    ∃ b : SimpleClass C, Nonempty (ExactPairing a.out b.out) := by
  obtain ⟨Y, ⟨p⟩⟩ := IsMultitensor.exists_rightDual k a.out
  have := IsMultitensor.simple_of_exactPairing k a.out Y
  obtain ⟨e⟩ := nonempty_out_mk_iso Y
  exact ⟨mk Y, ⟨exactPairingCongrRight e⟩⟩

/-- The chosen representative of the dual class is a right dual of the chosen
representative of the class. -/
theorem nonempty_exactPairing_out_dual [IsMultifusion k C] (a : SimpleClass C) :
    Nonempty (ExactPairing a.out (dual k a).out) := by
  have h := exists_exactPairing_out k a
  rw [dual, dif_pos h]
  exact h.choose_spec

/-- The dual class of the class of `X` is the class of any right dual `Y` of `X`. -/
theorem dual_mk [IsMultifusion k C] (X Y : C) [Simple X] [Simple Y] [p : ExactPairing X Y] :
    dual k (mk X) = mk Y := by
  obtain ⟨q⟩ := nonempty_exactPairing_out_dual k (mk X)
  obtain ⟨e⟩ := nonempty_out_mk_iso X
  have q' : ExactPairing (mk X).out Y := exactPairingCongrLeft e
  rw [← mk_out (dual k (mk X))]
  exact (mk_eq_mk_iff _ _).mpr ⟨rightDualIso q q'⟩

/-- The dual class of the class of `X` is the class of the right dual `Xᘁ`, for any right
rigid structure. -/
theorem dual_mk_rightDual [IsMultifusion k C] [RightRigidCategory C] (X : C) [Simple X] :
    dual k (mk X) = @mk C _ _ Xᘁ (IsMultitensor.simple_of_exactPairing k X Xᘁ) :=
  have := IsMultitensor.simple_of_exactPairing k X Xᘁ
  dual_mk k X Xᘁ

/-- The dual class of the class of `X` is also the class of any left dual `Y` of `X`: in a
multifusion category the two duals of a simple object are isomorphic. -/
theorem dual_mk_of_leftDual [IsMultifusion k C] (X Y : C) [Simple X] [Simple Y]
    [ExactPairing Y X] : dual k (mk X) = mk Y := by
  obtain ⟨Y', ⟨p⟩⟩ := IsMultitensor.exists_rightDual k X
  have := IsMultitensor.simple_of_exactPairing k X Y'
  rw [dual_mk k X Y']
  exact (mk_eq_mk_iff _ _).mpr (IsMultifusion.nonempty_iso_of_exactPairing k X Y' Y)

/-- In a multifusion category, the chosen representative of every class of simple objects
has a left dual which is the chosen representative of a class. -/
theorem exists_exactPairing_out_left [IsMultifusion k C] (a : SimpleClass C) :
    ∃ b : SimpleClass C, Nonempty (ExactPairing b.out a.out) := by
  obtain ⟨Y, ⟨p⟩⟩ := IsMultitensor.exists_leftDual k a.out
  have := IsMultitensor.simple_of_exactPairing_right k Y a.out
  obtain ⟨e⟩ := nonempty_out_mk_iso Y
  exact ⟨mk Y, ⟨exactPairingCongrLeft e⟩⟩

/-- A class whose chosen representative is a right dual of the chosen representative of `a`
is the dual class of `a`. -/
theorem dual_eq_of_exactPairing_out [IsMultifusion k C] (a b : SimpleClass C)
    (h : Nonempty (ExactPairing a.out b.out)) : dual k a = b := by
  obtain ⟨p⟩ := h
  have := dual_mk k a.out b.out
  rwa [mk_out, mk_out] at this

/-- There is exactly one class whose chosen representative is a right dual of the chosen
representative of a given class. -/
theorem existsUnique_exactPairing_out [IsMultifusion k C] (a : SimpleClass C) :
    ∃! b : SimpleClass C, Nonempty (ExactPairing a.out b.out) :=
  ⟨dual k a, nonempty_exactPairing_out_dual k a,
    fun b h => (dual_eq_of_exactPairing_out k a b h).symm⟩

/-- The dual class of the dual class of a class is the class itself. -/
theorem dual_dual [IsMultifusion k C] (a : SimpleClass C) : dual k (dual k a) = a := by
  obtain ⟨p⟩ := nonempty_exactPairing_out_dual k a
  have h := dual_mk_of_leftDual k (dual k a).out a.out
  rwa [mk_out, mk_out] at h

/-- Passing to the dual class is an involution of the classes of simple objects of a
multifusion category. -/
theorem dual_involutive [IsMultifusion k C] :
    Function.Involutive (dual k : SimpleClass C → SimpleClass C) :=
  dual_dual k

/-- The class of the unit object of a fusion category is its own dual. -/
theorem dual_unit [IsFusion k C] : dual k (unit k C) = unit k C :=
  have := IsFusion.simple_unit k C
  dual_mk k (𝟙_ C) (𝟙_ C)

end SimpleClass

end TensorCat
