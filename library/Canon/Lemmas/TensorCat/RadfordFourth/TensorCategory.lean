/-
Tensor categories that are finite abelian as finite tensor categories with simple unit.
-/
import Canon.Lemmas.TensorCat.FiniteLength
import Canon.Lemmas.TensorCat.RadfordFourth.UnitSimple
import Canon.TensorCat.Basic
import Canon.TensorCat.Invertible
import Canon.Lemmas.Pivotal.RigidDuals

/-!
# Finite tensor categories with simple unit

The quadruple dual formula is proved for a finite tensor category with simple unit. This file
reduces tensor categories that are finite abelian to that case, and shows that for an invertible
object the coevaluation and the evaluation of every pairing in which it is the right partner are
isomorphisms.

* `TensorCat.isFiniteTensorCategory_of_isTensor`, `TensorCat.simple_tensorUnit_of_isTensor`.
* `TensorCat.IsInvertible.isIso_leftPairing`: the statement on pairings.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory Limits

section Class

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]

/-- A rigid tensor category that is finite abelian is a finite tensor category. -/
theorem isFiniteTensorCategory_of_isTensor [IsTensor k C] [IsFiniteAbelian k C] :
    CategoryTheory.IsFiniteTensorCategory k C := by
  classical
  obtain ⟨n, S, -, hS⟩ := IsFiniteAbelian.finite_simples (k := k) (C := C)
  exact
    { finiteDimensional_hom := IsLocallyFinite.finite_hom
      isFiniteLengthObject := fun X =>
        have h := (hasFiniteLength_iff_isArtinianObject_and_isNoetherianObject X).1
          (IsLocallyFinite.hasFiniteLength (k := k) X)
        ⟨h.1, h.2⟩
      enoughProjectives := IsFiniteAbelian.enoughProjectives (k := k)
      exists_finset_simple := ⟨Finset.univ.image S, fun X hX => by
        obtain ⟨i, hi⟩ := hS X hX
        exact ⟨S i, Finset.mem_image_of_mem S (Finset.mem_univ i), hi⟩⟩
      nonempty_hasLeftDual := fun _ => ⟨inferInstance⟩
      nonempty_hasRightDual := fun _ => ⟨inferInstance⟩ }

/-- The unit object of a tensor category that is finite abelian is simple. -/
theorem simple_tensorUnit_of_isTensor [IsTensor k C] [IsFiniteAbelian k C] :
    Simple (𝟙_ C) := by
  have := isFiniteTensorCategory_of_isTensor k C
  refine CategoryTheory.IsFiniteTensorCategory.simple_tensorUnit k (fun h => ?_) fun f => ?_
  · exact one_ne_zero (α := k) ((IsTensor.unit_end (k := k) (C := C)).1 (h.eq_of_src _ _))
  · obtain ⟨a, rfl⟩ := (IsTensor.unit_end (k := k) (C := C)).2 f
    exact ⟨a, Algebra.algebraMap_eq_smul_one (A := End (𝟙_ C)) a⟩

end Class

section Invertible

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An exact pairing whose unit and counit are isomorphisms gives one with the partners
exchanged, by their inverses. -/
@[instance_reducible]
noncomputable def exactPairingInverse (X Y : C) [ExactPairing X Y] [IsIso (η_ X Y)]
    [IsIso (ε_ X Y)] : ExactPairing Y X where
  coevaluation' := inv (ε_ X Y)
  evaluation' := inv (η_ X Y)
  coevaluation_evaluation' := by
    rw [← IsIso.inv_eq_inv]
    simp [ExactPairing.evaluation_coevaluation]
  evaluation_coevaluation' := by
    rw [← IsIso.inv_eq_inv]
    simp [ExactPairing.coevaluation_evaluation]

/-- For an invertible object `D` the coevaluation and the evaluation of every exact pairing of
an object with `D` are isomorphisms. -/
theorem IsInvertible.isIso_leftPairing {D : C} (hD : IsInvertible D) (E : C)
    [ExactPairing E D] : IsIso (η_ E D) ∧ IsIso (ε_ E D) := by
  obtain ⟨F, hp, hε, hη⟩ := hD
  let p := exactPairingInverse D F
  let q : ExactPairing E D := inferInstance
  let i : E ≅ F := leftDualIso q p
  let r : ExactPairing E D := @exactPairingCongrLeft C _ _ E F D p i
  have hev : IsIso (r.evaluation') := by
    change IsIso (D ◁ i.hom ≫ inv (η_ D F))
    infer_instance
  have hco : IsIso (r.coevaluation') := by
    change IsIso (inv (ε_ D F) ≫ i.inv ▷ D)
    infer_instance
  have h₁ := Pivotal.RigidDuals.rightDualIso_hom_whiskerRight_evaluation q r
  have h₂ := Pivotal.RigidDuals.coevaluation_comp_whiskerLeft_rightDualIso_inv q r
  have : IsIso (@ExactPairing.evaluation C _ _ E D r) := hev
  have : IsIso (@ExactPairing.coevaluation C _ _ E D r) := hco
  exact ⟨h₂ ▸ inferInstance, h₁ ▸ inferInstance⟩

end Invertible

end TensorCat
