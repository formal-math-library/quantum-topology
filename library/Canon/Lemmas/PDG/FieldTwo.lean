/-
The field with two elements as a p-DG algebra.
-/
import Canon.Algebra.PDG.Module
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod

/-!
# The field with two elements as a p-DG algebra

At `p = 2` and `δ = 1` the field with two elements, in degree `0` with zero differential, is the
smallest p-DG algebra; its modules are the complexes over it.  Besides it the file gives its
one-dimensional module, its zero module, and the quasi-isomorphism from a contractible module to
the zero module.
-/

noncomputable section

open CategoryTheory

namespace PDG

namespace FieldTwo

/-- The pieces of the field with everything in degree `0`. -/
def degreeZero (i : ℤ) : Submodule (ZMod 2) (ZMod 2) :=
  if i = 0 then ⊤ else ⊥

/-- An element of the piece of degree `i` is zero unless `i = 0`. -/
theorem mem_degreeZero {i : ℤ} {x : ZMod 2} : x ∈ degreeZero i ↔ (i ≠ 0 → x = 0) := by
  unfold degreeZero
  split_ifs with h <;> simp [h]

/-- The pieces `degreeZero` are a grading. -/
theorem isInternal_degreeZero : DirectSum.IsInternal degreeZero := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_def.2 fun i => ?_) (eq_top_iff.2 (le_iSup_of_le 0 (by simp [degreeZero])))
  rcases eq_or_ne i 0 with rfl | hi
  · have : ⨆ j ≠ (0 : ℤ), degreeZero j = ⊥ := by
      simp only [iSup_eq_bot]
      intro j hj
      simp [degreeZero, hj]
    rw [this]
    exact disjoint_bot_right
  · simp [degreeZero, hi]

/-- The field as a p-DG algebra, in degree `0` with zero differential. -/
abbrev base : Alg (ZMod 2) 2 1 where
  carrier := ZMod 2
  grading := degreeZero
  d := 0
  isPDGAlgebra :=
    { graded :=
        { one_mem := mem_degreeZero.2 fun h => absurd rfl h
          mul_mem := fun i j a b ha hb => mem_degreeZero.2 fun h => by
            rcases eq_or_ne i 0 with rfl | hi
            · rw [mem_degreeZero.1 hb (by simpa using h), mul_zero]
            · rw [mem_degreeZero.1 ha hi, zero_mul] }
      isInternal := isInternal_degreeZero
      leibniz := fun a b => by simp
      map_mem := fun i a _ => by simp
      pow_eq_zero := zero_pow two_ne_zero }

/-- The field as a module over itself. -/
abbrev point : Mod base where
  carrier := ZMod 2
  isModule := inferInstanceAs (_root_.Module (ZMod 2) (ZMod 2))
  isScalarTower := inferInstanceAs (IsScalarTower (ZMod 2) (ZMod 2) (ZMod 2))
  grading := degreeZero
  d := 0
  isInternal := isInternal_degreeZero
  smul_mem := base.isPDGAlgebra.graded.mul_mem
  map_mem i m _ := by simp
  leibniz a m := (zero_add _).symm.trans (by simp [base])
  pow_eq_zero := zero_pow two_ne_zero

/-- The zero module. -/
abbrev nil : Mod base where
  carrier := PUnit
  grading _ := ⊥
  d := 0
  isInternal := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_def.2 fun _ => disjoint_bot_left) (Subsingleton.elim _ _)
  smul_mem _ _ _ _ _ _ := by simp
  map_mem _ _ _ := by simp
  leibniz _ _ := Subsingleton.elim _ _
  pow_eq_zero := Subsingleton.elim _ _

/-- The morphism to the zero module. -/
def toNil (M : Mod base) : M ⟶ nil :=
  ⟨0, fun _ _ _ => zero_mem _, fun _ => Subsingleton.elim _ _⟩

/-- A module whose identity is null-homotopic maps quasi-isomorphically to zero. -/
theorem isQuasiIso_toNil (M : Mod base)
    (h : IsNullHomotopic (ZMod 2) (M := M) (N := M) fun m => m) : IsQuasiIso (toNil M) := by
  obtain ⟨g, hg, he⟩ := h
  refine ⟨0, fun _ _ _ => zero_mem _, fun _ => by simp,
    ⟨-g, fun i m hm => neg_mem (hg i m hm), fun m => ?_⟩,
    ⟨0, fun _ _ _ => zero_mem _, fun _ => Subsingleton.elim _ _⟩⟩
  simp only [LinearMap.zero_apply, zero_sub, LinearMap.neg_apply, map_neg, Finset.sum_neg_distrib]
  exact congrArg Neg.neg (he m)

end FieldTwo

end PDG

end
