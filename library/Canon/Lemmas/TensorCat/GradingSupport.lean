/-
The subgroup of the degrees of the non-zero homogeneous objects of a fusion category graded by
a finite group, and the faithful grading of the category by it.
-/
import Canon.Lemmas.TensorCat.Grading
import Canon.Lemmas.TensorCat.NilpotentSubcategory

/-!
# The subgroup of the degrees of a grading

Let `γ` be a grading of a monoidal category `C` by a group `G`.

* `TensorCat.Grading.restrictSubgroup γ H`: the grading of `C` by a subgroup `H` that contains
  the degrees of the non-zero homogeneous objects, with the same homogeneous objects.
* `TensorCat.Grading.degreeSubgroup k γ`: for a fusion category `C` over `k` and a finite group `G`,
  the subgroup of the degrees of the non-zero homogeneous objects. It is a subgroup because the
  unit object is not zero and the tensor product of two non-zero objects is not zero.
* `TensorCat.Grading.toDegreeSubgroup k γ`: the grading of `C` by this subgroup. It is faithful
  (`toDegreeSubgroup_isFaithful`) and has the homogeneous objects of `γ`; in particular its
  component of degree `1` is that of `γ`.

So an extension by a finite group, whose grading need not be faithful, is a faithful extension
by a subgroup.
-/

namespace TensorCat

namespace Grading

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w' w v u

section Subgroup

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C]

/-- The grading by a subgroup `H` that contains the degrees of the non-zero homogeneous
objects: an object has degree `h` when it is homogeneous of degree `h` for the grading by `G`.
The homogeneous summands of an object that are zero objects are given the degree `1`. -/
def restrictSubgroup (γ : Grading G C) (H : Subgroup G)
    (hH : ∀ {g : G} {X : C}, γ.component g X → ¬ IsZero X → g ∈ H) : Grading H C :=
  haveI := γ.monoidalPreadditive
  ofTensorAdditive
    (component := fun h => γ.component (h : G))
    (tensor_mem := fun hX hY => γ.tensor_mem hX hY)
    (eq_zero_of_ne := fun hne _ _ hX hY f => γ.eq_zero_of_ne (fun h => hne (Subtype.ext h)) hX hY f)
    (exists_decomposition := fun X => by
      classical
      obtain ⟨n, g, Y, b, hY, hb, e⟩ := γ.exists_decomposition X
      refine ⟨n, fun i => if h : g i ∈ H then ⟨g i, h⟩ else 1, Y, b, fun i => ?_, hb, e⟩
      by_cases h : g i ∈ H
      · simp only [dif_pos h]
        exact hY i
      · simp only [dif_neg h]
        refine γ.of_isZero _ ?_
        by_contra h0
        exact h (hH (hY i) h0))
    (biproduct_mem := fun h _ _ b hb hY => γ.biproduct_mem h b hb hY)

end Subgroup

section DegreeSubgroup

variable (k : Type w') [Field k] {G : Type w} [Group G] [Finite G] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C]

/-- The subgroup of the degrees of the non-zero homogeneous objects of a fusion category graded
by a finite group. -/
def degreeSubgroup (γ : Grading G C) : Subgroup G where
  carrier := {g | ∃ X : C, γ.component g X ∧ ¬ IsZero X}
  mul_mem' := by
    rintro g h ⟨X, hX, hX0⟩ ⟨Y, hY, hY0⟩
    exact ⟨X ⊗ Y, γ.tensor_mem hX hY, not_isZero_tensor_of_isFusion k hX0 hY0⟩
  one_mem' := by
    have : Simple (𝟙_ C) := IsFusion.simple_unit k C
    exact ⟨𝟙_ C, γ.unit_mem, Simple.not_isZero (𝟙_ C)⟩
  inv_mem' := by
    rintro g ⟨X, hX, hX0⟩
    have : Simple (𝟙_ C) := IsFusion.simple_unit k C
    have hpow : ∀ n : ℕ, ∃ Y : C, γ.component (g ^ n) Y ∧ ¬ IsZero Y := by
      intro n
      induction n with
      | zero => exact ⟨𝟙_ C, by simpa using γ.unit_mem, Simple.not_isZero (𝟙_ C)⟩
      | succ n ih =>
        obtain ⟨Y, hY, hY0⟩ := ih
        exact ⟨Y ⊗ X, by simpa [pow_succ] using γ.tensor_mem hY hX,
          not_isZero_tensor_of_isFusion k hY0 hX0⟩
    have hinv : g⁻¹ = g ^ (orderOf g - 1) :=
      inv_eq_of_mul_eq_one_right (by
        rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos g), pow_orderOf_eq_one])
    change ∃ Y : C, γ.component g⁻¹ Y ∧ ¬ IsZero Y
    rw [hinv]
    exact hpow _

/-- The grading of a fusion category by the subgroup of the degrees of its non-zero homogeneous
objects, with the same homogeneous objects. -/
def toDegreeSubgroup (γ : Grading G C) : Grading (γ.degreeSubgroup k) C :=
  γ.restrictSubgroup (γ.degreeSubgroup k) fun hX hX0 => ⟨_, hX, hX0⟩

/-- The grading by the subgroup of the degrees of the non-zero homogeneous objects is
faithful. -/
theorem toDegreeSubgroup_isFaithful (γ : Grading G C) : (γ.toDegreeSubgroup k).IsFaithful :=
  fun h => h.2

end DegreeSubgroup

end Grading

end TensorCat
