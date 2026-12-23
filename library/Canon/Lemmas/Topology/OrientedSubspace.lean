import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Orientation

/-!
# Orientations of a subspace of finite rank

A subspace of rank `n` of a real vector space has a basis of `n` vectors, and any two of its
orientations are equal or opposite; for `n ≥ 1` the opposite of the orientation of a basis is
the orientation of the basis with its first vector reversed.
-/

namespace Submodule

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ} {W : Submodule ℝ E}

/-- For `n ≥ 1`, if an orientation of a subspace is the class of a basis, so is the opposite
orientation: it is the class of the basis with its first vector reversed. -/
theorem exists_basis_orientation_eq_neg (hn : n ≠ 0) {o : Orientation ℝ W (Fin n)}
    (h : ∃ b : Module.Basis (Fin n) ℝ W, b.orientation = o) :
    ∃ b : Module.Basis (Fin n) ℝ W, b.orientation = -o := by
  obtain ⟨b, hb⟩ := h
  exact ⟨b.unitsSMul (Function.update 1 ⟨0, Nat.pos_of_ne_zero hn⟩ (-1)),
    (Module.Basis.orientation_neg_single b _).trans (congrArg Neg.neg hb)⟩

/-- The opposite of the orientation of a basis of a subspace is the orientation of the basis
with one vector reversed. -/
theorem neg_orientation_eq_orientation_unitsSMul (b : Module.Basis (Fin n) ℝ W) (i : Fin n) :
    -b.orientation = (b.unitsSMul (Function.update 1 i (-1))).orientation :=
  (Module.Basis.orientation_neg_single b i).symm

/-- A subspace of rank `n` of a real vector space has a basis of `n` vectors. -/
theorem nonempty_basis_of_rank_eq (h : Module.rank ℝ W = n) :
    Nonempty (Module.Basis (Fin n) ℝ W) := by
  have : Module.Free ℝ W := Module.Free.of_divisionRing ℝ W
  have : Module.Finite ℝ W := Module.finite_of_rank_eq_nat h
  exact ⟨Module.finBasisOfFinrankEq ℝ W (Module.finrank_eq_of_rank_eq h)⟩

/-- A subspace of rank `n` of a real vector space has at most two orientations: any two of
them are equal or opposite. -/
theorem orientation_eq_or_eq_neg_of_rank_eq (h : Module.rank ℝ W = n)
    (o o' : Orientation ℝ W (Fin n)) : o' = o ∨ o' = -o := by
  have : Module.Free ℝ W := Module.Free.of_divisionRing ℝ W
  have : Module.Finite ℝ W := Module.finite_of_rank_eq_nat h
  exact Orientation.eq_or_eq_neg o' o
    ((Fintype.card_fin n).trans (Module.finrank_eq_of_rank_eq h).symm)

/-- The image of the orientation of a basis of a subspace under an injective linear map is the
orientation of the image basis of the image subspace. -/
theorem orientation_map_equivMapOfInjective {F : Type*} [AddCommGroup F] [Module ℝ F]
    (f : E →ₗ[ℝ] F) (hf : Function.Injective f) (b : Module.Basis (Fin n) ℝ W) :
    Orientation.map (Fin n) (equivMapOfInjective f hf W) b.orientation =
      (b.map (equivMapOfInjective f hf W)).orientation :=
  (Module.Basis.orientation_map b _).symm

/-- If an orientation of a subspace is the class of a basis, its image under an injective
linear map is the class of a basis of the image subspace. -/
theorem exists_basis_orientation_eq_map {F : Type*} [AddCommGroup F] [Module ℝ F]
    (f : E →ₗ[ℝ] F) (hf : Function.Injective f) {o : Orientation ℝ W (Fin n)}
    (h : ∃ b : Module.Basis (Fin n) ℝ W, b.orientation = o) :
    ∃ b : Module.Basis (Fin n) ℝ (W.map f),
      b.orientation = Orientation.map (Fin n) (equivMapOfInjective f hf W) o := by
  obtain ⟨b, rfl⟩ := h
  exact ⟨_, (orientation_map_equivMapOfInjective f hf b).symm⟩

/-- The vectors of a basis of a subspace are linearly independent in the ambient space. -/
theorem linearIndependent_coe_basis (b : Module.Basis (Fin n) ℝ W) :
    LinearIndependent ℝ fun i => (b i : E) :=
  b.linearIndependent.map' W.subtype (ker_subtype W)

/-- The vectors of a basis of a subspace span the subspace. -/
theorem span_range_coe_basis (b : Module.Basis (Fin n) ℝ W) :
    span ℝ (Set.range fun i => (b i : E)) = W := by
  have h1 : (Set.range fun i => (b i : E)) = W.subtype '' Set.range b := by
    rw [← Set.range_comp]
    rfl
  rw [h1, span_image, b.span_eq, map_top, range_subtype]

/-- Reversing one vector of a family does not change its span. -/
theorem span_range_update_neg {ι : Type*} [DecidableEq ι] (w : ι → E) (i : ι) :
    span ℝ (Set.range (Function.update w i (-(w i)))) = span ℝ (Set.range w) := by
  apply le_antisymm
  · rw [span_le]
    rintro _ ⟨j, rfl⟩
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      exact neg_mem (subset_span (Set.mem_range_self j))
    · rw [Function.update_of_ne hj]
      exact subset_span (Set.mem_range_self j)
  · rw [span_le]
    rintro _ ⟨j, rfl⟩
    by_cases hj : j = i
    · subst hj
      have h2 : -(Function.update w j (-(w j)) j) ∈
          span ℝ (Set.range (Function.update w j (-(w j)))) :=
        neg_mem (subset_span (Set.mem_range_self j))
      rwa [Function.update_self, neg_neg] at h2
    · have h2 : Function.update w i (-(w i)) j ∈
          span ℝ (Set.range (Function.update w i (-(w i)))) :=
        subset_span (Set.mem_range_self j)
      rwa [Function.update_of_ne hj] at h2

end Submodule
