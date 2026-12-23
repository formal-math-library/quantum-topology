import Canon.Lemmas.Links3.Surface.BoundaryAut
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic

/-!
# The letters of the boundary word

The first `h` commutators of the boundary word of a surface contain the generators of the first `h`
handles, and the other commutators those of the other handles. In genus one, an automorphism that
fixes the boundary word has determinant one on the homology.
-/

open commutatorElement
open FreeGroup (of)
open Multiplicative (ofAdd toAdd)

/-- Two homomorphisms that agree on the letters of a word agree on the word. -/
theorem FreeGroup.map_mk_congr {α G : Type*} [Group G] (φ ψ : FreeGroup α →* G)
    (L : List (α × Bool)) (h : ∀ x ∈ L, φ (of x.1) = ψ (of x.1)) :
    φ (FreeGroup.mk L) = ψ (FreeGroup.mk L) := by
  have h1 (χ : FreeGroup α →* G) : χ (FreeGroup.mk L) =
      (L.map fun x => cond x.2 (χ (of x.1)) (χ (of x.1))⁻¹).prod := by
    rw [← FreeGroup.lift_mk (f := fun x => χ (of x))]
    exact DFunLike.congr_fun (FreeGroup.ext_hom _ _ fun x => FreeGroup.lift_apply_of.symm) _
  rw [h1, h1]
  exact congrArg _ (List.map_congr_left fun x hx => by rw [h x hx])

/-- If all values of `f` have `n` entries, then to cut the concatenation of the values after `n * h`
entries is to cut the list of the arguments after `h` entries. -/
theorem List.splitAt_flatMap {α β : Type*} {n : ℕ} {f : α → List β} (hf : ∀ a, (f a).length = n)
    (l : List α) (h : ℕ) : (l.flatMap f).take (n * h) = (l.take h).flatMap f ∧
      (l.flatMap f).drop (n * h) = (l.drop h).flatMap f := by
  induction h generalizing l with
  | zero => simp
  | succ h ih =>
    cases l with
    | nil => simp
    | cons a l =>
      rw [List.flatMap_cons, Nat.mul_succ, Nat.add_comm, ← hf a, List.take_length_add_append,
        List.drop_length_add_append, hf, (ih l).1, (ih l).2]
      exact ⟨rfl, rfl⟩

namespace Published3.BoundaryAut

variable {g : ℕ}

/-- The letters of the first `h` commutators of the boundary word belong to the first `h` handles,
the other letters to the other handles. -/
theorem letters (g h : ℕ) : (∀ x ∈ (FlatConnection.surfaceWord g).take (4 * h), x.1.1 < h) ∧
    ∀ x ∈ (FlatConnection.surfaceWord g).drop (4 * h), h ≤ x.1.1 := by
  have hf (i : Fin g) : [((i, (0 : Fin 2)), true), ((i, 1), true), ((i, 0), false),
    ((i, 1), false)].length = 4 := rfl
  rw [FlatConnection.surfaceWord, (List.splitAt_flatMap hf _ h).1,
    (List.splitAt_flatMap hf _ h).2]
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> obtain ⟨i, hi, hx⟩ := List.mem_flatMap.1 hx
  · obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.1 hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simpa using (lt_min_iff.1 hj).1
  · obtain ⟨j, hj, rfl⟩ := List.mem_drop_iff_getElem.1 hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp

/-- The exponent sum of the letter `x`. -/
def exponent (x : Fin g × Fin 2) : FreeGroup (Fin g × Fin 2) →* Multiplicative ℤ :=
  FreeGroup.lift fun y => ofAdd (if y = x then 1 else 0)

/-- The matrix of an automorphism of the homology in genus one has determinant one if the
automorphism fixes the boundary word. -/
theorem det_eq_one {f : MulAut (FreeGroup (Fin 1 × Fin 2))} (hf : f ∈ BoundaryAut 1) :
    toAdd (exponent (0, 0) (f (of (0, 0)))) * toAdd (exponent (0, 1) (f (of (0, 1)))) -
      toAdd (exponent (0, 1) (f (of (0, 0)))) * toAdd (exponent (0, 0) (f (of (0, 1)))) = 1 := by
  let M : Fin 2 → Matrix.SpecialLinearGroup (Fin 3) ℤ :=
    ![⟨!![1, 1, 0; 0, 1, 0; 0, 0, 1], by simp [Matrix.det_fin_three]⟩,
      ⟨!![1, 0, 0; 0, 1, 1; 0, 0, 1], by simp [Matrix.det_fin_three]⟩]
  let φ : FreeGroup (Fin 1 × Fin 2) →* Matrix.SpecialLinearGroup (Fin 3) ℤ :=
    FreeGroup.lift fun x => M x.2
  have h (w) : ∃ z : ℤ, (φ w).1 = !![1, toAdd (exponent (0, 0) w), z;
      0, 1, toAdd (exponent (0, 1) w); 0, 0, 1] := by
    induction w using FreeGroup.induction_on with
    | C1 => exact ⟨0, by simp [Matrix.one_fin_three]⟩
    | of x =>
      obtain ⟨i, j⟩ := x
      fin_cases i; fin_cases j <;> exact ⟨0, by simp [φ, M, exponent]⟩
    | inv_of x _ =>
      obtain ⟨i, j⟩ := x
      refine ⟨0, ?_⟩
      rw [map_inv, Matrix.SpecialLinearGroup.coe_inv]
      fin_cases i; fin_cases j <;> simp [φ, M, exponent, Matrix.adjugate_fin_three]
    | mul v w hv hw =>
      obtain ⟨y, hy⟩ := hv
      obtain ⟨z, hz⟩ := hw
      refine ⟨z + toAdd (exponent (0, 0) v) * toAdd (exponent (0, 1) w) + y, ?_⟩
      rw [map_mul, Matrix.SpecialLinearGroup.coe_mul, hy, hz]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, add_comm]
  obtain ⟨w, hw⟩ : ∃ w, w = ⁅of ((0 : Fin 1), (0 : Fin 2)), of ((0 : Fin 1), (1 : Fin 2))⁆ :=
    ⟨_, rfl⟩
  have key (u v : FreeGroup (Fin 1 × Fin 2)) (huv : ⁅u, v⁆ = w) :
      toAdd (exponent (0, 0) u) * toAdd (exponent (0, 1) v) -
        toAdd (exponent (0, 1) u) * toAdd (exponent (0, 0) v) = (φ w).1 0 2 := by
    have h1 : φ (u * v) = φ w * φ (v * u) := by
      rw [← huv, ← map_mul]
      exact congrArg φ (by group)
    obtain ⟨x, hx⟩ := h u
    obtain ⟨y, hy⟩ := h v
    obtain ⟨z, hz⟩ := h w
    have h2 := congrArg (fun A => A.1 0 2) h1
    simp only [map_mul, Matrix.SpecialLinearGroup.coe_mul, hx, hy, hz] at h2
    rw [hz]
    simp [Matrix.mul_apply, Fin.sum_univ_three, hw, exponent, commutatorElement_def] at h2 ⊢
    linarith
  have h3 : f w = w := hw ▸ hf
  rw [key _ _ (by rw [← map_commutatorElement, ← hw, h3]), ← key _ _ hw.symm]
  simp [exponent]

end Published3.BoundaryAut
