import Canon.Lemmas.PDG.PComplex
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Projections onto sums of strings

For a string basis of a graded `p`-complex, each set of strings gives an idempotent endomorphism
commuting with `d` (`PComplex.stringProj`). It is null-homotopic, by a homogeneous homotopy, when
its strings have length `p` (`PComplex.exists_homotopy_stringProj`), and it has finite rank when
the set is finite (`PComplex.finiteDimensional_range_stringProj`).
-/

open Finset Module

namespace PComplex

variable {k M ι : Type*} [Field k] [AddCommGroup M] [Module k M] {a : ι → ℕ} {v : ι → M}
  (b : Basis (Σ t, Fin (a t + 1)) k M) {p : ℕ} {d : M →ₗ[k] M}

open scoped Classical in
/-- The projection onto the strings in `s` along the others. -/
noncomputable def stringProj (s : Set ι) : M →ₗ[k] M :=
  b.constr k fun x => if x.1 ∈ s then b x else 0

open scoped Classical in
/-- The projection keeps the vectors of the chosen strings and kills the others. -/
theorem stringProj_basis (s : Set ι) (x : Σ t, Fin (a t + 1)) :
    stringProj b s (b x) = if x.1 ∈ s then b x else 0 :=
  Basis.constr_basis _ _ _ _

/-- Projections compose to that of the intersection. -/
theorem stringProj_comp (s t : Set ι) :
    (stringProj b s).comp (stringProj b t) = stringProj b (s ∩ t) := by
  classical
  refine b.ext fun x => ?_
  by_cases h : x.1 ∈ t <;> simp [stringProj_basis, h]

/-- The projections to a set of strings and to its complement add up to the identity. -/
theorem stringProj_add_compl (s : Set ι) : stringProj b s + stringProj b sᶜ = LinearMap.id := by
  classical
  refine b.ext fun x => ?_
  by_cases h : x.1 ∈ s <;> simp [stringProj_basis, h]

variable (hv : ∀ t, (d ^ (a t + 1)) (v t) = 0) (hb : ∀ x, b x = (d ^ (x.2 : ℕ)) (v x.1))

include hv hb in
/-- The projection onto a set of strings commutes with `d`. -/
theorem stringProj_comm (s : Set ι) : (stringProj b s).comp d = d.comp (stringProj b s) := by
  classical
  refine b.ext fun ⟨t, j⟩ => ?_
  simp only [LinearMap.comp_apply, stringProj_basis]
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ j.isLt) with hj | hj
  · have h : d (b ⟨t, j⟩) = b ⟨t, ⟨j + 1, by omega⟩⟩ := by simp [hb, pow_succ']
    rw [h, stringProj_basis]
    split_ifs with hs
    · exact h.symm
    · exact (map_zero d).symm
  · have h : d (b ⟨t, j⟩) = 0 := by
      rw [hb, ← Module.End.mul_apply, ← pow_succ', hj]
      exact hv t
    rw [h, map_zero]
    split_ifs with hs
    · exact h.symm
    · exact (map_zero d).symm

include hb in
/-- If finitely many strings are in `s`, their sum is finite-dimensional. -/
theorem finiteDimensional_range_stringProj {s : Set ι} (hs : s.Finite) :
    FiniteDimensional k (LinearMap.range (stringProj b s)) := by
  classical
  have := hs.fintype
  have : FiniteDimensional k (Submodule.span k
      (Set.range fun x : Σ t : s, Fin (a t + 1) => (d ^ (x.2 : ℕ)) (v x.1))) :=
    FiniteDimensional.span_of_finite k (Set.finite_range _)
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span k
    (Set.range fun x : Σ t : s, Fin (a t + 1) => (d ^ (x.2 : ℕ)) (v x.1))) ?_
  rw [LinearMap.range_le_iff_comap, eq_top_iff, ← b.span_eq, Submodule.span_le]
  rintro _ ⟨⟨t, j⟩, rfl⟩
  simp only [SetLike.mem_coe, Submodule.mem_comap, stringProj_basis]
  split_ifs with h
  · exact Submodule.subset_span ⟨⟨⟨t, h⟩, j⟩, (hb ⟨t, j⟩).symm⟩
  · exact zero_mem _

include hv hb in
/-- A projection onto strings of length `p` is a homotopy sum. The homotopy is homogeneous of
degree `-(p - 1) δ`, in that it sends the last member of a string to the first. -/
theorem exists_homotopy_stringProj (hp : 0 < p) {s : Set ι} (hs : ∀ t ∈ s, a t = p - 1) :
    ∃ h : M →ₗ[k] M, (∀ x, h (b x) = 0 ∨ h (b x) = v x.1 ∧ (x.2 : ℕ) = p - 1) ∧
      stringProj b s =
        ∑ i ∈ range p, (d ^ (p - 1 - i)).comp (h.comp (d ^ i)) := by
  classical
  let h := b.constr k fun x => if x.1 ∈ s ∧ (x.2 : ℕ) = p - 1 then v x.1 else 0
  refine ⟨h, fun x => ?_, b.ext fun ⟨t, j⟩ => ?_⟩
  · simp only [h, Basis.constr_basis]
    split_ifs with hx
    · exact Or.inr ⟨rfl, hx.2⟩
    · exact Or.inl rfl
  have hj := j.isLt
  have hpow : ∀ i, (d ^ i) (b ⟨t, j⟩) =
      if hi : i + (j : ℕ) < a t + 1 then b ⟨t, ⟨i + j, hi⟩⟩ else 0 := by
    intro i
    rw [hb, ← Module.End.mul_apply, ← pow_add]
    split_ifs with hi
    · exact (hb ⟨t, ⟨i + j, hi⟩⟩).symm
    · rw [← Nat.sub_add_cancel (not_lt.mp hi), pow_add, Module.End.mul_apply, hv, map_zero]
  simp only [stringProj_basis, LinearMap.sum_apply, LinearMap.comp_apply, hpow]
  split_ifs with ht
  · have hat := hs t ht
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    rw [Nat.add_sub_cancel] at hat ⊢
    rw [Finset.sum_eq_single (q - (j : ℕ))]
    · rw [dif_pos (by omega)]
      simp only [h, Basis.constr_basis]
      rw [if_pos ⟨ht, show q - (j : ℕ) + j = q by omega⟩, show q - (q - (j : ℕ)) = j by omega, hb]
    · intro i hi hne
      split_ifs with hi'
      · simp only [h, Basis.constr_basis]
        rw [if_neg (fun hh => hne (by have := hh.2; dsimp at this; omega)), map_zero]
      · rw [map_zero, map_zero]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · refine (Finset.sum_eq_zero fun i _ => ?_).symm
    split_ifs with hi'
    · simp only [h, Basis.constr_basis]
      rw [if_neg (fun hh => ht hh.1), map_zero]
    · rw [map_zero, map_zero]

end PComplex
