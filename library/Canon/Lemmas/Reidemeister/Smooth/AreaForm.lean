/-
Area forms on real planes.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Area forms on real planes

An area form on a two-dimensional real normed space is a nonzero alternating bilinear form; on the
coordinate plane the determinant of two vectors is one.  The local analysis of the events of a
moving plane curve (cusps, tangencies, triple points) is written for a plane with an area form, so
that it applies to every model of the plane in use.

## Main definitions and results

* `Reidemeister.Smooth.IsAreaForm`: the predicate.
* `Reidemeister.Smooth.IsAreaForm.eq_smul_add_smul`: Cramer's rule.
* `Reidemeister.Smooth.IsAreaForm.apply_ne_zero_iff`: the form does not vanish on two vectors if
  and only if they are linearly independent.
* `Reidemeister.Smooth.IsAreaForm.exists_eq_smul`: two vectors on which the form vanishes are
  proportional.
-/

open Module

namespace Reidemeister.Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An area form on a real plane: a nonzero alternating continuous bilinear form on a
two-dimensional real normed space. -/
structure IsAreaForm (A : E →L[ℝ] E →L[ℝ] ℝ) : Prop where
  /-- The space is two-dimensional. -/
  finrank_eq : finrank ℝ E = 2
  /-- The form is alternating. -/
  self : ∀ u, A u u = 0
  /-- The form is not zero. -/
  exists_ne : ∃ u v, A u v ≠ 0

namespace IsAreaForm

variable {A : E →L[ℝ] E →L[ℝ] ℝ}

/-- A plane is finite-dimensional. -/
theorem finiteDimensional (hA : IsAreaForm A) : FiniteDimensional ℝ E :=
  Module.finite_of_finrank_pos (by rw [hA.finrank_eq]; norm_num)

/-- An area form is antisymmetric. -/
theorem swap (hA : IsAreaForm A) (u v : E) : A u v = -A v u := by
  have h := hA.self (u + v)
  simp only [map_add, add_apply, hA.self u, hA.self v] at h
  linarith

/-- Two vectors on which an area form does not vanish are linearly independent. -/
theorem linearIndependent (hA : IsAreaForm A) {u v : E} (h : A u v ≠ 0) :
    LinearIndependent ℝ ![u, v] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have h1 : A (a • u + b • v) v = 0 := by rw [hab]; simp
  have h2 : A u (a • u + b • v) = 0 := by rw [hab]; simp
  simp only [map_add, map_smul, add_apply, smul_apply,
    hA.self, smul_eq_mul, mul_zero, add_zero, zero_add] at h1 h2
  exact ⟨(mul_eq_zero.1 h1).resolve_right h, (mul_eq_zero.1 h2).resolve_right h⟩

/-- Cramer's rule: every vector is a combination of two vectors on which the area form does not
vanish, with the quotients of the values of the form as coefficients. -/
theorem eq_smul_add_smul (hA : IsAreaForm A) {u v : E} (h : A u v ≠ 0) (w : E) :
    w = (A w v / A u v) • u + (A u w / A u v) • v := by
  have := hA.finiteDimensional
  have hli := hA.linearIndependent h
  have hspan : Submodule.span ℝ (Set.range ![u, v]) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by simp [hA.finrank_eq])
  have hw : w ∈ Submodule.span ℝ (Set.range ![u, v]) := by rw [hspan]; trivial
  have hrange : Set.range ![u, v] = {u, v} := by
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  rw [hrange, Submodule.mem_span_pair] at hw
  obtain ⟨a, b, rfl⟩ := hw
  simp only [map_add, map_smul, add_apply, smul_apply,
    hA.self, smul_eq_mul, mul_zero, add_zero, zero_add]
  rw [mul_div_assoc, div_self h, mul_one, mul_div_assoc, div_self h, mul_one]

/-- An area form does not vanish on two vectors if and only if they are linearly independent. -/
theorem apply_ne_zero_iff (hA : IsAreaForm A) {u v : E} :
    A u v ≠ 0 ↔ LinearIndependent ℝ ![u, v] := by
  refine ⟨hA.linearIndependent, fun hli h => ?_⟩
  obtain ⟨u₀, v₀, h₀⟩ := hA.exists_ne
  obtain ⟨a, b, hu⟩ : ∃ a b : ℝ, u = a • u₀ + b • v₀ := ⟨_, _, hA.eq_smul_add_smul h₀ u⟩
  obtain ⟨c, d, hv⟩ : ∃ c d : ℝ, v = c • u₀ + d • v₀ := ⟨_, _, hA.eq_smul_add_smul h₀ v⟩
  have hdet : (a * d - b * c) * A u₀ v₀ = 0 := by
    have : A u v = (a * d - b * c) * A u₀ v₀ := by
      rw [hu, hv]
      simp only [map_add, map_smul, add_apply, smul_apply, hA.self, smul_eq_mul, mul_zero,
        add_zero, zero_add]
      rw [hA.swap v₀ u₀]
      ring
    rw [← this, h]
  have hdet' : a * d - b * c = 0 := (mul_eq_zero.1 hdet).resolve_right h₀
  rw [LinearIndependent.pair_iff] at hli
  have key1 : d • u + (-b) • v = (0 : E) := by
    have : d • (a • u₀ + b • v₀) + (-b) • (c • u₀ + d • v₀) = (a * d - b * c) • u₀ := by
      module
    rw [hu, hv, this, hdet', zero_smul]
  have key2 : (-c) • u + a • v = (0 : E) := by
    have : (-c) • (a • u₀ + b • v₀) + a • (c • u₀ + d • v₀) = (a * d - b * c) • v₀ := by
      module
    rw [hu, hv, this, hdet', zero_smul]
  obtain ⟨hd, hb⟩ := hli _ _ key1
  obtain ⟨hc, ha⟩ := hli _ _ key2
  have hu0 : u = 0 := by
    rw [hu, ha, neg_eq_zero.1 hb]
    simp
  have := hli 1 0 (by rw [hu0]; simp)
  exact one_ne_zero this.1

/-- An area form is nondegenerate: a nonzero vector is paired nontrivially with some vector. -/
theorem exists_apply_ne_zero (hA : IsAreaForm A) {u : E} (hu : u ≠ 0) : ∃ v, A u v ≠ 0 := by
  obtain ⟨u₀, v₀, h₀⟩ := hA.exists_ne
  by_contra hcon
  push Not at hcon
  have h := hA.eq_smul_add_smul h₀ u
  rw [hcon v₀, hA.swap u₀ u, hcon u₀] at h
  apply hu
  rw [h]
  simp

/-- If an area form vanishes on `u` and `v` and `u` is not zero, then `v` is a multiple of `u`. -/
theorem exists_eq_smul (hA : IsAreaForm A) {u v : E} (hu : u ≠ 0) (h : A u v = 0) :
    ∃ c : ℝ, v = c • u := by
  obtain ⟨v', hv'⟩ := hA.exists_apply_ne_zero hu
  have hv := hA.eq_smul_add_smul hv' v
  rw [h] at hv
  exact ⟨A v v' / A u v', hv.trans (by simp)⟩

/-- The dimension of a plane, for the rank conditions of the inverse function theorem. -/
theorem finrank_prod_real (hA : IsAreaForm A) : finrank ℝ (E × ℝ) = 3 := by
  have := hA.finiteDimensional
  rw [Module.finrank_prod, hA.finrank_eq, Module.finrank_self]

end IsAreaForm

end Reidemeister.Smooth
