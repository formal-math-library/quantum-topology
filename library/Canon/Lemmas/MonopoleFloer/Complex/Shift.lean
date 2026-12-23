/-
Shifts of the degrees of graded complexes.
-/
import Canon.Lemmas.MonopoleFloer.Complex.Graded

/-!
# Shifts of degrees

Graded complexes with an action, and their equivalences in low degrees, stay such if a constant is
added to all degrees.

## Main results

* `MonopoleFloer.IsGradedComplex.add_const`, `MonopoleFloer.IsEquivalenceBelow.add_const`
-/

open Finsupp

namespace MonopoleFloer

variable {R : Type*} [CommRing R] {G G' : Type*} {deg : G → ℤ} {deg' : G' → ℤ}
  {δ V : Module.End R (G →₀ R)} {δ' V' : Module.End R (G' →₀ R)}

theorem HasDegree.add_const {j : ℤ} {f : (G →₀ R) →ₗ[R] (G' →₀ R)} (h : HasDegree deg deg' j f)
    (c : ℤ) : HasDegree (fun x => deg x + c) (fun x => deg' x + c) j f := fun x =>
  supported_mono (fun y (hy : deg' y = deg x + j) => show deg' y + c = deg x + c + j by omega) (h x)

theorem IsGradedComplex.add_const (h : IsGradedComplex deg δ V) (c : ℤ) :
    IsGradedComplex (fun x => deg x + c) δ V where
  finite n := (h.finite (n - c)).subset fun x (hx : deg x + c ≤ n) => show deg x ≤ n - c by omega
  hasDegree_differential := h.hasDegree_differential.add_const c
  hasDegree_action := h.hasDegree_action.add_const c
  differential_apply_differential := h.differential_apply_differential
  commute := h.commute

theorem IsEquivalenceBelow.add_const {N : ℤ} {f : (G →₀ R) →ₗ[R] (G' →₀ R)}
    (h : IsEquivalenceBelow N deg δ V deg' δ' V' f) (c : ℤ) :
    IsEquivalenceBelow (N + c) (fun x => deg x + c) δ V (fun x => deg' x + c) δ' V' f := by
  have h1 : {x | deg x + c ≤ N + c} = {x | deg x ≤ N} := by ext; simp
  have h2 : {x | deg x + c < N + c} = {x | deg x < N} := by ext; simp
  have h3 : {x | deg' x + c < N + c} = {x | deg' x < N} := by ext; simp
  exact
  { hasDegree := h.hasDegree.add_const c
    map_differential := h1 ▸ h.map_differential
    mem_range := h2 ▸ h.mem_range
    exists_sub_mem_range := by rw [h2, h3]; exact h.exists_sub_mem_range
    map_action := h2 ▸ h.map_action }

end MonopoleFloer
