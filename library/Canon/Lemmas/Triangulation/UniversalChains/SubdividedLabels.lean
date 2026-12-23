/-
Labels of the vertices of a subdivided simplex that respect its faces.
-/
import Canon.Lemmas.Triangulation.UniversalChains.LiftedSubdivision
import Mathlib.Algebra.Module.Basic

/-!
# Subdivided labels

A labelling of the points of a simplex respects the faces if a point has the label of one of the
vertices of the smallest face containing it.  Alternating functions of the labels that are
coboundaries on every face then have on an iterated subdivision the value they have on the simplex.

* `TupleComplex.linearCombination_vertexSubdiv_one`: segments.
* `TupleComplex.linearCombination_vertexSubdiv_two`: triangles.
-/

open Finsupp SingularSubdivision TriangulationB

namespace TupleComplex


/-- A labelling respects the faces of a simplex with labelled vertices. -/
def RespectsFaces {α : Type*} {n : ℕ} (k : Fin (n + 1) → α) (K : Splx n → α) : Prop :=
  ∀ x, ∃ i, K x = k i ∧ x i ≠ 0

/-- At a vertex the label is that of the vertex. -/
theorem RespectsFaces.apply_vertex {α : Type*} {n : ℕ} {k : Fin (n + 1) → α} {K : Splx n → α}
    (hK : RespectsFaces k K) (i : Fin (n + 1)) : K (stdSimplex.vertex i) = k i := by
  obtain ⟨l, hl, hne⟩ := hK (stdSimplex.vertex i)
  obtain rfl : l = i := by
    by_contra h
    exact hne (by simp [h])
  exact hl

/-- On a face a labelling respects the faces of the face. -/
theorem RespectsFaces.comp_face {α : Type*} {n : ℕ} {k : Fin (n + 2) → α} {K : Splx (n + 1) → α}
    (hK : RespectsFaces k K) (i : Fin (n + 2)) :
    RespectsFaces (k ∘ i.succAbove) (K ∘ face n i) := by
  intro x
  obtain ⟨l, hl, hne⟩ := hK (face n i x)
  obtain ⟨m, rfl⟩ : ∃ m, i.succAbove m = l := by
    rcases eq_or_ne l i with rfl | h
    · refine absurd ?_ hne
      change (stdSimplex.map l.succAbove x : Fin (n + 2) → ℝ) l = 0
      rw [stdSimplex.map_coe]
      simp [FunOnFinite.linearMap_apply_apply, Fin.succAbove_ne]
    · exact Fin.exists_succAbove_eq h
  refine ⟨m, hl, fun h0 => hne ?_⟩
  change (stdSimplex.map i.succAbove x : Fin (n + 2) → ℝ) (i.succAbove m) = 0
  rw [stdSimplex.map_coe]
  simp [FunOnFinite.linearMap_apply_apply, Finset.filter_eq', h0]

variable {α A : Type*} [AddCommGroup A]

/-- An alternating function of two labels on a subdivided segment. -/
theorem linearCombination_vertexSubdiv_one (g : α → α → A) (hdiag : ∀ a, g a a = 0)
    (hanti : ∀ a b, g b a = -g a b) {k : Fin 2 → α} {K : Splx 1 → α}
    (hK : RespectsFaces k K) (j : ℕ) :
    linearCombination ℤ (fun v => g (K (v 0)) (K (v 1))) (vertexSubdiv j 1) = g (k 0) (k 1) := by
  have hval : ∀ x, K x = k 0 ∨ K x = k 1 := fun x => by
    obtain ⟨i, hi, -⟩ := hK x
    fin_cases i
    exacts [Or.inl hi, Or.inr hi]
  have hpair : ∀ x y : Splx 1, g (K x) (K y) = g (k 0) (K y) - g (k 0) (K x) := fun x y => by
    rcases hval x with hx | hx <;> rcases hval y with hy | hy <;>
      simp [hx, hy, hdiag, hanti (k 0) (k 1)]
  have hφ : linearCombination ℤ (fun v => g (K (v 0)) (K (v 1))) =
      linearCombination ℤ (fun u : Fin 1 → Splx 1 => g (k 0) (K (u 0))) ∘ₗ bdry (Splx 1) 1 := by
    refine Finsupp.lhom_ext' fun v => LinearMap.ext_ring ?_
    simp [bdry_single, Fin.sum_univ_two, hpair, sub_eq_add_neg]
  rw [hφ, LinearMap.comp_apply, bdry_vertexSubdiv, Fin.sum_univ_two, map_add, map_smul, map_smul,
    vertexSubdiv_zero_right, map_single, map_single, linearCombination_single,
    linearCombination_single, Function.comp_apply, Function.comp_apply,
    show face 0 0 (stdSimplex.vertex 0) = stdSimplex.vertex 1 from stdSimplex.map_vertex _ _,
    show face 0 1 (stdSimplex.vertex 0) = stdSimplex.vertex 0 from stdSimplex.map_vertex _ _,
    hK.apply_vertex, hK.apply_vertex, hdiag]
  simp

/-- A coboundary of an alternating function on a subdivided triangle. -/
theorem linearCombination_vertexSubdiv_two (u : α → α → A) (hdiag : ∀ a, u a a = 0)
    (hanti : ∀ a b, u b a = -u a b) (φ : (Fin 3 → α) → A)
    (hφ : ∀ a, φ a = u (a 1) (a 2) - u (a 0) (a 2) + u (a 0) (a 1))
    {k : Fin 3 → α} {K : Splx 2 → α} (hK : RespectsFaces k K) (j : ℕ) :
    linearCombination ℤ (fun v => φ (K ∘ v)) (vertexSubdiv j 2) = φ k := by
  have hlin : linearCombination ℤ (fun v => φ (K ∘ v)) =
      linearCombination ℤ (fun v : Fin 2 → Splx 2 => u (K (v 0)) (K (v 1))) ∘ₗ
        bdry (Splx 2) 2 := by
    refine Finsupp.lhom_ext' fun v => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, lsingle_apply, bdry_single, map_sum, map_smul,
      linearCombination_single, one_smul]
    rw [Fin.sum_univ_three, hφ]
    simp [Fin.succAbove]
    abel
  have hface : ∀ i : Fin 3, linearCombination ℤ (fun v : Fin 2 → Splx 2 => u (K (v 0)) (K (v 1)))
      (TupleComplex.map (face 1 i) 2 (vertexSubdiv j 1)) =
        u (k (i.succAbove 0)) (k (i.succAbove 1)) := fun i => by
    rw [TupleComplex.map, lmapDomain_apply, linearCombination_mapDomain]
    exact linearCombination_vertexSubdiv_one u hdiag hanti (hK.comp_face i) j
  rw [hlin, LinearMap.comp_apply, bdry_vertexSubdiv, map_sum, Fin.sum_univ_three, hφ]
  simp only [map_smul, hface]
  simp [Fin.succAbove]
  abel

end TupleComplex
