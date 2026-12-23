import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Singular
import Canon.Lemmas.SimplicialComplex.OnFinsupp

/-!
# Complexes whose faces have few vertices

A complex whose faces have at most `n` vertices has no ordered faces with `n + 1` vertices, so
the zero function is an orientation of it in dimension `n`. The standard `0`-simplex, a point,
has only faces with one vertex.
-/

universe u

open Geometry

namespace Geometry.SimplicialComplex

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {K : SimplicialComplex ℝ E}

/-- A complex whose faces have at most `n` vertices has no ordered faces with `n + 1`
vertices. -/
theorem not_isOrderedFace_of_card_le {n : ℕ} (h : ∀ s ∈ K.faces, s.card ≤ n)
    (f : Fin (n + 1) → E) : ¬ K.IsOrderedFace f := by
  rintro ⟨hinj, hf⟩
  have hcard := h _ hf
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hcard
  exact absurd hcard (Nat.not_succ_le_self n)

/-- The orientation in dimension `n` of a complex whose faces have at most `n` vertices: there
is no `n`-simplex to orient, and the function is zero. -/
def Orientation.ofCardLe {n : ℕ} (h : ∀ s ∈ K.faces, s.card ≤ n) : K.Orientation n where
  toFun _ := 0
  toFun_eq_zero _ _ := rfl
  toFun_eq_one_or f hf := absurd hf (not_isOrderedFace_of_card_le h f)
  toFun_comp_perm _ _ := (mul_zero _).symm
  opposite _ _ _ _ _ _ _ := neg_zero.symm

/-- The faces of the standard `0`-simplex, a point, have one vertex. -/
theorem card_le_one_of_mem_faces_stdSimplex_zero {s : Finset (Fin 1 →₀ ℝ)}
    (hs : s ∈ (stdSimplex 0).faces) : s.card ≤ 1 := by
  obtain ⟨u, -, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp hs
  exact Finset.card_image_le.trans (Finset.card_le_univ u)

end Geometry.SimplicialComplex
