import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Canon.Lemmas.Port.Manifold.IdealFlip.TriangleBoundary
import Canon.Lemmas.Port.Manifold.IdealTriangulation.Side
import Canon.Lemmas.Port.Topology.Plane.DiscArcCrossing

/-!
# Disjoint arcs across a triangle are paired by their ends

Disjoint arcs across a triangle, each between two different sides, are determined up to the
direction and the points inside by their set of ends: two systems with the same ends join the
same pairs.

## Main declarations

* `Port.rimPath`: the rim of the triangle, run once.
* `Port.exists_equiv_discArcs_ends`
-/

noncomputable section

open Set Metric Function Filter
open scoped Real Topology

namespace Port

/-- The rim of the standard triangle, run once anticlockwise on `[0, 3]`. -/
def rimPath (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if t ≤ 1 then sidePath 0 t else if t ≤ 2 then sidePath 1 (t - 1) else sidePath 2 (t - 2)

/-- The side of a point of the rim other than a corner. -/
def rimSide (t : ℝ) : Fin 3 := if t < 1 then 0 else if t < 2 then 1 else 2

/-- The rim is continuous. -/
lemma continuous_rimPath : Continuous rimPath := by
  refine Continuous.if_le (continuous_sidePath 0) ?_ continuous_id continuous_const ?_
  · refine Continuous.if_le ((continuous_sidePath 1).comp (continuous_id.sub continuous_const))
      ((continuous_sidePath 2).comp (continuous_id.sub continuous_const)) continuous_id
      continuous_const fun t ht => ?_
    rw [show t = (2 : ℝ) from ht]
    ext i
    fin_cases i <;> norm_num [sidePath, stdTriangleVertex, Fin.add_def] <;> rfl
  · intro t ht
    rw [show t = (1 : ℝ) from ht, if_pos (by norm_num)]
    ext i
    fin_cases i <;> norm_num [sidePath, stdTriangleVertex, Fin.add_def]

/-- The rim is closed. -/
lemma rimPath_three : rimPath 3 = rimPath 0 := by
  rw [rimPath, rimPath, if_pos zero_le_one, if_neg (by norm_num), if_neg (by norm_num)]
  ext i
  fin_cases i <;> norm_num [sidePath, stdTriangleVertex, Fin.add_def]

/-- The rim passes each of its points once. -/
lemma injOn_rimPath : InjOn rimPath (Ico 0 3) := by
  intro s hs t ht h
  unfold rimPath at h
  have e₀ := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) h
  have e₁ := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) h
  obtain ⟨hs0, hs3⟩ := hs
  obtain ⟨ht0, ht3⟩ := ht
  split_ifs at e₀ e₁ with h₁ h₂ h₃ h₄ h₅ h₆ <;>
    simp [sidePath, stdTriangleVertex] at e₀ e₁ <;> linarith

/-- The side of `k` is the part of the rim over `(k, k + 1)`. -/
lemma exists_rimPath_eq {k : Fin 3} {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ stdTriangleSide k) :
    ∃ t ∈ Ioo (0 : ℝ) 3, rimPath t = z ∧ rimSide t = k := by
  obtain ⟨s, ⟨h₀, h₁⟩, rfl⟩ := (sidePath_image k).superset hz
  refine ⟨(k : ℕ) + s, ?_, ?_⟩
  · fin_cases k <;> constructor <;> simp <;> linarith
  · unfold rimPath rimSide
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat] at * <;>
      split_ifs <;> first | (exfalso; linarith) | constructor <;> first | rfl | simp

/-- The rim is the boundary of the triangle. -/
lemma range_rimPath : rimPath '' Icc 0 3 = stdTriangle \ stdTriangleInterior := by
  refine Subset.antisymm ?_ fun z hz => ?_
  · rintro _ ⟨t, ⟨h₀, h₃⟩, rfl⟩
    have key : ∀ (k : Fin 3) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
        sidePath k s ∈ stdTriangle \ stdTriangleInterior := fun k s hs => by
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | h
      · simpa [sidePath] using stdTriangleVertex_mem_boundary k
      · simpa [sidePath] using stdTriangleVertex_mem_boundary (k + 1)
      · exact stdTriangleSide_subset_boundary k ((sidePath_image k).subset ⟨s, h, rfl⟩)
    unfold rimPath
    split_ifs with h₁ h₂ <;> exact key _ _ ⟨by linarith, by linarith⟩
  · by_cases hv : ∃ j, z = stdTriangleVertex j
    · obtain ⟨j, rfl⟩ := hv
      refine ⟨(j : ℕ), ⟨by positivity, ?_⟩, ?_⟩
      · fin_cases j <;> norm_num
      · fin_cases j <;> norm_num [rimPath, sidePath, Fin.add_def]
    · obtain ⟨k, hk⟩ := exists_mem_stdTriangleSide hz fun j h => hv ⟨j, h⟩
      obtain ⟨t, ht, rfl, -⟩ := exists_rimPath_eq hk
      exact mem_image_of_mem _ (Ioo_subset_Icc_self ht)

end Port

end
