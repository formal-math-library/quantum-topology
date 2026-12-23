/-
The signs of point strata.
-/
import Canon.Geometry.Manifold.Stratified.Oriented.Operations

/-!
# The sign of a point stratum

A point stratum of an oriented stratified manifold has a sign, which isomorphisms preserve.

## Main definition and result

* `OrientedStratified.Stratification.pointSign`
* `OrientedStratified.Stratification.IsIsoAt.pointSign_eq`
-/

open Set Filter Topology SignedModel
open scoped Manifold

noncomputable section

universe u

/-- In dimension zero all charts at a point have one sign. -/
theorem MaximalAtlas.fst_eq_of_mem_charts {C : Set (Fin 0 → ℝ)} {X : Type*} [TopologicalSpace X]
    {a : MaximalAtlas (smoothGroupoid C) X} {c c' : OpenPartialHomeomorph X (SignedModel C)}
    (hc : c ∈ a.charts) (hc' : c' ∈ a.charts) {x : X} (hx : x ∈ c.source) (hx' : x ∈ c'.source) :
    (c x).1 = (c' x).1 := by
  obtain ⟨-, g, -, -, hg⟩ := (a.compatible c hc c' hc').1 (c x) ⟨c.map_source hx, by
    change c.symm (c x) ∈ c'.source
    rwa [c.left_inv hx]⟩
  have h1 : (c.symm ≫ₕ c') (c x) = c' x := congrArg c' (c.left_inv hx)
  rw [h1, ContinuousLinearMap.det, LinearMap.det_eq_one_of_subsingleton, mul_one, one_mul] at hg
  rcases Int.units_eq_one_or (c x).1 with h | h <;>
    rcases Int.units_eq_one_or (c' x).1 with h' | h' <;> rw [h, h'] at hg ⊢ <;>
    exact absurd hg (by norm_num [sign])

namespace OrientedStratified.Stratification

variable {C : ∀ j, Set (Fin j → ℝ)} {n : ℕ} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

open scoped Classical in
/-- The sign of the point stratum `x`, and `1` if `x` is no point stratum. -/
def pointSign (S : Stratification C n X) (x : X) : ℤˣ :=
  if ∃ h : x ∈ S.stratum 0, ∃ c ∈ (S.strataAtlas 0).charts,
    (⟨x, h⟩ : S.stratum 0) ∈ c.source ∧ (c ⟨x, h⟩).1 = -1 then -1 else 1

variable {S : Stratification C n X} {S' : Stratification C n Y} {f : X → Y} {x : X}

/-- The sign of a point stratum is that of any chart. -/
theorem pointSign_eq_of_mem {x : S.stratum 0} {c : OpenPartialHomeomorph (S.stratum 0) _}
    (hc : c ∈ (S.strataAtlas 0).charts) (hx : x ∈ c.source) : S.pointSign x = (c x).1 := by
  unfold pointSign
  split_ifs with h
  · obtain ⟨_, c', hc', hx', h⟩ := h
    exact h.symm.trans (MaximalAtlas.fst_eq_of_mem_charts hc' hc hx' hx)
  · exact ((Int.units_eq_one_or _).resolve_right fun h' => h ⟨x.2, c, hc, hx, h'⟩).symm

/-- Isomorphisms preserve the signs of point strata. -/
theorem IsIsoAt.pointSign_eq (h : S.IsIsoAt S' f x) : S'.pointSign (f x) = S.pointSign x := by
  by_cases hx : x ∈ S.stratum 0
  · obtain ⟨φ, hφ, e, he, e', he', hxe, hm, heq⟩ := h.2 0 hx
    have h1 : S'.pointSign (φ ⟨x, hx⟩) = _ := pointSign_eq_of_mem he' (hm hxe)
    rw [hφ.self_of_nhds] at h1
    exact (h1.trans (congrArg Prod.fst (heq hxe))).trans
      (pointSign_eq_of_mem (x := ⟨x, hx⟩) he hxe).symm
  · have hy : f x ∉ S'.stratum 0 := fun hy => hx ((mem_stratum_iff h.1.self_of_nhds 0).1 hy)
    exact (if_neg fun h => hy h.1).trans (if_neg fun h => hx h.1).symm

theorem pointSign_toHalf (S : Stratification fullSpace n X) (x : X) :
    S.toHalf.pointSign x = S.pointSign x := by
  by_cases hx : x ∈ S.stratum 0
  · obtain ⟨c, hc, hxc⟩ := (S.strataAtlas 0).exists_mem_source ⟨x, hx⟩
    exact (pointSign_eq_of_mem (S := S.toHalf) (x := ⟨x, hx⟩) (MaximalAtlas.trans_mem_push _ _
      (interiorChange_source 0) (toHalf_mem_smoothGroupoid 0) hc) ⟨hxc, trivial⟩).trans
        (pointSign_eq_of_mem (x := ⟨x, hx⟩) hc hxc).symm
  · exact (if_neg fun h => hx h.1).trans (if_neg fun h => hx h.1).symm

end OrientedStratified.Stratification

end
