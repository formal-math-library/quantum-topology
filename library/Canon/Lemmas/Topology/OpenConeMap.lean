/-
The open cone of a map.
-/
import Canon.Lemmas.Topology.OpenConeScale

/-!
# The open cone of a map

A map `j : X → Y` gives the map of open cones that keeps the radius.  The cone of a closed embedding
is a closed embedding.

## Main results

* `Topology.OpenCone.map j`: the map of cones.
* `Topology.OpenCone.isClosedEmbedding_map`: the cone of a closed embedding.
-/

open scoped NNReal
open Set

universe u

namespace Topology.OpenCone

variable {X Y : Type u} (j : X → Y)

/-- The map of open cones of a map of spaces: it keeps the radius. -/
def map : OpenCone X → OpenCone Y :=
  Quotient.map (Sum.map id fun p : ℝ≥0 × X => (p.1, j p.2)) fun a b h => by
    rcases h with rfl | ⟨ha, hb⟩
    · exact Or.inl rfl
    · refine Or.inr ?_
      rcases a with _ | ⟨t, x⟩ <;> rcases b with _ | ⟨s, y⟩ <;> simp_all

@[simp]
theorem map_apex : map j apex = apex :=
  rfl

@[simp]
theorem map_mk (t : ℝ≥0) (x : X) : map j (mk t x) = mk t (j x) :=
  rfl

@[simp]
theorem radius_map (c : OpenCone X) : radius (map j c) = radius c := by
  rcases eq_apex_or_eq_mk c with rfl | ⟨t, x, -, rfl⟩ <;> rfl

@[simp]
theorem map_eq_apex_iff {c : OpenCone X} : map j c = apex ↔ c = apex := by
  rw [← radius_eq_zero_iff, radius_map, radius_eq_zero_iff]

theorem map_scale (r : ℝ≥0) (c : OpenCone X) : map j (scale r c) = scale r (map j c) := by
  rcases eq_apex_or_eq_mk c with rfl | ⟨t, x, -, rfl⟩ <;> rfl

variable {j}

theorem map_injective (hj : Function.Injective j) : Function.Injective (map j) := by
  intro c d h
  have hr : radius c = radius d := by rw [← radius_map j c, h, radius_map]
  rcases eq_apex_or_eq_mk c with rfl | ⟨t, x, ht, rfl⟩
  · exact (radius_eq_zero_iff.1 (hr.symm.trans radius_apex)).symm
  rcases eq_apex_or_eq_mk d with rfl | ⟨s, y, hs, rfl⟩
  · exact absurd (hr.trans radius_apex) ht.ne'
  obtain rfl : t = s := hr
  rcases mk_eq_mk_iff.1 h with ⟨-, h⟩ | ⟨h, -⟩
  · exact congrArg (mk t) (hj h)
  · exact absurd h ht.ne'

/-- The image of the cone of `j` is the cone on the image of `j`. -/
theorem range_map : range (map j) = insert apex (image2 mk univ (range j)) := by
  ext c
  constructor
  · rintro ⟨d, rfl⟩
    rcases eq_apex_or_eq_mk d with rfl | ⟨t, x, -, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨t, mem_univ t, j x, ⟨x, rfl⟩, rfl⟩
  · rintro (rfl | ⟨t, -, _, ⟨x, rfl⟩, rfl⟩)
    · exact ⟨apex, rfl⟩
    · exact ⟨mk t x, rfl⟩

variable [TopologicalSpace X] [TopologicalSpace Y]

theorem continuous_map (hj : Continuous j) : Continuous (map j) :=
  continuous_iff.2 (continuous_mk.comp (continuous_id.prodMap hj))

/-- The cone of a closed embedding is a closed embedding. -/
theorem isClosedEmbedding_map (hj : IsClosedEmbedding j) : IsClosedEmbedding (map j) := by
  refine .of_continuous_injective_isClosedMap (continuous_map hj.continuous)
    (map_injective hj.injective) fun s hs => isClosed_iff.2 ?_
  have h : {p : ℝ≥0 × Y | mk p.1 p.2 ∈ map j '' s} =
      Prod.map id j '' {p : ℝ≥0 × X | mk p.1 p.2 ∈ s} ∪ {p | p.1 = 0 ∧ apex ∈ s} := by
    ext ⟨t, y⟩
    constructor
    · rintro ⟨c, hc, h⟩
      rcases eq_apex_or_eq_mk c with rfl | ⟨r, x, hr, rfl⟩
      · exact Or.inr ⟨mk_eq_apex_iff.1 h.symm, hc⟩
      · rcases mk_eq_mk_iff.1 h with ⟨rfl, rfl⟩ | ⟨h, -⟩
        · exact Or.inl ⟨(r, x), hc, rfl⟩
        · exact absurd h hr.ne'
    · rintro (⟨⟨r, x⟩, hx, h⟩ | ⟨rfl, ha⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨_, hx, rfl⟩
      · exact ⟨apex, ha, (mk_zero y).symm⟩
  rw [h]
  refine ((IsClosedEmbedding.id.prodMap hj).isClosedMap _ (isClosed_iff.1 hs)).union ?_
  exact (isClosed_eq continuous_fst continuous_const).inter isClosed_const

end Topology.OpenCone
