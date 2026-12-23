/-
The 3-sphere with two parallel walls between any three regions.
-/
import Canon.Lemmas.StatementNotions.DefectTQFT.ThreeRegionSlab

/-!
# A slab between the regions of any defect data

Let `x`, `y` and `z` be labels of walls from a region `r` to `q`, from `q` to `r'` and from `r` to
`r'`.  In the 3-sphere cut by two parallel spheres the walls `x` and `y` enclose the region `q`, and
the wall `z` can take their place.

## Main definitions

* `DefectTQFT.RTDefect.slabBetween double hx hy hz`: the sphere with the walls `x` and `y` or with
  the wall `z` alone.
* `DefectTQFT.RTDefect.slabBetweenCobordism double hx hy hz n`: the same on the round sphere, of
  weight `n`.
-/

noncomputable section

open Finset

universe u

namespace DefectTQFT.RTDefect

open StratifiedComplex

variable {D : DefectData.{u} 3} {x y z : D.Label 2} {r q r' : D.Label 3}

/-- The labels of the three walls and the three regions. -/
def slabLabel (x y z : D.Label 2) (r q r' : D.Label 3) : ∀ i, ThreeLabel i → D.Label i
  | 3, a => ![r, q, r'] a.1
  | 2, a => ![x, y, z] a.1
  | 1, a => absurd a.2 (by decide)
  | 0, a => absurd a.2 (by decide)

/-- The two points around a wall get the labels of its sides. -/
theorem mapLabel_threePair (a : Fin 3) :
    (threePair a).mapLabel (slabLabel x y z r q r') =
      twoPointSphere (![r, q, r'] (threeSides a).1) (![r, q, r'] (threeSides a).2) := by
  simp only [StratifiedComplex.mapLabel, twoPointSphere, StratifiedComplex.mk.injEq, and_true]
  funext s
  split_ifs <;> rfl

section

variable (hx : D.adjacency 2 x 1 = Class.mk (twoPointSphere r q))
  (hy : D.adjacency 2 y 1 = Class.mk (twoPointSphere q r'))
  (hz : D.adjacency 2 z 1 = Class.mk (twoPointSphere r r'))

include hx hy hz

/-- The sides of the three walls. -/
theorem adjacency_slabLabel : ∀ a : Fin 3, D.adjacency 2 (![x, y, z] a) 1 =
    Class.mk (twoPointSphere (![r, q, r'] (threeSides a).1) (![r, q, r'] (threeSides a).2))
  | 0 => hx
  | 1 => hy
  | 2 => hz

/-- The 3-sphere with the walls `x` and `y` around the region `q`, or with the wall `z` alone. -/
def slabBetween (double : Bool) : DefectBordism (emptyDefectObj D) (emptyDefectObj D) where
  complex := (threeSlab double).mapLabel (slabLabel x y z r q r')
  inMap := id
  outMap := id
  injOn_in := Function.injective_id.injOn
  injOn_out := Function.injective_id.injOn
  label_in s hs := by simp [emptyDefectObj, mem_faces, StratifiedComplex.empty] at hs
  label_out s hs := by simp [emptyDefectObj, mem_faces, StratifiedComplex.empty] at hs
  disjoint_ends := by simp [emptyDefectObj, vertices, mem_faces, StratifiedComplex.empty]
  isModelled v hv _ _ := by
    rw [show ((threeSlab double).mapLabel (slabLabel x y z r q r')).vertices =
      (threeSlab double).vertices by simp [vertices, faces_mapLabel]] at hv
    have hv8 : v < 8 := mem_range.1 (liesIn_threeSlab double {v} hv (mem_singleton_self v))
    by_cases hw : IsSlabWall double {v}
    · have hl : (threeSlab double).label {v} = some (threeWall (wallAt double v)) :=
        threeShade_wallVertex double v hv8 hw
      refine ⟨⟨2, ![x, y, z] (wallAt double v)⟩, 1, ?_, Nat.zero_le _,
        Or.inr ⟨2, ![x, y, z] (wallAt double v), 1, _, rfl,
          (adjacency_slabLabel hx hy hz (wallAt double v)).symm, fun h' => absurd h' (by decide),
          fun _ => rfl, fun h' => absurd h' (by decide), ?_⟩⟩
      · simp only [StratifiedComplex.mapLabel, hl, Option.map_some]
        rfl
      · have h' := (equivalent_link_threeSlab double v hv8 hw).mapLabel (slabLabel x y z r q r')
        rw [joinSphere_mapLabel, ← link_mapLabel] at h'
        exact (congrArg (fun S : StratifiedComplex D.Label 3 => Equivalent _
          (joinSphere 1 (⟨2, ![x, y, z] (wallAt double v)⟩ : Σ i, D.Label i) 1 S))
          (mapLabel_threePair (wallAt double v))).mp h'
    · obtain ⟨a, ha, rfl, rfl⟩ : ∃ a < 4, v = 2 * a + 1 ∧ double = false := by
        cases double <;> interval_cases v <;>
          first
            | exact absurd (by decide +kernel) hw
            | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩
            | exact ⟨3, by decide⟩
      have h' := (equivalent_link_threeUpper a ha).mapLabel (slabLabel x y z r q r')
      rw [joinSphere_mapLabel, ← link_mapLabel] at h'
      have hl : (threeSlab false).label {2 * a + 1} = some (threeRegion 2) :=
        threeShade_regionVertex false _ hv8 hw
      refine ⟨⟨3, r'⟩, 1, ?_, Nat.zero_le _,
        Or.inl ⟨rfl, fun h'' => absurd (show (3 : ℕ) = 0 from h'') (by norm_num), ?_⟩⟩
      · simp only [StratifiedComplex.mapLabel, hl, Option.map_some]
        rfl
      · exact h'
  cone_in v hv := by simp [emptyDefectObj, vertices, mem_faces, StratifiedComplex.empty] at hv
  cone_out v hv := by simp [emptyDefectObj, vertices, mem_faces, StratifiedComplex.empty] at hv

/-- The round sphere with the walls `x` and `y` or with the wall `z` alone, of weight `n`. -/
def slabBetweenCobordism (double : Bool) (n : ℤ) :
    DefectCobordism (emptyDefectSurface D) (emptyDefectSurface D) where
  toExtendedBordismB := ⟨BordismB.sphere 2, n⟩
  shape := slabBetween hx hy hz double
  triangulation := slabTriangulationB
  vertex := Fin.val
  isRealisation := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := isRealisation_threeSlab double
    exact ⟨h1, h2, fun s => (h3 s).trans (by rw [slabBetween, faces_mapLabel]),
      fun t ht => h4 t (by rwa [slabBetween, faces_mapLabel] at ht), h5⟩
  in_compat y := (BordismB.ExtendedSurface.isEmpty_surface_empty.false
    ((emptyDefectSurface D).triangulation.toHomeomorph y)).elim
  out_compat y := (BordismB.ExtendedSurface.isEmpty_surface_empty.false
    ((emptyDefectSurface D).triangulation.toHomeomorph y)).elim

end

section Labels

variable (hx : D.adjacency 2 x 1 = Class.mk (twoPointSphere r q))
  (hy : D.adjacency 2 y 1 = Class.mk (twoPointSphere q r'))
  (hz : D.adjacency 2 z 1 = Class.mk (twoPointSphere r r')) {s : Finset ℕ}

/-- The labels are those of the example, renamed. -/
theorem label_slabBetween {double : Bool} {t : Σ i, ThreeLabel i}
    (h : threeShade double s = some t) :
    (slabBetween hx hy hz double).complex.label s = some ⟨t.1, slabLabel x y z r q r' t.1 t.2⟩ := by
  change (threeShade double s).map _ = _
  rw [h]
  rfl

/-- The simplices are those of the example. -/
theorem isSome_of_mem_slabBetween {double : Bool}
    (h : s ∈ (slabBetween hx hy hz double).complex.faces) : (threeShade double s).isSome := by
  rw [slabBetween, faces_mapLabel] at h
  exact h

/-- Only the two spheres lie in walls. -/
theorem mem_walls_of_label_slabBetween {w : D.Label 2}
    (h : (slabBetween hx hy hz true).complex.label s = some ⟨2, w⟩) :
    s ∈ wallSimplices ∪ upperWall := by
  obtain ⟨t, ht, e⟩ := Option.map_eq_some_iff.1 (show (threeShade true s).map _ = _ from h)
  have h2 : t.1 = 2 := congrArg Sigma.fst e
  have hs : s ∈ (range 8).powerset := mem_powerset.2
    (subset_of_slabShade ((isSome_threeShade true s).symm.trans (by rw [ht]; rfl)))
  have key : ∀ s ∈ (range 8).powerset, ((threeShade true s).all fun t => t.1 != 2) = true ∨
      s ∈ wallSimplices ∪ upperWall := by
    decide +kernel
  refine (key s hs).resolve_left fun hn => ?_
  rw [ht] at hn
  simp [h2] at hn

/-- The sphere with the wall `z` arises from that with the walls `x` and `y`. -/
theorem label_slabBetween_merged :
    (slabBetween hx hy hz false).complex.label s =
      if s ∈ wallSimplices then some ⟨2, z⟩ else if s ∈ slabInside ∪ upperWall then some ⟨3, r'⟩
        else (slabBetween hx hy hz true).complex.label s := by
  by_cases hs : s ∈ (range 8).powerset
  · have h := threeShade_merged s hs
    change (threeShade false s).map _ = _
    rw [h]
    split_ifs <;> rfl
  · have hn : ∀ d, threeShade d s = none := fun d => if_neg fun h => hs (mem_powerset.2 h.2.1)
    rw [if_neg fun h => hs (subset_range_eight (by simp [h])),
      if_neg fun h => hs (subset_range_eight (by simp only [mem_union] at h ⊢; tauto))]
    change (threeShade false s).map _ = (threeShade true s).map _
    rw [hn, hn]

end Labels

/-- The example between three regions is the case of its own data. -/
theorem threeSlabBordism_eq (double : Bool) : threeSlabBordism double =
    slabBetween (D := threeSidesData) (x := threeSidesData.wall 0) (y := threeSidesData.wall 1)
      (z := threeSidesData.wall 2) (r := threeSidesData.region 0) (q := threeSidesData.region 1)
      (r' := threeSidesData.region 2) rfl rfl rfl double := by
  have key : ∀ t : Σ i, ThreeLabel i, t = (⟨t.1, slabLabel (D := threeSidesData)
      (threeSidesData.wall 0) (threeSidesData.wall 1) (threeSidesData.wall 2)
      (threeSidesData.region 0) (threeSidesData.region 1) (threeSidesData.region 2) t.1 t.2⟩ :
        Σ i, ThreeLabel i) := by
    decide +kernel
  simp only [threeSlabBordism, slabBetween]
  congr 1
  refine StratifiedComplex.ext (funext fun s => ?_) rfl
  change threeShade double s = Option.map _ (threeShade double s)
  rcases threeShade double s with _ | t
  exacts [rfl, congrArg some (key t)]

/-- Parallel walls with one label in one region are the case of equal labels. -/
theorem slabShadedBordism_eq (double : Bool)
    (hx : D.adjacency 2 x 1 = Class.mk (twoPointSphere r r)) :
    slabShadedBordism double hx = slabBetween hx hx hx double := by
  simp only [slabShadedBordism, slabBetween]
  congr 1
  refine StratifiedComplex.ext (funext fun s => ?_)
    (funext fun s => (orient_threeSlab double s).symm)
  change Option.map _ (slabShade double s) = Option.map _ (threeShade double s)
  unfold slabShade threeShade
  split_ifs <;> rfl

end DefectTQFT.RTDefect

end
