/-
The 3-sphere with two parallel walls between three different regions.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.SlabWallSimplices
import Canon.Lemmas.DefectTQFT.Bord.TransverseSpheres
import Canon.Lemmas.DefectTQFT.Bord.Invariants
import Canon.Lemmas.DefectTQFT.Bord.IsoComp

/-!
# A slab between different regions

Three regions `0`, `1`, `2` and three walls: the wall `0` from the region `0` to `1`, the wall `1`
from `1` to `2` and the wall `2` from `0` to `2`.  In the 3-sphere cut by two parallel spheres the
walls `0` and `1` enclose the region `1`, and the wall `2` can take their place.

## Main definitions

* `DefectTQFT.RTDefect.threeSidesData`: the data.
* `DefectTQFT.RTDefect.threeSlabBordism double`: the sphere with both walls or with the wall `2`.
* `DefectTQFT.RTDefect.threeSlabCobordism double n`: the same on the round sphere, of weight `n`.
-/

noncomputable section

open Finset

namespace DefectTQFT.RTDefect

open StratifiedComplex

section SecondSide

universe u

variable {D : DefectData.{u} 3} {M N : DefectObj D} {x : D.Label 2} {a b : D.Label 3}

/-- Next to a vertex of a wall off the ends the second region of the wall occurs. -/
theorem exists_label_secondSide (P : DefectBordism M N)
    (hx : D.adjacency 2 x 1 = Class.mk (twoPointSphere a b)) {v : ℕ}
    (hv : P.complex.label {v} = some ⟨2, x⟩) (hin : v ∉ P.inMap '' M.complex.vertices)
    (hout : v ∉ P.outMap '' N.complex.vertices) :
    ∃ t, v ∈ t ∧ P.complex.label t = some ⟨3, b⟩ := by
  have hvv : v ∈ P.complex.vertices := by
    show ({v} : Finset ℕ) ∈ P.complex.faces
    rw [mem_faces, hv]
    rfl
  obtain ⟨z, o, hz, -, h⟩ := P.isModelled v hvv hin hout
  obtain rfl : z = ⟨2, x⟩ := Option.some.inj (hz.symm.trans hv)
  rcases h with ⟨h, -, -⟩ | ⟨i, y, ε, S, hy, hS, -, hε, -, he⟩
  · exact absurd h (show (2 : Fin 4) ≠ Fin.last 3 by decide)
  · obtain rfl : i = 2 := Fin.castSucc_injective _ (congrArg Sigma.fst hy).symm
    obtain rfl := eq_of_heq (Sigma.mk.inj_iff.1 hy).2
    rw [hε (by decide), hx] at hS
    have hSe : Equivalent (twoPointSphere a b) S :=
      equivalence_equivalent.eqvGen_iff.1 (Quot.eqvGen_exact hS.symm)
    obtain ⟨e⟩ := hSe
    obtain ⟨s, hs⟩ := e.exists_label_eq (s := {1}) (x := ⟨3, b⟩) rfl
    obtain ⟨u, hu⟩ : ∃ u, (joinSphere 1 (⟨2, x⟩ : Σ i, D.Label i) o S).label u = some ⟨3, b⟩ := by
      refine ⟨s.image (2 * · + 1), ?_⟩
      have hne : s.Nonempty := nonempty_of_mem_faces (mem_faces.2 (by rw [hs]; rfl))
      have hodd : oddPart (s.image (2 * · + 1)) = s := by
        ext w
        simp only [oddPart, mem_image, mem_filter]
        constructor
        · rintro ⟨_, ⟨⟨j, hj, rfl⟩, -⟩, rfl⟩
          rwa [show (2 * j + 1) / 2 = j by omega]
        · exact fun hw => ⟨2 * w + 1, ⟨⟨w, hw, rfl⟩, by omega⟩, by omega⟩
      have heven : evenPart (s.image (2 * · + 1)) = ∅ := by
        ext w
        simp [evenPart]
      show joinLabel _ _ _ _ = _
      rw [joinLabel, if_neg, if_neg, hodd, hs]
      · rw [hodd]; exact hne.ne_empty
      · simp [heven, hne.ne_empty, Finset.ssubset_iff_subset_ne]
        decide
    obtain ⟨e'⟩ := he
    obtain ⟨t, ht⟩ := e'.symm.exists_label_eq hu
    refine ⟨insert v t, mem_insert_self _ _, ?_⟩
    have ht' : (if v ∈ t ∨ t = ∅ then none else P.complex.label (insert v t)) = some _ := ht
    split_ifs at ht'
    exact ht'

/-- So a wall cannot stand where next to it there are only walls and regions with other labels than
its second one. -/
theorem false_of_noSecondSide (P : DefectBordism M N)
    (hx : D.adjacency 2 x 1 = Class.mk (twoPointSphere a b)) {v : ℕ}
    (hv : P.complex.label {v} = some ⟨2, x⟩) (hin : v ∉ P.inMap '' M.complex.vertices)
    (hout : v ∉ P.outMap '' N.complex.vertices)
    (h : ∀ t, v ∈ t → P.complex.label t ≠ some ⟨3, b⟩) : False :=
  let ⟨t, ht, hl⟩ := exists_label_secondSide P hx hv hin hout
  h t ht hl

end SecondSide

/-- The labels: three walls and three regions. -/
abbrev ThreeLabel : Fin 4 → Type :=
  fun i => {_a : Fin 3 // 2 ≤ i}

/-- The wall `a`. -/
abbrev threeWall (a : Fin 3) : Σ i, ThreeLabel i :=
  ⟨2, ⟨a, le_refl _⟩⟩

/-- The region `a`. -/
abbrev threeRegion (a : Fin 3) : Σ i, ThreeLabel i :=
  ⟨3, ⟨a, by decide⟩⟩

/-- The region on the negative and that on the positive side of each wall. -/
def threeSides : Fin 3 → Fin 3 × Fin 3 :=
  ![(0, 1), (1, 2), (0, 2)]

/-- The two points around a wall. -/
abbrev threePair (a : Fin 3) : StratifiedComplex ThreeLabel 3 :=
  twoPointSphere (threeRegion (threeSides a).1).2 (threeRegion (threeSides a).2).2

/-- The sphere around each wall for each sign. -/
def threeAdjacency (i : Fin 3) (x : ThreeLabel i.castSucc) (ε : ℤˣ) :
    Class ThreeLabel (i + 1) :=
  match i, x with
  | 2, x => if ε = 1 then Class.mk (threePair x.1) else Class.mk (threePair x.1).reverse
  | 1, x => absurd x.2 (by decide)
  | 0, x => absurd x.2 (by decide)

/-- The defect data with three walls between three regions. -/
def threeSidesData : DefectData.{0} 3 where
  Label := ThreeLabel
  adjacency := threeAdjacency
  adjacency_neg i x :=
    match i, x with
    | 2, _ => rfl
    | 1, x => absurd x.2 (by decide)
    | 0, x => absurd x.2 (by decide)
  exists_isDefectSphere i x ε :=
    match i, x with
    | 2, x => by
      rcases Int.units_eq_one_or ε with rfl | rfl
      · exact ⟨threePair x.1, rfl, isDefectSphere_twoPointSphere (L := ThreeLabel) _ _ _⟩
      · exact ⟨(threePair x.1).reverse, rfl,
          (isDefectSphere_twoPointSphere (L := ThreeLabel) _ _ _).reverse⟩
    | 1, x => absurd x.2 (by decide)
    | 0, x => absurd x.2 (by decide)

/-- The wall of the data. -/
abbrev threeSidesData.wall (a : Fin 3) : threeSidesData.Label 2 :=
  ⟨a, le_refl _⟩

/-- The region of the data. -/
abbrev threeSidesData.region (a : Fin 3) : threeSidesData.Label 3 :=
  ⟨a, by decide⟩

/-- The label of a simplex: below the lower sphere the region `0`, above the upper one `2`; with
both walls the region `1` between them, else `2`. -/
def threeShade (double : Bool) (s : Finset ℕ) : Option (Σ i, ThreeLabel i) :=
  if IsSlabSimplex s then
    if IsSlabWall double s then
      some (threeWall (if double then if evenPart s = ∅ then 1 else 0 else 2))
    else some (threeRegion (if evenPart s = range 4 then 0
      else if double ∧ evenPart s ≠ ∅ then 1 else 2))
  else none

/-- The simplices and the dimensions of their strata are those of the slab in one region. -/
theorem threeShade_fst (double : Bool) (s : Finset ℕ) :
    (threeShade double s).map (·.1) = (slabShade double s).map (·.1) := by
  unfold threeShade slabShade
  split_ifs <;> rfl

/-- The simplices are those of the slab. -/
theorem isSome_threeShade (double : Bool) (s : Finset ℕ) :
    (threeShade double s).isSome = (slabShade double s).isSome := by
  simpa using congrArg Option.isSome (threeShade_fst double s)

/-- The labelled sphere. -/
def threeSlab (double : Bool) : StratifiedComplex ThreeLabel 0 where
  label := threeShade double
  label_empty := by simp [threeShade, IsSlabSimplex]
  finite_faces := (range 8).powerset.finite_toSet.subset fun s hs =>
    mem_powerset.2 (subset_of_slabShade ((isSome_threeShade double s).symm.trans hs))
  isSome_of_subset s t hs hts ht :=
    (isSome_threeShade double t).trans ((shadedSlab double).isSome_of_subset (s := s) (t := t)
      ((isSome_threeShade double s).symm.trans hs) hts ht)
  card_le s x hx := by
    have h := threeShade_fst double s
    rw [hx] at h
    obtain ⟨y, hy, hyx⟩ := Option.map_eq_some_iff.1 h.symm
    have hc := (shadedSlab double).card_le hy
    rw [hyx] at hc
    exact hc
  orient := topOrient (threeShade double) 0 slabSign
  orient_eq_one := topOrient_eq_one _ _ _

/-- Its signs. -/
theorem hasSigns_threeSlab (double : Bool) : HasSigns (threeSlab double) slabSign :=
  fun _ ⟨x, hx, hc⟩ => if_pos ⟨x, hx, hc⟩

/-- Its vertices. -/
theorem liesIn_threeSlab (double : Bool) : LiesIn (threeSlab double) (range 8) :=
  fun s hs => subset_of_slabShade ((isSome_threeShade double s).symm.trans hs)

/-- The join at a point of the wall `a`. -/
abbrev threeModel (a : Fin 3) : StratifiedComplex ThreeLabel 1 :=
  joinSphere 1 (threeWall a) 1 (threePair a)

/-- Its signs. -/
theorem hasSigns_threeModel (a : Fin 3) : HasSigns (threeModel a) fun u =>
    1 * (-1) ^ ((range 3 \ evenPart u).sum id) *
      (if oddPart u = ∅ then 1 else -(if oddPart u = {0} then (-1 : ℤˣ) else 1)) *
      shuffleSign ((oddPart u).image (2 * · + 1)) ((evenPart u).image (2 * ·)) :=
  HasSigns.joinSphere (c := 1) (x := threeWall a) (gS := fun s => if s = {0} then -1 else 1)
    (fun _ => rfl) 1

/-- Its vertices. -/
theorem liesIn_threeModel (a : Fin 3) : LiesIn (threeModel a) {0, 2, 4, 1, 3} := fun u hu => by
  refine (LiesIn.joinSphere (c := 1) (x := threeWall a) (S := threePair a) (V := {0, 1})
    (fun s hs => ?_) 1 u hu).trans
    (show (range (2 + 1 - 1 + 1)).image (2 * ·) ∪ ({0, 1} : Finset ℕ).image (2 * · + 1) ⊆
      {0, 2, 4, 1, 3} by decide)
  have h : ((threePair a).label s).isSome := hs
  simp only [threePair, twoPointSphere] at h
  split_ifs at h with h0 h1
  · simp [h0]
  · simp [h1]
  · simp at h

/-- The wall at a vertex: with both walls `0` below and `1` above, else `2`. -/
def wallAt (double : Bool) (v : ℕ) : Fin 3 :=
  if double then if Even v then 0 else 1 else 2

/-- The link at a vertex of a wall is the join of a circle with the two sides of that wall. -/
theorem equivalent_link_threeSlab : ∀ double : Bool, ∀ v < 8, IsSlabWall double {v} →
    Equivalent ((threeSlab double).link v) (threeModel (wallAt double v)) := by
  intro double v hv hw
  refine equivalent_of_cuts ((hasSigns_threeSlab double).link v) (hasSigns_threeModel _)
    ((liesIn_threeSlab double).link v) (liesIn_threeModel _) (l := slabCuts v)
    (l' := modelCuts v) ?_ ?_ (slabNames v) ?_ ?_ ?_
  all_goals revert hw; revert hv; revert v; revert double; decide +kernel

/-- The join at a point of the region `2`. -/
abbrev threeRegionModel : StratifiedComplex ThreeLabel 1 :=
  joinSphere 1 (threeRegion 2) 1 (StratifiedComplex.empty ThreeLabel 4)

/-- With one wall the link at an upper vertex is a subdivided tetrahedron in the region `2`. -/
theorem equivalent_link_threeUpper : ∀ a < 4,
    Equivalent ((threeSlab false).link (2 * a + 1)) threeRegionModel := by
  intro a ha
  refine equivalent_of_cuts ((hasSigns_threeSlab false).link (2 * a + 1))
    (HasSigns.joinSphere (c := 1) (x := threeRegion 2) (gS := fun _ => 1) (fun _ => rfl) 1)
    ((liesIn_threeSlab false).link (2 * a + 1))
    (V := (range 8).erase (2 * a + 1)) (W := {0, 2, 4, 6})
    (fun u hu => (LiesIn.joinSphere (c := 1) (x := threeRegion 2)
      (S := StratifiedComplex.empty ThreeLabel 4)
      (V := ∅) (fun s hs => by simp [mem_faces, StratifiedComplex.empty] at hs) 1 u hu).trans
        (by decide))
    (l := []) (l' := regionCuts (2 * a + 1)) ?_ ?_ (regionNames (2 * a + 1)) ?_ ?_ ?_
  all_goals interval_cases a <;> decide +kernel

/-- The label of a vertex of a wall. -/
theorem threeShade_wallVertex (double : Bool) : ∀ v < 8,
    IsSlabWall double {v} → threeShade double {v} = some (threeWall (wallAt double v)) := by
  cases double <;> decide +kernel

/-- The label of a vertex off the walls. -/
theorem threeShade_regionVertex (double : Bool) : ∀ v < 8,
    ¬ IsSlabWall double {v} → threeShade double {v} = some (threeRegion 2) := by
  cases double <;> decide +kernel

/-- The sphere with the walls `0` and `1` around the region `1`, or with the wall `2` alone. -/
def threeSlabBordism (double : Bool) :
    DefectBordism (emptyDefectObj threeSidesData) (emptyDefectObj threeSidesData) where
  complex := threeSlab double
  inMap := id
  outMap := id
  injOn_in := Function.injective_id.injOn
  injOn_out := Function.injective_id.injOn
  label_in s hs := by simp [emptyDefectObj, mem_faces, StratifiedComplex.empty] at hs
  label_out s hs := by simp [emptyDefectObj, mem_faces, StratifiedComplex.empty] at hs
  disjoint_ends := by simp [emptyDefectObj, vertices, mem_faces, StratifiedComplex.empty]
  isModelled v hv _ _ := by
    have hv8 : v < 8 := mem_range.1 (liesIn_threeSlab double {v} hv (mem_singleton_self v))
    have hs : IsSlabSimplex {v} := by interval_cases v <;> decide +kernel
    by_cases hw : IsSlabWall double {v}
    · have hl : (threeSlab double).label {v} = some (threeWall (wallAt double v)) :=
        threeShade_wallVertex double v hv8 hw
      exact ⟨⟨2, threeSidesData.wall (wallAt double v)⟩, 1, hl, Nat.zero_le _,
        Or.inr ⟨2, threeSidesData.wall (wallAt double v), 1, threePair (wallAt double v), rfl, rfl,
          fun h' => absurd h' (by decide), fun _ => rfl, fun h' => absurd h' (by decide),
          equivalent_link_threeSlab double v hv8 hw⟩⟩
    · obtain ⟨a, ha, rfl, rfl⟩ : ∃ a < 4, v = 2 * a + 1 ∧ double = false := by
        cases double <;> interval_cases v <;>
          first
            | exact absurd (by decide +kernel) hw
            | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩
            | exact ⟨3, by decide⟩
      exact ⟨threeRegion 2, 1, threeShade_regionVertex false _ (by omega) hw, Nat.zero_le _,
        Or.inl ⟨rfl, fun h'' => absurd (show (3 : ℕ) = 0 from h'') (by norm_num),
          equivalent_link_threeUpper a ha⟩⟩
  cone_in v hv := by simp [emptyDefectObj, vertices, mem_faces, StratifiedComplex.empty] at hv
  cone_out v hv := by simp [emptyDefectObj, vertices, mem_faces, StratifiedComplex.empty] at hv

/-- The walls and the slab. -/
theorem threeShade_mem : ∀ s ∈ (range 8).powerset,
    (s ∈ wallSimplices ↔ threeShade true s = some (threeWall 0)) ∧
    (s ∈ upperWall ↔ threeShade true s = some (threeWall 1)) := by
  decide +kernel

/-- The region between the walls. -/
theorem threeShade_slabInside : ∀ s ∈ (range 8).powerset,
    s ∈ slabInside → threeShade true s = some (threeRegion 1) := by
  decide +kernel

/-- Off the walls and the slab the lower wall bounds the region `0`. -/
theorem threeShade_below : ∀ s ∈ (range 8).powerset, (threeShade true s).isSome = true →
    s ∉ slabInside ∪ (wallSimplices ∪ upperWall) → (∃ t ∈ wallSimplices, t ⊆ s) →
      threeShade true s = some (threeRegion 0) := by
  decide +kernel

/-- Off the walls and the slab the upper wall bounds the region `2`. -/
theorem threeShade_above : ∀ s ∈ (range 8).powerset, (threeShade true s).isSome = true →
    s ∉ slabInside ∪ (wallSimplices ∪ upperWall) → (∃ t ∈ upperWall, t ⊆ s) →
      threeShade true s = some (threeRegion 2) := by
  decide +kernel

/-- The sphere with the wall `2` arises from that with two walls. -/
theorem threeShade_merged : ∀ s ∈ (range 8).powerset,
    threeShade false s = (if s ∈ wallSimplices then some (threeWall 2)
      else if s ∈ slabInside ∪ upperWall then some (threeRegion 2) else threeShade true s) := by
  decide +kernel

/-- The signs are those of the slab in one region. -/
theorem orient_threeSlab (double : Bool) (s : Finset ℕ) :
    (threeSlab double).orient s = (shadedSlab double).orient s := by
  change topOrient (threeShade double) 0 slabSign s = topOrient (slabShade double) 0 slabSign s
  have h := threeShade_fst double s
  refine if_congr ⟨?_, ?_⟩ rfl rfl <;> rintro ⟨y, hy, hc⟩ <;> rw [hy] at h
  · obtain ⟨z, hz, hzy⟩ := Option.map_eq_some_iff.1 h.symm
    exact ⟨z, hz, by rw [hc, hzy]⟩
  · obtain ⟨z, hz, hzy⟩ := Option.map_eq_some_iff.1 h
    exact ⟨z, hz, by rw [hc, hzy]⟩

/-- The round sphere realises the labelled one. -/
theorem isRealisation_threeSlab (double : Bool) :
    IsRealisation (threeSlab double) slabTriangulationB Fin.val
      (BordismB.sphere 2).orientation 3 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := isRealisation_shadedSlab (D := threeSidesData) double
    (shadeMap (threeSidesData.wall 0) (threeSidesData.region 0) (threeSidesData.region 0))
  have hf : ∀ s, s ∈ (threeSlab double).faces ↔ s ∈ (shadedSlab double).faces := fun s => by
    rw [mem_faces, mem_faces]
    exact iff_of_eq (congrArg (· = true) (isSome_threeShade double s))
  refine ⟨h1, h2, fun s => (h3 s).trans (by rw [faces_mapLabel, hf]),
    fun t ht => h4 t (by rw [faces_mapLabel]; exact (hf t).1 ht), fun a ha hs => ?_⟩
  rw [orient_threeSlab]
  exact h5 a ha hs

/-- The round sphere with the walls `0` and `1` or with the wall `2` alone, of weight `n`. -/
def threeSlabCobordism (double : Bool) (n : ℤ) :
    DefectCobordism (emptyDefectSurface threeSidesData) (emptyDefectSurface threeSidesData) where
  toExtendedBordismB := ⟨BordismB.sphere 2, n⟩
  shape := threeSlabBordism double
  triangulation := slabTriangulationB
  vertex := Fin.val
  isRealisation := isRealisation_threeSlab double
  in_compat y := (BordismB.ExtendedSurface.isEmpty_surface_empty.false
    ((emptyDefectSurface threeSidesData).triangulation.toHomeomorph y)).elim
  out_compat y := (BordismB.ExtendedSurface.isEmpty_surface_empty.false
    ((emptyDefectSurface threeSidesData).triangulation.toHomeomorph y)).elim

end DefectTQFT.RTDefect

end
