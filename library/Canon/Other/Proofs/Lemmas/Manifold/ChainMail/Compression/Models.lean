import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Compression.HalfPiece
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Compression.PieceSets

/-!
# The regions of the three pieces in the sphere

Each piece is a region mapped into the sphere, meeting the tubes in half tubes, with the handles of
rings beyond the bands. The first region is the sublevel set of height `1/2`, placed; the second the
layer between the heights `2/5` and `1/2`, upside down; the third the complement of the placed
sublevel set of height `2/5`, pushed to that of height `3/5`.

## Main definitions

* `Canon.ChainMail.RingCoordinates`: the handles as solid cylinders with coned tube coordinates;
* `Canon.ChainMail.thirdMap`: the push of the third region;
* `Canon.ChainMail.firstModel`, `secondModel`, `thirdModel`

## Main results

* `Canon.ChainMail.carrier_firstModel`, `carrier_secondModel`, `carrier_thirdModel`
-/

open Set Metric
open scoped Manifold

noncomputable section

namespace Canon.ChainMail

open Link Link.IsOpenTubeFamily

variable {V : Type} [DecidableEq V] [Fintype V] {T : OrientedSingularManifold V}
  {L : SpatialFramedLink}

/-- A handle of an edge and a side of a triangle below height `2/5` are apart, as are those of two
edges and of two triangles. -/
theorem eq_of_mem_ringHandle {c c' : T.Simplex 1 ⊕ T.Simplex 2} {x : Space T}
    (hx : x ∈ ringHandle T c) (hx' : x ∈ ringHandle T c') : c = c' := by
  have hcross : ∀ e s, x ∈ ringHandle T (Sum.inl e) → x ∉ ringHandle T (Sum.inr s) :=
    fun e s he hs => by
      obtain ⟨a, b, hab, h⟩ := he.1
      obtain ⟨u, hu₁, hu₂, hle⟩ := hs.1 a b hab
      linarith [h u hu₁ hu₂]
  rcases c with e | s <;> rcases c' with e' | s'
  · exact congrArg _ (by_contra fun h => disjoint_left.1 (disjoint_handle_inl h) hx hx')
  · exact (hcross e s' hx hx').elim
  · exact (hcross e' s hx' hx).elim
  · exact congrArg _ (by_contra fun h => disjoint_left.1
      (disjoint_triangleSide h (c := 2 / 5) (δ := 3 / 32) (by norm_num)) hx hx')

/-- The handles of the rings as solid cylinders, with the coordinates of the tubes on their sides
coned over them. -/
structure RingCoordinates (P : Placement T L) where
  /-- The cylinder of a ring. -/
  handle : T.Simplex 1 ⊕ T.Simplex 2 → ℂ × ℝ → Space T
  /-- The coned coordinates. -/
  cone : T.Simplex 1 ⊕ T.Simplex 2 → C(ℂ × ℝ, ℂ × ℝ)
  continuousOn_handle : ∀ c, ContinuousOn (handle c) (closedBall 0 1)
  injOn_handle : ∀ c, InjOn (handle c) (closedBall 0 1)
  image_handle : ∀ c, handle c '' closedBall 0 1 = ringHandle T c
  mem_slab_iff : ∀ c, ∀ v ∈ closedBall 0 1,
    handle c v ∈ slab T (2 / 5) (1 / 2) ↔ v ∈ cylinderSide
  mem_ringCell_iff : ∀ c, ∀ v ∈ closedBall 0 1, handle c v ∈ ringCell T c ↔ |v.2| = 1
  bijective_cone : ∀ c, Function.Bijective (cone c)
  norm_cone : ∀ c v, ‖cone c v‖ = ‖v‖
  mem_cylinderSide : ∀ c v, cone c v ∈ cylinderSide → v ∈ cylinderSide
  abs_cone_iff : ∀ c, ∀ v ∈ closedBall 0 1, |(cone c v).2| = 1 ↔ |v.2| = 1
  middleMap_handle : ∀ c, ∀ v ∈ cylinderSide, ∃ a : Circle, (a : ℂ) = (cone c v).1 ∧
    middleMap P (handle c v) = sphereTube P.tube (P.comp c) (a, ((cone c v).2 : ℂ))

/-- A banded placement has such coordinates. -/
theorem nonempty_ringCoordinates [Nontrivial V] {P : Placement T L} (hB : P.IsBanded) :
    Nonempty (RingCoordinates P) := by
  choose S G h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₀ using fun c => exists_ringModel hB c
  exact ⟨⟨S, G, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₀⟩⟩

variable {P : Placement T L}

/-- A point of a handle has coordinates in the cylinder. -/
theorem RingCoordinates.exists_eq (R : RingCoordinates P) {c : T.Simplex 1 ⊕ T.Simplex 2}
    {x : Space T} (hx : x ∈ ringHandle T c) : ∃ v ∈ closedBall 0 1, R.handle c v = x :=
  (R.image_handle c).symm.subset hx

/-- A point with coordinates in a cylinder is in the handle. -/
theorem RingCoordinates.handle_mem (R : RingCoordinates P) (c : T.Simplex 1 ⊕ T.Simplex 2)
    {v : ℂ × ℝ} (hv : v ∈ closedBall 0 1) : R.handle c v ∈ ringHandle T c :=
  R.image_handle c ▸ mem_image_of_mem _ hv

/-- The handle of an edge is at height `1/2` or more. -/
theorem le_height_of_mem_edgeHandle [Nontrivial V] {e : T.Simplex 1} {x : Space T}
    (hx : x ∈ ringHandle T (Sum.inl e)) : 1 / 2 ≤ height x :=
  (mem_highSet_iff_cutHeight (by norm_num) x).1 hx.1

/-- The side of a triangle below height `2/5` is at that height or less. -/
theorem height_le_of_mem_triangleBelow [Nontrivial V] {s : T.Simplex 2} {x : Space T}
    (hx : x ∈ ringHandle T (Sum.inr s)) : height x ≤ 2 / 5 :=
  (mem_lowSet_iff_cutHeight (by norm_num) x).1 hx.1

/-- The side of a triangle below height `2/5` lies in the domain of the placement. -/
theorem triangleBelow_subset_lowSet (s : T.Simplex 2) : triangleBelow T s ⊆ lowSet T (2 / 3) :=
  fun _ hx => lowSet_mono (by norm_num) hx.1

section Third

variable (P)

/-- The shift of heights of the third region. -/
def thirdShift (h : ℝ) : ℝ := 3 / 5 + (h - 2 / 5) / 4

/-- The inverse of the shift of heights of the third region. -/
def thirdShiftInv (h : ℝ) : ℝ := 2 / 5 + 4 * (h - 3 / 5)

open Classical in
/-- The third region pushed to height `3/5`: the placed layer between the heights `2/5` and `2/3`
is shifted and the rest stays. -/
def thirdMap (q : SphereThree) : SphereThree :=
  if h : ∃ x ∈ slab T (2 / 5) (2 / 3), sphereMap P x = q then
    sphereMap P (levelShift thirdShift h.choose) else q

variable {P}

/-- The shift of the third region moves a point of the layer within it. -/
theorem height_thirdShift {x : Space T} (hx : x ∈ slab T (2 / 5) (2 / 3)) :
    height (levelShift thirdShift x) = thirdShift (height x) :=
  height_levelShift (by linarith [hx.1]) (by linarith [hx.2])
    (by rw [thirdShift]; linarith [hx.1]) (by rw [thirdShift]; linarith [hx.2])

/-- The layer is shifted into that between the heights `3/5` and `2/3`. -/
theorem mapsTo_thirdShift :
    MapsTo (levelShift thirdShift) (slab T (2 / 5) (2 / 3)) (slab T (3 / 5) (2 / 3)) :=
  fun x hx => by
    constructor <;> rw [height_thirdShift hx, thirdShift] <;> linarith [hx.1, hx.2]

variable [Nontrivial V]

/-- On the placed layer the push is the shift. -/
theorem thirdMap_sphereMap {x : Space T} (hx : x ∈ slab T (2 / 5) (2 / 3)) :
    thirdMap P (sphereMap P x) = sphereMap P (levelShift thirdShift x) := by
  have h : ∃ y ∈ slab T (2 / 5) (2 / 3), sphereMap P y = sphereMap P x := ⟨x, hx, rfl⟩
  rw [thirdMap, dif_pos h]
  obtain ⟨h1, h2⟩ := h.choose_spec
  rw [injOn_sphereMap (slab_subset_lowSet le_rfl h1) (slab_subset_lowSet le_rfl hx) h2]

/-- At height `2/5` the push is the middle layer's map. -/
theorem thirdMap_sphereMap_of_eq {x : Space T} (hx : height x = 2 / 5) :
    thirdMap P (sphereMap P x) = middleMap P x := by
  rw [thirdMap_sphereMap (show x ∈ slab T (2 / 5) (2 / 3) from ⟨hx.ge, by rw [hx]; norm_num⟩),
    middleMap, levelShift, levelShift, hx, thirdShift]
  norm_num

/-- Off the placed open sublevel set of height `2/3` the push does nothing. -/
theorem thirdMap_of_notMem {q : SphereThree}
    (hq : q ∉ sphereMap P '' {x | height x < 2 / 3}) : thirdMap P q = q := by
  by_cases h : ∃ x ∈ slab T (2 / 5) (2 / 3), sphereMap P x = q
  · obtain ⟨x, hx, rfl⟩ := h
    have he : height x = 2 / 3 := le_antisymm hx.2 (not_lt.1 fun hl => hq ⟨x, hl, rfl⟩)
    rw [thirdMap_sphereMap hx, levelShift_eq_self (by linarith [hx.1]) (by rw [he]; norm_num)
      (by rw [he, thirdShift]; norm_num)]
  · rw [thirdMap, dif_neg h]

/-- The third region consists of what lies off the placed open sublevel set of height `2/3` and of
the placed layer. -/
theorem compl_image_eq_union :
    (sphereMap P '' {x | height x < 2 / 5})ᶜ =
      (sphereMap P '' {x | height x < 2 / 3})ᶜ ∪ sphereMap P '' slab T (2 / 5) (2 / 3) := by
  ext q
  constructor
  · intro hq
    by_cases h : q ∈ sphereMap P '' {x | height x < 2 / 3}
    · obtain ⟨x, hx, rfl⟩ := h
      exact Or.inr ⟨x, ⟨not_lt.1 fun hl => hq ⟨x, hl, rfl⟩, le_of_lt hx⟩, rfl⟩
    · exact Or.inl h
  · rintro (hq | ⟨x, hx, rfl⟩)
    · exact fun ⟨y, hy, e⟩ => hq ⟨y,
        lt_trans (hy : height y < _) (by norm_num : (2 : ℝ) / 5 < 2 / 3), e⟩
    · rintro ⟨y, hy, e⟩
      obtain rfl := injOn_sphereMap (mem_lowSet_of_height_lt (by norm_num) hy)
        (slab_subset_lowSet le_rfl hx) e
      exact (not_lt.2 hx.1) hy

/-- The push is injective on the third region. -/
theorem injOn_thirdMap : InjOn (thirdMap P) (sphereMap P '' {x | height x < 2 / 5})ᶜ := by
  have hin : ∀ x ∈ slab T (2 / 5) (2 / 3),
      levelShift thirdShiftInv (levelShift thirdShift x) = x := fun x hx =>
    levelShift_levelShift (by linarith [hx.1]) (by linarith [hx.2])
      (by rw [thirdShift]; linarith [hx.1]) (by rw [thirdShift]; linarith [hx.2])
      (by rw [thirdShift, thirdShiftInv]; ring)
  have hcross : ∀ x ∈ slab T (2 / 5) (2 / 3), ∀ q ∉ sphereMap P '' {x | height x < 2 / 3},
      thirdMap P (sphereMap P x) = q → sphereMap P x = q := fun x hx q hq e => by
    refine (thirdMap_of_notMem fun ⟨y, hy, e'⟩ => hq ⟨levelShift thirdShift x, ?_, ?_⟩).symm.trans e
    · obtain rfl := injOn_sphereMap (mem_lowSet_of_height_lt le_rfl hy)
        (slab_subset_lowSet le_rfl hx) e'
      show height (levelShift thirdShift y) < 2 / 3
      rw [height_thirdShift hx, thirdShift]
      simp only [mem_ofPred_eq] at hy
      linarith
    · rw [← thirdMap_sphereMap hx, e]
  rw [compl_image_eq_union]
  rintro q (hq | ⟨x, hx, rfl⟩) q' (hq' | ⟨y, hy, rfl⟩) e
  · rwa [thirdMap_of_notMem hq, thirdMap_of_notMem hq'] at e
  · rw [thirdMap_of_notMem hq] at e
    exact (hcross y hy q hq e.symm).symm
  · rw [thirdMap_of_notMem hq'] at e
    exact hcross x hx q' hq' e
  · rw [thirdMap_sphereMap hx, thirdMap_sphereMap hy] at e
    rw [← hin x hx, ← hin y hy, injOn_sphereMap
      (slab_subset_lowSet le_rfl (mapsTo_thirdShift hx))
      (slab_subset_lowSet le_rfl (mapsTo_thirdShift hy)) e]

/-- The push carries the third region onto the complement of the placed open sublevel set of
height `3/5`. -/
theorem image_thirdMap :
    thirdMap P '' (sphereMap P '' {x | height x < 2 / 5})ᶜ =
      (sphereMap P '' {x | height x < 3 / 5})ᶜ := by
  refine Subset.antisymm ?_ fun q hq => ?_
  · rintro _ ⟨q, hq, rfl⟩
    rw [compl_image_eq_union] at hq
    rcases hq with hq | ⟨x, hx, rfl⟩
    · rw [thirdMap_of_notMem hq]
      exact fun ⟨y, hy, e⟩ => hq ⟨y,
        lt_trans (hy : height y < _) (by norm_num : (3 : ℝ) / 5 < 2 / 3), e⟩
    · rw [thirdMap_sphereMap hx]
      rintro ⟨y, hy, e⟩
      obtain rfl := injOn_sphereMap (mem_lowSet_of_height_lt (by norm_num) hy)
        (slab_subset_lowSet le_rfl (mapsTo_thirdShift hx)) e
      exact (not_lt.2 (mapsTo_thirdShift hx).1) hy
  · by_cases h : q ∈ sphereMap P '' {x | height x < 2 / 3}
    · obtain ⟨y, hy, rfl⟩ := h
      have hy1 : 3 / 5 ≤ height y := not_lt.1 fun hl => hq ⟨y, hl, rfl⟩
      simp only [mem_ofPred_eq] at hy
      have hh := height_levelShift (φ := thirdShiftInv) (x := y) (by linarith) (by linarith)
        (by rw [thirdShiftInv]; linarith) (by rw [thirdShiftInv]; linarith)
      have hmem : levelShift thirdShiftInv y ∈ slab T (2 / 5) (2 / 3) := by
        constructor <;> rw [hh, thirdShiftInv] <;> linarith
      refine ⟨_, (compl_image_eq_union (P := P)).symm.subset (Or.inr ⟨_, hmem, rfl⟩), ?_⟩
      rw [thirdMap_sphereMap hmem, levelShift_levelShift (by linarith) (by linarith)
        (by rw [thirdShiftInv]; linarith) (by rw [thirdShiftInv]; linarith)
        (by rw [thirdShift, thirdShiftInv]; ring)]
    · exact ⟨q, (compl_image_eq_union (P := P)).symm.subset (Or.inl h), thirdMap_of_notMem h⟩

/-- The push is continuous on the third region. -/
theorem continuousOn_thirdMap {M : ClosedOrientedManifold 3} {h : Space T → M.carrier}
    (hh : IsCellChart h) :
    ContinuousOn (thirdMap P) (sphereMap P '' {x | height x < 2 / 5})ᶜ := by
  rw [compl_image_eq_union]
  have hcont : ContinuousOn (sphereMap P) (slab T (2 / 5) (2 / 3)) :=
    continuousOn_sphereMap.mono (slab_subset_lowSet le_rfl)
  refine (continuousOn_id.congr fun q hq => thirdMap_of_notMem hq).union_of_isClosed ?_
    (isOpen_image_sphereMap P hh (isOpen_lt continuous_height continuous_const)
      fun x hx => hx).isClosed_compl ((isCompact_slab _ _).image_of_continuousOn hcont).isClosed
  have : CompactSpace (slab T (2 / 5) (2 / 3)) := isCompact_iff_compactSpace.1 (isCompact_slab _ _)
  let e : slab T (2 / 5) (2 / 3) ≃ₜ sphereMap P '' slab T (2 / 5) (2 / 3) :=
    Continuous.homeoOfEquivCompactToT2
      (f := ((injOn_sphereMap (P := P)).mono (slab_subset_lowSet le_rfl)).bijOn_image.equiv _)
      ((continuousOn_iff_continuous_domRestrict.1 hcont).subtype_mk
        fun x : slab T (2 / 5) (2 / 3) => mem_image_of_mem (sphereMap P) x.2)
  have hshift : ContinuousOn (levelShift thirdShift) (slab T (2 / 5) (2 / 3)) :=
    continuousOn_levelShift (by norm_num) (by norm_num)
      ((continuous_const.add ((continuous_id.sub continuous_const).div_const 4)).continuousOn)
      fun t ht => ⟨by rw [thirdShift]; linarith [ht.1], by rw [thirdShift]; linarith [ht.2]⟩
  rw [continuousOn_iff_continuous_domRestrict]
  refine ((continuousOn_sphereMap (P := P)).comp_continuous
    ((continuousOn_iff_continuous_domRestrict.1 hshift).comp e.symm.continuous)
    fun q => slab_subset_lowSet le_rfl (mapsTo_thirdShift (e.symm q).2)).congr fun q => ?_
  show sphereMap P (levelShift thirdShift (e.symm q).1) = thirdMap P q.1
  rw [← thirdMap_sphereMap (e.symm q).2]
  exact congrArg (thirdMap P) (congrArg Subtype.val (e.apply_symm_apply q))

end Third

variable [Nontrivial V]

/-- A point in a tube has height near that of the ring, on the side given by the imaginary part. -/
theorem exists_height_of_sphereTube (c : T.Simplex 1 ⊕ T.Simplex 2) (p : Circle × ℂ) :
    ∃ x ∈ lowSet T (2 / 3), sphereMap P x = sphereTube P.tube (P.comp c) p ∧
      (height x ≤ ringHeight T c ↔ p.2.im ≤ 0) ∧ (ringHeight T c ≤ height x ↔ 0 ≤ p.2.im) ∧
        ringHeight T c - 1 / 25 ≤ height x ∧ height x ≤ ringHeight T c + 1 / 25 := by
  obtain ⟨x, hx, e, -, -⟩ := exists_sphereMap_eq (P := P) c p
  obtain ⟨h1, h2, h3⟩ := height_sphereTube hx e
  exact ⟨x, hx, e, h1, h2, by linarith [(abs_le.1 h3).1], by linarith [(abs_le.1 h3).2]⟩

/-- The first region. -/
def firstModel (R : RingCoordinates P) : HalfModel P.tube (Space T) where
  core := lowSet T (1 / 2)
  isCompact_core := (isClosed_lowSet _).isCompact
  map := sphereMap P
  continuousOn_map := continuousOn_sphereMap.mono (lowSet_mono (by norm_num))
  injOn_map := injOn_sphereMap.mono (lowSet_mono (by norm_num))
  rings := range (P.comp ∘ Sum.inl)
  side _ := 1
  side_eq _ := Or.inl rfl
  mem_image_iff i p := by
    obtain ⟨c, rfl⟩ := P.comp.surjective i
    obtain ⟨x, hx, e, h1, h2, h3, h4⟩ := exists_height_of_sphereTube (P := P) c p
    have : sphereTube P.tube (P.comp c) p ∈ sphereMap P '' lowSet T (1 / 2) ↔ height x ≤ 1 / 2 := by
      rw [← e]
      refine ⟨fun ⟨y, hy, e'⟩ => ?_, fun h => ⟨x, (mem_lowSet_iff_cutHeight (by norm_num) x).2 h,
        rfl⟩⟩
      obtain rfl := injOn_sphereMap (lowSet_mono (by norm_num) hy) hx e'
      exact (mem_lowSet_iff_cutHeight (by norm_num) y).1 hy
    rw [this, one_mul]
    rcases c with c | c <;> simp only [ringHeight, Sum.elim_inl, Sum.elim_inr] at h1 h3
    · exact ⟨fun h => ⟨⟨c, rfl⟩, h1.1 h⟩, fun h => h1.2 h.2⟩
    · refine ⟨fun h => absurd h (by linarith), fun ⟨⟨c', hc'⟩, _⟩ => ?_⟩
      exact absurd (P.comp.injective hc') Sum.inl_ne_inr
  handle i := R.handle (P.comp.symm i)
  continuousOn_handle i _ := R.continuousOn_handle _
  injOn_handle i _ := R.injOn_handle _
  eq_of_handle_eq i _ j _ v hv w hw e :=
    P.comp.symm.injective (eq_of_mem_ringHandle (R.handle_mem _ hv) (e ▸ R.handle_mem _ hw))
  handle_mem_core_iff := by
    rintro _ ⟨c, rfl⟩ v hv
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    have hh := le_height_of_mem_edgeHandle (R.handle_mem (Sum.inl c) hv)
    rw [← R.mem_slab_iff _ v hv, mem_lowSet_iff_cutHeight (by norm_num)]
    exact ⟨fun h => ⟨by linarith, h⟩, fun h => h.2⟩
  cone i := R.cone (P.comp.symm i)
  bijective_cone i _ := R.bijective_cone _
  norm_cone i _ := R.norm_cone _
  mem_cylinderSide i _ := R.mem_cylinderSide _
  map_handle := by
    rintro _ ⟨c, rfl⟩ v hv
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    have hv' := HalfModel.cylinderSide_subset hv
    have hh : height (R.handle (Sum.inl c) v) = 1 / 2 :=
      le_antisymm ((R.mem_slab_iff _ v hv').2 hv).2
        (le_height_of_mem_edgeHandle (R.handle_mem _ hv'))
    rw [← middleMap_eq_sphereMap hh]
    exact R.middleMap_handle _ v hv

/-- The first region with its handles is the first piece. -/
theorem carrier_firstModel (R : RingCoordinates P) : (firstModel R).carrier = firstPiece T := by
  refine congrArg (lowSet T (1 / 2) ∪ ·) ?_
  ext x
  simp only [firstModel, mem_iUnion, mem_range, Function.comp_apply]
  constructor
  · rintro ⟨_, ⟨c, rfl⟩, hx⟩
    rw [Equiv.symm_apply_apply, R.image_handle] at hx
    exact ⟨c, hx⟩
  · rintro ⟨c, hx⟩
    exact ⟨_, ⟨c, rfl⟩, by rwa [Equiv.symm_apply_apply, R.image_handle]⟩

/-- The second region. -/
def secondModel (R : RingCoordinates P) : HalfModel P.tube (Space T) where
  core := slab T (2 / 5) (1 / 2)
  isCompact_core := isCompact_slab _ _
  map := middleMap P
  continuousOn_map := continuousOn_middleMap
  injOn_map := injOn_middleMap
  rings := univ
  side i := Sum.elim (fun _ => -1) (fun _ => 1) (P.comp.symm i)
  side_eq i := by
    rcases P.comp.symm i with c | c
    · exact Or.inr rfl
    · exact Or.inl rfl
  mem_image_iff i p := by
    obtain ⟨c, rfl⟩ := P.comp.surjective i
    obtain ⟨x, hx, e, h1, h2, h3, h4⟩ := exists_height_of_sphereTube (P := P) c p
    have : sphereTube P.tube (P.comp c) p ∈ middleMap P '' slab T (2 / 5) (1 / 2) ↔
        x ∈ slab T (1 / 2) (3 / 5) := by
      rw [← e]
      refine ⟨fun ⟨y, hy, e'⟩ => ?_, fun h => ⟨levelShift (fun h => 1 - h) x, ?_, ?_⟩⟩
      · have hy' := slab_subset_lowSet (b := 3 / 5) (by norm_num) (mapsTo_levelShift_middle hy)
        rw [← injOn_sphereMap hy' hx e']
        exact mapsTo_levelShift_middle hy
      · have hh := height_levelShift (φ := fun h => 1 - h) (x := x) (by linarith [h.1])
          (by linarith [h.2]) (by linarith [h.2]) (by linarith [h.1])
        constructor <;> rw [hh] <;> linarith [h.1, h.2]
      · rw [middleMap, levelShift_levelShift (by linarith [h.1]) (by linarith [h.2])
          (by linarith [h.2]) (by linarith [h.1]) (sub_sub_cancel 1 (height x))]
    rw [this, Equiv.symm_apply_apply]
    rcases c with c | c <;>
      simp only [ringHeight, Sum.elim_inl, Sum.elim_inr, mem_univ, true_and] at h1 h2 h3 h4 ⊢
    · rw [neg_one_mul, neg_nonpos, ← h2]
      exact ⟨fun h => h.1, fun h => ⟨h, by linarith⟩⟩
    · rw [one_mul, ← h1]
      exact ⟨fun h => h.2, fun h => ⟨by linarith, h⟩⟩
  handle i := R.handle (P.comp.symm i)
  continuousOn_handle i _ := R.continuousOn_handle _
  injOn_handle i _ := R.injOn_handle _
  eq_of_handle_eq i _ j _ v hv w hw e :=
    P.comp.symm.injective (eq_of_mem_ringHandle (R.handle_mem _ hv) (e ▸ R.handle_mem _ hw))
  handle_mem_core_iff i _ v hv := R.mem_slab_iff _ v hv
  cone i := R.cone (P.comp.symm i)
  bijective_cone i _ := R.bijective_cone _
  norm_cone i _ := R.norm_cone _
  mem_cylinderSide i _ := R.mem_cylinderSide _
  map_handle i _ v hv := by
    obtain ⟨c, rfl⟩ := P.comp.surjective i
    rw [Equiv.symm_apply_apply]
    exact R.middleMap_handle _ v hv

/-- The second region with its handles is the second piece. -/
theorem carrier_secondModel (R : RingCoordinates P) : (secondModel R).carrier = secondPiece T := by
  refine congrArg (slab T (2 / 5) (1 / 2) ∪ ·) ?_
  simp only [secondModel, mem_univ, iUnion_true, R.image_handle]
  exact P.comp.symm.surjective.iUnion_comp (ringHandle T)

/-- The third region. -/
def thirdModel {M : ClosedOrientedManifold 3} {h : Space T → M.carrier} (hh : IsCellChart h)
    (R : RingCoordinates P) :
    HalfModel P.tube SphereThree where
  core := (sphereMap P '' {x | height x < 2 / 5})ᶜ
  isCompact_core := (isOpen_image_sphereMap P hh (isOpen_lt continuous_height continuous_const)
    fun x hx => lt_trans hx (by norm_num)).isClosed_compl.isCompact
  map := thirdMap P
  continuousOn_map := continuousOn_thirdMap hh
  injOn_map := injOn_thirdMap
  rings := range (P.comp ∘ Sum.inr)
  side _ := -1
  side_eq _ := Or.inr rfl
  mem_image_iff i p := by
    obtain ⟨c, rfl⟩ := P.comp.surjective i
    obtain ⟨x, hx, e, h1, h2, h3, h4⟩ := exists_height_of_sphereTube (P := P) c p
    have : sphereTube P.tube (P.comp c) p ∈
        thirdMap P '' (sphereMap P '' {x | height x < 2 / 5})ᶜ ↔ 3 / 5 ≤ height x := by
      rw [image_thirdMap, ← e]
      refine ⟨fun hn => not_lt.1 fun hl => hn ⟨x, hl, rfl⟩, fun hge ⟨y, hy, e'⟩ => ?_⟩
      obtain rfl := injOn_sphereMap (mem_lowSet_of_height_lt (by norm_num) hy) hx e'
      exact (not_lt.2 hge) hy
    rw [this, neg_one_mul, neg_nonpos]
    rcases c with c | c <;> simp only [ringHeight, Sum.elim_inl, Sum.elim_inr] at h2 h4
    · refine ⟨fun hge => absurd hge (by linarith), fun ⟨⟨c', hc'⟩, _⟩ => ?_⟩
      exact absurd (P.comp.injective hc') Sum.inr_ne_inl
    · exact ⟨fun hge => ⟨⟨c, rfl⟩, h2.1 hge⟩, fun hge => h2.2 hge.2⟩
  handle i := sphereMap P ∘ R.handle (P.comp.symm i)
  continuousOn_handle := by
    rintro _ ⟨c, rfl⟩
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    exact continuousOn_sphereMap.comp (R.continuousOn_handle _)
      fun v hv => triangleBelow_subset_lowSet c (R.handle_mem (Sum.inr c) hv)
  injOn_handle := by
    rintro _ ⟨c, rfl⟩
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    exact injOn_sphereMap.comp (R.injOn_handle _)
      fun v hv => triangleBelow_subset_lowSet c (R.handle_mem (Sum.inr c) hv)
  eq_of_handle_eq := by
    rintro _ ⟨c, rfl⟩ _ ⟨c', rfl⟩ v hv w hw e
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at e
    have h' := injOn_sphereMap (triangleBelow_subset_lowSet c (R.handle_mem (Sum.inr c) hv))
      (triangleBelow_subset_lowSet c' (R.handle_mem (Sum.inr c') hw)) e
    exact congrArg P.comp (eq_of_mem_ringHandle (R.handle_mem _ hv) (h' ▸ R.handle_mem _ hw))
  handle_mem_core_iff := by
    rintro _ ⟨c, rfl⟩ v hv
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    have hle := height_le_of_mem_triangleBelow (R.handle_mem (Sum.inr c) hv)
    rw [← R.mem_slab_iff _ v hv]
    refine ⟨fun hn => ⟨not_lt.1 fun hl => hn ⟨_, hl, rfl⟩, by linarith⟩, fun hs ⟨y, hy, e⟩ => ?_⟩
    obtain rfl := injOn_sphereMap (mem_lowSet_of_height_lt (by norm_num) hy)
      (triangleBelow_subset_lowSet c (R.handle_mem (Sum.inr c) hv)) e
    exact (not_lt.2 hs.1) hy
  cone i := R.cone (P.comp.symm i)
  bijective_cone i _ := R.bijective_cone _
  norm_cone i _ := R.norm_cone _
  mem_cylinderSide i _ := R.mem_cylinderSide _
  map_handle := by
    rintro _ ⟨c, rfl⟩ v hv
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    have hv' := HalfModel.cylinderSide_subset hv
    have hh : height (R.handle (Sum.inr c) v) = 2 / 5 :=
      le_antisymm (height_le_of_mem_triangleBelow (R.handle_mem _ hv'))
        ((R.mem_slab_iff _ v hv').2 hv).1
    rw [thirdMap_sphereMap_of_eq hh]
    exact R.middleMap_handle _ v hv

/-- The third region with its handles is the third piece. -/
theorem carrier_thirdModel {M : ClosedOrientedManifold 3} {h : Space T → M.carrier}
    (hh : IsCellChart h)
    (R : RingCoordinates P) : (thirdModel hh R).carrier = thirdPiece P := by
  refine congrArg ((sphereMap P '' {x | height x < 2 / 5})ᶜ ∪ ·) ?_
  ext q
  simp only [thirdModel, mem_iUnion, mem_range, Function.comp_apply]
  constructor
  · rintro ⟨_, ⟨c, rfl⟩, hq⟩
    rw [Equiv.symm_apply_apply, ← image_image, R.image_handle] at hq
    exact ⟨c, hq⟩
  · rintro ⟨c, hq⟩
    exact ⟨_, ⟨c, rfl⟩, by rw [Equiv.symm_apply_apply, ← image_image, R.image_handle]; exact hq⟩

end Canon.ChainMail

end
