/-
The colours of the boundary of a banded list.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.BandedSystem
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.PieceUnion

/-!
# The colours of a banded list

The components of the sides of the banded list colour its boundary, with connected colours, and
the colour of a boundary point of the core is the colour listed at the labels of its side.

## Main definitions and results

* `LowDimensionalTopology.DiscDatum.colourSet`: the colours as sets.
* `LowDimensionalTopology.DiscDatum.isBoundaryColouring_colourSet`, `isPreconnected_colourSet`.
* `LowDimensionalTopology.DiscDatum.mem_coreColour_side`: the colour of a side in the core.
-/

open Set Topology Function
open LowDimensionalTopology.ListedGroup
open Manifold3 (tetrahedraSpace IsTetrahedronList)
open Canon (manifoldBoundary)
open NormalSurfaces (tetraList)
open NormalSurfaces.Haken (componentList mem_componentList_iff mem_of_mem_componentList
  mem_componentList_space_iff memberFace sharesLabel_iff)

noncomputable section

namespace LowDimensionalTopology.DiscDatum

variable (D : DiscDatum)

/-- The points of a colour: boundary points with all labels of that colour. -/
def colourSet (a : Fin (colourComponents D).length) : Set (tetrahedraSpace (bandedList D)) :=
  {p | (p.1 : Fin (D.1.1 + 1) → ℝ) ∈ tetrahedraSpace (D.1.1, sideList (bandedList D)) ∧
    ∀ v : Fin (D.1.1 + 1), (p.1 : Fin (D.1.1 + 1) → ℝ) v ≠ 0 → (colours D).getD v 0 = a}

/-- The sides have no repetitions. -/
theorem nodup_sideList (c : ℕ × List (List ℕ)) : (sideList c).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun a _ => List.nodup_flatMap.2 ⟨fun b _ => List.nodup_flatMap.2
    ⟨fun e _ => ?_, ?_⟩, ?_⟩, ?_⟩
  · cases NormalSurfaces.Haken.isSide c a b e <;> simp
  all_goals refine List.nodup_range.imp fun {x y} hxy l hx hy => ?_
  all_goals simp only [List.mem_flatMap, Bool.cond_eq_ite] at hx hy
  all_goals aesop

/-- A nonzero coordinate of a point of a member is a label of it. -/
theorem label_mem_of_ne_zero {d : ℕ × List (List ℕ)} {u : List ℕ} {x : Fin (d.1 + 1) → ℝ}
    (hx : x ∈ AbstractSimplicialComplex.closedFace (memberFace d u)) {v : Fin (d.1 + 1)}
    (hv : x v ≠ 0) : (v : ℕ) ∈ u :=
  by_contra fun h => hv (hx.2 v (by simp [memberFace, h]))

/-- A point of a member has a nonzero coordinate. -/
theorem exists_ne_zero_of_mem_closedFace {d : ℕ × List (List ℕ)} {u : List ℕ}
    {x : Fin (d.1 + 1) → ℝ}
    (hx : x ∈ AbstractSimplicialComplex.closedFace (memberFace d u)) : ∃ v, x v ≠ 0 := by
  by_contra! h
  simpa [h] using hx.1.2

variable {D}

/-- The listed colours are components of the sides. -/
theorem exists_colourComponent (a : Fin (colourComponents D).length) :
    ∃ r ∈ componentStarts (D.1.1, sideList (bandedList D)),
      (colourComponents D)[a] = componentList (D.1.1, sideList (bandedList D)) r := by
  obtain ⟨r, hr, e⟩ := List.mem_map.1 (List.getElem_mem a.2)
  exact ⟨r, hr, e.symm⟩

/-- A label of a listed colour is listed with that colour. -/
theorem colours_getD_eq {a : Fin (colourComponents D).length} {v : ℕ} (hv : v ≤ D.1.1)
    {u : List ℕ} (hu : u ∈ (colourComponents D)[a].2) (hvu : v ∈ u) :
    (colours D).getD v 0 = a := by
  simp only [colours]
  rw [List.getD_eq_getElem _ _ (by simpa using Nat.lt_succ_of_le hv), List.getElem_map,
    List.getElem_range]
  refine List.findIdx_eq a.2 |>.2 ⟨?_, fun j hj => ?_⟩
  · simp only [hasLabel, List.any_eq_true, decide_eq_true_eq]
    exact ⟨u, hu, v, hvu, rfl⟩
  · by_contra h
    simp only [Bool.not_eq_false, hasLabel, List.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨u', hu', w, hw, rfl⟩ := h
    obtain ⟨r, hr, ha⟩ := exists_colourComponent a
    obtain ⟨r', hr', hja⟩ := exists_colourComponent (D := D) ⟨j, hj.trans a.2⟩
    have hrS := mem_of_mem_componentStarts hr
    have hrS' := mem_of_mem_componentStarts hr'
    rw [ha] at hu
    change u' ∈ ((colourComponents D)[(⟨j, hj.trans a.2⟩ : Fin _)]).2 at hu'
    rw [hja] at hu'
    have hmem : u' ∈ (componentList (D.1.1, sideList (bandedList D)) r).2 :=
      (mem_componentList_iff hrS).2 (((mem_componentList_iff hrS).1 hu).tail
        ⟨mem_of_mem_componentList hrS' hu', sharesLabel_iff.2 ⟨w, hvu, hw⟩⟩)
    have he := (componentList_eq_of_mem hrS' hu').symm.trans (componentList_eq_of_mem hrS hmem)
    exact hj.ne ((List.Nodup.getElem_inj_iff (nodup_map_componentStarts
      (d := (D.1.1, sideList (bandedList D))) (nodup_sideList _))).1
        (hja.trans (he.trans ha.symm)))

/-- A colour is the space of its component. -/
theorem mem_colourSet_iff {a : Fin (colourComponents D).length} {r : List ℕ}
    (hr : r ∈ sideList (bandedList D))
    (ha : (colourComponents D)[a] = componentList (D.1.1, sideList (bandedList D)) r)
    (p : tetrahedraSpace (bandedList D)) :
    p ∈ colourSet D a ↔ (p.1 : Fin (D.1.1 + 1) → ℝ) ∈
      tetrahedraSpace (componentList (D.1.1, sideList (bandedList D)) r) := by
  have hkey : ∀ (v : Fin (D.1.1 + 1)) (u : List ℕ),
      u ∈ (componentList (D.1.1, sideList (bandedList D)) r).2 → (v : ℕ) ∈ u →
      (colours D).getD v 0 = a := fun v u hu hvu =>
    colours_getD_eq (Nat.le_of_lt_succ v.2) (ha ▸ hu) hvu
  constructor
  · rintro ⟨hp, hall⟩
    obtain ⟨u, hu, hpu⟩ :=
      (NormalSurfaces.Haken.mem_tetrahedraSpace_iff (d := (D.1.1, sideList (bandedList D)))).1 hp
    obtain ⟨v, hv⟩ := exists_ne_zero_of_mem_closedFace hpu
    obtain ⟨r', hr', he⟩ := exists_componentStart_eq (d := (D.1.1, sideList (bandedList D))) hu
    obtain ⟨j, hj, hja⟩ := List.mem_iff_getElem.1 (List.mem_map_of_mem
      (f := componentList (D.1.1, sideList (bandedList D))) hr')
    have hvu : (v : ℕ) ∈ u := label_mem_of_ne_zero hpu hv
    have huc : u ∈ ((colourComponents D)[(⟨j, hj⟩ : Fin _)]).2 := by
      refine Eq.mpr (congrArg (fun e => u ∈ Prod.snd e) (hja.trans he)) ?_
      exact (mem_componentList_iff hu).2 .refl
    have hjeq := (colours_getD_eq (Nat.le_of_lt_succ v.2) huc hvu).symm.trans (hall v hv)
    refine mem_componentList_space_iff.2 ⟨u, ?_, hpu⟩
    obtain rfl : (⟨j, hj⟩ : Fin (colourComponents D).length) = a := Fin.ext hjeq
    exact ha ▸ huc
  · intro hp
    obtain ⟨u, hu, hpu⟩ := mem_componentList_space_iff.1 hp
    refine ⟨NormalSurfaces.Haken.tetrahedraSpace_componentList_subset hr hp, fun v hv => ?_⟩
    exact hkey v u hu (label_mem_of_ne_zero hpu hv)

/-- **The components of the sides colour the boundary.** -/
theorem isBoundaryColouring_colourSet
    (hR : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace (bandedList D))) :
    IsBoundaryColouring (colourSet D) := by
  refine ⟨fun a => ?_, fun a b hab => disjoint_left.2 fun p ha hb => ?_, ?_⟩
  · obtain ⟨r, hr, ha⟩ := exists_colourComponent a
    rw [show colourSet D a = Subtype.val ⁻¹'
        tetrahedraSpace (componentList (D.1.1, sideList (bandedList D)) r) from
      Set.ext (mem_colourSet_iff (mem_of_mem_componentStarts hr) ha)]
    exact (NormalSurfaces.Haken.isClosed_componentList_space (d := (D.1.1, sideList (bandedList D)))
      (l := r)).preimage continuous_subtype_val
  · obtain ⟨r, hr, har⟩ := exists_colourComponent a
    obtain ⟨u, hu, hpu⟩ := mem_componentList_space_iff.1
      ((mem_colourSet_iff (mem_of_mem_componentStarts hr) har p).1 ha)
    obtain ⟨v, hv⟩ := exists_ne_zero_of_mem_closedFace hpu
    exact hab (Fin.ext ((ha.2 v hv).symm.trans (hb.2 v hv)))
  · ext p
    have hside : p ∈ manifoldBoundary 3 (tetrahedraSpace (bandedList D)) ↔
        (p.1 : Fin (D.1.1 + 1) → ℝ) ∈ tetrahedraSpace (D.1.1, sideList (bandedList D)) := by
      rw [← hR.boundary_eq_other, show (tetrahedraSpace (D.1.1, sideList (bandedList D)) :
        Set (Fin (D.1.1 + 1) → ℝ)) = _ from tetrahedraSpace_sideList hR]
      exact Subtype.val_injective.mem_set_image.symm
    rw [mem_iUnion, hside]
    refine ⟨fun ⟨a, ha⟩ => ha.1, fun hp => ?_⟩
    obtain ⟨u, hu, -, hpu⟩ :=
      NormalSurfaces.Haken.exists_mem_componentsList (d := (D.1.1, sideList (bandedList D))) hp
    obtain ⟨r', hr', he⟩ := exists_componentStart_eq (d := (D.1.1, sideList (bandedList D))) hu
    obtain ⟨j, hj, hja⟩ := List.mem_iff_getElem.1 (List.mem_map_of_mem
      (f := componentList (D.1.1, sideList (bandedList D))) hr')
    exact ⟨⟨j, hj⟩, (mem_colourSet_iff (D := D) (a := ⟨j, hj⟩) hu (hja.trans he) p).2 hpu⟩

/-- A colour is the space of its listed component. -/
theorem image_colourSet
    {a : Fin (colourComponents D).length} {r : List ℕ} (hr : r ∈ sideList (bandedList D))
    (ha : (colourComponents D)[a] = componentList (D.1.1, sideList (bandedList D)) r) :
    Subtype.val '' colourSet D a =
      tetrahedraSpace (componentList (D.1.1, sideList (bandedList D)) r) := by
  have hsub : tetrahedraSpace (componentList (D.1.1, sideList (bandedList D)) r) ⊆
      (tetrahedraSpace (bandedList D) : Set (Fin (D.1.1 + 1) → ℝ)) := fun p hp => by
    obtain ⟨u, hu, hpu⟩ := mem_componentList_space_iff.1 hp
    obtain ⟨M, hM, huM⟩ := exists_superset_of_mem_sideList (mem_of_mem_componentList hr hu)
    refine NormalSurfaces.Haken.mem_tetrahedraSpace_iff.2 ⟨M, hM, hpu.1, fun v hv => hpu.2 v ?_⟩
    intro h
    exact hv (Finset.mem_filter.2 ⟨Finset.mem_univ _, huM (Finset.mem_filter.1 h).2⟩)
  ext p
  refine ⟨?_, fun hp => ⟨⟨p, hsub hp⟩, (mem_colourSet_iff hr ha _).2 hp, rfl⟩⟩
  rintro ⟨q, hq, rfl⟩
  exact (mem_colourSet_iff hr ha q).1 hq

/-- A colour is connected. -/
theorem isPreconnected_colourSet (hR : IsTetrahedronList (bandedList D))
    (a : Fin (colourComponents D).length) : IsPreconnected (colourSet D a) := by
  obtain ⟨r, hr, ha⟩ := exists_colourComponent a
  have hrS := mem_of_mem_componentStarts hr
  refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
  rw [image_colourSet hrS ha]
  refine (NormalSurfaces.Haken.isConnected_componentList (d := (D.1.1, sideList (bandedList D)))
    (fun u hu => ?_) hrS).isPreconnected
  obtain ⟨-, h3, hle, -⟩ := (mem_sideList_iff hR).1 hu
  exact ⟨fun h => by simp [h] at h3, hle⟩

/-- **The colour of a side in the core**: on a side of the list the colour is the one listed at
any of its labels. -/
theorem mem_coreColour_side (hP : IsTetrahedronList D.1) (hB : isBands D.1 D.2.1 = true)
    (hR : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace (bandedList D)))
    {Θ : (bandedDiscs hP hB).core ≃ₜ tetrahedraSpace D.1}
    (hfix : ∀ x : (bandedDiscs hP hB).core,
      (x : tetrahedraSpace (bandedList D)).1 ∈ tetrahedraSpace D.1 →
        (∀ k, ∃ j, (x : tetrahedraSpace (bandedList D)).1 (endCorner D.1 D.2.1 k j) = 0) →
          (Θ x : Fin (D.1.1 + 1) → ℝ) = (x : tetrahedraSpace (bandedList D)).1)
    (hM : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace D.1))
    {u : List ℕ} (hu : u ∈ sideList D.1) {v : ℕ} (hv : v ∈ u)
    {a : Fin (colourComponents D).length} {x : (bandedDiscs hP hB).core}
    (hxu : (Θ x : Fin (D.1.1 + 1) → ℝ) ∈ tetrahedraSpace (D.1.1, [u]))
    (ha : x ∈ (bandedDiscs hP hB).coreColour (colourSet D) a) :
    (colours D).getD v 0 = a := by
  classical
  have hX := hR.toOther
  have hc :=
    (bandedDiscs hP hB).isBoundaryColouring_coreColour hX (isBoundaryColouring_colourSet hR)
  obtain ⟨hinc, h3, hle, -⟩ := (mem_sideList_iff hP).1 hu
  let w : Fin (D.1.1 + 1) := ⟨v, Nat.lt_succ_of_le (hle v hv)⟩
  have hsub : (tetrahedraSpace (D.1.1, [u]) : Set (Fin (D.1.1 + 1) → ℝ)) ⊆
      tetrahedraSpace (D.1.1, sideList D.1) := fun p hp => by
    obtain ⟨m, hm, hpm⟩ := (NormalSurfaces.Haken.mem_tetrahedraSpace_iff (d := (D.1.1, [u]))).1 hp
    obtain rfl := List.mem_singleton.1 hm
    exact (NormalSurfaces.Haken.mem_tetrahedraSpace_iff (d := (D.1.1, sideList D.1))).2
      ⟨_, hu, hpm⟩
  have hsp : (tetrahedraSpace (D.1.1, sideList D.1) : Set (Fin (D.1.1 + 1) → ℝ)) =
      Subtype.val '' manifoldBoundary 3 (tetrahedraSpace D.1) := by
    rw [← hM.boundary_eq_other]
    exact tetrahedraSpace_sideList hM
  have hw : Pi.single w (1 : ℝ) ∈ tetrahedraSpace (D.1.1, [u]) :=
    (NormalSurfaces.Haken.mem_tetrahedraSpace_iff (d := (D.1.1, [u]))).2
      ⟨u, List.mem_singleton_self u, single_mem_stdSimplex ℝ w, fun z hz =>
        Pi.single_eq_of_ne (fun h => hz (by subst h; simpa [memberFace, w] using hv)) _⟩
  have hwP : Pi.single w (1 : ℝ) ∈ tetrahedraSpace D.1 := by
    obtain ⟨q, -, hq⟩ := hsp.subset (hsub hw)
    exact hq ▸ q.2
  -- the label as a point of the core
  let qX : tetrahedraSpace (bandedList D) :=
    ⟨Pi.single w 1, tetrahedraSpace_subset_banded hP hB hwP⟩
  have hqnot : ∀ p, (bandedDiscs hP hB).band p ≠ qX := fun p hp => bandMap_notMem hP hB p
    (show (bandMap hP hB p).1 ∈ tetrahedraSpace D.1 from (congrArg Subtype.val hp).symm ▸ hwP)
  let q : (bandedDiscs hP hB).core := ⟨qX, fun ⟨p, _, hp⟩ => hqnot p hp⟩
  have hΘq : (Θ q : Fin (D.1.1 + 1) → ℝ) = Pi.single w 1 := hfix q hwP fun k => by
    by_contra! h
    have h01 : ∀ j, endCorner D.1 D.2.1 k j = w := fun j => by
      by_contra hne
      exact h j (Pi.single_eq_of_ne hne _)
    exact absurd (endCorner_injective hP hB k ((h01 0).trans (h01 1).symm)) (by decide)
  -- the triangle carried into the boundary of the core
  let T : Set (bandedDiscs hP hB).core :=
    {y | (Θ y : Fin (D.1.1 + 1) → ℝ) ∈ tetrahedraSpace (D.1.1, [u])}
  have hTb : T ⊆ manifoldBoundary 3 (bandedDiscs hP hB).core := fun y hy => by
    obtain ⟨z, hz, hzy⟩ := hsp.subset (hsub hy)
    rw [Subtype.ext hzy] at hz
    rwa [← Canon.image_manifoldBoundary Θ, Θ.injective.mem_set_image] at hz
  have hTpre : IsPreconnected T := by
    have : T = Θ.symm '' (Subtype.val ⁻¹' tetrahedraSpace (D.1.1, [u])) := by
      ext y
      exact ⟨fun hy => ⟨Θ y, hy, Θ.symm_apply_apply y⟩,
        fun ⟨z, hz, hzy⟩ => by
          subst hzy
          show (Θ (Θ.symm z) : Fin (D.1.1 + 1) → ℝ) ∈ tetrahedraSpace (D.1.1, [u])
          rw [Θ.apply_symm_apply]
          exact hz⟩
    rw [this]
    refine (IsInducing.subtypeVal.isPreconnected_image.1 ?_).image _ Θ.symm.continuous.continuousOn
    rw [Subtype.image_preimage_coe, inter_eq_right.2 fun p hp => ?_]
    · have : tetrahedraSpace (D.1.1, [u]) = AbstractSimplicialComplex.closedFace
          (memberFace (D.1.1, [u]) u) := by
        ext p
        simp [NormalSurfaces.Haken.mem_tetrahedraSpace_iff]
      rw [this]
      exact (AbstractSimplicialComplex.convex_closedFace _).isPreconnected
    · obtain ⟨z, -, hz⟩ := hsp.subset (hsub hp)
      exact hz ▸ z.2
  have hqT : q ∈ T := by
    show (Θ q : Fin (D.1.1 + 1) → ℝ) ∈ tetrahedraSpace (D.1.1, [u])
    rw [hΘq]
    exact hw
  obtain ⟨b, hb⟩ := mem_iUnion.1 (hc.iUnion_eq.ge (hTb hqT))
  have hTcol := hc.subset_of_isPreconnected hTpre hTb hqT hb
  obtain rfl : b = a := by
    by_contra hne
    exact disjoint_left.1 (hc.disjoint hne) (hTcol (show x ∈ T from hxu)) ha
  rcases hb with hb | ⟨p, -, -, hp⟩
  · refine hb.2 w ?_
    show (Pi.single w (1 : ℝ) : Fin (D.1.1 + 1) → ℝ) w ≠ 0
    rw [Pi.single_eq_same]
    exact one_ne_zero
  · exact absurd hp (hqnot p)

end LowDimensionalTopology.DiscDatum
