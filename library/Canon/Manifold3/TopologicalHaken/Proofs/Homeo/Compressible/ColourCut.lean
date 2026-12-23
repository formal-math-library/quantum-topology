/-
The colours of a banded list as colours of the cut along the middle discs.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.BandedRetraction
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.CodeColours
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.ColourEuler
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.CutColour
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SurfaceTree

/-!
# The colours across the middle discs

A point of a prism is on the boundary of the banded list exactly over the rim, so a colour holds
with a point of a prism the whole segment over it.  A colour is thus a connected surface that
meets each band in the circle times the levels: a colour of the cut along the middle discs.

## Main results

* `LowDimensionalTopology.DiscDatum.prismMap_mem_colourSet`.
* `LowDimensionalTopology.DiscDatum.isCutColour_colourSet`.
* `LowDimensionalTopology.DiscDatum.exists_loops_null`.
-/

open Set Metric Topology Function
open LowDimensionalTopology.ListedGroup
open Manifold3 (tetrahedraSpace IsTetrahedronList)
open NormalSurfaces (tetraList sortLabels mem_tetraList mem_sortLabels)
open Canon (manifoldBoundary)
open scoped Manifold
open LowDimensionalTopology.CylinderPush (Disc)

noncomputable section

namespace LowDimensionalTopology.DiscDatum

variable {D : DiscDatum} (hP : IsTetrahedronList D.1) (hB : isBands D.1 D.2.1 = true)
  (hR : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace (bandedList D)))

include hP hB hR in
/-- The open triangle at an end of a prism is off the boundary. -/
theorem norm_eq_one_of_end_mem_boundary (i : Fin D.2.1.length) (b : Bool) {z : Disc}
    {x : tetrahedraSpace (bandedList D)} (hx : x.1 = Prism.corner (endCorner D.1 D.2.1 (i, b)) z)
    (hb : x ∈ manifoldBoundary 3 (tetrahedraSpace (bandedList D))) : ‖(z : ℂ)‖ = 1 := by
  classical
  refine le_antisymm (norm_disc_le z) (not_lt.1 fun hlt => ?_)
  have hside : x.1 ∈ tetrahedraSpace (D.1.1, sideList (bandedList D)) := by
    rw [show (tetrahedraSpace (D.1.1, sideList (bandedList D)) : Set (Fin (D.1.1 + 1) → ℝ)) = _
      from tetrahedraSpace_sideList hR, hR.boundary_eq_other]
    exact ⟨x, hb, rfl⟩
  obtain ⟨u, hu, hxu⟩ :=
    (NormalSurfaces.Haken.mem_tetrahedraSpace_iff (d := (D.1.1, sideList (bandedList D)))).1 hside
  have hinj : Injective (endCorner D.1 D.2.1 (i, b)) :=
    (corner_injective' hP hB i).comp (endPlace_injective b)
  -- all three corners are labels of the side
  have hcu : ∀ j, (endCorner D.1 D.2.1 (i, b) j : ℕ) ∈ u := fun j =>
    label_mem_of_ne_zero hxu (by
      rw [hx, Prism.corner, Prism.weighted_corner hinj]
      have h0 := TriangleDisc.weight_nonneg_iff.2 (le_refl ‖(z : ℂ)‖) j
      simp only [TriangleDisc.weight] at h0 ⊢
      intro h
      linarith)
  have hR' := isTetrahedronList_bandedList hP hB
  obtain ⟨hinc, h3, -, hone⟩ := (mem_sideList_iff hR').1 hu
  have hus : ∀ a ∈ u, ∃ j, (endCorner D.1 D.2.1 (i, b) j : ℕ) = a := fun a ha => by
    have hcard : (Finset.univ.image fun j => (endCorner D.1 D.2.1 (i, b) j : ℕ)) = u.toFinset := by
      refine Finset.eq_of_subset_of_card_le (fun a ha => ?_) ?_
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ha
        exact List.mem_toFinset.2 (hcu j)
      · rw [Finset.card_image_of_injective _ fun j j' h => hinj (Fin.ext h)]
        simpa [h3] using u.toFinset_card_le
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (hcard.ge (List.mem_toFinset.2 ha))
    exact ⟨j, hj⟩
  obtain ⟨hval, -⟩ := isBands_facts hP hB
  -- a tetrahedron of the list and one of the prism lie over it
  obtain ⟨M, w, hM, -, hw, hset, -⟩ := exists_endMember hP hB (i, b)
  have hMF : ∀ v : Fin (D.1.1 + 1), (v : ℕ) ∈ M ↔
      v ∈ insert w (Finset.univ.image (endCorner D.1 D.2.1 (i, b))) := fun v => by
    rw [← hset]; simp
  obtain ⟨t, j₀, ht, ht₀, hte, hj₀⟩ : ∃ (t : List ℕ) (j₀ : Fin 6), t ∈ prism (D.2.1[i]) ∧
      (D.2.1[i]).getD j₀ 0 ∈ t ∧ (∀ j, (D.2.1[i]).getD (endPlace b j) 0 ∈ t) ∧
      ∀ j, endPlace b j ≠ j₀ := by
    cases b
    · exact ⟨_, 5, List.mem_cons_self, by simp, fun j => by fin_cases j <;> simp [endPlace],
        by decide⟩
    · exact ⟨_, 0, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), by simp,
        fun j => by fin_cases j <;> simp [endPlace], by decide⟩
  obtain ⟨m, hm⟩ := Finset.card_eq_one.1 hone
  have hle : ∀ v : Fin (D.1.1 + 1), (v : ℕ) ≤ D.1.1 := fun v => Nat.le_of_lt_succ v.2
  have hMm : sortLabels D.1.1 M = m := Finset.mem_singleton.1 (hm ▸ mem_membersOver.2
    ⟨mem_tetraList_bandedList.2 (.inl (mem_tetraList.2 ⟨M, hM, rfl⟩)), fun a ha => by
      obtain ⟨j, rfl⟩ := hus a ha
      exact mem_sortLabels.2 ⟨hle _, (hMF _).2
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))⟩⟩)
  have htm : sortLabels D.1.1 t = m := Finset.mem_singleton.1 (hm ▸ mem_membersOver.2
    ⟨mem_tetraList_bandedList.2 (.inr ⟨D.2.1[i], List.getElem_mem i.2, t, ht, rfl⟩),
      fun a ha => by
        obtain ⟨j, rfl⟩ := hus a ha
        exact mem_sortLabels.2 ⟨hle _, (hval i (endPlace b j)).1 ▸ hte j⟩⟩)
  have h₀ : (corner D.1 D.2.1 i j₀ : ℕ) ∈ sortLabels D.1.1 M :=
    hMm.trans htm.symm ▸ mem_sortLabels.2 ⟨hle _, (hval i j₀).1 ▸ ht₀⟩
  rcases Finset.mem_insert.1 ((hMF _).1 (mem_sortLabels.1 h₀).2) with h | h
  · exact hw i j₀ h
  · obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h
    exact hj₀ j (corner_injective' hP hB i hj)

include hP hB hR in
/-- **A point of a prism is on the boundary exactly over the rim.** -/
theorem prismMap_mem_boundary_iff (i : Fin D.2.1.length) (z : Disc) (s : Icc (0 : ℝ) 1) :
    prismMap hP hB (i, z, s) ∈ manifoldBoundary 3 (tetrahedraSpace (bandedList D)) ↔
      ‖(z : ℂ)‖ = 1 := by
  have hin : ∀ s : Icc (0 : ℝ) 1, (s : ℝ) ∈ Ioo (0 : ℝ) 1 →
      (prismMap hP hB (i, z, s) ∈ manifoldBoundary 3 (tetrahedraSpace (bandedList D)) ↔
        ‖(z : ℂ)‖ = 1) := fun s hs => by
    obtain ⟨t, ht⟩ := level_facts.2.2.1.ge hs
    rw [show prismMap hP hB (i, z, s) = (bandedDiscs hP hB).band (i, z, t) from
      Subtype.ext (show bandPoint D.1 D.2.1 i z s = bandPoint D.1 D.2.1 i z (level t) by rw [ht])]
    exact (bandedDiscs hP hB).band_mem_boundary (i, z, t)
  constructor
  · intro h
    by_cases hs : (s : ℝ) ∈ Ioo (0 : ℝ) 1
    · exact (hin s hs).1 h
    obtain ⟨b, hb⟩ : ∃ b : Bool, (s : ℝ) = if b then 1 else 0 := by
      rcases s.2.1.eq_or_lt with h0 | h0
      · exact ⟨false, h0.symm⟩
      · exact ⟨true, le_antisymm s.2.2 (not_lt.1 fun h1 => hs ⟨h0, h1⟩)⟩
    refine norm_eq_one_of_end_mem_boundary hP hB hR i b ?_ h
    show bandPoint D.1 D.2.1 i z s = _
    rw [hb]
    exact bandPoint_end D.1 D.2.1 (i, b) (norm_disc_le z)
  · intro hz
    let f : ℝ → tetrahedraSpace (bandedList D) := fun r =>
      prismMap hP hB (i, z, projIcc 0 1 zero_le_one r)
    have hcl : IsClosed (f ⁻¹' manifoldBoundary 3 (tetrahedraSpace (bandedList D))) :=
      Canon.isClosed_manifoldBoundary.preimage ((continuous_prismMap hP hB).comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_projIcc)))
    have hsub : Ioo (0 : ℝ) 1 ⊆ f ⁻¹' manifoldBoundary 3 (tetrahedraSpace (bandedList D)) :=
      fun r hr => (hin _ (by rwa [projIcc_of_mem _ (Ioo_subset_Icc_self hr)])).2 hz
    have h : (s : ℝ) ∈ f ⁻¹' manifoldBoundary 3 (tetrahedraSpace (bandedList D)) := by
      refine hcl.closure_subset_iff.2 hsub ?_
      rw [closure_Ioo zero_ne_one]
      exact s.2
    simpa only [mem_preimage, f, projIcc_val] using h

include hP hB hR in
/-- **A colour holds the segment of a prism through each of its points.** -/
theorem prismMap_mem_colourSet (b : Fin (colourComponents D).length) {i : Fin D.2.1.length}
    {z : Disc} {s s' : Icc (0 : ℝ) 1} (h : prismMap hP hB (i, z, s) ∈ colourSet D b) :
    prismMap hP hB (i, z, s') ∈ colourSet D b := by
  have hc := isBoundaryColouring_colourSet hR
  have hz := (prismMap_mem_boundary_iff hP hB hR i z s).1 (hc.iUnion_eq.le (mem_iUnion.2 ⟨b, h⟩))
  refine hc.subset_of_isPreconnected (isPreconnected_range (f := fun r => prismMap hP hB (i, z, r))
    ((continuous_prismMap hP hB).comp (continuous_const.prodMk
      (continuous_const.prodMk continuous_id)))) ?_ (mem_range_self s) h (mem_range_self s')
  rintro _ ⟨r, rfl⟩
  exact (prismMap_mem_boundary_iff hP hB hR i z r).2 hz

include hP hB hR in
/-- **A colour is a colour of the cut along the middle discs.** -/
theorem isCutColour_colourSet (b : Fin (colourComponents D).length) :
    IsCutColour (middleCut hP hB) (colourSet D b) := by
  have hc := isBoundaryColouring_colourSet hR
  have hplanar : ∀ x : colourSet D b, Surface.IsPlanarAt x := hc.isPlanarAt hR.toOther
  choose c hmem using hplanar
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (colourSet D b) :=
    { atlas := range c, chartAt := c, mem_chart_source := hmem, chart_mem_atlas := mem_range_self }
  have hlpc : LocallyPathConnectedSpace (colourSet D b) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  refine ⟨hc.isClosed b, ?_, hlpc,
    Canon.exists_nhds_loops_nullhomotopic_of_model 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
    fun s t => ?_, fun s s' hs hs' hj => ?_⟩
  · have hne : (colourSet D b).Nonempty := by
      obtain ⟨r, hr, hb⟩ := exists_colourComponent b
      rw [← Set.image_nonempty (f := Subtype.val),
        image_colourSet (mem_of_mem_componentStarts hr) hb]
      exact (NormalSurfaces.Haken.isConnected_componentList
        (d := (D.1.1, sideList (bandedList D))) (fun u hu => by
          obtain ⟨-, h3, hle, -⟩ := (mem_sideList_iff (isTetrahedronList_bandedList hP hB)).1 hu
          exact ⟨fun h => by simp [h] at h3, hle⟩) (mem_of_mem_componentStarts hr)).nonempty
    have : ConnectedSpace (colourSet D b) := isConnected_iff_connectedSpace.1
      ⟨hne, isPreconnected_colourSet (isTetrahedronList_bandedList hP hB) b⟩
    exact isPathConnected_iff_pathConnectedSpace.2 (pathConnectedSpace_iff_connectedSpace.2 this)
  · obtain ⟨q, hq⟩ : ∃ q, (bandedDiscs hP hB).isEmbedding_discs.toHomeomorph q = s :=
      ⟨_, (bandedDiscs hP hB).isEmbedding_discs.toHomeomorph.apply_symm_apply s⟩
    subst hq
    show (bandedDiscs hP hB).band ((_ : Fin D.2.1.length × Disc).1, _, t) ∈ _ ↔ _
    rw [Homeomorph.symm_apply_apply]
    exact ⟨fun h => prismMap_mem_colourSet hP hB hR b h,
      fun h => prismMap_mem_colourSet hP hB hR b h⟩
  · obtain ⟨⟨i, z⟩, hq⟩ := s.2
    obtain ⟨⟨i', z'⟩, hq'⟩ := s'.2
    replace hq : (bandedDiscs hP hB).band (i, z, 0) = (s : tetrahedraSpace (bandedList D)) := hq
    replace hq' : (bandedDiscs hP hB).band (i', z', 0) =
        (s' : tetrahedraSpace (bandedList D)) := hq'
    obtain ⟨γ, hγ⟩ := hj
    let γ' : C(unitInterval, Fin (bandedDiscs hP hB).num) :=
      ⟨fun r => ((bandedDiscs hP hB).isEmbedding_discs.toHomeomorph.symm ⟨γ r, hγ r⟩).1,
        continuous_fst.comp ((Homeomorph.continuous _).comp (γ.continuous.subtype_mk _))⟩
    have hend : ∀ (r : unitInterval) (k : Fin (bandedDiscs hP hB).num) (v : Disc),
        (bandedDiscs hP hB).band (k, v, 0) = γ r → γ' r = k := fun r k v h => by
      have he : (bandedDiscs hP hB).isEmbedding_discs.toHomeomorph.symm ⟨γ r, hγ r⟩ = (k, v) :=
        (Homeomorph.symm_apply_eq _).2 (Subtype.ext h.symm)
      exact congrArg Prod.fst he
    obtain rfl : i = i' := by
      rw [← hend 0 i z (hq.trans γ.source.symm), ← hend 1 i' z' (hq'.trans γ.target.symm)]
      exact (isPreconnected_range γ'.continuous).subsingleton (mem_range_self _) (mem_range_self _)
    have hzb : (bandedDiscs hP hB).band (i, z, 0) ∈ colourSet D b := by rw [hq]; exact hs
    have hzb' : (bandedDiscs hP hB).band (i, z', 0) ∈ colourSet D b := by rw [hq']; exact hs'
    have hrim : ∀ {v : Disc}, (bandedDiscs hP hB).band (i, v, 0) ∈ colourSet D b →
        ‖(v : ℂ)‖ = 1 := fun {v} hv => ((bandedDiscs hP hB).band_mem_boundary (i, v, 0)).1
      (hc.iUnion_eq.le (mem_iUnion.2 ⟨b, hv⟩))
    obtain ⟨δ, hδ⟩ := (isPathConnected_sphere (by simp) (0 : ℂ) zero_le_one).joinedIn (z : ℂ)
      (mem_sphere_zero_iff_norm.2 (hrim hzb)) (z' : ℂ) (mem_sphere_zero_iff_norm.2 (hrim hzb'))
    let w : C(unitInterval, Disc) :=
      ⟨fun r => ⟨δ r, sphere_subset_closedBall (hδ r)⟩, δ.continuous.subtype_mk _⟩
    have hw0 : w 0 = z := Subtype.ext δ.source
    have hw1 : w 1 = z' := Subtype.ext δ.target
    let η : Path (s : tetrahedraSpace (bandedList D)) s' :=
      { toFun := fun r => (bandedDiscs hP hB).band (i, w r, 0)
        continuous_toFun := (bandedDiscs hP hB).isOpenEmbedding.continuous.comp
          (continuous_const.prodMk (w.continuous.prodMk continuous_const))
        source' := by rw [hw0, hq]
        target' := by rw [hw1, hq'] }
    have hbase := ((bandedDiscs hP hB).band_mem_iff hc (p := (i, z, 0)) (hrim hzb)).1 hzb
    have hcol : ∀ r, (bandedDiscs hP hB).band (i, w r, 0) ∈ colourSet D b := fun r =>
      ((bandedDiscs hP hB).band_mem_iff hc (p := (i, w r, 0))
        (mem_sphere_zero_iff_norm.1 (hδ r))).2 hbase
    exact ⟨η, fun r => ⟨hcol r, (i, w r), rfl⟩⟩

include hR in
/-- The space of a banded list has small loops that are null. -/
theorem exists_loops_null (x : tetrahedraSpace (bandedList D)) :
    ∃ N ∈ 𝓝 x, ∀ (a : tetrahedraSpace (bandedList D)) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a) := by
  choose e he using hR.toOther.exists_chart
  let _ : ChartedSpace (EuclideanHalfSpace 3) (tetrahedraSpace (bandedList D)) :=
    { atlas := range e, chartAt := e, mem_chart_source := he, chart_mem_atlas := mem_range_self }
  exact Canon.exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3) x

end LowDimensionalTopology.DiscDatum
