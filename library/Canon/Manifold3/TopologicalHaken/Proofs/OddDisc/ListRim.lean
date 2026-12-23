/-
The test for discs with rim off marked lines, on a list and its tower of double covers.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.CoverTest.ListedRim
import Canon.Manifold3.TopologicalHaken.Proofs.OddDisc.ListDisc

/-!
# The rim test of a listed manifold

A disc found by the rim test has its rim in the boundary without the marked lines, so this part of
the boundary is not injective on fundamental groups.  The part over it in a double cover is marked
by the pairs over the pairs, so the same holds for discs found in the tower.

## Main definitions and results

* `NormalSurfaces.Haken.markedTowerList`, `NormalSurfaces.Haken.isPassingRim`.
* `NormalSurfaces.Haken.not_isPi1Injective_openRim_of_listRimTest`.
* `NormalSurfaces.Haken.isPassingRim_of_isPi1Injective`: an injective open rim passes.
-/

open Set Topology Canon Canon.TetraComplex Canon.TetraComplex.Pattern Manifold3

namespace NormalSurfaces.Haken

/-- A list with marked pairs, and its tower of double covers with the pairs over them. -/
def markedTowerList (d : ℕ × List (List ℕ)) (z : List (ℕ × ℕ)) :
    List ((ℕ × List (List ℕ)) × List (ℕ × ℕ)) :=
  (d, z) :: (cocycleList d).flatMap fun s => (coverList d s, coverPairs z) ::
    (cocycleList (coverList d s)).map fun t =>
      (coverList (coverList d s) t, coverPairs (coverPairs z))

/-- No space of the marked tower has a disc with rim off its lines. -/
def isPassingRim (d : ℕ × List (List ℕ)) (z : List (ℕ × ℕ)) : Bool :=
  !(markedTowerList d z).any fun q => listRimTest q.1 q.2

/-- A member of the marked tower is the list, a cover, or a cover of a cover. -/
theorem mem_markedTowerList {d : ℕ × List (List ℕ)} {z : List (ℕ × ℕ)}
    {q : (ℕ × List (List ℕ)) × List (ℕ × ℕ)} :
    q ∈ markedTowerList d z ↔ q = (d, z) ∨ ∃ s ∈ cocycleList d,
      q = (coverList d s, coverPairs z) ∨ ∃ t ∈ cocycleList (coverList d s),
        q = (coverList (coverList d s) t, coverPairs (coverPairs z)) := by
  simp only [markedTowerList, List.mem_cons, List.mem_flatMap, List.mem_map, eq_comm (a := q)]

/-- Without the pairs the marked tower is the tower. -/
theorem map_fst_markedTowerList (d : ℕ × List (List ℕ)) (z : List (ℕ × ℕ)) :
    (markedTowerList d z).map Prod.fst = towerList d := by
  simp [markedTowerList, towerList, List.map_flatMap, Function.comp_def]

/-- The spaces of the marked tower lie in the tower. -/
theorem fst_mem_towerList {d : ℕ × List (List ℕ)} {z : List (ℕ × ℕ)}
    {q : (ℕ × List (List ℕ)) × List (ℕ × ℕ)} (hq : q ∈ markedTowerList d z) :
    q.1 ∈ towerList d :=
  map_fst_markedTowerList d z ▸ List.mem_map_of_mem hq

/-- A side passes when the rim test fails on the whole marked tower. -/
theorem isPassingRim_iff {d : ℕ × List (List ℕ)} {z : List (ℕ × ℕ)} :
    isPassingRim d z = true ↔ ∀ q ∈ markedTowerList d z, listRimTest q.1 q.2 = false := by
  simp [isPassingRim, List.any_eq_false]

/-- The rim test of a tower is computable. -/
theorem computable_isPassingRim : Computable₂ isPassingRim := by
  have h0 : Primrec fun q : ((ℕ × List (List ℕ)) × List (ℕ × ℕ)) × List ℕ => q.1.1 :=
    Primrec.fst.comp Primrec.fst
  have hz : Primrec fun q : ((ℕ × List (List ℕ)) × List (ℕ × ℕ)) × List ℕ => coverPairs q.1.2 :=
    primrec_coverPairs.comp (Primrec.snd.comp Primrec.fst)
  have hc : Primrec fun q : ((ℕ × List (List ℕ)) × List (ℕ × ℕ)) × List ℕ =>
      coverList q.1.1 q.2 := primrec_coverList.comp h0 Primrec.snd
  have htow : Primrec₂ markedTowerList :=
    Primrec.list_cons.comp Primrec.id (Primrec.list_flatMap
      (primrec_cocycleList.comp Primrec.fst)
      (Primrec.list_cons.comp (Primrec.pair hc hz) (Primrec.list_map (primrec_cocycleList.comp hc)
        (Primrec.pair (primrec_coverList.comp (hc.comp Primrec.fst) Primrec.snd)
          (primrec_coverPairs.comp (hz.comp Primrec.fst))).to₂)).to₂)
  exact (Primrec.not.comp (primrec_list_any htow (primrec_listRimTest.comp
    (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂)).to_comp

variable {d : ℕ × List (List ℕ)} {z : List (ℕ × ℕ)}

/-- A normal surface whose coordinates put no point on the avoided edges misses the marked
lines. -/
theorem notMem_avoidedLines_of_normalSurface (hd : IsTetrahedronList d)
    {hK : (listTriangulation d).tetraComplex.IsPseudoManifold}
    {v : Finset (Fin (usedLabels d).length) → Finset (Fin (usedLabels d).length) → ℕ}
    {hv : (listTriangulation d).tetraComplex.IsAdmissible v}
    (hoff : ∀ e ∈ listAvoided d z, (ofVector hK hv).count e = 0)
    {D : Set (tetrahedraSpace d)}
    (hD : (listTriangulation d).IsNormalSurfaceWithCoordinates D (Triangulation.onDiscTypes v))
    {p : tetrahedraSpace d} (hp : p ∈ D) :
    (p : Fin (d.1 + 1) → ℝ) ∉ avoidedLines (d.1 + 1) z := by
  classical
  rintro ⟨⟨a, b⟩, hab, hsupp⟩
  set T := listTriangulation d
  set y := T.homeo.symm p with hy
  obtain ⟨s, hs, hys⟩ : ∃ s ∈ T.simplicesOfDim 3, (y : Fin _ → ℝ) ∈ closedSimplex s := by
    obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 y.2
    obtain ⟨q, hq, htq⟩ : ∃ q ∈ T.simplicesOfDim 3, t ⊆ q :=
      let ⟨_, l, hl, hsub⟩ := ht
      ⟨_, (mem_tets_listTriangulation hd).2 ⟨l, hl, rfl⟩, hsub⟩
    exact ⟨q, hq, hyt.1, fun i hi => hyt.2 i fun h => hi (htq h)⟩
  obtain ⟨E, hE, -, hun⟩ := hD.exists_discs s hs
  have hmem : (y : Fin _ → ℝ) ∈ ⋃ i, E i :=
    hun ▸ ⟨⟨y, by rw [mem_preimage, hy, T.homeo.apply_symm_apply]; exact hp, rfl⟩, hys⟩
  obtain ⟨⟨⟨τ, hτ⟩, k⟩, hk⟩ := mem_iUnion.1 hmem
  obtain ⟨h, hh, hEeq⟩ := hE ⟨⟨τ, hτ⟩, k⟩
  rw [hEeq] at hk
  obtain ⟨x, hx, hxy⟩ := hk
  set t : Finset (Fin T.numVertices) := {i ∈ s | (labelAt i : ℕ) = a ∨ (labelAt i : ℕ) = b}
  have hyt : (y : Fin _ → ℝ) ∈ closedSimplex t := ⟨hys.1, fun i hi => by
    by_contra hne
    refine hi (Finset.mem_filter.2 ⟨by_contra fun his => hne (hys.2 i his), hsupp _ ?_⟩)
    rwa [← spreadWeights_labelAt (y : Fin _ → ℝ) i, ← coe_homeo_listTriangulation y,
      hy, T.homeo.apply_symm_apply] at hne⟩
  subst hτ
  have hxt : x.1 ∈ closedSimplex t := by
    refine (hh t (Finset.filter_subset _ _) x).1 ?_
    rw [show ((h x).1 : Fin _ → ℝ) = y from hxy]
    exact hyt
  have hsum : ∑ i ∈ τ.part ∩ t, x.1 i = 1 / 2 := by
    rw [← hx]
    exact Finset.sum_subset Finset.inter_subset_left fun i hi hit =>
      hxt.2 i fun h => hit (Finset.mem_inter.2 ⟨hi, h⟩)
  have hone : ∑ i ∈ t, x.1 i = 1 := by
    rw [← hxt.1.2]
    exact Finset.sum_subset (Finset.subset_univ t) fun i _ hi => hxt.2 i hi
  have hcount : t.card ≤ 2 := by
    refine le_trans ?_ (Finset.card_le_two (a := a) (b := b))
    exact Finset.card_le_card_of_injOn (fun i => (labelAt i : ℕ))
      (fun i hi => by simpa using (Finset.mem_filter.1 hi).2)
      fun i _ j _ h => strictMono_labelAt.injective (Fin.ext h)
  have hpart : (τ.part ∩ t).card = 1 ∧ t.card = 2 := by
    have h1 : (τ.part ∩ t).Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty.1 hne] at hsum
      simp at hsum
    have h2 : τ.part ∩ t ≠ t := fun e => by
      rw [e, hone] at hsum
      norm_num at hsum
    have h3 := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.2 ⟨Finset.inter_subset_right, h2⟩)
    have h4 := Finset.card_pos.2 h1
    omega
  have hte : t ∈ listAvoided d z := by
    obtain ⟨i, j, hij, htij⟩ := Finset.card_eq_two.1 hpart.2
    have hi : i ∈ t := htij ▸ Finset.mem_insert_self i _
    have hj : j ∈ t := htij ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
    have hne : (labelAt i : ℕ) ≠ labelAt j := fun e => hij
      (strictMono_labelAt.injective (Fin.ext e))
    have key : ∀ i j : Fin (usedLabels d).length, (labelAt i : ℕ) = a → (labelAt j : ℕ) = b →
        ((i : ℕ), (j : ℕ)) ∈ compactPairs d z := fun i j e e' =>
      List.mem_map.2 ⟨(a, b), hab, by rw [← e, ← e', idxOf_labelAt, idxOf_labelAt]⟩
    rcases (Finset.mem_filter.1 hi).2 with e | e <;> rcases (Finset.mem_filter.1 hj).2 with e' | e'
    · exact absurd (e.trans e'.symm) hne
    · exact mem_avoidedEdges.2 ⟨i, j, hij, key i j e e', htij⟩
    · exact mem_avoidedEdges.2 ⟨j, i, hij.symm, key j i e' e, htij.trans (Finset.pair_comm i j)⟩
    · exact absurd (e.trans e'.symm) hne
  have hs' : τ.tetrahedron ∈ T.tetraComplex.tets := hs
  have hedge : t ∈ T.tetraComplex.edges :=
    T.tetraComplex.mem_edges.2 ⟨_, hs', Finset.filter_subset _ _, hpart.2⟩
  have h0 := hoff t hte
  rw [count_ofVector hK hv hedge] at h0
  have hle : v τ.tetrahedron τ.part ≤ crossing v τ.tetrahedron t :=
    Finset.single_le_sum (f := fun U => v τ.tetrahedron U) (fun _ _ => Nat.zero_le _)
      (Finset.mem_filter.2 ⟨τ.part_mem_discParts, hpart.1⟩)
  have hle' : crossing v τ.tetrahedron t ≤ T.tetraComplex.edgeWeight v t :=
    Finset.le_sup (f := fun s => crossing v s t)
      (Finset.mem_filter.2 ⟨hs', Finset.filter_subset _ _⟩)
  have hpos : 0 < Triangulation.onDiscTypes v τ := k.pos
  simp only [Triangulation.onDiscTypes] at hpos
  omega

/-- **A found disc shows that the open rim is not injective.** -/
theorem not_isPi1Injective_openRim_of_listRimTest (hd : IsTetrahedronList d)
    (hX : IsOrientableManifold 3 (tetrahedraSpace d)) (ht : listRimTest d z = true) :
    ¬ IsPi1Injective (openRim d z) := by
  classical
  have hK := isPseudoManifold_listTriangulation hX
  obtain ⟨w, hw, v, hv, hP, hc, hoff⟩ := exists_of_listRimTest hd hK ht
  have := compactSpace_tetrahedraSpace (d := d)
  have : Nonempty (tetrahedraSpace d) := by
    obtain ⟨x, hx⟩ := hc.1
    obtain ⟨t, ht, -⟩ := (TetraComplex.mem_edges _).1 ((ofVector hK hv).mem_edges x hx)
    obtain ⟨-, hfaces, -⟩ := Finset.mem_filter.1 ht
    obtain ⟨i, hi⟩ := ((listTriangulation d).complex.isRelLowerSet_faces hfaces).1
    exact ⟨(listTriangulation d).homeo ⟨_, mem_iUnion₂.2 ⟨_, hfaces, single_mem_stdSimplex ℝ i,
      fun u hu => Pi.single_eq_of_ne (fun h : u = i => hu (h ▸ hi)) 1⟩⟩⟩
  obtain ⟨θ, hθ, h0, hroot⟩ :=
    exists_root_of_boundaryCocycle (T := listTriangulation d) hX hX.1 hw
  obtain ⟨D, hD, hDv⟩ := Triangulation.exists_normal_disc hX.1 hK hθ h0 hroot v hv hP hc
  exact not_isPi1Injective_of_isSpanningDisc_subset hD sdiff_subset fun p hp =>
    ⟨hp.2, notMem_avoidedLines_of_normalSurface hd hoff hDv hp.1⟩

/-- The open rim over an open rim in a double cover. -/
theorem exists_isCoveringMap_openRim (hd : IsTetrahedronList d) {s : List ℕ}
    (hs : isCocycleList d s = true) :
    ∃ p : tetrahedraSpace (coverList d s) → tetrahedraSpace d, IsCoveringMap p ∧
      openRim (coverList d s) (coverPairs z) = p ⁻¹' openRim d z ∧
      (∀ y : tetrahedraSpace (coverList d s), (y : Fin ((coverList d s).1 + 1) → ℝ) ∈
          avoidedLines ((coverList d s).1 + 1) (coverPairs z) ↔
        (p y : Fin (d.1 + 1) → ℝ) ∈ avoidedLines (d.1 + 1) z) := by
  obtain ⟨p, hp, -, hval⟩ := exists_isCoveringMap_coverList hd hs
  refine ⟨p, hp, ?_, fun y => mem_avoidedLines_coverList y.2 (hval y)⟩
  rw [openRim, openRim, preimage_sdiff, ← manifoldBoundary_eq_preimage (n := 3) hp]
  ext y
  exact and_congr_right fun _ => not_congr (mem_avoidedLines_coverList y.2 (hval y))

/-- An injective open rim is inherited by the marked tower. -/
theorem isPi1Injective_openRim_of_mem_markedTowerList (hd : IsTetrahedronList d)
    {q : (ℕ × List (List ℕ)) × List (ℕ × ℕ)} (hq : q ∈ markedTowerList d z)
    (h : IsPi1Injective (openRim d z)) : IsPi1Injective (openRim q.1 q.2) := by
  have step : ∀ {d : ℕ × List (List ℕ)} {z : List (ℕ × ℕ)} {s : List ℕ}, IsTetrahedronList d →
      s ∈ cocycleList d → IsPi1Injective (openRim d z) →
        IsPi1Injective (openRim (coverList d s) (coverPairs z)) := fun hd hs h => by
    obtain ⟨p, hp, he, -⟩ := exists_isCoveringMap_openRim hd (List.mem_filter.1 hs).2
    rw [he]
    exact isPi1Injective_preimage hp h
  rcases mem_markedTowerList.1 hq with rfl | ⟨s, hs, rfl | ⟨t, ht, rfl⟩⟩
  exacts [h, step hd hs h, step (isTetrahedronList_coverList hd s) ht (step hd hs h)]

/-- **An injective open rim passes.** -/
theorem isPassingRim_of_isPi1Injective (hd : IsTetrahedronList d)
    (hX : IsOrientableManifold 3 (tetrahedraSpace d)) (h : IsPi1Injective (openRim d z)) :
    isPassingRim d z = true :=
  isPassingRim_iff.2 fun _ hq => Bool.eq_false_iff.2 fun ht =>
    not_isPi1Injective_openRim_of_listRimTest
      (isTetrahedronList_of_mem_towerList hd (fst_mem_towerList hq))
      (isOrientableManifold_of_mem_towerList hd hX (fst_mem_towerList hq)) ht
      (isPi1Injective_openRim_of_mem_markedTowerList hd hq h)

end NormalSurfaces.Haken
