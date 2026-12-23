/-
Odd rims in listed covers.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.CoverTest.AvoidedLines
import Canon.Manifold3.TopologicalHaken.Proofs.CoverTest.OddRim
import Canon.Manifold3.TopologicalHaken.Proofs.CoverTest.Tower
import Canon.Manifold3.TopologicalHaken.Proofs.OddDisc.DiscListed

/-!
# Odd rims in listed covers

A compressible boundary of a listed manifold gives a disc with odd rim in the list or in the listed
cover of every cocycle with one class on the boundary.  Such a disc lifts to every further listed
cover, and it leaves an odd pattern on the used labels.

## Main results

* `NormalSurfaces.Haken.exists_hasOddRim_or_class_off`, with the case `exists_hasOddRim_or_class`
  of no marked line.
* `NormalSurfaces.Haken.hasOddRim_coverList`.
* `NormalSurfaces.Haken.exists_oddPattern_listTriangulation`.
-/

open Set Topology Geometry Canon Canon.TriangleSurface Manifold3

namespace NormalSurfaces.Haken

variable {d : ℕ × List (List ℕ)} {s : List ℕ}

/-- The space of a listed manifold is a polyhedral manifold. -/
theorem isPLManifoldSet_tetrahedraSpace
    (hM : IsTopologicalManifoldWithBoundary 3 (tetrahedraSpace d)) :
    IsPLManifoldSet 3 (tetrahedraSpace d) := by
  have hsp : (spanComplex (memberSets d)).space = tetrahedraSpace d := space_spanComplex_members
  exact hsp ▸ isPLManifoldSet_of_isTopologicalManifoldWithBoundary finite_faces_spanComplex
    (hM.of_homeomorph (Homeomorph.setCongr hsp.symm))

/-- Every cocycle of the complex of a list is a listed one. -/
theorem exists_bitVector_eq (hd : IsTetrahedronList d)
    {c : (Fin (d.1 + 1) → ℝ) → (Fin (d.1 + 1) → ℝ) → ZMod 2}
    (hc : IsEdgeCocycle (spanComplex (memberSets d)) c) :
    ∃ s ∈ cocycleList d, ∀ x ∈ unitVertices (d.1 + 1), ∀ y ∈ unitVertices (d.1 + 1),
      bitVector d s x y = c x y := by
  classical
  obtain ⟨s, hs, hbit⟩ := exists_mem_cocycleList (c := d)
    (fun l hl v hv => ((hd l hl).2.2 v hv).2) (fun u v => c (unitVertex u) (unitVertex v))
    fun l hl u v w hu hv hw => by
      refine hc _ ⟨Finset.univ.filter fun a : Fin (d.1 + 1) => (a : ℕ) ∈ l,
        ⟨⟨u, by simpa using hu⟩, _, ⟨l, hl, rfl⟩, subset_rfl⟩, rfl⟩ _ ?_ _ ?_ _ ?_ <;>
        exact Finset.mem_map_of_mem _ (by simpa)
  refine ⟨s, hs, fun x hx y hy => ?_⟩
  obtain ⟨u, -, rfl⟩ := Finset.mem_map.1 hx
  obtain ⟨v, -, rfl⟩ := Finset.mem_map.1 hy
  rw [bitVector_unitVertex, hbit]

/-- No line is marked without pairs. -/
theorem avoidedLines_nil (N : ℕ) : avoidedLines N [] = ∅ := by
  ext x
  simp [avoidedLines]

/-- The disc of the double cover is one of the listed cover. -/
theorem hasOddRim_coverList_of_listCover (hd : IsTetrahedronList d)
    (hX : IsOrientableManifold 3 (tetrahedraSpace d)) (hs : isCocycleList d s = true)
    {z : List (ℕ × ℕ)}
    (h : HasOddRim (listCover hs).space {w | w.1 ∈ avoidedLines (d.1 + 1) z}) :
    HasOddRim (tetrahedraSpace (coverList d s))
      (avoidedLines ((coverList d s).1 + 1) (coverPairs z)) := by
  have hsp : (spanComplex (memberSets d)).space = tetrahedraSpace d := space_spanComplex_members
  obtain ⟨hW, -⟩ := DoubleCover.isPLManifoldSet_and_plBoundary (n := 3)
    (isEdgeCocycle_bitVector hs) subset_unitVertices finite_faces_spanComplex
    (hsp ▸ isPLManifoldSet_tetrahedraSpace hX.1)
  have himg := image_coverCoord_space hd hs
  rw [← himg]
  exact h.image hW ((finite_faces_listCover hs).isCompact_biUnion fun t _ =>
    t.finite_toSet.isCompact_convexHull ℝ)
    (himg.symm ▸ isPLManifoldSet_tetrahedraSpace (isOrientableManifold_coverList hd hs hX).1)
    (isPiecewiseAffineOn_continuousAffineMap (coverCoord d s).toContinuousAffineMap _)
    (injOn_coverCoord hs) fun w hw hA =>
      (mem_avoidedLines_coverList (himg.subset (mem_image_of_mem _ hw)) fun v => by
        rw [coverCoord_apply, coverCoord_apply]
        exact fst_eq_add hs hw v).1 hA

/-- **A disc with odd rim off marked lines lifts to every listed cover.** -/
theorem hasOddRim_coverList_off (hd : IsTetrahedronList d)
    (hX : IsOrientableManifold 3 (tetrahedraSpace d)) (hs : isCocycleList d s = true)
    {z : List (ℕ × ℕ)} (h : HasOddRim (tetrahedraSpace d) (avoidedLines (d.1 + 1) z)) :
    HasOddRim (tetrahedraSpace (coverList d s))
      (avoidedLines ((coverList d s).1 + 1) (coverPairs z)) := by
  have hsp : (spanComplex (memberSets d)).space = tetrahedraSpace d := space_spanComplex_members
  exact hasOddRim_coverList_of_listCover hd hX hs ((hsp.symm ▸ h :
    HasOddRim (spanComplex (memberSets d)).space (avoidedLines (d.1 + 1) z)).doubleCover
      (isEdgeCocycle_bitVector hs) subset_unitVertices finite_faces_spanComplex
      (hsp ▸ isPLManifoldSet_tetrahedraSpace hX.1) fun _ _ hy => hy)

/-- **A disc with odd rim lifts to every listed cover.** -/
theorem hasOddRim_coverList (hd : IsTetrahedronList d)
    (hX : IsOrientableManifold 3 (tetrahedraSpace d)) (hs : isCocycleList d s = true)
    (h : HasOddRim (tetrahedraSpace d)) : HasOddRim (tetrahedraSpace (coverList d s)) :=
  avoidedLines_nil _ ▸
    hasOddRim_coverList_off hd hX hs (z := []) ((avoidedLines_nil (d.1 + 1)).symm ▸ h)

open scoped Classical in
/-- **A closed curve off marked lines of the boundary, null-homotopic in the whole and not in the
boundary, gives a disc with odd rim off them** in the list, or in the listed cover of every cocycle
with the class on the boundary of one which is not zero there. -/
theorem exists_hasOddRim_or_class_off (hd : IsTetrahedronList d)
    (hX : IsOrientableManifold 3 (tetrahedraSpace d)) {z : List (ℕ × ℕ)}
    {γ : C(Circle, manifoldBoundary 3 (tetrahedraSpace d))}
    (hγz : ∀ t, ((γ t).1 : Fin (d.1 + 1) → ℝ) ∉ avoidedLines (d.1 + 1) z)
    (hγ : ¬ γ.Nullhomotopic)
    (hnull : ((⟨Subtype.val, continuous_subtype_val⟩ :
      C(manifoldBoundary 3 (tetrahedraSpace d), tetrahedraSpace d)).comp γ).Nullhomotopic) :
    HasOddRim (tetrahedraSpace d) (avoidedLines (d.1 + 1) z) ∨
      ∃ c, IsEdgeCocycle (spanComplex (memberSets d)) c ∧
      (¬ ∃ φ : (Fin (d.1 + 1) → ℝ) → ZMod 2,
        ∀ t ∈ boundaryTriangles (topFaces (finite_faces_spanComplex (F := memberSets d)) 3),
          ∀ a ∈ t, ∀ b ∈ t, c a b = φ a + φ b) ∧
      ∀ s, isCocycleList d s = true → (∃ φ : (Fin (d.1 + 1) → ℝ) → ZMod 2,
        ∀ t ∈ boundaryTriangles (topFaces (finite_faces_spanComplex (F := memberSets d)) 3),
          ∀ a ∈ t, ∀ b ∈ t, bitVector d s a b = c a b + φ a + φ b) →
        HasOddRim (tetrahedraSpace (coverList d s))
          (avoidedLines ((coverList d s).1 + 1) (coverPairs z)) := by
  set K := spanComplex (memberSets d)
  have hsp : K.space = tetrahedraSpace d := space_spanComplex_members
  have hKX : IsPLManifoldSet 3 K.space := hsp ▸ isPLManifoldSet_tetrahedraSpace hX.1
  have : Nonempty (tetrahedraSpace d) := ⟨(γ 1).1⟩
  let e : K.space ≃ₜ tetrahedraSpace d := Homeomorph.setCongr hsp
  have hb : ∀ p : K.space, (p : Fin (d.1 + 1) → ℝ) ∈ plBoundary 3 K.space ↔
      e p ∈ manifoldBoundary 3 (tetrahedraSpace d) := fun p => by
    rw [mem_plBoundary_iff_mem_manifoldBoundary hKX p]
    exact OpenPartialHomeomorph.mem_manifoldBoundary_iff e.toOpenPartialHomeomorph (mem_univ p)
  let i : C(manifoldBoundary 3 (tetrahedraSpace d), plBoundary 3 K.space) :=
    ⟨fun p => ⟨e.symm p.1, (hb _).2 (by rw [e.apply_symm_apply]; exact p.2)⟩,
      (continuous_subtype_val.comp (e.symm.continuous.comp continuous_subtype_val)).subtype_mk _⟩
  let i' : C(plBoundary 3 K.space, manifoldBoundary 3 (tetrahedraSpace d)) :=
    ⟨fun p => ⟨e ⟨p.1, p.2.1⟩, (hb _).1 p.2⟩, (e.continuous.comp
      (continuous_subtype_val.subtype_mk fun p : plBoundary 3 K.space => p.2.1)).subtype_mk _⟩
  have hγ' : ¬ (i.comp γ).Nullhomotopic := fun h => hγ (by
    have := h.comp_right i'
    rwa [show i'.comp (i.comp γ) = γ from ContinuousMap.ext fun z =>
      Subtype.ext (e.apply_symm_apply (γ z).1)] at this)
  have hnull' : ((⟨Set.inclusion fun _ hp => hp.1, continuous_inclusion _⟩ :
      C(plBoundary 3 K.space, K.space)).comp (i.comp γ)).Nullhomotopic :=
    hnull.comp_right ⟨e.symm, e.symm.continuous⟩
  let ρ : (Fin (d.1 + 1) → ℝ) → tetrahedraSpace d := fun p =>
    if h : p ∈ tetrahedraSpace d then ⟨p, h⟩ else Classical.arbitrary _
  have hρ : ∀ p ∈ K.space, (ρ p : Fin (d.1 + 1) → ℝ) = p := fun p hp => by
    simp [ρ, dif_pos (hsp ▸ hp : p ∈ tetrahedraSpace d)]
  have hρc : ContinuousOn ρ K.space := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine e.continuous.congr fun p => Subtype.ext ?_
    exact (hρ p p.2).symm
  rcases exists_oddDisc_or_doubleCover finite_faces_spanComplex hKX hX hρc
    (fun p hp q hq h => by rw [← hρ p hp, ← hρ q hq, h])
    (isClosed_avoidedLines (d.1 + 1) z).isOpen_compl (γ := i.comp γ) hγz hγ' hnull'
    with h | ⟨c, hc, hne, hall⟩
  · refine Or.inl ?_
    rw [← hsp]
    exact h
  · refine Or.inr ⟨c, hc, hne, fun s hs hsame => ?_⟩
    exact hasOddRim_coverList_of_listCover hd hX hs
      (hall _ (isEdgeCocycle_bitVector hs) hsame _ subset_unitVertices)

/-- **A compressible boundary gives a disc with odd rim** in the list, or in the listed cover of
every cocycle with the class on the boundary of one which is not zero there. -/
theorem exists_hasOddRim_or_class (hd : IsTetrahedronList d)
    (hX : IsOrientableManifold 3 (tetrahedraSpace d))
    (hinj : ¬ IsPi1Injective (manifoldBoundary 3 (tetrahedraSpace d))) :
    HasOddRim (tetrahedraSpace d) ∨ ∃ c, IsEdgeCocycle (spanComplex (memberSets d)) c ∧
      (¬ ∃ φ : (Fin (d.1 + 1) → ℝ) → ZMod 2,
        ∀ t ∈ boundaryTriangles (topFaces (finite_faces_spanComplex (F := memberSets d)) 3),
          ∀ a ∈ t, ∀ b ∈ t, c a b = φ a + φ b) ∧
      ∀ s, isCocycleList d s = true → (∃ φ : (Fin (d.1 + 1) → ℝ) → ZMod 2,
        ∀ t ∈ boundaryTriangles (topFaces (finite_faces_spanComplex (F := memberSets d)) 3),
          ∀ a ∈ t, ∀ b ∈ t, bitVector d s a b = c a b + φ a + φ b) →
        HasOddRim (tetrahedraSpace (coverList d s)) := by
  classical
  obtain ⟨x, hx⟩ := not_forall.1 hinj
  obtain ⟨γ, -, hγ, hnull⟩ := exists_circleMap_of_not_injective _ hx
  rcases exists_hasOddRim_or_class_off hd hX (z := []) (fun t => by simp [avoidedLines_nil])
    hγ hnull with h | ⟨c, hc, hne, hall⟩
  · exact Or.inl (avoidedLines_nil (d.1 + 1) ▸ h)
  · refine Or.inr ⟨c, hc, hne, fun s hs hsame => ?_⟩
    have h := hall s hs hsame
    rwa [show coverPairs [] = [] from rfl, avoidedLines_nil] at h

/-- The weights read at the used labels. -/
noncomputable def readLabels (d : ℕ × List (List ℕ)) :
    (Fin (d.1 + 1) → ℝ) →L[ℝ] (Fin (usedLabels d).length → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (labelAt i)

/-- **A disc with odd rim off marked lines leaves an odd pattern on the used labels** without
points on the edges at the pairs, when their lines lie in the boundary. -/
theorem exists_oddPattern_listTriangulation_off
    (hM : IsTopologicalManifoldWithBoundary 3 (tetrahedraSpace d)) {z : List (ℕ × ℕ)}
    (hz : Subtype.val ⁻¹' avoidedLines (d.1 + 1) z ⊆ manifoldBoundary 3 (tetrahedraSpace d))
    (h : HasOddRim (tetrahedraSpace d) (avoidedLines (d.1 + 1) z)) :
    ∃ w : Fin (usedLabels d).length → Fin (usedLabels d).length → ZMod 2,
      (∀ F, (listTriangulation d).tetraComplex.IsBoundaryTriangle F →
        ∀ a ∈ F, ∀ b ∈ F, ∀ e ∈ F, w a b + w b e = w a e) ∧
      ∃ P : (listTriangulation d).tetraComplex.Pattern,
        P.IsOddSpanning ((listTriangulation d).tetraComplex.capEdges w) ∧
          ∀ e ∈ listAvoided d z, P.count e = 0 := by
  have hsp := (listTriangulation d).space_geometricComplex
  have himg : readLabels d '' tetrahedraSpace d = (listTriangulation d).geometricComplex.space := by
    rw [hsp]
    refine Subset.antisymm ?_ fun y hy => ⟨spreadWeights y, spreadWeights_mem hy,
      funext fun i => spreadWeights_labelAt y i⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (comp_labelAt_mem hx).1
  set A := avoidedLines (usedLabels d).length (compactPairs d z)
  have hA : ∀ x ∈ tetrahedraSpace d, readLabels d x ∈ A → x ∈ avoidedLines (d.1 + 1) z := by
    rintro x hx ⟨p, hp, hsupp⟩
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := List.mem_map.1 hp
    refine ⟨(u, v), huv, fun a ha => ?_⟩
    obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 hx
    obtain ⟨k, rfl⟩ := exists_labelAt_eq hl (Finset.mem_filter.1
      (by_contra fun hn => ha (hxl.2 a hn))).2
    refine (hsupp k ha).imp (fun e => ?_) fun e => ?_ <;>
      · dsimp only at e
        show (usedLabels d)[(k : ℕ)] = _
        simp only [e, List.getElem_idxOf]
  have hpre : ∀ y ∈ A, ∀ hy : y ∈ (listTriangulation d).geometricComplex.space,
      y ∈ plBoundary 3 (listTriangulation d).geometricComplex.space := fun y hyA hy => by
    have hy' : y ∈ geometricRealization (usedComplex d) := hsp ▸ hy
    refine ((listTriangulation d).mem_plBoundary_iff hM ⟨y, hy⟩).2 (hz ?_)
    refine hA _ (spreadWeights_mem hy') ?_
    convert hyA using 1
    exact funext fun i => spreadWeights_labelAt y i
  have := compactSpace_tetrahedraSpace (d := d)
  refine exists_oddPattern (T := listTriangulation d) hM (A := A) (Z := listAvoided d z)
    (isClosed_avoidedLines _ _)
    (fun e he heK y hy => ?_) (himg ▸ ?_)
  · obtain ⟨i, j, hij, hpair, rfl⟩ := mem_avoidedEdges.1 he
    have hyA : y ∈ A := ⟨_, hpair, fun k hk => by
      by_contra hne
      refine hk (hy.2 k fun hm => hne ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm.imp (congrArg Fin.val) (congrArg Fin.val)⟩
    obtain ⟨t, ht, hsub, -⟩ := (TetraComplex.mem_edges _).1 heK
    refine ⟨hyA, hpre y hyA (hsp.symm ▸ mem_iUnion₂.2
      ⟨t, ((listTriangulation d).mem_tets.1 ht).1, hy.1, fun k hk => hy.2 k fun h => hk (hsub h)⟩)⟩
  · exact h.image (isPLManifoldSet_tetrahedraSpace hM) (isCompact_iff_compactSpace.2 inferInstance)
      (himg.symm ▸ (listTriangulation d).isPLManifoldSet_geometricComplex hM)
      (isPiecewiseAffineOn_continuousAffineMap (readLabels d).toContinuousAffineMap _)
      (fun x hx y hy e => by
        rw [← (comp_labelAt_mem hx).2, ← (comp_labelAt_mem hy).2]
        exact congrArg spreadWeights e) hA

/-- **A disc with odd rim leaves an odd pattern on the used labels.** -/
theorem exists_oddPattern_listTriangulation
    (hM : IsTopologicalManifoldWithBoundary 3 (tetrahedraSpace d))
    (h : HasOddRim (tetrahedraSpace d)) :
    ∃ w : Fin (usedLabels d).length → Fin (usedLabels d).length → ZMod 2,
      (∀ F, (listTriangulation d).tetraComplex.IsBoundaryTriangle F →
        ∀ a ∈ F, ∀ b ∈ F, ∀ e ∈ F, w a b + w b e = w a e) ∧
      ∃ P : (listTriangulation d).tetraComplex.Pattern,
        P.IsOddSpanning ((listTriangulation d).tetraComplex.capEdges w) := by
  obtain ⟨w, hw, P, hP, -⟩ := exists_oddPattern_listTriangulation_off (z := []) hM
    (by simp [avoidedLines_nil]) ((avoidedLines_nil (d.1 + 1)).symm ▸ h)
  exact ⟨w, hw, P, hP⟩

end NormalSurfaces.Haken
