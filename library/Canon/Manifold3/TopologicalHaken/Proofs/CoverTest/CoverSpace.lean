/-
The listed double cover is the double cover of the listed complex.
-/
import Canon.Lemmas.NormalSurfaces.Haken.CoverList
import Canon.Manifold3.TopologicalHaken.Proofs.BoundaryTest.ListedBoundary
import Canon.Other.Proofs.Lemmas.Manifold.PL.DoubleCover

/-!
# The space of a listed double cover

The double cover of the complex of a list by a cocycle holds the weights of a point in its second
component. Reading them at the labels `2 * v + i` is linear and carries the cover one to one, face
to face, onto the space of the listed cover. So this space covers that of the list.

## Main definitions and results

* `NormalSurfaces.Haken.listCover`, `coverCoord`, `coverHomeo`.
* `NormalSurfaces.Haken.exists_isCoveringMap_coverList`.
-/

open Set Topology Geometry Canon Manifold3

namespace NormalSurfaces.Haken

variable {c : ℕ × List (List ℕ)} {s : List ℕ}

/-- The label sets of the members. -/
def memberSets (c : ℕ × List (List ℕ)) : Set (Finset (Fin (c.1 + 1))) :=
  {q | ∃ l ∈ c.2, q = Finset.univ.filter fun v : Fin (c.1 + 1) => (v : ℕ) ∈ l}

/-- The unit vectors of the labels. -/
noncomputable def unitVertices (N : ℕ) : Finset (Fin N → ℝ) := Finset.univ.map unitVertex

/-- A unit vector is among those of the labels. -/
theorem unitVertex_mem_unitVertices {N : ℕ} (v : Fin N) : unitVertex v ∈ unitVertices N :=
  Finset.mem_map_of_mem _ (Finset.mem_univ v)

/-- The faces lie among the unit vectors. -/
theorem subset_unitVertices {N : ℕ} {F : Set (Finset (Fin N))} :
    ∀ t ∈ (spanComplex F).faces, t ⊆ unitVertices N := by
  rintro _ ⟨u, -, rfl⟩
  exact Finset.map_subset_map.2 (Finset.subset_univ u)

open scoped Classical in
/-- The values of a list at the unit vectors. -/
noncomputable def bitVector (c : ℕ × List (List ℕ)) (s : List ℕ)
    (x y : Fin (c.1 + 1) → ℝ) : ZMod 2 :=
  ∑ u, ∑ v, if x = unitVertex u ∧ y = unitVertex v then bitFun (c.1 + 1) s u v else 0

/-- The value at two unit vectors is that of their labels. -/
theorem bitVector_unitVertex (u v : Fin (c.1 + 1)) :
    bitVector c s (unitVertex u) (unitVertex v) = bitFun (c.1 + 1) s u v := by
  simp only [bitVector, unitVertex.injective.eq_iff, ite_and]
  simp

/-- A listed cocycle is one of the complex of the list. -/
theorem isEdgeCocycle_bitVector (hs : isCocycleList c s = true) :
    IsEdgeCocycle (spanComplex (memberSets c)) (bitVector c s) := by
  rintro _ ⟨t, ⟨-, q, ⟨l, hl, rfl⟩, htq⟩, rfl⟩ _ hx _ hy _ hz
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hy
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hz
  simp only [bitVector_unitVertex]
  exact bitFun_add_of_mem hs hl (Finset.mem_filter.1 (htq hu)).2 (Finset.mem_filter.1 (htq hv)).2
    (Finset.mem_filter.1 (htq hw)).2

/-- The double cover of the complex of a list by a listed cocycle. -/
noncomputable def listCover (hs : isCocycleList c s = true) :
    SimplicialComplex ℝ ((Fin (c.1 + 1) → ℝ) × (unitVertices (c.1 + 1) × ZMod 2 → ℝ)) :=
  DoubleCover.complex (unitVertices (c.1 + 1)) (isEdgeCocycle_bitVector hs) subset_unitVertices

variable (c s) in
/-- The label over `v` in the sheet `i`. -/
def coverLabel (v : Fin (c.1 + 1)) (i : ZMod 2) : Fin ((coverList c s).1 + 1) :=
  ⟨2 * v + i.val, by
    have := ZMod.val_lt i
    have := v.isLt
    simp only [coverList]
    omega⟩

variable (c s) in
/-- The label below a label of the cover. -/
def baseLabel (k : Fin ((coverList c s).1 + 1)) : Fin (c.1 + 1) :=
  ⟨k / 2, by
    have := k.isLt
    simp only [coverList] at this
    omega⟩

variable (c s) in
/-- The weights read at the labels of the cover. -/
noncomputable def coverCoord :
    ((Fin (c.1 + 1) → ℝ) × (unitVertices (c.1 + 1) × ZMod 2 → ℝ)) →L[ℝ]
      (Fin ((coverList c s).1 + 1) → ℝ) :=
  ContinuousLinearMap.pi fun k =>
    (ContinuousLinearMap.proj (⟨unitVertex (baseLabel c s k), unitVertex_mem_unitVertices _⟩,
      ((k : ℕ) : ZMod 2))).comp (ContinuousLinearMap.snd ℝ _ _)

/-- The reading at a label. -/
theorem coverCoord_apply (z) (v : Fin (c.1 + 1)) (i : ZMod 2) :
    coverCoord c s z (coverLabel c s v i) =
      z.2 (⟨unitVertex v, unitVertex_mem_unitVertices v⟩, i) := by
  have hb : baseLabel c s (coverLabel c s v i) = v := Fin.ext (by
    simp only [baseLabel, coverLabel]
    have := ZMod.val_lt i
    omega)
  have hi : (((coverLabel c s v i : Fin _) : ℕ) : ZMod 2) = i := by
    simp [coverLabel, show (2 : ZMod 2) = 0 from rfl]
  simp only [coverCoord, ContinuousLinearMap.pi_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply, hb, hi]

/-- Every label of the cover is over one label. -/
theorem exists_eq_coverLabel (k : Fin ((coverList c s).1 + 1)) :
    ∃ v i, k = coverLabel c s v i := by
  refine ⟨baseLabel c s k, ((k : ℕ) : ZMod 2), Fin.ext ?_⟩
  simp only [coverLabel, baseLabel, ZMod.val_natCast]
  omega

/-- Different sheets or labels give different labels of the cover. -/
theorem coverLabel_injective {u v : Fin (c.1 + 1)} {i j : ZMod 2}
    (h : coverLabel c s u i = coverLabel c s v j) : u = v ∧ i = j := by
  have := ZMod.val_lt i
  have := ZMod.val_lt j
  have h' : 2 * (u : ℕ) + i.val = 2 * v + j.val := congrArg Fin.val h
  exact ⟨Fin.ext (by omega), ZMod.val_injective 2 (by omega)⟩

/-- A lifted vertex reads as the unit vector of its label. -/
theorem coverCoord_liftVertex (v : Fin (c.1 + 1)) (i : ZMod 2) :
    coverCoord c s (DoubleCover.liftVertex (unitVertices (c.1 + 1)) (unitVertex v) i) =
      unitVertex (coverLabel c s v i) := by
  funext k
  obtain ⟨u, j, rfl⟩ := exists_eq_coverLabel k
  rw [coverCoord_apply, unitVertex_apply]
  simp only [DoubleCover.liftVertex, unitVertex.injective.eq_iff]
  exact if_congr ⟨fun ⟨h, h'⟩ => by rw [h, h'], coverLabel_injective⟩ rfl rfl

/-- The labels of a lift of some labels. -/
def liftLabels (c : ℕ × List (List ℕ)) (s : List ℕ) (t : Finset (Fin (c.1 + 1)))
    (v : Fin (c.1 + 1)) (i : ZMod 2) : Finset (Fin ((coverList c s).1 + 1)) :=
  t.image fun u => coverLabel c s u (i + bitFun (c.1 + 1) s v u)

/-- A lifted face reads as the unit vectors of its labels. -/
theorem image_coverCoord_liftFace (t : Finset (Fin (c.1 + 1))) (v : Fin (c.1 + 1)) (i : ZMod 2) :
    (DoubleCover.liftFace (unitVertices (c.1 + 1)) (bitVector c s) (t.map unitVertex)
      (unitVertex v) i).image (coverCoord c s) = (liftLabels c s t v i).map unitVertex := by
  classical
  simp only [DoubleCover.liftFace, liftLabels, Finset.map_eq_image, Finset.image_image]
  refine Finset.image_congr fun u _ => ?_
  simp only [Function.comp_apply, bitVector_unitVertex, coverCoord_liftVertex]

/-- The closed face of a lift is the reading of the lifted face. -/
theorem image_convexHull_liftFace (t : Finset (Fin (c.1 + 1))) (v : Fin (c.1 + 1)) (i : ZMod 2) :
    coverCoord c s '' convexHull ℝ ↑(DoubleCover.liftFace (unitVertices (c.1 + 1)) (bitVector c s)
      (t.map unitVertex) (unitVertex v) i) =
        AbstractSimplicialComplex.closedFace (liftLabels c s t v i) := by
  classical
  rw [← ContinuousLinearMap.coe_coe, LinearMap.image_convexHull, ← Finset.coe_image,
    ContinuousLinearMap.coe_coe, image_coverCoord_liftFace, convexHull_map_unitVertex]
  exact Set.ext fun x => ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

/-- The labels of a lifted member are those of the lift of its labels. -/
theorem filter_mem_liftMember {l : List ℕ} (hle : ∀ v ∈ l, v ≤ c.1)
    (hh : l.headI ≤ c.1) (i : ℕ) :
    (Finset.univ.filter fun k : Fin ((coverList c s).1 + 1) => (k : ℕ) ∈ liftMember c s i l) =
      liftLabels c s (Finset.univ.filter fun u : Fin (c.1 + 1) => (u : ℕ) ∈ l)
        ⟨l.headI, Nat.lt_succ_of_le hh⟩ (i : ZMod 2) := by
  have hval : ∀ u : Fin (c.1 + 1),
      ((i : ZMod 2) + bitFun (c.1 + 1) s ⟨l.headI, Nat.lt_succ_of_le hh⟩ u).val =
        (i + edgeBit (c.1 + 1) s l.headI u) % 2 := fun u => by
    simp only [bitFun, ← Nat.cast_add, ZMod.val_natCast]
  ext k
  simp only [liftMember, liftLabels, List.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_image]
  constructor
  · rintro ⟨a, ha, e⟩
    exact ⟨⟨a, Nat.lt_succ_of_le (hle a ha)⟩, ha, Fin.ext (by simp only [coverLabel, hval, e])⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, hu, by simp only [coverLabel, hval]⟩

/-- Parts of a member lift into lifts of the member. -/
theorem liftLabels_subset {l : List ℕ} (hs : isCocycleList c s = true) (hl : l ∈ c.2)
    {t : Finset (Fin (c.1 + 1))} (ht : ∀ u ∈ t, (u : ℕ) ∈ l) {v w : Fin (c.1 + 1)}
    (hv : (v : ℕ) ∈ l) (hw : (w : ℕ) ∈ l) (i : ZMod 2) :
    liftLabels c s t v i ⊆ liftLabels c s (Finset.univ.filter fun u => (u : ℕ) ∈ l) w
      (i + bitFun (c.1 + 1) s v w) := by
  intro k hk
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hk
  refine Finset.mem_image.2 ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, ht u hu⟩, ?_⟩
  rw [add_assoc, bitFun_add_of_mem hs hl hv hw (ht u hu)]

/-- **The reading carries the cover onto the listed cover.** -/
theorem image_coverCoord_space (hc : IsTetrahedronList c) (hs : isCocycleList c s = true) :
    coverCoord c s '' (listCover hs).space = tetrahedraSpace (coverList c s) := by
  have hle : ∀ l ∈ c.2, ∀ v ∈ l, v ≤ c.1 := fun l hl v hv => ((hc l hl).2.2 v hv).2
  have hhead : ∀ l ∈ c.2, l.headI ∈ l := fun l hl => by
    obtain ⟨a, m, rfl⟩ := List.exists_cons_of_length_pos
      (show 0 < l.length by rw [(hc l hl).1]; norm_num)
    exact List.mem_cons_self
  ext y
  simp only [mem_image, SimplicialComplex.mem_space_iff, tetrahedraSpace, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨z, ⟨_, ⟨_, ⟨t, ⟨-, _, ⟨l, hl, rfl⟩, htl⟩, rfl⟩, _, hv, i, rfl⟩, hz⟩, rfl⟩
    obtain ⟨v, hv', rfl⟩ := Finset.mem_map.1 hv
    have ht : ∀ u ∈ t, (u : ℕ) ∈ l := fun u hu => (Finset.mem_filter.1 (htl hu)).2
    set w : Fin (c.1 + 1) := ⟨l.headI, Nat.lt_succ_of_le (hle l hl _ (hhead l hl))⟩
    refine ⟨liftMember c s (i + bitFun (c.1 + 1) s v w).val l,
      mem_coverList.2 ⟨l, hl, _, ZMod.val_lt _, rfl⟩, ?_⟩
    rw [filter_mem_liftMember (hle l hl) (hle l hl _ (hhead l hl)), ZMod.natCast_zmod_val]
    have hy := (image_convexHull_liftFace t v i).subset (mem_image_of_mem _ hz)
    exact ⟨hy.1, fun k hk => hy.2 k fun h => hk
      (liftLabels_subset hs hl ht (ht v hv') (hhead l hl) i h)⟩
  · rintro ⟨l', hl', hy⟩
    obtain ⟨l, hl, i, -, rfl⟩ := mem_coverList.1 hl'
    set t : Finset (Fin (c.1 + 1)) := Finset.univ.filter fun u => (u : ℕ) ∈ l
    set w : Fin (c.1 + 1) := ⟨l.headI, Nat.lt_succ_of_le (hle l hl _ (hhead l hl))⟩
    rw [filter_mem_liftMember (hle l hl) (hle l hl _ (hhead l hl)),
      ← image_convexHull_liftFace] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    have hw : w ∈ t := Finset.mem_filter.2 ⟨Finset.mem_univ w, hhead l hl⟩
    exact ⟨z, ⟨_, ⟨t.map unitVertex, ⟨t, ⟨⟨w, hw⟩, t, ⟨l, hl, rfl⟩, subset_rfl⟩, rfl⟩,
      unitVertex w, Finset.mem_map_of_mem _ hw, (i : ZMod 2), rfl⟩, hz⟩, rfl⟩

/-- In the cover the point below is read from the weights. -/
theorem fst_eq_add (hs : isCocycleList c s = true) {z} (hz : z ∈ (listCover hs).space)
    (v : Fin (c.1 + 1)) :
    z.1 v = z.2 (⟨unitVertex v, unitVertex_mem_unitVertices v⟩, 0) +
      z.2 (⟨unitVertex v, unitVertex_mem_unitVertices v⟩, 1) := by
  classical
  obtain ⟨_, ⟨t, -, rfl⟩, _, -, i, w, -, -, -, rfl⟩ := DoubleCover.exists_repr _ _ hz
  rw [DoubleCover.fst_sum, DoubleCover.snd_sum, DoubleCover.snd_sum]
  simp only [Finset.sum_map, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, unitVertex_apply, mul_ite, mul_one, mul_zero, Finset.mem_map']
  rw [Finset.sum_ite_eq]
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1)
    (i + bitVector c s _ (unitVertex v)) with e | e <;> rw [e] <;> by_cases hv : v ∈ t <;> simp [hv]

/-- The reading is one to one on the cover. -/
theorem injOn_coverCoord (hs : isCocycleList c s = true) :
    InjOn (coverCoord c s) (listCover hs).space := by
  intro z hz z' hz' h
  have h2 : ∀ v i, z.2 (⟨unitVertex v, unitVertex_mem_unitVertices v⟩, i) =
      z'.2 (⟨unitVertex v, unitVertex_mem_unitVertices v⟩, i) := fun v i => by
    rw [← coverCoord_apply, ← coverCoord_apply, h]
  refine Prod.ext (funext fun v => ?_) (funext fun q => ?_)
  · rw [fst_eq_add hs hz, fst_eq_add hs hz', h2, h2]
  · obtain ⟨⟨x, hx⟩, i⟩ := q
    obtain ⟨v, -, rfl⟩ := Finset.mem_map.1 hx
    exact h2 v i

/-- The cover is finite. -/
theorem finite_faces_listCover (hs : isCocycleList c s = true) : (listCover hs).faces.Finite :=
  DoubleCover.finite_faces _ _ finite_faces_spanComplex

/-- **The cover is homeomorphic to the listed cover** by the reading. -/
noncomputable def coverHomeo (hc : IsTetrahedronList c) (hs : isCocycleList c s = true) :
    (listCover hs).space ≃ₜ tetrahedraSpace (coverList c s) :=
  have : CompactSpace (listCover hs).space := isCompact_iff_compactSpace.1
    ((finite_faces_listCover hs).isCompact_biUnion fun t _ =>
      t.finite_toSet.isCompact_convexHull ℝ)
  Continuous.homeoOfEquivCompactToT2
    (f := ((injOn_coverCoord hs).bijOn_image.equiv _).trans
      (Equiv.setCongr (image_coverCoord_space hc hs)))
    (((coverCoord c s).continuous.comp continuous_subtype_val).subtype_mk _)

/-- The homeomorphism is the reading. -/
theorem coe_coverHomeo (hc : IsTetrahedronList c) (hs : isCocycleList c s = true) (z) :
    (coverHomeo hc hs z : Fin ((coverList c s).1 + 1) → ℝ) = coverCoord c s z := rfl

/-- **The listed cover covers**: adding the weights of the two sheets is a covering map. -/
theorem exists_isCoveringMap_coverList (hc : IsTetrahedronList c)
    (hs : isCocycleList c s = true) :
    ∃ p : tetrahedraSpace (coverList c s) → tetrahedraSpace c, IsCoveringMap p ∧
      Function.Surjective p ∧ ∀ y v, (p y : Fin (c.1 + 1) → ℝ) v =
        (y : Fin ((coverList c s).1 + 1) → ℝ) (coverLabel c s v 0) +
          (y : Fin ((coverList c s).1 + 1) → ℝ) (coverLabel c s v 1) := by
  have hsp : (spanComplex (memberSets c)).space = tetrahedraSpace c := space_spanComplex_members
  let p₀ := (DoubleCover.mapsTo_fst (isEdgeCocycle_bitVector hs) subset_unitVertices).restrict
    Prod.fst (listCover hs).space (spanComplex (memberSets c)).space
  have hp₀ : IsCoveringMap p₀ := DoubleCover.isCoveringMap_restrict _ _ finite_faces_spanComplex
  let e := coverHomeo hc hs
  refine ⟨Homeomorph.setCongr hsp ∘ p₀ ∘ e.symm,
    (hp₀.comp_homeomorph e.symm).homeomorph_comp _, ?_, fun y v => ?_⟩
  · refine (Homeomorph.setCongr hsp).surjective.comp
      (Function.Surjective.comp (g := p₀) (fun x => ?_) e.symm.surjective)
    obtain ⟨z, hz, e'⟩ := (DoubleCover.image_fst (isEdgeCocycle_bitVector hs)
      subset_unitVertices).symm.subset x.2
    exact ⟨⟨z, hz⟩, Subtype.ext e'⟩
  · obtain ⟨z, rfl⟩ := e.surjective y
    simp only [Function.comp_apply, Homeomorph.symm_apply_apply, e, coe_coverHomeo,
      coverCoord_apply]
    exact fst_eq_add hs z.2 v

end NormalSurfaces.Haken
