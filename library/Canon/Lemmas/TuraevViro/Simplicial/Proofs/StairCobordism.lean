/-
The staircase triangulation of a cylinder as a triangulated cobordism.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Reindex
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.RelativeFields.Proofs.Boundary
import Canon.Lemmas.ShortProofs.TuraevViro.Staircase.Orientation
import Canon.Lemmas.Triangulation.PrismTriangulation

/-!
# The staircase over a closed surface

The staircase over a triangulated closed surface triangulates the cylinder.  Its boundary consists
of the bottom and the top copy of the surface.

## Main results

* `TuraevViro.exists_relativeComplex_stair`: it is a triangulated cobordism from the surface to
  itself.
-/

open PreAbstractSimplicialComplex ShortProofs.TuraevViroExtended

namespace TuraevViro

variable {n : ℕ}

/-- The staircase is the prism with other names for the vertices. -/
theorem exists_stairEquiv (K : AbstractSimplicialComplex (Fin n)) :
    ∃ σ : Fin (n + n) ≃ Fin (collapseCount (∅ : Finset (Fin n))),
      (∀ a, σ (Fin.castAdd n a) = bottomCopy ∅ a) ∧ (∀ a, σ (Fin.natAdd n a) = topCopy ∅ a) ∧
        ∀ s, s ∈ (collapseComplex ∅ K).faces ↔ s.map σ.symm.toEmbedding ∈
          (TriangulationB.ofHomeomorph K (.refl _)).prismComplex.faces := by
  obtain ⟨σ, hσ, hσ'⟩ : ∃ σ : Fin (n + n) ≃ Fin (collapseCount (∅ : Finset (Fin n))),
      (∀ a, σ (Fin.castAdd n a) = bottomCopy ∅ a) ∧ ∀ a, σ (Fin.natAdd n a) = topCopy ∅ a := by
    refine ⟨Equiv.ofBijective (Fin.append (bottomCopy ∅) (topCopy ∅)) ⟨?_, fun v => ?_⟩,
      fun a => Fin.append_left _ _ a, fun a => Fin.append_right _ _ a⟩
    · exact Fin.append_injective_iff.2 ⟨strictMono_bottomCopy.injective,
        strictMono_topCopy.injective, fun a b h =>
          Finset.notMem_empty b (mem_of_bottomCopy_eq_topCopy h).2⟩
    · rcases eq_bottomCopy_or_topCopy v with h | h
      exacts [⟨_, (Fin.append_left _ _ _).trans h.symm⟩, ⟨_, (Fin.append_right _ _ _).trans h.symm⟩]
  have hp : ∀ v, TriangulationB.prismProj n (σ.symm v) = copyBase ∅ v := fun v => by
    rcases eq_bottomCopy_or_topCopy v with h | h
    · rw [h, copyBase_bottomCopy, ← hσ, σ.symm_apply_apply, TriangulationB.prismProj_castAdd]
    · rw [h, copyBase_topCopy, ← hσ', σ.symm_apply_apply, TriangulationB.prismProj_natAdd]
  refine ⟨σ, hσ, hσ', fun s => and_congr ?_ ⟨fun h a b ha hb => ?_,
    fun h u hu w hw _ hu' hw' => ?_⟩⟩
  · have hs : (s.map σ.symm.toEmbedding).image (TriangulationB.prismProj n) =
        s.image (copyBase ∅) := by
      rw [Finset.map_eq_image, Finset.image_image]
      exact Finset.image_congr fun v _ => hp v
    exact iff_of_eq (congrArg (· ∈ K.faces) hs.symm)
  · have ha : topCopy ∅ a ∈ s := hσ' a ▸ Finset.mem_map_equiv.1 ha
    have hb : bottomCopy ∅ b ∈ s := hσ b ▸ Finset.mem_map_equiv.1 hb
    simpa only [copyBase_bottomCopy, copyBase_topCopy] using h _ hb _ ha
      (Finset.notMem_empty _) (copyLevel_bottomCopy b) ((copyLevel_topCopy a).trans (by simp))
  · refine h _ _ (Finset.mem_map_equiv.2 ?_) (Finset.mem_map_equiv.2 ?_)
    · have e : σ (Fin.natAdd n (copyBase ∅ w)) = w := (hσ' _).trans
        (copy_ext (copyBase_topCopy _) ((copyLevel_topCopy _).trans (by simp [hw'])))
      exact e.symm ▸ hw
    · have e : σ (Fin.castAdd n (copyBase ∅ u)) = u := (hσ _).trans
        (copy_ext (copyBase_bottomCopy _) ((copyLevel_bottomCopy _).trans hu'.symm))
      exact e.symm ▸ hu

/-- The staircase triangulates the product with the unit interval.  The height of a point is its
weight on the top copies, and the other weight lies on the bottom copies. -/
theorem exists_stairHomeomorph (K : AbstractSimplicialComplex (Fin n)) :
    ∃ h : (collapseComplex ∅ K).stdRealization ≃ₜ K.stdRealization × unitInterval,
      ∀ z, ((h z).2 : ℝ) = ∑ a, z.1 (topCopy ∅ a) ∧
        1 - ((h z).2 : ℝ) = ∑ a, z.1 (bottomCopy ∅ a) := by
  let T : TriangulationB K.stdRealization := .ofHomeomorph K (.refl _)
  obtain ⟨σ, hσ, hσ', hc⟩ := exists_stairEquiv K
  have hr : (collapseComplex ∅ K).stdRealization =
      (DefectTQFT.reindexComplex T.prismTriangulation σ).stdRealization :=
    congrArg (fun F : Set (Finset _) => ⋃ s ∈ F, AbstractSimplicialComplex.closedFace s)
      (Set.ext hc)
  refine ⟨(Homeomorph.setCongr hr).trans
    ((DefectTQFT.reindexHomeomorph T.prismTriangulation σ).trans T.prismHomeomorph), fun z => ?_⟩
  have hz : ∑ a : Fin n, z.1 (σ (Fin.natAdd n a)) = ∑ a, z.1 (topCopy ∅ a) :=
    Finset.sum_congr rfl fun a _ => congrArg z.1 (hσ' a)
  refine ⟨hz, sub_eq_iff_eq_add.2 ?_⟩
  have h1 := (σ.sum_comp z.1).trans
    ((collapseComplex ∅ K).realization_subset_stdSimplex z.2).2
  rw [Fin.sum_univ_add] at h1
  exact h1.symm.trans (congrArg (· + _) (Finset.sum_congr rfl fun a _ => congrArg z.1 (hσ a)))

/-- The staircase over a closed surface is a 3-manifold. -/
theorem isCombinatorialManifoldWithBoundary_stair {K : AbstractSimplicialComplex (Fin n)}
    (hK : TopManifold.IsClosedManifold 2 K.stdRealization) :
    (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ)
      (collapsePre ∅ K.toPreAbstractSimplicialComplex)).IsCombinatorialManifoldWithBoundary 3 := by
  obtain ⟨h, -⟩ := exists_stairHomeomorph K
  exact isCombinatorialManifoldWithBoundary_of_triangulation
    ((TopManifold.isClosedManifold_iff_isTopologicalManifold.1 hK).1.prod_one
      TopManifold.isTopologicalManifold_unitInterval) (.ofHomeomorph (collapseComplex ∅ K) h)

open Classical in
/-- The boundary of the staircase over a closed surface consists of its bottom and its top copy. -/
theorem mem_boundary_stair_iff {K : AbstractSimplicialComplex (Fin n)}
    (hK : TopManifold.IsClosedManifold 2 K.stdRealization)
    (s : Finset (Fin (collapseCount (∅ : Finset (Fin n))))) :
    (s.image fun x => Finsupp.single x (1 : ℝ)) ∈
        ((Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ)
          (collapsePre ∅ K.toPreAbstractSimplicialComplex)).boundary 3).faces ↔
      (∃ a ∈ K.faces, a.image (bottomCopy ∅) = s) ∨ ∃ a ∈ K.faces, a.image (topCopy ∅) = s := by
  obtain ⟨h, hh⟩ := exists_stairHomeomorph K
  refine mem_boundary_faces_iff_of_triangulation (A := {s |
      (∃ a ∈ K.faces, a.image (bottomCopy ∅) = s) ∨ ∃ a ∈ K.faces, a.image (topCopy ∅) = s})
    ((TopManifold.isClosedManifold_iff_isTopologicalManifold.1 hK).1.prod_one
      TopManifold.isTopologicalManifold_unitInterval)
    (.ofHomeomorph (collapseComplex ∅ K) h) ?_ ?_ s
  · rintro s (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    exacts [image_bottomCopy_mem ha, image_topCopy_mem ha]
  · intro s z hz
    have hs : s.image (copyBase ∅) ∈ K.faces := by
      obtain ⟨t, ht, hzt⟩ := Set.mem_iUnion₂.1 z.2
      refine (K.isRelLowerSet_faces ht.1).2 (Finset.image_subset_image fun v hv =>
        by_contra fun h => ((hz v).2 hv).ne' (hzt.2 v h)) (Finset.Nonempty.image ?_ _)
      obtain ⟨v, -, hv⟩ := Finset.exists_lt_of_sum_lt
        (show ∑ v : Fin (collapseCount ∅), (0 : ℝ) < ∑ v, z.1 v by simp [hzt.1.2])
      exact ⟨v, (hz v).1 hv⟩
    have key : ∀ e e' : Fin n → Fin (collapseCount ∅), (∀ a b, e a ≠ e' b) →
        (∀ v, v = e (copyBase ∅ v) ∨ v = e' (copyBase ∅ v)) →
        (∑ a, z.1 (e' a) = 0 ↔ ∃ a ∈ K.faces, a.image e = s) := fun e e' hne he => by
      have h0 : ∀ v, 0 ≤ z.1 v :=
        ((collapseComplex ∅ K).realization_subset_stdSimplex z.2).1
      rw [Finset.sum_eq_zero_iff_of_nonneg fun a _ => h0 _]
      constructor
      · intro h
        refine ⟨_, hs, ?_⟩
        rw [Finset.image_image]
        refine (Finset.image_congr fun v hv => ?_).trans Finset.image_id
        refine ((he v).resolve_right fun h' => ((hz v).2 hv).ne' ?_).symm
        rw [h']
        exact h _ (Finset.mem_univ _)
      · rintro ⟨a, -, rfl⟩ b -
        refine le_antisymm (not_lt.1 fun hb => ?_) (h0 _)
        obtain ⟨c, -, hc⟩ := Finset.mem_image.1 ((hz _).1 hb)
        exact hne c b hc
    have hne : ∀ a b : Fin n, bottomCopy ∅ a ≠ topCopy ∅ b := fun a b h =>
      Finset.notMem_empty b (mem_of_bottomCopy_eq_topCopy h).2
    rw [hK.boundary_prod_unitInterval]
    refine or_congr ?_ ?_
    · rw [← key (bottomCopy ∅) (topCopy ∅) hne eq_bottomCopy_or_topCopy, ← (hh z).1]
      exact Subtype.ext_iff
    · rw [← key (topCopy ∅) (bottomCopy ∅) (fun a b h => hne b a h.symm)
        fun v => (eq_bottomCopy_or_topCopy v).symm, ← (hh z).2, sub_eq_zero]
      exact Subtype.ext_iff.trans eq_comm

/-- **The staircase over a closed surface** is a triangulated cobordism from the surface to itself,
if the last tetrahedra over the positive triangles are positive. -/
theorem exists_relativeComplex_stair {ι : Type} [IsEmpty ι] {K : AbstractSimplicialComplex (Fin n)}
    (hK : TopManifold.IsClosedManifold 2 K.stdRealization) {P : Set (Fin 3 → Fin n)}
    {v : ι → Fin n} (S : DiscClosure K.toPreAbstractSimplicialComplex P v)
    {O : Set (Fin 4 → Fin (collapseCount ∅))}
    (hO : (collapsePre ∅ K.toPreAbstractSimplicialComplex).IsOrientation O)
    (hP : ∀ t : Fin 3 → Fin n, StrictMono t → Finset.univ.image t ∈ K.faces →
      (stairTetrahedron ∅ t 2 ∈ O ↔ t ∈ P)) :
    ∃ R : RelativeComplex S S (collapsePre ∅ K.toPreAbstractSimplicialComplex) O,
      R.source = bottomCopy ∅ ∧ R.target = topCopy ∅ := by
  have hne : ∀ {a b : Fin n}, bottomCopy ∅ a ≠ topCopy ∅ b := fun {a b} h =>
    Finset.notMem_empty b (mem_of_bottomCopy_eq_topCopy h).2
  -- a simplex on a triangle of an end lies over this triangle
  have hbase : ∀ e : Fin n → Fin (collapseCount ∅), (∀ a, copyBase ∅ (e a) = a) →
      ∀ {t : Fin 3 → Fin n} {w}, StrictMono t →
        Finset.univ.image ![e (t 0), e (t 1), e (t 2), w] ∈ collapseFaces ∅ K.faces →
        ∃ j, t j = copyBase ∅ w := fun e he {t w} ht hf => by
    have hsub : Finset.univ.image t ⊆
        (Finset.univ.image ![e (t 0), e (t 1), e (t 2), w]).image (copyBase ∅) := fun a ha => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ha
      refine Finset.mem_image.2 ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ j.castSucc), ?_⟩
      fin_cases j <;> exact he _
    have heq := Finset.eq_of_subset_of_card_le hsub ((S.card_le_three _ hf.1).trans_eq (by
      rw [Finset.card_image_of_injective _ ht.injective, Finset.card_fin]))
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (heq.symm ▸ Finset.mem_image_of_mem (copyBase ∅)
      (Finset.mem_image_of_mem _ (Finset.mem_univ (3 : Fin 4))))
    exact ⟨j, hj⟩
  refine ⟨{
    source := bottomCopy ∅
    target := topCopy ∅
    source_strictMono := strictMono_bottomCopy
    target_strictMono := strictMono_topCopy
    singleton_mem := singleton_mem_collapsePre K.singleton_mem
    isManifold := isCombinatorialManifoldWithBoundary_stair hK
    isOrientation := hO
    boundary_faces := mem_boundary_stair_iff hK
    common_faces := fun a ha a' _ h => ?_
    source_orientation := fun t w ht htK hw hf => ?_
    target_orientation := fun t w ht htK hw hf => ?_
    disc_sides := isEmptyElim }, rfl, rfl⟩
  · obtain ⟨x, hx⟩ := (K.isRelLowerSet_faces ha).1
    obtain ⟨y, -, hy⟩ := Finset.mem_image.1 (h ▸ Finset.mem_image_of_mem (bottomCopy ∅) hx)
    exact absurd hy.symm hne
  · obtain rfl : w = topCopy ∅ (t 2) := by
      obtain ⟨j, hj⟩ := hbase _ copyBase_bottomCopy ht hf
      have hw' : w = topCopy ∅ (copyBase ∅ w) := (eq_bottomCopy_or_topCopy w).resolve_left
        fun h => hw ⟨j, (congrArg (bottomCopy ∅) hj).trans h.symm⟩
      have h2 := hf.2 (bottomCopy ∅ (t 2)) (Finset.mem_image_of_mem _ (Finset.mem_univ (2 : Fin 4)))
        w (Finset.mem_image_of_mem _ (Finset.mem_univ (3 : Fin 4))) (Finset.notMem_empty _)
        (copyLevel_bottomCopy _) (by rw [hw', copyLevel_topCopy]; simp)
      rw [copyBase_bottomCopy, ← hj] at h2
      rw [hw', ← hj, le_antisymm (ht.monotone (Fin.le_last j)) h2]
      rfl
    exact hP t ht htK
  · obtain rfl : w = bottomCopy ∅ (t 0) := by
      obtain ⟨j, hj⟩ := hbase _ copyBase_topCopy ht hf
      have hw' : w = bottomCopy ∅ (copyBase ∅ w) := (eq_bottomCopy_or_topCopy w).resolve_right
        fun h => hw ⟨j, (congrArg (topCopy ∅) hj).trans h.symm⟩
      have h2 := hf.2 w (Finset.mem_image_of_mem _ (Finset.mem_univ (3 : Fin 4)))
        (topCopy ∅ (t 0)) (Finset.mem_image_of_mem _ (Finset.mem_univ (0 : Fin 4)))
        (Finset.notMem_empty _) (by rw [hw', copyLevel_bottomCopy])
        ((copyLevel_topCopy _).trans (by simp))
      rw [copyBase_topCopy, ← hj] at h2
      rw [hw', ← hj, le_antisymm h2 (ht.monotone (Fin.zero_le j))]
    have hi : ∀ i, Function.Injective (stairTetrahedron ∅ t i) := fun i =>
      (strictMono_stairTetrahedron ht (Finset.notMem_empty _)).injective
    have hm : ∀ i, Finset.univ.image (stairTetrahedron ∅ t i) ∈ collapseFaces ∅ K.faces :=
      stairTetrahedron_mem ht htK
    have h01 := hO.mem_iff_notMem_of_eq_off (hi 0) (hm 0) (hi 1) (hm 1) 1 hne.symm fun j hj => by
      fin_cases j <;> simp [stairTetrahedron] at hj ⊢
    have h12 := hO.mem_iff_notMem_of_eq_off (hi 1) (hm 1) (hi 2) (hm 2) 2 hne.symm fun j hj => by
      fin_cases j <;> simp [stairTetrahedron] at hj ⊢
    have hr := hO.comp_perm_mem_iff (hi 0) (hm 0) (finRotate 4)
    have heq : stairTetrahedron ∅ t 0 ∘ ⇑(finRotate 4) =
        ![topCopy ∅ (t 0), topCopy ∅ (t 1), topCopy ∅ (t 2), bottomCopy ∅ (t 0)] := by
      funext j
      fin_cases j <;> rfl
    rw [heq, show Equiv.Perm.sign (finRotate 4) = -1 by decide] at hr
    simp only [show ((-1 : ℤˣ) = 1) = False from eq_false (by decide), iff_false] at hr
    exact hr.trans (not_congr (h01.trans ((not_congr h12).trans (not_not.trans (hP t ht htK)))))

end TuraevViro
