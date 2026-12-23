/-
A move inside a larger polyhedron.
-/
import Canon.Models.BipyramidSpines

/-!
# A move next to a whisker

A segment is attached to the two dual spines of the model bipyramid, at a point of their common
part on the boundary and pointing outwards.  The larger polyhedra differ by a 2–3 move and by a 3–2
move: the segment is carried over, and only the piece inside the bipyramid is exchanged.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex

namespace SpineMoveWhisker

open BipyramidSpines

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

theorem affineIndependent_pair (v w : E) (hne : v ≠ w) :
    AffineIndependent ℝ ((↑) : ({v, w} : Finset E) → E) := by
  have := (affineIndependent_of_ne ℝ hne).range
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union] at this
  refine this.mono (s := ((({v, w} : Finset E)) : Set E)) ?_
  simp

/-- A complex with a segment attached at one of its vertices. -/
def addSegment (K : Geometry.SimplicialComplex ℝ E) (v w : E) (hv : v ∈ K.vertices) (hne : v ≠ w)
    (h : segment ℝ v w ∩ K.space ⊆ {v}) : Geometry.SimplicialComplex ℝ E where
  faces := K.faces ∪ {s | s.Nonempty ∧ s ⊆ {v, w}}
  isRelLowerSet_faces := fun _ hs => by
    rcases hs with hs | hs
    · exact ⟨(K.isRelLowerSet_faces hs).1, fun u hu hun => Or.inl (K.down_closed hs hu hun)⟩
    · exact ⟨hs.1, fun u hu hun => Or.inr ⟨hun, Finset.Subset.trans hu hs.2⟩⟩
  indep := fun {s} hs => by
    rcases hs with hs | ⟨-, hs⟩
    · exact K.indep hs
    · exact (affineIndependent_pair v w hne).mono (t := (↑({v, w} : Finset E) : Set E))
        (Finset.coe_subset.2 hs)
  inter_subset_convexHull := fun {s t} hs ht => by
    have key : ∀ s ∈ K.faces, ∀ t : Finset E, t ⊆ {v, w} →
        convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
          convexHull ℝ ((s : Set E) ∩ t) := by
      rintro a ha b hb x ⟨hxs, hxt⟩
      have hxv : x = v := h ⟨by
        rw [← convexHull_pair]
        exact convexHull_mono (by simpa using Finset.coe_subset.2 hb) hxt, mem_space_iff.2 ⟨a, ha, hxs⟩⟩
      rw [hxv] at hxs hxt ⊢
      refine subset_convexHull ℝ _ ⟨(vertex_mem_convexHull_iff hv ha).1 hxs, ?_⟩
      by_contra hx
      have : (b : Set E) ⊆ {w} := fun y hy => by
        have := hb hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        exact this.resolve_left fun e => hx (e ▸ hy)
      have := convexHull_mono this hxt
      rw [convexHull_singleton, mem_singleton_iff] at this
      exact hne this
    rcases hs with hs | hs <;> rcases ht with ht | ht
    · exact K.inter_subset_convexHull hs ht
    · exact key s hs t ht.2
    · rw [inter_comm, inter_comm (s : Set E)]
      exact key t ht s hs.2
    · have hvw : AffineIndependent ℝ ((↑) : ({v, w} : Finset E) → E) := affineIndependent_pair v w hne
      exact (hvw.convexHull_inter hs.2 ht.2).ge

theorem finite_faces_addSegment {K : Geometry.SimplicialComplex ℝ E} (hK : K.faces.Finite)
    {v w : E} (hv : v ∈ K.vertices) (hne : v ≠ w) (h : segment ℝ v w ∩ K.space ⊆ {v}) :
    (addSegment K v w hv hne h).faces.Finite :=
  hK.union ((Finset.finite_toSet ({v, w} : Finset E).powerset).subset
    fun _ hs => Finset.mem_powerset.2 hs.2)

theorem space_addSegment {K : Geometry.SimplicialComplex ℝ E} {v w : E} (hv : v ∈ K.vertices)
    (hne : v ≠ w) (h : segment ℝ v w ∩ K.space ⊆ {v}) :
    (addSegment K v w hv hne h).space = K.space ∪ segment ℝ v w := by
  ext x
  rw [mem_union, mem_space_iff, mem_space_iff]
  constructor
  · rintro ⟨s, hs | ⟨-, hs⟩, hx⟩
    · exact Or.inl ⟨s, hs, hx⟩
    · rw [← convexHull_pair]
      exact Or.inr (convexHull_mono (by simpa using Finset.coe_subset.2 hs) hx)
  · rintro (⟨s, hs, hx⟩ | hx)
    · exact ⟨s, Or.inl hs, hx⟩
    · rw [← convexHull_pair] at hx
      exact ⟨{v, w}, Or.inr ⟨by simp, subset_rfl⟩, by simpa using hx⟩

/-- The middle of the edge from `p` to `a`. -/
def foot : Fin 3 → ℝ := centre {3, 0}

/-- The far end of the segment. -/
def tip : Fin 3 → ℝ := (2 : ℝ) • foot

theorem gauge_foot : gauge foot = 1 := by
  simp [foot, centre, gauge, dCoord, pts]
  norm_num

theorem foot_ne_tip : foot ≠ tip := fun h => by
  have := congrArg gauge h
  rw [tip, gauge_smul zero_le_two, gauge_foot] at this
  norm_num at this

/-- The segment leaves the bipyramid at its foot. -/
theorem gauge_segment {x : Fin 3 → ℝ} (hx : x ∈ segment ℝ foot tip) :
    1 ≤ gauge x ∧ (gauge x ≤ 1 → x = foot) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
  have : a • foot + b • tip = (1 + b) • foot := by
    rw [tip, smul_smul, ← add_smul]
    congr 1
    linarith
  rw [this, gauge_smul (by linarith), gauge_foot, mul_one]
  refine ⟨by linarith, fun h => ?_⟩
  rw [show b = 0 by linarith, add_zero, one_smul]

theorem segment_inter_subset {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    (hK : K.space ⊆ model.solid) : segment ℝ foot tip ∩ K.space ⊆ {foot} := fun x hx =>
  (gauge_segment hx.1).2 (by simpa [solid_eq] using hK hx.2)

variable {Fs : Finset (Finset (Finset (Fin 5)))} {Ts : Finset (Finset (Fin 5))}

theorem space_piece_subset_solid (h : InjOn toPoint (onFinsupp (𝕜 := ℝ) (complexOf Fs)).space)
    (hFs : IsAdmissible Fs Ts) : (piece Fs h).space ⊆ model.solid := by
  classical
  rw [piece, space_imageOfInjOn]
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨hw, hs⟩ := (isWeight_layerSum hFs hy).1
  rw [toPoint_eq, Bipyramid.solid, range_pts]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => hw i) hs
    fun i _ => subset_convexHull ℝ _ (mem_range_self i)

theorem foot_mem_vertices (h : InjOn toPoint (onFinsupp (𝕜 := ℝ) (complexOf Fs)).space)
    (hF : ∃ F ∈ Fs, ({3, 0} : Finset (Fin 5)) ∈ F) : foot ∈ (piece Fs h).vertices := by
  classical
  obtain ⟨F, hF, hm⟩ := hF
  refine ⟨_, (image_single_mem_faces_onFinsupp (complexOf Fs) {({3, 0} : Finset (Fin 5))}).2
    ⟨Finset.singleton_nonempty _, F, hF, Finset.singleton_subset_iff.2 hm⟩, ?_⟩
  simp [toPoint, foot]

/-- The two butterflies with the segment. -/
def twoWhisker : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ) :=
  addSegment (piece twoFs injOn_twoFs) foot tip (foot_mem_vertices injOn_twoFs (by decide +kernel)) foot_ne_tip
    (segment_inter_subset (space_piece_subset_solid injOn_twoFs isAdmissible_twoFs))

/-- The three butterflies with the segment. -/
def threeWhisker : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ) :=
  addSegment (piece threeFs injOn_threeFs) foot tip (foot_mem_vertices injOn_threeFs (by decide +kernel)) foot_ne_tip
    (segment_inter_subset (space_piece_subset_solid injOn_threeFs isAdmissible_threeFs))

/-- The graph with the segment. -/
def rimWhisker : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ) :=
  addSegment (piece rimFs injOn_rimFs) foot tip (foot_mem_vertices injOn_rimFs (by decide +kernel)) foot_ne_tip
    (segment_inter_subset (space_piece_subset_solid injOn_rimFs isAdmissible_rimFs.1))

theorem space_twoWhisker : twoWhisker.space = model.dualTwo ∪ segment ℝ foot tip := by
  rw [twoWhisker, space_addSegment, ← two, space_two]

theorem space_threeWhisker : threeWhisker.space = model.dualThree ∪ segment ℝ foot tip := by
  rw [threeWhisker, space_addSegment, ← three, space_three]

theorem tip_not_mem : tip ∉ model.dualTwo ∧ tip ∉ model.dualThree := by
  have h : tip ∉ model.solid := by
    rw [solid_eq, mem_ofPred_eq, tip, gauge_smul zero_le_two, gauge_foot]
    norm_num
  refine ⟨fun hm => h ?_, fun hm => h ?_⟩
  · exact space_piece_subset_solid injOn_twoFs isAdmissible_twoFs (space_two.symm.subset hm)
  · exact space_piece_subset_solid injOn_threeFs isAdmissible_threeFs (space_three.symm.subset hm)

theorem finite_faces_piece (h : InjOn toPoint (onFinsupp (𝕜 := ℝ) (complexOf Fs)).space) :
    (piece Fs h).faces.Finite := by
  classical
  exact finite_faces_imageOfInjOn _ _ h (finite_faces_onFinsupp _)

/-- Two pieces with the same part on the boundary are exchanged next to the segment. -/
theorem isSpineExchange_whisker {Gs : Finset (Finset (Finset (Fin 5)))}
    (hF : InjOn toPoint (onFinsupp (𝕜 := ℝ) (complexOf Fs)).space)
    (hG : InjOn toPoint (onFinsupp (𝕜 := ℝ) (complexOf Gs)).space)
    (hFS : (piece Fs hF).space ⊆ model.solid) (hGS : (piece Gs hG).space ⊆ model.solid)
    (hFfr : (piece Fs hF).space ∩ frontier model.solid = rimGraph.space)
    (hGfr : (piece Gs hG).space ∩ frontier model.solid = rimGraph.space)
    {P P' : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    (hP : P.space = (piece Fs hF).space ∪ segment ℝ foot tip)
    (hP' : P'.space = (piece Gs hG).space ∪ segment ℝ foot tip) :
    IsSpineExchange model.solid (piece Fs hF).space (piece Gs hG).space P P' := by
  classical
  have hgle : ∀ x ∈ (piece Fs hF).space, gauge x ≤ 1 := fun x hx => by
    simpa [solid_eq] using hFS hx
  have hcut : id '' ((piece Fs hF).space \ frontier model.solid) = P.space ∩ {x | gauge x < 1} := by
    rw [image_id, hP]
    ext x
    simp only [mem_sdiff, mem_frontier_solid, mem_inter_iff, mem_union, mem_ofPred_eq]
    refine ⟨fun h => ⟨Or.inl h.1, lt_of_le_of_ne (hgle x h.1) h.2⟩, fun ⟨h, h1⟩ => ?_⟩
    rcases h with h | h
    · exact ⟨h, h1.ne⟩
    · exact absurd h1 (not_lt.2 (gauge_segment h).1)
  have hR : P.space \ id '' ((piece Fs hF).space \ frontier model.solid) = rimWhisker.space := by
    rw [hcut, rimWhisker, space_addSegment, ← rimGraph, hP, ← hFfr]
    ext x
    simp only [mem_sdiff, mem_union, mem_inter_iff, mem_frontier_solid, mem_ofPred_eq]
    refine ⟨fun ⟨h, h1⟩ => h.imp (fun h' => ⟨h', (hgle x h').antisymm (not_lt.1 fun hlt =>
      h1 ⟨h, hlt⟩)⟩) id, ?_⟩
    rintro (⟨h, h1⟩ | h)
    · exact ⟨Or.inl h, fun h' => h'.2.ne h1⟩
    · exact ⟨Or.inr h, fun h' => not_lt.2 (gauge_segment h).1 h'.2⟩
  have hfoot : foot ∈ rimGraph.space := rimGraph.vertices_subset_space
    (foot_mem_vertices injOn_rimFs (by decide +kernel))
  have hrim : rimWhisker.space = rimGraph.space ∪ segment ℝ foot tip := by
    rw [rimWhisker, space_addSegment, ← rimGraph]
  have hsub : rimGraph.space ⊆ (piece Gs hG).space := hGfr ▸ inter_subset_left
  refine ⟨id, id, id, isPLEmbeddingOn_id hF, by rw [image_id, hP]; exact subset_union_left, ?_,
    isPLEmbeddingOn_id hG, ?_, ?_, ?_, fun _ _ => rfl⟩
  · rw [hcut, preimage_inter]
    exact (by simp : IsOpen ((↑) ⁻¹' P.space : Set P.space)).inter
      ((isOpen_lt continuous_gauge continuous_const).preimage continuous_subtype_val)
  · rw [hR]
    have hfin : rimWhisker.faces.Finite :=
      finite_faces_addSegment (finite_faces_piece injOn_rimFs) _ _ _
    exact ⟨injOn_id _, rimWhisker, rfl, hfin, rimWhisker, hfin, rfl,
      fun _ _ => ⟨AffineMap.id ℝ _, fun _ _ => rfl⟩⟩
  · rw [hR, image_id, image_id, hrim, hP', ← union_assoc,
      union_eq_self_of_subset_right hsub]
  · rw [hR, image_id, image_id, image_id, hrim, hGfr]
    refine Subset.antisymm ?_ fun x hx => ⟨hsub hx, Or.inl hx⟩
    rintro x ⟨hxG, hx | hx⟩
    · exact hx
    · rw [(gauge_segment hx).2 (by simpa [solid_eq] using hGS hxG)]
      exact hfoot

/-- Next to the segment the two butterflies are exchanged for the three. -/
theorem isSpineExchange_twoWhisker :
    IsSpineExchange model.solid model.dualTwo model.dualThree twoWhisker threeWhisker := by
  rw [← space_two, ← space_three]
  exact isSpineExchange_whisker injOn_twoFs injOn_threeFs
    (space_piece_subset_solid injOn_twoFs isAdmissible_twoFs)
    (space_piece_subset_solid injOn_threeFs isAdmissible_threeFs)
    (by rw [← two, space_two]; exact dualTwo_inter_frontier)
    (by rw [← three, space_three]; exact dualThree_inter_frontier)
    (by rw [space_twoWhisker, ← space_two, two]) (by rw [space_threeWhisker, ← space_three, three])

/-- Next to the segment the two butterflies become the three by a 2–3 move. -/
theorem isSpineMoveTwoThree_whisker : IsSpineMoveTwoThree twoWhisker threeWhisker :=
  ⟨model, isSpineExchange_twoWhisker⟩

theorem foot_eq : foot = ![1 / 2, 0, 1 / 2] ∧ tip = ![1, 0, 1] := by
  constructor <;> ext i <;> fin_cases i <;> simp [tip, foot, centre, pts]

/-- Next to the segment the three butterflies become the two by a 3–2 move. -/
theorem isSpineMoveThreeTwo_whisker : IsSpineMoveThreeTwo threeWhisker twoWhisker := by
  refine ⟨model, ?_⟩
  rw [← space_two, ← space_three]
  exact isSpineExchange_whisker injOn_threeFs injOn_twoFs
    (space_piece_subset_solid injOn_threeFs isAdmissible_threeFs)
    (space_piece_subset_solid injOn_twoFs isAdmissible_twoFs)
    (by rw [← three, space_three]; exact dualThree_inter_frontier)
    (by rw [← two, space_two]; exact dualTwo_inter_frontier)
    (by rw [space_threeWhisker, ← space_three, three]) (by rw [space_twoWhisker, ← space_two, two])

end SpineMoveWhisker
