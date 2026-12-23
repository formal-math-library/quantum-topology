import Canon.Lemmas.Topology.ManifoldGraph.CellEmbedding
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# An arc in the half-line and a segment of the line

Labelled graphs in dimension one, with a vertex on the boundary: the arc from `1` to the boundary
point `0` of the half-line `[0, ∞)`, and the segment from `1` to `-1` of the line, which contains
the image of the arc under the inclusion of the half-line and runs on through the image of the
boundary point.
-/

open Set
open scoped Manifold ContDiff

namespace ManifoldGraph.HalfLine

/-! ### Points of the line and of the half-line -/

/-- The point of the line with coordinate `s`. -/
noncomputable def pt (s : ℝ) : EuclideanSpace ℝ (Fin 1) := s • EuclideanSpace.single 0 1

/-- The coordinate of the point `pt s` is `s`. -/
@[simp]
theorem pt_apply (s : ℝ) : pt s 0 = s := by simp [pt]

/-- Points of the line with the same coordinate are equal. -/
theorem pt_inj {s t : ℝ} : pt s = pt t ↔ s = t :=
  ⟨fun h => by simpa using congrArg (fun y : EuclideanSpace ℝ (Fin 1) => y 0) h, fun h => h ▸ rfl⟩

/-- Every point of the line is the point of its coordinate. -/
theorem eq_pt (y : EuclideanSpace ℝ (Fin 1)) : y = pt (y 0) := by
  ext i
  fin_cases i
  simp [pt]

/-- The velocity of a point that moves on the line with coordinate `a + b t`. -/
theorem hasDerivAt_pt (a b t : ℝ) : HasDerivAt (fun t : ℝ => pt (a + b * t)) (pt b) t := by
  simpa [pt] using
    HasDerivAt.smul_const (HasDerivAt.const_add a (HasDerivAt.const_mul b (hasDerivAt_id t)))
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))

/-- A point that moves on the line with coordinate `a + b t` moves smoothly. -/
theorem contDiff_pt (a b : ℝ) : ContDiff ℝ ∞ (fun t : ℝ => pt (a + b * t)) := by
  unfold pt
  fun_prop

/-- A curve in the line with nonzero velocity has a nonzero derivative within `[0, 1]`. -/
theorem fderivWithin_ne_zero {g : ℝ → EuclideanSpace ℝ (Fin 1)} {c : EuclideanSpace ℝ (Fin 1)}
    {t : ℝ} (hg : HasDerivAt g c t) (hc : c ≠ 0) (ht : t ∈ Icc (0 : ℝ) 1) :
    fderivWithin ℝ g (Icc 0 1) t ≠ 0 := by
  intro h
  have h1 := congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) => L 1) h
  simp only [fderivWithin_derivWithin, zero_apply] at h1
  rw [hg.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)] at h1
  exact hc h1

/-- The inclusion of the half-line in the line is a smooth embedding. -/
theorem isSmoothEmbedding_incl :
    Manifold.IsSmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞ (𝓡∂ 1) := by
  refine ⟨Manifold.IsImmersionOfComplement.isImmersion (F := PUnit.{1}) fun x => ?_,
    (𝓡∂ 1).isClosedEmbedding.isEmbedding⟩
  exact Manifold.IsImmersionAtOfComplement.mk_of_continuousAt (𝓡∂ 1).continuousAt
    (.prodUnique _ _ _) (.refl _) (.refl _) (by simp) (by simp)
    (IsManifold.subset_maximalAtlas (by simp)) (IsManifold.subset_maximalAtlas (by simp))
    fun y hy => by
      have hy' : y ∈ range (𝓡∂ 1) := by simpa using hy
      simpa using (𝓡∂ 1).right_inv hy'

/-- The point of the half-line with coordinate `s`, for `0 ≤ s`. -/
noncomputable def hpt (s : ℝ) : EuclideanHalfSpace 1 := (𝓡∂ 1).symm (pt s)

/-- The inclusion of the half-line carries the point of coordinate `s` to the point of coordinate
`s`. -/
theorem incl_hpt {s : ℝ} (hs : 0 ≤ s) : (𝓡∂ 1) (hpt s) = pt s := by
  have h : pt s ∈ range (𝓡∂ 1) := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    show 0 ≤ pt s 0
    simpa using hs
  exact (𝓡∂ 1).right_inv h

/-- Points of the half-line with the same coordinate are equal. -/
theorem hpt_inj {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : hpt s = hpt t ↔ s = t :=
  ⟨fun h => pt_inj.1 (by rw [← incl_hpt hs, ← incl_hpt ht, h]), fun h => h ▸ rfl⟩

/-- A point of the half-line is a boundary point exactly when its coordinate is `0`. -/
theorem mem_boundary_halfLine (x : EuclideanHalfSpace 1) :
    x ∈ (𝓡∂ 1).boundary (EuclideanHalfSpace 1) ↔ x.val 0 = 0 := by
  rw [ModelWithCorners.boundary, mem_ofPred_eq, ModelWithCorners.isBoundaryPoint_iff,
    frontier_range_modelWithCornersEuclideanHalfSpace]
  simp [eq_comm, chartAt_self_eq]

/-- The boundary of the half-line is its point `0`. -/
theorem boundary_halfLine : (𝓡∂ 1).boundary (EuclideanHalfSpace 1) = {hpt 0} := by
  ext x
  rw [mem_boundary_halfLine, mem_singleton_iff]
  constructor
  · intro h
    have hx : (𝓡∂ 1) x = pt 0 := by
      rw [eq_pt ((𝓡∂ 1) x)]
      exact congrArg pt h
    exact (𝓡∂ 1).injective (hx.trans (incl_hpt le_rfl).symm)
  · rintro rfl
    exact (congrArg (fun y : EuclideanSpace ℝ (Fin 1) => y 0) (incl_hpt le_rfl)).trans
      (pt_apply 0)

/-! ### The arc in the half-line -/

/-- A curve with distinct ends has exactly one end at each of its two end points. -/
theorem card_ends {X : Type*} (f : ℝ → X) (h : f 0 ≠ f 1) {v : X} (hv : v = f 0 ∨ v = f 1) :
    Nat.card {p : Fin 1 × Bool // f (if p.2 then 1 else 0) = v} = 1 := by
  rw [Nat.card_eq_one_iff_exists]
  have key : ∀ c : Bool, f (if c then 1 else 0) = v → ∀ d : Bool,
      f (if d then 1 else 0) = v → c = d := by
    intro c hc d hd
    cases c <;> cases d
    · rfl
    · exact absurd (hc.trans hd.symm) h
    · exact absurd (hd.trans hc.symm) h
    · rfl
  rcases hv with rfl | rfl
  · exact ⟨⟨(0, false), rfl⟩, fun ⟨⟨_, c⟩, hc⟩ =>
      Subtype.ext (Prod.ext (Subsingleton.elim _ _) (key c hc false rfl))⟩
  · exact ⟨⟨(0, true), rfl⟩, fun ⟨⟨_, c⟩, hc⟩ =>
      Subtype.ext (Prod.ext (Subsingleton.elim _ _) (key c hc true rfl))⟩

/-- The arc `t ↦ 1 - t` of the half-line is smooth on `[0, 1]`. -/
theorem contMDiffOn_arc :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ (fun t : ℝ => hpt (1 + -1 * t)) (Icc 0 1) :=
  ((𝓡∂ 1).contMDiffOn_symm).comp (contDiff_pt 1 (-1)).contMDiff.contMDiffOn fun t ht => by
    rw [range_modelWithCornersEuclideanHalfSpace]
    show 0 ≤ pt (1 + -1 * t) 0
    rw [pt_apply]
    linarith [ht.2]

/-- The arc `t ↦ 1 - t` of the half-line has nonzero velocity on `[0, 1]`. -/
theorem mfderivWithin_arc_ne_zero {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 1) (fun t : ℝ => hpt (1 + -1 * t)) (Icc 0 1) t ≠ 0 := by
  intro h0
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) t :=
    (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt
  have hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 1) (fun t : ℝ => hpt (1 + -1 * t)) (Icc 0 1) t :=
    (contMDiffOn_arc t ht).mdifferentiableWithinAt (by simp)
  have hI : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (𝓡∂ 1)
      (hpt (1 + -1 * t)) :=
    (((𝓡∂ 1).contMDiff (n := ∞)) (hpt (1 + -1 * t))).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp_mfderivWithin t hI hγ hu
  rw [h0, ContinuousLinearMap.comp_zero,
    mfderivWithin_congr (f₁ := (𝓡∂ 1) ∘ fun t : ℝ => hpt (1 + -1 * t))
      (f := fun t : ℝ => pt (1 + -1 * t))
      (fun s hs => incl_hpt (by linarith [hs.2])) (incl_hpt (by linarith [ht.2])),
    mfderivWithin_eq_fderivWithin] at hcomp
  exact fderivWithin_ne_zero (hasDerivAt_pt 1 (-1) t)
    (fun h => by simpa using congrArg (fun y : EuclideanSpace ℝ (Fin 1) => y 0) h) ht hcomp

variable {Λ : Type*} {τ : Λ → Λ}

/-- The arc from `1` to the boundary point `0` of the half-line: two vertices, the inner one `1`
and the external one `0`, and one edge.  The orientation of the edge that points to the boundary
point carries the label `ℓ`, the other one `τ ℓ`. -/
noncomputable def halfArc (hτ : Function.Involutive τ) (ℓ : Λ) :
    LabeledManifoldGraph.WithBoundary (𝓡∂ 1) (EuclideanHalfSpace 1) τ {hpt 0} (fun _ => ℓ) where
  V := {hpt 1, hpt 0}
  finite_V := toFinite _
  nE := 1
  nC := 0
  edge _ t := hpt (1 + -1 * t)
  loop := Fin.elim0
  contMDiffOn_edge _ := contMDiffOn_arc
  mfderivWithin_edge_ne_zero _ _ ht := mfderivWithin_arc_ne_zero ht
  contMDiff_loop j := j.elim0
  mfderiv_loop_ne_zero j := j.elim0
  periodic_loop j := j.elim0
  edge_end_mem _ b := by cases b <;> simp
  cell_notMem := by
    rintro (_ | j) s hs
    · have hs' : s ∈ Ioo (0 : ℝ) 1 := hs
      show hpt (1 + -1 * s) ∉ ({hpt 1, hpt 0} : Set (EuclideanHalfSpace 1)) ∪
        (𝓡∂ 1).boundary (EuclideanHalfSpace 1)
      rw [boundary_halfLine]
      have h0 : (0 : ℝ) ≤ 1 + -1 * s := by linarith [hs'.2]
      rintro ((h | h) | h)
      · linarith [hs'.1, (hpt_inj h0 zero_le_one).1 h]
      · linarith [hs'.2, (hpt_inj h0 le_rfl).1 h]
      · linarith [hs'.2, (hpt_inj h0 le_rfl).1 h]
    · exact j.elim0
  cell_inj := by
    rintro (i | j) (i' | j') s s' hs hs' h
    · have hs1 : s ∈ Ioo (0 : ℝ) 1 := hs
      have hs2 : s' ∈ Ioo (0 : ℝ) 1 := hs'
      have h' := (hpt_inj (by linarith [hs1.2]) (by linarith [hs2.2])).1 h
      exact ⟨congrArg Sum.inl (Subsingleton.elim _ _), by linarith⟩
    · exact j'.elim0
    · exact j.elim0
    · exact j.elim0
  valence_ne_two v hv := by
    rw [card_ends (fun t : ℝ => hpt (1 + -1 * t))
      (fun h => by simpa using (hpt_inj (by norm_num) (by norm_num)).1 h) (by simpa using hv)]
    decide
  valence_ext v hv _ := card_ends (fun t : ℝ => hpt (1 + -1 * t))
    (fun h => by simpa using (hpt_inj (by norm_num) (by norm_num)).1 h) (by simpa using hv)
  label _ b := cond b ℓ (τ ℓ)
  involutive := hτ
  label_not _ b := by
    cases b
    · exact (hτ _).symm
    · rfl
  ext_eq := by
    rw [boundary_halfLine]
    ext x
    simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
    exact ⟨fun h => h.2, fun h => ⟨Or.inr h, h⟩⟩
  label_outward _ b h := by
    cases b
    · have h1 : hpt (1 + -1 * 0) = hpt 0 := by simpa using h
      exact absurd ((hpt_inj (by norm_num) le_rfl).1 h1) (by norm_num)
    · rfl

/-- The edge of the arc ends at the boundary point. -/
theorem halfArc_edge_one (hτ : Function.Involutive τ) (ℓ : Λ) (i : Fin (halfArc hτ ℓ).nE) :
    (halfArc hτ ℓ).edge i 1 = hpt 0 := by
  show hpt (1 + -1 * 1) = hpt 0
  norm_num

/-- The points of the arc are the points of the half-line with coordinate in `[0, 1]`. -/
theorem support_halfArc (hτ : Function.Involutive τ) (ℓ : Λ) :
    (halfArc hτ ℓ).support = hpt '' Icc 0 1 := by
  have h : (⋃ c, (halfArc hτ ℓ).path c '' (halfArc hτ ℓ).dom c) = hpt '' Icc 0 1 := by
    ext y
    simp only [mem_iUnion]
    constructor
    · rintro ⟨(_ | j), t, ht, rfl⟩
      · have ht' : t ∈ Icc (0 : ℝ) 1 := ht
        exact ⟨1 + -1 * t, ⟨by linarith [ht'.2], by linarith [ht'.1]⟩, rfl⟩
      · exact j.elim0
    · rintro ⟨s, hs, rfl⟩
      refine ⟨.inl (0 : Fin 1), 1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
      show hpt (1 + -1 * (1 - s)) = hpt s
      congr 1
      ring
  rw [ManifoldGraph.support, h]
  apply union_eq_self_of_subset_left
  rintro _ (rfl | rfl)
  · exact ⟨1, by simp, rfl⟩
  · exact ⟨0, by simp, rfl⟩

/-! ### The segment of the line -/

/-- The segment from `1` to `-1` of the line: two vertices and one edge, run from `1` to `-1`.
The orientation of the edge that points to `-1` carries the label `ℓ`, the other one `τ ℓ`.  The
line has no boundary, so the segment has no external vertex. -/
noncomputable def segment (hτ : Function.Involutive τ) (ℓ : Λ) (β : EuclideanSpace ℝ (Fin 1) → Λ) :
    LabeledManifoldGraph.WithBoundary 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) τ
      ∅ β where
  V := {pt 1, pt (-1)}
  finite_V := toFinite _
  nE := 1
  nC := 0
  edge _ t := pt (1 + -2 * t)
  loop := Fin.elim0
  contMDiffOn_edge _ := (contDiff_pt 1 (-2)).contMDiff.contMDiffOn
  mfderivWithin_edge_ne_zero _ t ht := by
    rw [mfderivWithin_eq_fderivWithin]
    exact fderivWithin_ne_zero (hasDerivAt_pt 1 (-2) t)
      (fun h => by simpa using congrArg (fun y : EuclideanSpace ℝ (Fin 1) => y 0) h) ht
  contMDiff_loop j := j.elim0
  mfderiv_loop_ne_zero j := j.elim0
  periodic_loop j := j.elim0
  edge_end_mem _ b := by cases b <;> norm_num
  cell_notMem := by
    rintro (_ | j) s hs
    · have hs' : s ∈ Ioo (0 : ℝ) 1 := hs
      show pt (1 + -2 * s) ∉ ({pt 1, pt (-1)} : Set (EuclideanSpace ℝ (Fin 1))) ∪
        𝓘(ℝ, EuclideanSpace ℝ (Fin 1)).boundary (EuclideanSpace ℝ (Fin 1))
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty, union_empty]
      rintro (h | h)
      · linarith [hs'.1, pt_inj.1 h]
      · linarith [hs'.2, pt_inj.1 (mem_singleton_iff.1 h)]
    · exact j.elim0
  cell_inj := by
    rintro (i | j) (i' | j') s s' hs hs' h
    · exact ⟨congrArg Sum.inl (Subsingleton.elim _ _), by linarith [pt_inj.1 h]⟩
    · exact j'.elim0
    · exact j.elim0
    · exact j.elim0
  valence_ne_two v hv := by
    have h1 : (1 : ℝ) + -2 = -1 := by norm_num
    rw [card_ends (fun t : ℝ => pt (1 + -2 * t)) (fun h => by simpa using pt_inj.1 h)
      (by simpa [h1] using hv)]
    decide
  valence_ext v _ hv := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hv
    exact hv.elim
  label _ b := cond b ℓ (τ ℓ)
  involutive := hτ
  label_not _ b := by
    cases b
    · exact (hτ _).symm
    · rfl
  ext_eq := by rw [ModelWithCorners.Boundaryless.boundary_eq_empty, inter_empty]
  label_outward _ _ h := h.elim

variable (hτ : Function.Involutive τ) (ℓ ℓ' : Λ) (β : EuclideanSpace ℝ (Fin 1) → Λ)

/-- The points of the segment are the points of the line with coordinate in `[-1, 1]`. -/
theorem support_segment : (segment hτ ℓ β).support = pt '' Icc (-1) 1 := by
  have h : (⋃ c, (segment hτ ℓ β).path c '' (segment hτ ℓ β).dom c) = pt '' Icc (-1) 1 := by
    ext y
    simp only [mem_iUnion]
    constructor
    · rintro ⟨(_ | j), t, ht, rfl⟩
      · have ht' : t ∈ Icc (0 : ℝ) 1 := ht
        exact ⟨1 + -2 * t, ⟨by linarith [ht'.2], by linarith [ht'.1]⟩, rfl⟩
      · exact j.elim0
    · rintro ⟨s, hs, rfl⟩
      refine ⟨.inl (0 : Fin 1), (1 - s) / 2, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
      show pt (1 + -2 * ((1 - s) / 2)) = pt s
      congr 1
      ring
  rw [ManifoldGraph.support, h]
  apply union_eq_self_of_subset_left
  rintro _ (rfl | rfl)
  · exact ⟨1, by simp, rfl⟩
  · exact ⟨-1, by simp, rfl⟩

/-! ### The arc inside the segment -/

/-- The segment meets the image of the half-line in the image of the arc. -/
theorem support_segment_inter_range :
    (segment hτ ℓ β).support ∩ range (𝓡∂ 1) = (𝓡∂ 1) '' (halfArc hτ ℓ').support := by
  rw [support_segment, support_halfArc, image_image, image_congr (fun s hs => incl_hpt hs.1),
    range_modelWithCornersEuclideanHalfSpace]
  ext y
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, hy⟩
    have h0 : 0 ≤ pt s 0 := hy
    rw [pt_apply] at h0
    exact ⟨s, ⟨h0, hs.2⟩, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    refine ⟨⟨s, ⟨by linarith [hs.1], hs.2⟩, rfl⟩, ?_⟩
    show 0 ≤ pt s 0
    rw [pt_apply]
    exact hs.1

/-- Away from the image of the boundary point, the vertices of the segment in the image of the
half-line are the images of the inner vertices of the arc: the point `1`. -/
theorem V_segment_inter_range :
    ((segment hτ ℓ β).V ∩ range (𝓡∂ 1)) \ (𝓡∂ 1) '' (𝓡∂ 1).boundary (EuclideanHalfSpace 1) =
      (𝓡∂ 1) '' ((halfArc hτ ℓ').V \ (𝓡∂ 1).boundary (EuclideanHalfSpace 1)) := by
  have hV : ({hpt 1, hpt 0} : Set (EuclideanHalfSpace 1)) \ {hpt 0} = {hpt 1} := by
    ext x
    simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
    exact ⟨fun h => h.1.resolve_right h.2, fun h => ⟨Or.inl h, h ▸ fun h' => by
      simpa using (hpt_inj zero_le_one le_rfl).1 h'⟩⟩
  rw [boundary_halfLine]
  show (({pt 1, pt (-1)} : Set (EuclideanSpace ℝ (Fin 1))) ∩ range (𝓡∂ 1)) \ (𝓡∂ 1) '' {hpt 0} =
    (𝓡∂ 1) '' (({hpt 1, hpt 0} : Set (EuclideanHalfSpace 1)) \ {hpt 0})
  rw [hV, image_singleton, image_singleton, incl_hpt le_rfl, incl_hpt zero_le_one,
    range_modelWithCornersEuclideanHalfSpace]
  ext y
  simp only [mem_sdiff, mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨rfl | rfl, h0⟩, -⟩
    · rfl
    · norm_num at h0
  · rintro rfl
    exact ⟨⟨Or.inl rfl, by simp⟩, fun h => by simpa using pt_inj.1 h⟩

/-- The image of the external vertex of the arc is not a vertex of the segment, which runs
through it. -/
theorem incl_hpt_zero_notMem_V_segment : (𝓡∂ 1) (hpt 0) ∉ (segment hτ ℓ β).V := by
  rw [incl_hpt le_rfl]
  show pt 0 ∉ ({pt 1, pt (-1)} : Set (EuclideanSpace ℝ (Fin 1)))
  simp [pt_inj]

/-- The inclusion of the half-line in the line, as a labelled embedding of the arc in the
segment: the edge of the arc runs along the first half of the edge of the segment. -/
noncomputable def inclEmbedding :
    (halfArc hτ ℓ).toLabeledManifoldGraph.Embedding (segment hτ ℓ β).toLabeledManifoldGraph :=
  LabeledManifoldGraph.Embedding.ofCells (𝓡∂ 1) isSmoothEmbedding_incl
    (fun x hx => ((support_segment_inter_range hτ ℓ ℓ β).symm.subset (mem_image_of_mem _ hx)).1)
    (W := {y : EuclideanSpace ℝ (Fin 1) | 0 < y 0}) (isOpen_lt continuous_const (by fun_prop))
    (by
      have hext : (halfArc hτ ℓ).extVertices = {hpt 0} := (halfArc hτ ℓ).ext_eq
      rw [hext, support_segment, support_halfArc]
      ext y
      constructor
      · rintro ⟨hy, s, hs, rfl⟩
        have h0 : 0 < pt s 0 := hy
        rw [pt_apply] at h0
        exact ⟨hpt s, ⟨⟨s, ⟨h0.le, hs.2⟩, rfl⟩, fun h => h0.ne' ((hpt_inj h0.le le_rfl).1 h)⟩,
          incl_hpt h0.le⟩
      · rintro ⟨x, ⟨⟨s, hs, rfl⟩, hx⟩, rfl⟩
        have h0 : 0 < s := lt_of_le_of_ne hs.1 fun h => hx (by rw [← h]; rfl)
        rw [incl_hpt hs.1]
        refine ⟨?_, s, ⟨by linarith, hs.2⟩, rfl⟩
        show 0 < pt s 0
        rw [pt_apply]
        exact h0)
    (by
      rintro (i | j)
      · refine ⟨.inl (0 : Fin 1), false, fun t => t / 2, ?_, ?_, ?_, fun b => ?_⟩
        · exact fun a _ b _ hab => by dsimp only; linarith
        · exact fun t ht => ⟨by dsimp only; linarith [ht.1], by dsimp only; linarith [ht.2]⟩
        · intro t ht
          have ht' : t ∈ Icc (0 : ℝ) 1 := ht
          show (𝓡∂ 1) (hpt (1 + -1 * t)) = pt (1 + -2 * (t / 2))
          rw [incl_hpt (by linarith [ht'.2])]
          congr 1
          ring
        · cases b <;> rfl
      · exact j.elim0)

end ManifoldGraph.HalfLine
