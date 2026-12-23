/-
The parts of a surface that is cut along strips.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.AlongStrips
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.FewEnds
import Canon.Lemmas.StatementNotions.OpenModuli.FillingGlue

/-!
# The parts of a cut surface

The strips of a surface that is cut along them are simply connected and have two open boundaries,
and the rest is simply connected if the middle arcs cut the surface into simply connected pieces.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.StripCut.next_next`: the strips have two ends.
* `StatementNotions.OpenModuli.SurfaceFamily.StripCut.isSimplyConnected_rest`
-/

open ChainFactorization Set Filter Function Topology Manifold OpenClosedTFT
open scoped ContDiff unitInterval

universe u

noncomputable section

namespace StatementNotions.OpenModuli

attribute [local instance] inhabitedExtendedSimplex

/-- The components of the source of an open embedding. -/
theorem image_connectedComponent {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] {f : S → T}
    (hf : IsOpenEmbedding f) (x : S) :
    f '' connectedComponent x = connectedComponentIn (range f) (f x) := by
  have h := connectedComponentIn_image_union hf isOpen_univ isOpen_empty (disjoint_empty _)
    (mem_univ x)
  rwa [image_univ, union_empty, connectedComponentIn_univ, eq_comm] at h

/-- The ends of the half-circle of radius `3` in the two halves of a strip. -/
theorem seamMap_middlePoint (s : Bool) :
    seamMap s (middlePoint 0).1 = edgePoint (if s then -1 else 9) ∧
      seamMap s (middlePoint 1).1 = edgePoint (if s then 1 else -9) := by
  have h0 : (middlePoint 0).1.1 = !₂[0, 3] := by
    ext i
    fin_cases i <;> simp [middlePoint]
  have h1 : (middlePoint 1).1.1 = !₂[0, -3] := by
    ext i
    fin_cases i <;> simp [middlePoint]
  cases s
  · constructor <;> refine Subtype.ext ?_ <;> ext i <;> fin_cases i <;>
      norm_num [seamMap, coe_dilation, h0, h1, edgePoint]
  · constructor <;> refine Subtype.ext (toComplex.injective ?_) <;>
      simp only [seamMap, if_true, coe_dilation, map_smul, toComplex_halfTurn, h0, h1] <;>
      apply Complex.ext <;> norm_num [toComplex_apply, edgePoint, Complex.div_re, Complex.div_im,
        Complex.normSq]

namespace SurfaceFamily.StripCut

variable {L : Type u} {α β : OpenClosedBoundary L} {ι : Type} {Z : SurfaceFamily α β 0}
  {w : ι → EuclideanHalfSpace 2 → Z.carrier} (c : Z.StripCut w) (h : Z.IsWideStrips w)

/-- The seams are the incoming collars of the rest. -/
theorem right_incoming (b : ExtendedSimplex 0) (k : Fin c.middle.numOpen) (z : halfAnnulus) :
    c.right b (c.rest.incoming k b z) = Z.seam w (c.index k) z := by
  rw [← c.left_outgoing b, ← (c.isComposite.eq_iff b _ _).2 ⟨k, z, rfl, rfl⟩]

/-- The components of the rest are simply connected. -/
theorem isSimplyConnected_rest (hZ : ∀ x ∉ Z.cuts w,
    SimplyConnectedSpace (connectedComponentIn (Z.cuts w)ᶜ x)) (x : c.rest.carrier) :
    SimplyConnectedSpace (connectedComponent x) := by
  have hj := c.isComposite.right.isEmbeddingFamily.isOpenEmbedding default
  refine hj.isEmbedding.isSimplyConnected_image.1 ?_
  rw [image_connectedComponent hj, c.range_right]
  exact hZ _ ((c.range_right default).le ⟨x, rfl⟩)

include h

/-- The components of the strips. -/
theorem exists_image_eq (x : c.strips.carrier) :
    ∃ k, c.left default '' connectedComponent x = Z.stripPart w k := by
  have hi := c.isComposite.left.isEmbeddingFamily.isOpenEmbedding default
  obtain ⟨k, hk⟩ := mem_iUnion.1 ((c.range_left default).le ⟨x, rfl⟩)
  exact ⟨k, by rw [image_connectedComponent hi, c.range_left, h.connectedComponentIn_strips hk]⟩

/-- The strips are simply connected and have open boundaries. -/
theorem strips_spec (x : c.strips.carrier) :
    SimplyConnectedSpace (connectedComponent x) ∧ (c.strips.endsAt x).Nonempty := by
  have hi := c.isComposite.left.isEmbeddingFamily.isOpenEmbedding default
  obtain ⟨k, hk⟩ := c.exists_image_eq h x
  refine ⟨hi.isEmbedding.isSimplyConnected_image.1 (hk ▸ h.isSimplyConnected_stripPart k), ?_⟩
  obtain ⟨l, rfl⟩ : ∃ l : Fin α.numOpen ⊕ ι × Bool, l.map id Prod.fst = k := by
    rcases k with k | k
    exacts [⟨.inl k, rfl⟩, ⟨.inr (k, false), rfl⟩]
  refine ⟨.inr (c.index.symm l), (mem_endsAt_iff default (middlePoint 0)).2 ?_⟩
  have h1 := IsWideStrips.seam_mem_stripPart (Z := Z) (w := w) l (middlePoint 0)
  rw [← hk, ← c.index.apply_symm_apply l, ← c.left_outgoing default] at h1
  exact (hi.injective.mem_set_image).1 h1

/-- Boundary points of a strip on one side. -/
theorem mk_eq_mk {k : ι} {u v : ℝ} {x y : (𝓡∂ 2).boundary c.strips.carrier}
    (hx : c.left default x = w k (edgePoint u)) (hy : c.left default y = w k (edgePoint v))
    (huv : ∀ t ∈ uIcc u v, 3 / 8 < |t| ∧ |t| < 24) : ConnectedComponents.mk x = .mk y := by
  have hi := c.isComposite.left.isEmbeddingFamily
  have h0 : ∀ t ∈ uIcc u v, (edgePoint t).1 ≠ 0 := fun t ht =>
    norm_pos_iff.1 (by rw [norm_edgePoint]; linarith [(huv t ht).1])
  have h1 : w k '' (edgePoint '' uIcc u v) ⊆ range (c.left default) := by
    rw [c.range_left]
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    have := huv t ht
    rw [← norm_edgePoint] at this
    exact mem_iUnion.2 ⟨.inr k, _, this, rfl⟩
  refine mk_eq_mk_of_isPreconnected
    (A := c.left default ⁻¹' (w k '' (edgePoint '' uIcc u v))) ?_ ?_
    ⟨_, ⟨u, left_mem_uIcc, rfl⟩, hx.symm⟩ ⟨_, ⟨v, right_mem_uIcc, rfl⟩, hy.symm⟩
  · rw [← (hi.isOpenEmbedding default).isInducing.isPreconnected_image,
      image_preimage_eq_of_subset h1]
    refine (isPreconnected_uIcc.image _ continuous_edgePoint.continuousOn).image _ ?_
    rintro _ ⟨t, ht, rfl⟩
    exact (h.isLocalDiffeomorphAt k _ (h0 t ht)).contMDiffAt.continuousAt.continuousWithinAt
  · rintro z ⟨_, ⟨t, ht, rfl⟩, hz⟩
    refine (hi.mem_boundary_iff default).1 (hz ▸ ?_)
    exact ((h.isLocalDiffeomorphAt k _ (h0 t ht)).isBoundaryPoint_iff (by simp)).1
      ((HalfSpace.mem_boundary_iff (z := edgePoint t)).2 rfl)

omit h in
/-- The strips at the incoming boundaries are thin. -/
theorem side_inl (k : Fin α.numOpen) (s : Bool) :
    c.strips.side (.inl k) s = c.strips.side (.inr (c.index.symm (.inl k))) s := by
  have h' : (fun b => (c.strips.collarStrip b (.inl k)).toFun) =
      fun b => (c.strips.collarStrip b (.inr (c.index.symm (.inl k)))).toFun :=
    funext fun b => funext fun z => c.isComposite.left.isEmbeddingFamily.injective b (by
      obtain rfl := Subsingleton.elim default b
      refine (c.isComposite.incoming k default z).symm.trans (Eq.trans ?_
        (c.left_outgoing default _ z).symm)
      rw [Equiv.apply_symm_apply]
      rfl)
  simp only [side, h']

/-- The two sides of a strip. -/
theorem side_inr (k : ι) (s : Bool) : c.strips.side (.inr (c.index.symm (.inr (k, s)))) true =
    c.strips.side (.inr (c.index.symm (.inr (k, !s)))) false := by
  have hb : ∀ l t, (t = 0 ∨ t = 1) → (c.strips.collarStrip default (.inr l)).toFun (middlePoint t) ∈
      (𝓡∂ 2).boundary c.strips.carrier := fun l t ht =>
    ((isEmbeddingFamily_collarStrip (X := c.strips) (.inr l)).mem_boundary_iff default).2 (by
      rcases ht with rfl | rfl
      exacts [middleArc.2.1, middleArc.2.2])
  have h1 := mk_eq_side (X := c.strips) (b := default) (e := .inr (c.index.symm (.inr (k, s))))
    (x := ⟨_, hb _ 0 (.inl rfl)⟩) rfl
  have h2 := mk_eq_side (X := c.strips) (b := default) (e := .inr (c.index.symm (.inr (k, !s))))
    (x := ⟨_, hb _ 1 (.inr rfl)⟩) rfl
  rw [show decide (0 < (middlePoint 0).1.1 1) = true by simp [middlePoint]] at h1
  rw [show decide (0 < (middlePoint 1).1.1 1) = false by simp [middlePoint]] at h2
  rw [← h1, ← h2]
  refine c.mk_eq_mk h (k := k) (u := if s then -1 else 9) (v := if !s then 1 else -9) ?_ ?_ ?_
  · refine (c.left_outgoing default _ _).trans ?_
    rw [Equiv.apply_symm_apply, ← (seamMap_middlePoint s).1]
    rfl
  · refine (c.left_outgoing default _ _).trans ?_
    rw [Equiv.apply_symm_apply, ← (seamMap_middlePoint !s).2]
    rfl
  · intro t ht
    cases s
    · simp only [Bool.false_eq_true, if_false, Bool.not_false, if_true] at ht
      rw [uIcc_of_ge (by norm_num)] at ht
      rw [abs_of_pos (by linarith [ht.1])]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · simp only [if_true, Bool.not_true, Bool.false_eq_true, if_false] at ht
      rw [uIcc_of_ge (by norm_num)] at ht
      rw [abs_of_neg (by linarith [ht.2])]
      exact ⟨by linarith [ht.2], by linarith [ht.1]⟩

omit h in
/-- The order of the open boundaries of the thin strips. -/
theorem next_inl (k : Fin α.numOpen) :
    c.strips.next (.inl k) = .inr (c.index.symm (.inl k)) ∧
      c.strips.next (.inr (c.index.symm (.inl k))) = .inl k :=
  ⟨next_eq_iff.2 (c.side_inl k false), next_eq_iff.2 (c.side_inl k true).symm⟩

/-- The order of the open boundaries of the wide strips. -/
theorem next_inr (k : ι) (s : Bool) : c.strips.next (.inr (c.index.symm (.inr (k, s)))) =
    .inr (c.index.symm (.inr (k, !s))) := next_eq_iff.2 (c.side_inr h k s)

/-- **The strips have two ends.** -/
theorem next_next (e : Fin α.numOpen ⊕ Fin c.middle.numOpen) :
    c.strips.next (c.strips.next e) = e ∧ c.strips.next e ≠ e := by
  rcases e with k | l
  · rw [(c.next_inl k).1, (c.next_inl k).2]
    exact ⟨rfl, by simp⟩
  · obtain ⟨l, rfl⟩ := c.index.symm.surjective l
    rcases l with k | ⟨k, s⟩
    · rw [(c.next_inl k).2, (c.next_inl k).1]
      exact ⟨rfl, by simp⟩
    · rw [c.next_inr h, c.next_inr h, Bool.not_not]
      exact ⟨rfl, by simp⟩

end SurfaceFamily.StripCut

end StatementNotions.OpenModuli
