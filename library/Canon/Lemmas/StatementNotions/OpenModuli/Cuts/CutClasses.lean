/-
The arcs of a surface that is cut along strips.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.CutPieces
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.StripPieces

/-!
# The arcs of a cut surface

The seams of a surface that is cut along wide strips are homotopic to the middle arcs of the strips.

## Main definitions

* `StatementNotions.OpenModuli.SurfaceFamily.IsWideStrips.strip`: the middle parts as strips.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.StripCut.union_arcClasses_eq`
-/

open ChainFactorization Set Filter Function Topology Manifold OpenClosedTFT
open scoped ContDiff unitInterval

universe u

noncomputable section

namespace StatementNotions.OpenModuli

attribute [local instance] inhabitedExtendedSimplex

/-- The classes of the arc of one of the strips. -/
theorem pair_subset_arcClasses {S ι : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] (κ : ι → Strip S) (i : ι) :
    {.mk (κ i).arc, ArcClass.reverse (.mk (κ i).arc)} ⊆ arcClasses κ :=
  subset_iUnion (fun i => ({.mk (κ i).arc, ArcClass.reverse (.mk (κ i).arc)} :
    Set (ArcClass ((𝓡∂ 2).boundary S)))) i

namespace SurfaceFamily

variable {L : Type u} {α β : OpenClosedBoundary L} {ι : Type} {Z : SurfaceFamily α β 0}
  {w : ι → EuclideanHalfSpace 2 → Z.carrier}

/-- The middle parts of wide strips as strips. -/
def IsWideStrips.strip (h : Z.IsWideStrips w) (k : ι) : Strip Z.carrier where
  toFun z := w k z.1
  isLocalDiffeomorph z := IsLocalDiffeomorphAt.comp
    (hf := isLocalDiffeomorph_subtype_val halfAnnulus z)
    (hg := h.isLocalDiffeomorphAt k z.1 (norm_pos_iff.1 (one_pos.trans z.2.1)))
  injective z z' e := Subtype.ext (h.eq_of_eq (norm_pos_iff.1 (one_pos.trans z.2.1))
    (norm_pos_iff.1 (one_pos.trans z'.2.1)) e).2

/-- The middle arcs of the strips. -/
theorem IsWideStrips.iUnion_range_arc (h : Z.IsWideStrips w) :
    ⋃ k, range (h.strip k).arc.1 = Z.cuts w := by
  refine iUnion_congr fun k => ?_
  rw [Strip.range_arc]
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z.1, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    have hz : ‖z.1‖ = 3 := hz
    exact ⟨⟨z, by rw [hz]; norm_num, by rw [hz]; norm_num⟩, hz, rfl⟩

namespace StripCut

variable (c : Z.StripCut w) (h : Z.IsWideStrips w) (b : ExtendedSimplex 0)

/-- The classes of the seams at the incoming boundaries. -/
theorem mk_arc_seams_inl (k : Fin α.numOpen) :
    (.mk (c.isComposite.seams b (c.index.symm (.inl k))).arc :
      ArcClass ((𝓡∂ 2).boundary Z.carrier)) = .mk (Z.collarStrip b (.inl k)).arc := by
  obtain rfl := Subsingleton.elim default b
  refine congrArg (fun s : Strip Z.carrier => ZerothHomotopy.mk s.arc)
    (Strip.ext (funext fun z => ?_))
  refine (c.right_incoming default _ z).trans ?_
  rw [Equiv.apply_symm_apply]
  rfl

include h

/-- The classes of the seams of the strips. -/
theorem mk_arc_seams_inr (k : ι) :
    (.mk (c.isComposite.seams b (c.index.symm (.inr (k, false)))).arc :
      ArcClass ((𝓡∂ 2).boundary Z.carrier)) = .mk (h.strip k).arc := by
  obtain rfl := Subsingleton.elim default b
  let r : I → ℝ := fun t => 3 - 2 * t
  have hr : ∀ t, 0 < r t := fun t => by linarith [t.2.2]
  let f : I × I → EuclideanHalfSpace 2 := fun q =>
    ⟨r q.1 • (middlePoint q.2).1.1, mul_nonneg (hr q.1).le (middlePoint q.2).1.2⟩
  have hf : Continuous f := by
    have h1 : Continuous r := by fun_prop
    exact ((h1.comp continuous_fst).smul (continuous_subtype_val.comp (continuous_subtype_val.comp
      (middleArc.1.continuous.comp continuous_snd)))).subtype_mk _
  have hf0 : ∀ q, (f q).1 ≠ 0 := fun q => smul_ne_zero (hr q.1).ne'
    (norm_pos_iff.1 (one_pos.trans (middlePoint q.2).2.1))
  have hw : ∀ q, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (w k) (f q) := fun q =>
    h.isLocalDiffeomorphAt k _ (hf0 q)
  have hb : ∀ q, (middlePoint q.2).1.1 0 = 0 → w k (f q) ∈ (𝓡∂ 2).boundary Z.carrier := fun q hq =>
    ((hw q).isBoundaryPoint_iff (by simp)).1 (HalfSpace.mem_boundary_iff.2 (by
      show r q.1 * (middlePoint q.2).1.1 0 = 0
      rw [hq, mul_zero]))
  refine ArcClass.mk_eq_mk_of_homotopy ⟨fun q => w k (f q), continuous_iff_continuousAt.2 fun q =>
    (hw q).contMDiffAt.continuousAt.comp hf.continuousAt⟩ (fun s => ?_) (fun s => ?_)
    fun t => ⟨hb _ (by simp [middlePoint]), hb _ (by simp [middlePoint])⟩
  · refine Eq.trans ?_ (c.right_incoming default _ _).symm
    rw [Equiv.apply_symm_apply]
    exact congrArg (w k) (Subtype.ext (by simp [f, r, seamMap, coe_dilation]; rfl))
  · exact congrArg (w k) (Subtype.ext (by simp [f, r]; norm_num; rfl))

/-- The same for the other end of the strips. -/
theorem mk_arc_seams_inr' (k : ι) :
    (.mk (c.isComposite.seams b (c.index.symm (.inr (k, true)))).arc :
      ArcClass ((𝓡∂ 2).boundary Z.carrier)) = ArcClass.reverse (.mk (h.strip k).arc) := by
  rw [← c.mk_arc_seams_inr h b k]
  exact c.isComposite.mk_arc_seams_eq_reverse b (fun x => (c.strips_spec h x).1)
    (c.next_inr h k false) (c.next_inr h k true)

/-- The classes of all seams. -/
theorem arcClasses_seams : arcClasses (c.isComposite.seams b) =
    arcClasses (Z.collarStrip b ∘ .inl) ∪ arcClasses h.strip := by
  refine Subset.antisymm (iUnion_subset fun l => ?_) (union_subset (iUnion_subset fun k => ?_)
    (iUnion_subset fun k => ?_))
  · obtain ⟨l, rfl⟩ := c.index.symm.surjective l
    rcases l with k | ⟨k, _ | _⟩
    · rw [c.mk_arc_seams_inl]
      exact (pair_subset_arcClasses (Z.collarStrip b ∘ .inl) k).trans subset_union_left
    · rw [c.mk_arc_seams_inr h]
      exact (pair_subset_arcClasses h.strip k).trans subset_union_right
    · rw [c.mk_arc_seams_inr' h, ArcClass.reverse_reverse, pair_comm]
      exact (pair_subset_arcClasses h.strip k).trans subset_union_right
  · rw [comp_apply, ← c.mk_arc_seams_inl]
    exact pair_subset_arcClasses _ _
  · rw [← c.mk_arc_seams_inr h b]
    exact pair_subset_arcClasses _ _

/-- **The arcs of the cut surface.** -/
theorem union_arcClasses_eq : constantArcs ((𝓡∂ 2).boundary Z.carrier) ∪
    c.isComposite.right.isEmbeddingFamily.arcs '' arcClasses (c.rest.collarStrip b) =
      constantArcs _ ∪ arcClasses (Z.collarStrip b) ∪ arcClasses h.strip := by
  have hj := c.isComposite.right.isEmbeddingFamily
  have h1 : Strip.map (hj.isLocalDiffeomorph_apply b) (hj.injective b) ∘ c.rest.collarStrip b =
      Sum.elim (c.isComposite.seams b) (Z.collarStrip b ∘ .inr) := funext fun e => by
    rcases e with l | k
    · rfl
    · exact Strip.ext (funext fun z => (c.isComposite.outgoing k b z).symm)
  have h2 : arcClasses (Z.collarStrip b) = arcClasses (Z.collarStrip b ∘ .inl) ∪
      arcClasses (Z.collarStrip b ∘ .inr) := iUnion_sum
  rw [← hj.mapArcs_eq_arcs b, mapArcs_arcClasses _ (hj.injective b), h1, arcClasses_sum,
    c.arcClasses_seams h, h2, union_right_comm, ← union_assoc]

end StripCut

end SurfaceFamily

end StatementNotions.OpenModuli
