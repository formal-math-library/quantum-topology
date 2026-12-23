/-
Tests for enclosing loops, associated arcs and the matrix of tagged arcs.
-/
import Canon.MarkedSurface.TaggedArc.Associated
import Canon.MarkedSurface.TaggedArc.Tagged.Sanity
import Canon.MarkedSurface.TaggedArc.Witnesses.Digon
import Canon.Lemmas.MarkedSurface.TaggedArc.EnclosingLoopUnique
import Canon.Lemmas.MarkedSurface.TaggedArc.LoopAroundDetour
import Canon.Lemmas.MarkedSurface.TaggedArc.PlanarCrossing
import Canon.MarkedSurface.TaggedArc.Witnesses.Pentagon
import Canon.Lemmas.MarkedSurface.TaggedArc.RealisationUnique
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for the ideal triangulation of tagged arcs

On the half-plane with punctures `p`, `q`, `r` the arc `p q`, plain and notched at `q`, is replaced
by the arc and the loop at `p` around `q`; where all ends at a puncture are notched, the notches
only disappear. On the disc with five marked points on its boundary the two plain arcs of the cut
pentagon have the matrix of type A₂. In the once-punctured digon the arc to the puncture, plain
and notched there, gives the self-folded triangle and the zero matrix.
-/

namespace MarkedSurface

noncomputable section

open Set Metric
open scoped Manifold

section

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {M : Finset S} {ι : Type*}

/-- An enclosing loop cuts out a once-punctured monogon, so it carries no tagged arc. -/
theorem Arc.IsEnclosingLoop.cutsOut {l a : Arc I M} {b : S} (h : l.IsEnclosingLoop a b) :
    l.CutsOutOncePuncturedMonogon := by
  obtain ⟨-, C, C', hC, -, e, he, hcirc, -, hb⟩ := h
  exact ⟨C, hC, e, he, hcirc, by rw [hb, ncard_singleton]⟩

/-- The enclosed end point is not on the loop, whose end is the other end point of the arc. -/
theorem Arc.IsEnclosingLoop.notMem_ends {l a : Arc I M} {b : S} (h : l.IsEnclosingLoop a b) :
    b ∉ l.ends := by
  obtain ⟨-, C, C', hC, -, e, -, -, -, hb⟩ := h
  have hb' : b ∈ (range e ∩ ↑M) \ C := hb ▸ rfl
  exact fun h' => hb'.2 (hC.ends_eq ▸ h').1

/-- The enclosed arc stays in the monogon, so its ends are the enclosed point and the base. -/
theorem Arc.IsEnclosingLoop.ends_subset {l a : Arc I M} {b : S} (h : l.IsEnclosingLoop a b) :
    a.ends ⊆ insert b l.ends := by
  obtain ⟨-, C, C', hC, hC', e, -, -, hin, hb⟩ := h
  rw [hC'.ends_eq, hC.ends_eq]
  rintro x ⟨hx, hxM⟩
  by_cases hxC : x ∈ C
  · exact Or.inr ⟨hxC, hxM⟩
  · exact Or.inl (mem_singleton_iff.1 (hb ▸ (⟨⟨hin hx, hxM⟩, hxC⟩ : x ∈ (range e ∩ ↑M) \ C)))

/-- An enclosing loop differs from the arc that it encloses. -/
theorem Arc.IsEnclosingLoop.ne {l a : Arc I M} {b : S} (h : l.IsEnclosingLoop a b) : l ≠ a :=
  fun he => h.notMem_ends (he ▸ h.1)

/-- A loop that is a tagged arc encloses no arc. -/
theorem TaggedArc.not_isEnclosingLoop (α : TaggedArc I M) (a : Arc I M) (b : S) :
    ¬ α.arc.IsEnclosingLoop a b :=
  fun h => α.not_monogon h.cutsOut

/-- If no puncture carries a plain and a notched end, the associated arcs are the untagged
versions: plain families keep their arcs and notches common to a puncture are dropped. -/
theorem isAssociated_iff_of_agree {T : ι → TaggedArc I M} {T₀ : ι → Arc I M}
    (h : ∀ i j, ∀ b ∈ (T i).notched, b ∈ (T j).arc.ends → b ∈ (T j).notched) :
    IsAssociatedIdealTriangulation T T₀ ↔ ∀ i, T₀ i = (T i).arc := by
  have he : ∀ i, pairedNotches T i = ∅ := fun i => eq_empty_of_forall_notMem
    fun b ⟨hb, j, hj, hj'⟩ => hj' (h i j b hb hj)
  exact forall_congr' fun i =>
    ⟨fun hi => hi.1 (he i), fun hi => ⟨fun _ => hi, fun b hb => absurd hb (by simp [he])⟩⟩

/-- Plain tagged arcs keep their arcs. -/
theorem isAssociated_iff_of_plain {T : ι → TaggedArc I M} {T₀ : ι → Arc I M}
    (h : ∀ i, (T i).notched = ∅) :
    IsAssociatedIdealTriangulation T T₀ ↔ ∀ i, T₀ i = (T i).arc :=
  isAssociated_iff_of_agree fun i _ b hb _ => absurd hb (by simp [h i])

/-- A notch at a puncture where another arc is plain is never just dropped. -/
theorem IsAssociatedIdealTriangulation.ne_arc {T : ι → TaggedArc I M} {T₀ : ι → Arc I M}
    (h : IsAssociatedIdealTriangulation T T₀) {i j : ι} {b : S} (hb : b ∈ (T i).notched)
    (hj : b ∈ (T j).arc.ends) (hj' : b ∉ (T j).notched) : T₀ i ≠ (T i).arc :=
  ((h i).2 b ⟨hb, j, hj, hj'⟩).ne

/-- An arc notched at both ends next to plain ends at both has no associated arc. -/
theorem not_isAssociated_of_two_paired {T : ι → TaggedArc I M} {i j k : ι} {a b : S}
    (hab : a ≠ b) (ha : a ∈ (T i).notched) (hb : b ∈ (T i).notched)
    (hj : a ∈ (T j).arc.ends) (hj' : a ∉ (T j).notched)
    (hk : b ∈ (T k).arc.ends) (hk' : b ∉ (T k).notched) (T₀ : ι → Arc I M) :
    ¬ IsAssociatedIdealTriangulation T T₀ := by
  intro h
  obtain ⟨-, C, C', hC, hC', e, -, -, hsub, hset⟩ := (h i).2 a ⟨ha, j, hj, hj'⟩
  have hB := (h i).2 b ⟨hb, k, hk, hk'⟩
  have hbC' : b ∈ C' ∩ ↑M := hC'.ends_eq.symm ▸ hB.1
  by_cases hbC : b ∈ C
  · exact hB.notMem_ends (hC.ends_eq ▸ ⟨hbC, hbC'.2⟩)
  · exact hab (eq_of_mem_singleton (hset ▸ (⟨⟨hsub hbC'.1, hbC'.2⟩, hbC⟩ :
      b ∈ (range e ∩ ↑M) \ C))).symm

end

section

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) 1 S] {M : Finset S} {ι : Type*} [DecidableEq ι]

/-- Where no puncture carries a plain and a notched end, the matrix of the tagged arcs is the
matrix of their untagged versions. -/
theorem isTaggedSignedAdjacencyMatrix_iff_of_agree {o : Manifold.Orientation (𝓡∂ 2) S}
    {T : ι → TaggedArc (𝓡∂ 2) M} {B : Matrix ι ι ℤ}
    (h : ∀ i j, ∀ b ∈ (T i).notched, b ∈ (T j).arc.ends → b ∈ (T j).notched) :
    IsTaggedSignedAdjacencyMatrix o T B ↔
      IsSignedAdjacencyMatrix o (fun i => (T i).arc) B := by
  constructor
  · rintro ⟨T₀, hT₀, hB⟩
    rwa [← funext ((isAssociated_iff_of_agree h).1 hT₀)]
  · exact fun hB => ⟨_, (isAssociated_iff_of_agree h).2 fun _ => rfl, hB⟩

/-- The matrices of tagged arcs are skew-symmetric. -/
theorem transpose_of_isTaggedSignedAdjacencyMatrix {o : Manifold.Orientation (𝓡∂ 2) S}
    {T : ι → TaggedArc (𝓡∂ 2) M} {B : Matrix ι ι ℤ} (h : IsTaggedSignedAdjacencyMatrix o T B) :
    B.transpose = -B := by
  obtain ⟨T₀, -, R, rfl⟩ := h
  ext i j
  have hskew : ∀ e e', R.triangulation.skewAdjacency e e' =
      -R.triangulation.skewAdjacency e' e := fun e e' => by
    simp [Surface.IdealTriangulation.skewAdjacency, Surface.skewAdjacency]
  simp only [Matrix.transpose_apply, Matrix.neg_apply, Realisation.matrix, Matrix.submatrix_apply,
    Surface.IdealTriangulation.signedAdjacency, Matrix.of_apply]
  rw [neg_neg, ← Finset.sum_neg_distrib]
  refine Eq.trans ?_ Finset.sum_comm
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun e' _ => by rw [hskew e e', neg_neg]

/-- On a compact connected surface tagged arcs have one associated family as soon as one of the
families cuts the surface into triangles. -/
theorem IsAssociatedIdealTriangulation.unique [T2Space S] [CompactSpace S] [ConnectedSpace S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {T : ι → TaggedArc (𝓡∂ 2) M}
    {T₀ T₁ : ι → Arc (𝓡∂ 2) M} (R : Realisation o T₀) (h : IsAssociatedIdealTriangulation T T₀)
    (h' : IsAssociatedIdealTriangulation T T₁) : T₁ = T₀ := by
  funext i
  rcases (pairedNotches T i).eq_empty_or_nonempty with he | ⟨b, hb⟩
  · rw [(h i).1 he, (h' i).1 he]
  · exact R.isEnclosingLoop_unique ((h' i).2 b hb) ((h i).2 b hb)

/-- On a compact connected surface tagged arcs have at most one matrix, whatever associated
family and whatever triangles it is computed from. -/
theorem IsTaggedSignedAdjacencyMatrix.unique [T2Space S] [CompactSpace S] [ConnectedSpace S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {T : ι → TaggedArc (𝓡∂ 2) M} {B B' : Matrix ι ι ℤ}
    (h : IsTaggedSignedAdjacencyMatrix o T B) (h' : IsTaggedSignedAdjacencyMatrix o T B') :
    B = B' := by
  obtain ⟨T₀, hT₀, hB⟩ := h
  obtain ⟨T₁, hT₁, hB'⟩ := h'
  obtain ⟨R, hR⟩ := id hB
  obtain rfl := IsAssociatedIdealTriangulation.unique R hT₀ hT₁
  exact hB.unique hB'

end

namespace HalfPlaneExample

attribute [local instance] t2Space

/-- The loop at `p` around `q` encloses the arc `p q` and its end `q`. -/
theorem pp_isEnclosingLoop : pp.IsEnclosingLoop pq q := by
  refine ⟨by simp [ends_pq], _, range segPQ, ⟨_, rfl⟩, ⟨_, rfl⟩, disc, isEmbedding_disc,
    disc_image_circle, ?_, disc_marked⟩
  rintro _ ⟨t, rfl⟩
  refine ⟨⟨((t : ℝ) - 1 : ℝ), ?_⟩, toC_injective ?_⟩
  · rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [t.2.1, t.2.2]
  · rw [toC_disc, toC_segPQ]
    simp [Complex.ext_iff]
    ring

/-- The loop does not enclose its own base point, and the arc `p q` encloses nothing. -/
theorem not_isEnclosingLoop :
    ¬ pp.IsEnclosingLoop pq p ∧ ¬ pq.IsEnclosingLoop pq q :=
  ⟨fun h => h.notMem_ends (by simp [ends_pp]), fun h => h.ne rfl⟩

/-- The loop at `p` around `q` encloses no arc leading from `q` out to `r`. -/
theorem not_isEnclosingLoop_leaving :
    ∀ a : Arc (𝓡∂ 2) M, r ∈ a.ends → ¬ pp.IsEnclosingLoop a q := fun a hr h => by
  rcases h.ends_subset hr with h' | h'
  · exact q_ne_r h'.symm
  · simp [ends_pp, p_ne_r.symm] at h'

/-- The loop does not enclose itself and a point off it. -/
theorem not_isEnclosingLoop_self : ¬ pp.IsEnclosingLoop pp q :=
  fun h => h.notMem_ends h.1

/-- Labelled by a family with no plain end at `q`, the arc `p q` notched at `q` keeps its place. -/
theorem associated_agree : ∀ α β : TaggedArc (𝓡∂ 2) M, α.arc = pq → β.arc = pr →
    α.notched = {q} → β.notched = ∅ → IsAssociatedIdealTriangulation ![α, β] ![pq, pr] := by
  intro α β hα hβ ha hb
  refine (isAssociated_iff_of_agree ?_).2 fun i => by fin_cases i <;> simp [hα, hβ]
  intro i j b hb' hj
  fin_cases i <;> simp [ha, hb] at hb'
  subst hb'
  fin_cases j <;> simp [ha, hb, hα, hβ, ends_pq, ends_pr] at hj ⊢
  rcases hj with h | h
  · exact p_ne_q h.symm
  · exact q_ne_r h

/-- A plain arc is associated with itself only. -/
theorem not_associated_plain : ∀ α : TaggedArc (𝓡∂ 2) M, α.arc = pq → α.notched = ∅ →
    ¬ IsAssociatedIdealTriangulation ![α] ![pp] := fun α hα ha h => by
  have h0 : pp = pq := by
    have := (isAssociated_iff_of_plain (T := ![α]) (fun i => by fin_cases i; simpa using ha)).1 h 0
    simpa [hα] using this
  exact pp_isEnclosingLoop.ne h0

/-- The arc `p q` plain, and notched at `q`. -/
def digonPair : Fin 2 → TaggedArc (𝓡∂ 2) M :=
  ![taggedPQ ∅ (empty_subset _), taggedPQ {q} (by simp)]

theorem pairedNotches_digonPair :
    pairedNotches digonPair 0 = ∅ ∧ pairedNotches digonPair 1 = {q} := by
  constructor
  · exact eq_empty_of_forall_notMem fun b hb => by simpa [digonPair, taggedPQ] using hb.1
  · refine subset_antisymm (fun b hb => by simpa [digonPair, taggedPQ] using hb.1) ?_
    rintro _ rfl
    exact ⟨by simp [digonPair, taggedPQ], 0, by simp [digonPair, taggedPQ, ends_pq],
      by simp [digonPair, taggedPQ]⟩

/-- The pair gives the arc and its enclosing loop: a self-folded triangle. -/
theorem isAssociated_digonPair : IsAssociatedIdealTriangulation digonPair ![pq, pp] := by
  intro i
  fin_cases i
  · exact ⟨fun _ => rfl, fun b hb => absurd hb (by simp [pairedNotches_digonPair.1])⟩
  · refine ⟨fun h => ?_, fun b hb => ?_⟩
    · change pairedNotches digonPair 1 = ∅ at h
      rw [pairedNotches_digonPair.2] at h
      exact absurd h (singleton_ne_empty q)
    · change b ∈ pairedNotches digonPair 1 at hb
      rw [pairedNotches_digonPair.2] at hb
      obtain rfl := hb
      exact pp_isEnclosingLoop

/-- The pair does not give the arc twice, nor with the two labels exchanged. -/
theorem not_isAssociated_digonPair :
    ¬ IsAssociatedIdealTriangulation digonPair ![pq, pq] ∧
      ¬ IsAssociatedIdealTriangulation digonPair ![pp, pq] := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact h.ne_arc (i := 1) (j := 0) (b := q) (by simp [digonPair, taggedPQ])
      (by simp [digonPair, taggedPQ, ends_pq]) (by simp [digonPair, taggedPQ]) rfl
  · have h0 : pp = pq := (h 0).1 pairedNotches_digonPair.1
    exact pp_isEnclosingLoop.ne h0

/-- When the arc notched at `q` meets no plain end there, the notch is dropped. -/
theorem isAssociated_signatureMinus :
    IsAssociatedIdealTriangulation ![taggedPQ {q} (by simp), taggedPR ∅ (empty_subset _)]
      ![pq, pr] := by
  refine (isAssociated_iff_of_agree ?_).2 fun i => by fin_cases i <;> rfl
  intro i j b hb hj
  fin_cases i <;> simp [taggedPQ, taggedPR] at hb
  subst hb
  fin_cases j <;> simp [taggedPQ, taggedPR, ends_pq, ends_pr] at hj ⊢
  rcases hj with h | h
  · exact p_ne_q h.symm
  · exact q_ne_r h

/-- An arc notched at both ends next to a plain one gives no matrix. -/
theorem not_taggedMatrix_two_paired :
    ∀ (o : Manifold.Orientation (𝓡∂ 2) Plane) (α β : TaggedArc (𝓡∂ 2) M)
      (B : Matrix (Fin 2) (Fin 2) ℤ), α.arc = pq → β.arc = pq → α.notched = ∅ →
      β.notched = {p, q} → ¬ IsTaggedSignedAdjacencyMatrix o ![α, β] B := by
  rintro o α β B hα hβ ha hb ⟨T₀, h, -⟩
  exact not_isAssociated_of_two_paired (T := ![α, β]) (i := 1) (j := 0) (k := 0) p_ne_q
    (by simp [hb]) (by simp [hb]) (by simp [hα, ends_pq]) (by simp [ha])
    (by simp [hα, ends_pq]) (by simp [ha]) T₀ h

end HalfPlaneExample

namespace PlanarCrossing

/-- The loop with two punctures inside encloses no arc with either of them. -/
theorem loopArc_not_isEnclosingLoop :
    ∀ (a : Arc 𝓘(ℝ, ℂ) crossMarks) (b : ℂ), ¬ loopArc.IsEnclosingLoop a b := by
  rintro a b ⟨-, C, C', hC, -, e, he, hcirc, -, hb⟩
  have h := hb ▸ two_inside hC he hcirc
  have h0 : (0 : ℂ) = b := h (by simp)
  have h1 : ((-1 / 2 : ℝ) : ℂ) = b := h (by simp)
  simpa [Complex.ext_iff] using h1.trans h0.symm

end PlanarCrossing

namespace PlanarCurves

/-- In the plane with the punctures `0`, `1/2` and `1` the loop at `0` around the arc that passes
above `1/2` encloses this arc and its end `1`. -/
theorem isEnclosingLoop_upper : aroundArc.IsEnclosingLoop (detourArc 1 one_ne_zero) 1 :=
  have ⟨he, hcirc, hsub, hM⟩ := aroundDisc_spec
  ⟨by simp [ends_detourArc], _, _, ⟨_, rfl⟩, ⟨_, rfl⟩, aroundDisc, he, hcirc, hsub, hM⟩

/-- It does not enclose the arc with the same ends that passes below `1/2`. -/
theorem not_isEnclosingLoop_lower :
    ¬ aroundArc.IsEnclosingLoop (detourArc (-1) (by norm_num)) 1 :=
  fun ⟨_, _, _, hC, hC', _, he, hcirc, hsub, hM⟩ => not_subset_range hC hC' he hcirc hM hsub

end PlanarCurves

namespace DigonTest

open Manifold DigonModel
open SquareModel (Disc west ext_coords mem_boundary_iff)

/-- `T°` of the pair is the arc with the loop around it. -/
theorem isAssociated_pair : IsAssociatedIdealTriangulation pair arcs := by
  have h1 : pairedNotches pair 1 = {centre} :=
    subset_antisymm (fun b hb => by simpa [pair] using hb.1)
      (singleton_subset_iff.2 ⟨by simp [pair], 0, by simp [pair, ends_spoke], by simp [pair]⟩)
  intro i
  fin_cases i
  · exact ⟨fun _ => rfl, fun b hb => absurd hb.1 (by simp [pair])⟩
  · refine ⟨fun h => absurd (h1.symm.trans h) (singleton_ne_empty _), fun b hb => ?_⟩
    obtain rfl : b = centre := by simpa using (h1 ▸ hb : b ∈ ({centre} : Set Disc))
    exact ⟨by simp [pair, ends_spoke], _, _, ⟨_, rfl⟩, ⟨_, rfl⟩, innerDisc, innerDisc_spec.1,
      innerDisc_spec.2.1, innerDisc_spec.2.2.1, innerDisc_spec.2.2.2⟩

/-- The tagged triangulation of the digon by one arc with two taggings has the zero matrix. Its
two tagged arcs are the same arc, and the untagged arcs have no matrix at all. -/
theorem isTaggedSignedAdjacencyMatrix_pair :
    IsTaggedSignedAdjacencyMatrix (ClosedBall.orientation 2) pair 0 ∧
      (∀ B, ¬ IsSignedAdjacencyMatrix (ClosedBall.orientation 2) (fun i => (pair i).arc) B) ∧
      Function.Injective arcs := by
  refine ⟨⟨arcs, isAssociated_pair, realisation, ?_⟩,
    fun B ⟨R, _⟩ => absurd (@R.isIdealTriangulation.1 0 1 rfl) (by decide), ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> decide
  · have hne : arcs 0 ≠ arcs 1 := fun h => by
      have hc : centre ∈ (arcs 1).ends := h ▸ (by simp [ends_spoke])
      have := (mem_range_loopPath centre).1 hc.1
      norm_num [centre] at this
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h hne | exact absurd h.symm hne

/-- A compact surface on which one arc with two taggings has a signed adjacency matrix: the
arcs `T°`, not the untagged arcs, are cut along. -/
theorem exists_matrix_of_arc_twice : ∃ (S : Type) (_ : TopologicalSpace S) (_ : T2Space S)
    (_ : CompactSpace S) (_ : ConnectedSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
    (_ : IsManifold (𝓡∂ 2) 1 S) (o : Manifold.Orientation (𝓡∂ 2) S) (M : Finset S)
    (T : Fin 2 → TaggedArc (𝓡∂ 2) M),
      (T 0).arc = (T 1).arc ∧ IsTaggedSignedAdjacencyMatrix o T 0 :=
  ⟨ClosedBall 2, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ClosedBall.orientation 2, marked, pair, rfl,
    isTaggedSignedAdjacencyMatrix_pair.1⟩

/-- The pair has `T°` the arc and the loop alone, and the zero matrix alone. -/
theorem pair_unique :
    (∀ A, IsAssociatedIdealTriangulation pair A ↔ A = arcs) ∧
      ∀ B, IsTaggedSignedAdjacencyMatrix (ClosedBall.orientation 2) pair B ↔ B = 0 :=
  ⟨fun A => ⟨fun h => IsAssociatedIdealTriangulation.unique realisation isAssociated_pair h,
      fun h => h ▸ isAssociated_pair⟩,
    fun B => ⟨fun h => h.unique isTaggedSignedAdjacencyMatrix_pair.1,
      fun h => h ▸ isTaggedSignedAdjacencyMatrix_pair.1⟩⟩

end DigonTest

namespace PentagonTest

open Manifold PentagonModel Surface.MarkedSquare

/-- The ends of an arc of the pentagon. -/
theorem ends_arcs (i : Fin 2) :
    (arcs i).ends = {toDisc (segmentPath i 0), toDisc (segmentPath i 1)} := by
  change chord i ∩ ↑marked = _
  ext x
  constructor
  · rintro ⟨⟨t, rfl⟩, ht⟩
    have h := (toDisc_mem_marked_iff _).1 ht
    rw [mem_vertices_iff] at h
    have h01 : (t : ℝ) = 0 ∨ (t : ℝ) = 1 := by
      simp only [segmentPath] at h
      rcases h with h | h
      · exact h.2
      · exact Or.inl h.2
    rcases h01 with h01 | h01
    · exact Or.inl (by rw [show t = 0 from Subtype.ext h01])
    · exact Or.inr (by rw [show t = 1 from Subtype.ext h01]; rfl)
  · rintro (rfl | rfl) <;> refine ⟨⟨_, rfl⟩, (toDisc_mem_marked_iff _).2 ?_⟩ <;>
      rw [mem_vertices_iff] <;> rcases slope_cases i with h | h <;>
      simp [segmentPath, h] <;> norm_num

/-- The plain tagged arcs of the cut pentagon. -/
def plainArc (i : Fin 2) : TaggedArc (𝓡∂ 2) marked where
  arc := arcs i
  notched := ∅
  notched_subset := empty_subset _
  not_monogon := fun ⟨_, hC, _, he, hcirc, _⟩ => HalfPlaneExample.no_embedded_circle
    (fun h => zero_ne_one (congrArg Prod.snd (squareHomeomorph.injective h) :
      (0 : unitInterval) = 1)) (ends_arcs i) hC he hcirc

/-- The matrix of the two plain arcs is `!![0, 1; -1, 0]`, of type A₂. -/
theorem isTaggedSignedAdjacencyMatrix_pentagon :
    IsTaggedSignedAdjacencyMatrix (ClosedBall.orientation 2) plainArc !![0, 1; -1, 0] := by
  refine (isTaggedSignedAdjacencyMatrix_iff_of_agree fun i _ b hb _ => ?_).2 ⟨realisation, ?_⟩
  · exact absurd hb (notMem_empty b)
  · ext i j
    fin_cases i <;> fin_cases j <;> decide

/-- On a compact surface plain arcs with a realisation of matrix `!![0, 1; -1, 0]` have this
matrix, with this sign. -/
theorem exists_matrix_sign : ∃ (S : Type) (_ : TopologicalSpace S) (_ : T2Space S)
    (_ : CompactSpace S) (_ : ConnectedSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
    (_ : IsManifold (𝓡∂ 2) 1 S) (o : Manifold.Orientation (𝓡∂ 2) S) (M : Finset S)
    (T : Fin 2 → TaggedArc (𝓡∂ 2) M) (R : Realisation o fun i => (T i).arc),
      (∀ i, (T i).notched = ∅) ∧ R.matrix = !![0, 1; -1, 0] ∧
        IsTaggedSignedAdjacencyMatrix o T !![0, 1; -1, 0] := by
  refine ⟨ClosedBall 2, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ClosedBall.orientation 2, marked, plainArc, realisation, fun _ => rfl, ?_,
    isTaggedSignedAdjacencyMatrix_pentagon⟩
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- The identity matrix is the matrix of no family of tagged arcs. -/
theorem not_isTaggedSignedAdjacencyMatrix_one :
    ¬ IsTaggedSignedAdjacencyMatrix (ClosedBall.orientation 2) plainArc 1 := fun h => by
  have := transpose_of_isTaggedSignedAdjacencyMatrix h
  simpa using congrFun (congrFun this 0) 0

end PentagonTest

end

end MarkedSurface
