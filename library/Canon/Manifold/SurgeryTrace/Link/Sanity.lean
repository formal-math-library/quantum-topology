/-
Tests for the trace of a surgery along a framed link.
-/
import Canon.Manifold.SurgeryTrace.Link
import Canon.Bordism.Cylinder
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.Bordism.EndsBoundary
import Canon.Lemmas.FloerAnalysis.UnknotTrace.Example
import Canon.Lemmas.Manifold.Surgery.LinkTraceSum

/-!
# Tests for `Manifold.FramedSphere.IsLinkTrace`

A family of one framed sphere has the trace of that sphere, with the same cylinder and handle, and
for no sphere at all the cylinder `[0, 1] × M` is a trace.  The images of the spheres of a family
with a trace are disjoint and their order plays no part; the trace over a compact manifold is
compact, with the two ends as its oriented boundary.  Two components: the disjoint union of two
copies of the trace of the zero-framed unknot is the trace of the framed link that the two unknots
form.  The trace of one unknot is not that of the family in which this unknot is listed twice.
-/

namespace Manifold.FramedSphere

open scoped Manifold ContDiff
open Module Metric Set FloerAnalysis

section General

variable {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  [IsManifold (𝓡∂ (n + 1)) ∞ W] [T2Space W]
  {o : Orientation (𝓡 n) M} {k m r : ℕ}
  {oN : Orientation (𝓡 n) N} {oW : Orientation (𝓡∂ (n + 1)) W} {j : M ⊕ N → W}

/-- Link with the trace of one framed sphere. A family of one sphere has the trace of that
sphere, with the same cylinder and the same handle. -/
theorem isLinkTraceWith_one_iff (S : FramedSphere.Embedding o k m) (c : M × unitInterval → W)
    (h : EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin m) → W) :
    IsLinkTraceWith (fun _ : Fin 1 => S) oN oW j c (fun _ => h) ↔ S.IsTraceWith oN oW j c h := by
  have hp : ∀ P : Fin 1 → Fin 1 → Prop, Pairwise P := fun P a b hab =>
    absurd (Subsingleton.elim a b) hab
  unfold IsLinkTraceWith Embedding.IsTraceWith
  simp only [iUnion_const, forall_const, exists_const, hp, true_and]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    exists_congr fun i => ⟨fun ⟨B, hB, h₁⟩ => ⟨B 0, hB 0, ?_⟩, fun ⟨B, hB, h₁⟩ =>
      ⟨fun _ => B, fun _ => hB, ?_⟩⟩
  · have e : ⋃ a, B a = B 0 := ciSup_unique
    rwa [e] at h₁
  · rwa [iUnion_const]

/-- Link with the trace of one framed sphere, without the cylinder and the handle. -/
theorem isLinkTrace_one_iff (S : FramedSphere.Embedding o k m) :
    IsLinkTrace (fun _ : Fin 1 => S) oN oW j ↔ S.IsTrace oN oW j :=
  exists_congr fun c => ⟨fun ⟨h, hh⟩ => ⟨h 0, (isLinkTraceWith_one_iff S c (h 0)).1 <| by
    rwa [show (fun _ : Fin 1 => h 0) = h from funext fun a => congrArg h (Subsingleton.elim 0 a)]⟩,
    fun ⟨h, hh⟩ => ⟨fun _ => h, (isLinkTraceWith_one_iff S c h).2 hh⟩⟩

/-- Property. The images of different spheres of the family are disjoint: a family with a sphere
repeated has no trace. -/
theorem IsLinkTrace.disjoint_range {S : Fin r → FramedSphere.Embedding o k m}
    (h : IsLinkTrace S oN oW j) {a b : Fin r} (hab : a ≠ b) :
    Disjoint (range (S a).toFun) (range (S b).toFun) := by
  obtain ⟨c, g, -, -, -, hd, -, hglue, -⟩ := h
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  refine Set.disjoint_left.1 (hd hab)
    ⟨(p.1, p.2), ⟨sphere_subset_closedBall p.1.2, p.2.2⟩, hglue a p⟩
    ⟨(q.1, q.2), ⟨sphere_subset_closedBall q.1.2, q.2.2⟩, ?_⟩
  rw [hglue b q, hq]

/-- Property. The order of the spheres plays no part. -/
theorem IsLinkTrace.comp_perm {S : Fin r → FramedSphere.Embedding o k m}
    (h : IsLinkTrace S oN oW j) (σ : Equiv.Perm (Fin r)) : IsLinkTrace (S ∘ σ) oN oW j := by
  obtain ⟨c, g, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, i, B, hB, hi, hinj, hpres,
    himg, htop, htube⟩ := h
  have e : ⋃ a, B (σ a) = ⋃ a, B a := σ.surjective.iUnion_comp B
  refine ⟨c, g ∘ σ, h₁, fun a => h₂ _, fun a => h₃ _, fun a b hab => h₄ (σ.injective.ne hab), ?_,
    fun a => h₆ _, fun a => h₇ _, fun z hz => h₈ z fun ⟨h, a, p, hp⟩ => hz ⟨h, σ.symm a, p, ?_⟩,
    fun a => h₉ _, h₁₀, h₁₁, h₁₂, h₁₃, i, B ∘ σ, fun a => hB _, ?_⟩
  · rw [← h₅]
    exact congrArg _ (σ.surjective.iUnion_comp fun a => g a '' _)
  · simpa using hp
  · simp only [Function.comp_apply, e]
    refine ⟨hi, hinj, hpres, ?_, fun y hy hy' => htop y hy fun a => ?_, fun a => htube _⟩
    · rw [himg]
      exact congrArg _ (σ.surjective.iUnion_comp fun a => (S a).core).symm
    · simpa using hy' (σ.symm a)

/-- Link with oriented boundaries. The boundary of the trace is the disjoint union of `M` with
the reversed orientation and of the outgoing end. -/
theorem IsLinkTrace.isBoundary {S : Fin r → FramedSphere.Embedding o k m}
    (h : IsLinkTrace S oN oW j) : ((-o).sum oN).IsBoundary j oW := by
  obtain ⟨c, g, -, -, -, -, -, -, -, -, -, -, -, hbd, -⟩ := h
  exact hbd

/-- Property. The trace of a surgery on a compact manifold is compact. -/
theorem IsLinkTrace.compactSpace [CompactSpace M] {S : Fin r → FramedSphere.Embedding o k m}
    (h : IsLinkTrace S oN oW j) : CompactSpace W := by
  obtain ⟨c, g, hc, hg, -, -, hcover, -⟩ := h
  refine isCompact_univ_iff.1 ?_
  rw [← hcover]
  exact (isCompact_range hc.continuous).union (isCompact_iUnion fun a =>
    ((isCompact_closedBall 0 1).prod (isCompact_closedBall 0 1)).image_of_continuousOn (hg a))

end General

/-- Example. The trace of the surgery along no sphere at all is the cylinder `[0, 1] × M`, whose
outgoing end is `M` again. -/
theorem isLinkTrace_cylinder {n k m : ℕ} [NeZero n] (hkm : k + m = n)
    (M : BordismB.ClosedOrientedManifold n) (S : Fin 0 → Embedding M.orientation k m) :
    IsLinkTrace S M.orientation (BordismB.cylinder M).orientation
      (Sum.elim (BordismB.cylinder M).inEnd (BordismB.cylinder M).outEnd) := by
  let c : (M.carrier × unitInterval) ≃ₘ^∞⟮(𝓡 n).prod (𝓡∂ 1), 𝓡∂ (n + 1)⟯
      (BordismB.cylinder M).carrier :=
    (Diffeomorph.prodComm (𝓡 n) (𝓡∂ 1) M.carrier unitInterval ∞).trans
      (BordismB.cylinderDiffeomorph M).symm
  refine ⟨c, finZeroElim, c.toHomeomorph.isClosedEmbedding, finZeroElim, finZeroElim, ?_, ?_,
    finZeroElim, finZeroElim, fun z _ => ⟨c.contMDiff z, ?_⟩, finZeroElim, fun x => ?_,
    (BordismB.cylinder M).contMDiff_sumElim_ends, (BordismB.cylinder M).isBoundary_sumElim_ends,
    by simpa using hkm, id, finZeroElim, finZeroElim, contMDiffOn_id, injOn_id _,
    fun y _ => M.orientation.preservesAt_id y, ?_, fun y _ _ => ?_, finZeroElim⟩
  · exact finZeroElim
  · exact eq_univ_of_forall fun w => Or.inl ⟨c.symm w, c.apply_symm_apply w⟩
  · exact (c.mfderivToContinuousLinearEquiv (by simp) z).injective
  · exact BordismB.inEnd_cylinder_apply M x
  · simp
  · exact BordismB.outEnd_cylinder_apply M y

/-- Example. Two components: the zero-framed unknots of two 3-spheres form a framed link in their
disjoint union, and the disjoint union of the two traces is the trace of the surgery along it. -/
theorem isLinkTrace_twoUnknots :
    ∃ S : Fin 2 → Embedding
        (UnknotTrace.sphereBased.orientation.sum UnknotTrace.sphereBased.orientation) 1 2,
      (∀ p, (S 0).toFun p = Sum.inl (UnknotTrace.frame.toFun p)) ∧
      (∀ p, (S 1).toFun p = Sum.inr (UnknotTrace.frame.toFun p)) ∧
      IsLinkTrace S (UnknotTrace.endOrientation.sum UnknotTrace.endOrientation)
        (UnknotTrace.traceOrientation.sum UnknotTrace.traceOrientation)
        (Sum.elim (UnknotTrace.traceBordism.sum UnknotTrace.traceBordism).inEnd
          (UnknotTrace.traceBordism.sum UnknotTrace.traceBordism).outEnd) := by
  have h : IsLinkTrace (fun _ : Fin 1 => UnknotTrace.frame) UnknotTrace.endOrientation
      UnknotTrace.traceOrientation
      (Sum.elim UnknotTrace.traceBordism.inEnd UnknotTrace.traceBordism.outEnd) :=
    (isLinkTrace_one_iff _).2 ⟨_, _, UnknotTrace.isTraceWith_frame⟩
  exact ⟨_, fun _ => rfl, fun _ => rfl, isLinkTrace_sum (W := UnknotTrace.traceBordism)
    (W' := UnknotTrace.traceBordism) h h⟩

/-- Non-example. The trace of the zero-framed unknot is not the trace of the family in which this
sphere is listed twice: two spheres have two handles. -/
theorem not_isLinkTrace_unknotTwice :
    ¬ IsLinkTrace (fun _ : Fin 2 => UnknotTrace.frame) UnknotTrace.endOrientation
      UnknotTrace.traceOrientation
      (Sum.elim UnknotTrace.traceBordism.inEnd UnknotTrace.traceBordism.outEnd) := fun h => by
  have h' := h.disjoint_range (show (0 : Fin 2) ≠ 1 by decide)
  rw [disjoint_self] at h'
  exact (range_nonempty_iff_nonempty.2 ⟨(⟨EuclideanSpace.single 0 1, by simp⟩, ⟨0, by simp⟩)⟩ :
    (range UnknotTrace.frame.toFun).Nonempty).ne_empty h'

end Manifold.FramedSphere
