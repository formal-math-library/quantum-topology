import Canon.Other.Proofs.Lemmas.Knot.DiagramLinkingMatrix
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.ReflectedProjection
import Canon.Other.Proofs.Lemmas.Knot.Tangle.UpsideDownCode
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Mirror
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Reverse
import Canon.Other.Proofs.QuantumInvariant.RTInvariant

/-!
# A surgery diagram upside down presents the manifold with the opposite orientation

A labelled sliced diagram of a surgery presentation, turned upside down, is a diagram of the
mirror image with every component reversed. That framed link presents the manifold with the
opposite orientation, and its two inertia indices are exchanged.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

namespace SpatialFramedLink

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M}

/-- The mirror image of a framed link has the opposite framing numbers. -/
theorem framingNumber_mirrorImage (F : SpatialFramedLink) :
    F.mirrorImage.framingNumber = -F.framingNumber := by
  funext (i : Fin F.numComponents)
  have h := congrFun (congrFun F.linkingMatrix_mirrorImage i) i
  exact (dif_pos rfl).symm.trans (h.trans (congrArg Neg.neg (dif_pos rfl)))

/-- The mirror image of a surgery presentation presents the opposite orientation. -/
theorem IsSurgeryPresentation.mirrorImage {L : SpatialFramedLink}
    (h : L.IsSurgeryPresentation o) : L.mirrorImage.IsSurgeryPresentation (-o) := by
  obtain ⟨L', hL, hs⟩ := h
  refine ⟨L'.mirrorImage, hL.mirrorImage, ?_⟩
  rw [framingNumber_mirrorImage]
  exact hs.mirror

/-- Reversing components of a surgery presentation changes nothing. -/
theorem IsSurgeryPresentation.of_reverseComponents {L : SpatialFramedLink}
    (h : L.IsSurgeryPresentation o) (r : Fin L.numComponents → Bool) :
    (L.reverseComponents r).IsSurgeryPresentation o :=
  let ⟨L', hL, hs⟩ := h
  ⟨L', (L.isIsotopicUnoriented_reverseComponents r).symm.trans hL, hs⟩

/-- The mirror image, any components reversed, has the inertia indices exchanged. -/
theorem sigma_mirrorImage_reverseComponents (L : SpatialFramedLink)
    (r : Fin L.numComponents → Bool) :
    (L.mirrorImage.reverseComponents r).sigmaPos = L.sigmaNeg ∧
      (L.mirrorImage.reverseComponents r).sigmaNeg = L.sigmaPos := by
  obtain ⟨hp, hn⟩ := (L.mirrorImage.isIsotopicUnoriented_reverseComponents r).inertia_eq
  have key : ∀ A : Matrix (Fin L.numComponents) (Fin L.numComponents) ℤ,
      IntegralForm.realForm (-A) = -IntegralForm.realForm A := fun A => by
    ext x
    show _ = -(IntegralForm.realForm A x)
    rw [IntegralForm.realForm_apply, IntegralForm.realForm_apply]
    simp [Finset.sum_neg_distrib]
  have hneg : IntegralForm.realForm L.mirrorImage.linkingMatrix =
      -IntegralForm.realForm L.linkingMatrix :=
    (congrArg IntegralForm.realForm L.linkingMatrix_mirrorImage).trans (key L.linkingMatrix)
  exact ⟨hp.trans ((congrArg sigPos hneg).trans sigPos_neg),
    hn.trans ((congrArg sigNeg hneg).trans sigNeg_neg)⟩

end SpatialFramedLink

/-- A labelled diagram of a surgery presentation, upside down, is labelled and draws a
presentation of the manifold with the opposite orientation whose inertia indices are exchanged. -/
theorem SlicedTangle.IsComponentLabelled.exists_presentation_upsideDown {m : ℕ}
    {d : SlicedTangle (Fin m) (SlicedTangle.NoCoupon (Fin m)) [] []}
    (hd : d.IsComponentLabelled) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : ManifoldOrientation (𝓡 3) M} {L : SpatialFramedLink} (hL : L.IsSurgeryPresentation o)
    (hdL : d.linkDiagram.RepresentsFramed L) :
    d.upsideDown.IsComponentLabelled ∧ ∃ L' : SpatialFramedLink,
      L'.IsSurgeryPresentation (-o) ∧ d.upsideDown.linkDiagram.RepresentsFramed L' ∧
      L'.sigmaPos = L.sigmaNeg ∧ L'.sigmaNeg = L.sigmaPos := by
  have hrep : d.upsideDown.linkDiagram.RepresentsFramed
      (L.mirrorImage.reverseComponents fun _ => true) :=
    hdL.reflect.reverse.of_isIso d.linkDiagram_upsideDown_isIso.symm
  refine ⟨⟨?_, fun i => ?_⟩, _, hL.mirrorImage.of_reverseComponents _, hrep,
    L.sigma_mirrorImage_reverseComponents _⟩
  · exact hrep.represents.numComponents_eq.trans
      (hdL.represents.numComponents_eq.symm.trans hd.1)
  · obtain ⟨x, hx, a, ha, hai⟩ := hd.2 i
    refine ⟨x.upsideDown, List.mem_map_of_mem (List.mem_reverse.2 hx), a, ?_, hai⟩
    rw [Slice.src_upsideDown, Slice.tgt_upsideDown]
    simpa [or_comm] using ha

end Canon

end
