/-
The punctured surface of a marked surface.
-/
import Canon.Lemmas.Links5.Proofs.StatedTangle.Reduced
import Canon.Surface.PuncturedBordered

/-!
# The punctured surface of a marked surface

* `Links5.isPuncturedBordered_or_closed`: it is a punctured bordered surface or closed.
-/

noncomputable section

open Set Skein
open scoped Manifold ContDiff

namespace Links5

variable {S : Canon.MarkedSurface}

/-- The punctured surface is second countable. -/
theorem secondCountableTopology_punctured (S : Canon.MarkedSurface) :
    SecondCountableTopology S.punctured := by
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology S.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) S.carrier
  exact Topology.IsEmbedding.subtypeVal.secondCountableTopology

/-- The punctured surface has the orientation of the surface. -/
theorem preserves_subtypeVal (S : Canon.MarkedSurface) :
    (puncturedOrientation S).Preserves (Manifold.Orientation.ofOther S.orientation) Subtype.val :=
  (Manifold.Orientation.preserves_ofOther_iff _ _ _).2
    (S.orientation.isOrientationPreserving_restrict S.punctured)

/-- The punctured surface of a marked surface with a marked point on every boundary circle. -/
theorem isPuncturedBordered_punctured (hS : S.IsPuncturedBordered) :
    Surface.IsPuncturedBordered (puncturedOrientation S) :=
  ⟨S.carrier, inferInstance, inferInstance, inferInstance, .ofOther S.orientation, S.marked,
    S.punctured, Diffeomorph.refl _ _ _, inferInstance, inferInstance, S.marked.finite_toSet,
    hS.1, fun y hy => by
      obtain ⟨p, hp, hpy⟩ := hS.2 y hy
      exact ⟨p, hpy, hp⟩, rfl, preserves_subtypeVal S⟩

/-- The surfaces for which the bases are bases. -/
theorem isPuncturedBordered_or_closed (hS : S.IsPuncturedBordered ∨ S.boundary = ∅) :
    Surface.IsPuncturedBordered (puncturedOrientation S) ∨
      (CompactSpace S.punctured ∧ T2Space S.punctured ∧ (𝓡∂ 2).boundary S.punctured = ∅) := by
  rcases S.marked.eq_empty_or_nonempty with he | hne
  · have hb := hS.resolve_left fun h => h.1.ne_empty he
    refine .inr ⟨isCompact_iff_compactSpace.1 ?_, inferInstance,
      eq_empty_of_forall_notMem fun x hx => hb.subset
        ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 hx)⟩
    convert isCompact_univ (X := S.carrier) using 1
    simp [Canon.MarkedSurface.punctured, he]
  · exact .inl (isPuncturedBordered_punctured (hS.elim id fun h => ⟨hne, by simp [h]⟩))

end Links5
