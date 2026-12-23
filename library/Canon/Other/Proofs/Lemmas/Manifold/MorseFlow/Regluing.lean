import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.LowEquiv
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.ReversedRegluing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.GluedManifolds

/-!
# A lower part glued to itself

The lower part of a flow with one source and one sink is glued to itself, with the orientation
reversed, along the collar by `(p, t) ↦ (φ p, -t)` for an orientation-preserving diffeomorphism `φ`
of the middle surface. The result is a closed oriented three-manifold; for the identity it is the
double of the lower part.

## Main definitions

* `HeegaardFlow.MiddleSurface.regluing m φ hφ`: the glued manifold.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.HeegaardFlow.MiddleSurface

variable {M : ClosedOrientedManifold 3} {H : HeegaardFlow M} (m : H.MiddleSurface)

/-- The collar into the lower part preserves orientations. -/
theorem preservesOrientationAt_collarLow (z : m.surface.carrier × ℝ) :
    PreservesOrientationAt (m.surface.orientation.prod ManifoldOrientation.real)
      (M.orientation.restrict H.lowPart) m.collarLow z :=
  PreservesOrientationAt.of_comp_left (g := Subtype.val) (o'' := M.orientation)
    (M.orientation.isOrientationPreserving_restrict H.lowPart (m.collarLow z))
    (m.preservesOrientation z)
    (H.lowPart.isLocalDiffeomorph_val.mdifferentiable (n := ∞) (by simp) _)
    (m.isLocalDiffeomorph_collarLow.mdifferentiable (by simp) _)

/-- The part of the lower part which is not at positive times of the collar is compact. -/
theorem isCompact_lowerPart_collarLow : IsCompact (lowerPart m.collarLow) := by
  rw [Subtype.isCompact_iff]
  have e : Subtype.val '' lowerPart m.collarLow = m.upperHalfᶜ := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩ (hh | ⟨z, hz, e⟩)
      · exact m.isTame.notMem_highGraph a hh
      · exact ha ⟨z, hz, Subtype.ext e⟩
    · intro hx
      refine ⟨⟨x, H.mem_lowPart_iff.2 fun hh => hx (.inl hh)⟩, ?_, rfl⟩
      rintro ⟨z, hz, e⟩
      exact hx (.inr ⟨z, hz, congrArg Subtype.val e⟩)
  rw [e]
  exact m.isTame.isOpen_upperHalf.isClosed_compl.isCompact

variable {m} {φ : m.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ m.surface.carrier}

/-- The gluing map preserves orientations when the second orientation is reversed. -/
theorem preservesOrientationAt_collarMap [Nonempty m.surface.carrier]
    (hφ : IsOrientationPreserving m.surface.orientation m.surface.orientation φ)
    {b : H.lowPart} (hb : b ∈ (collarMap m.isCollar_collarLow m.isCollar_collarLow φ).source) :
    PreservesOrientationAt (-M.orientation.restrict H.lowPart)
      (M.orientation.restrict H.lowPart)
      (collarMap m.isCollar_collarLow m.isCollar_collarLow φ) b := by
  rw [collarMap_source] at hb
  obtain ⟨z, rfl⟩ := hb
  set Φ := collarMap m.isCollar_collarLow m.isCollar_collarLow φ
  have hd := m.isLocalDiffeomorph_collarLow.mdifferentiable (n := ∞) (by simp)
  have hcomp : PreservesOrientationAt (-(m.surface.orientation.prod ManifoldOrientation.real))
      (M.orientation.restrict H.lowPart) (Φ ∘ m.collarLow) z := by
    rw [show Φ ∘ m.collarLow = m.collarLow ∘ collarTurn φ from
      funext fun w => collarMap_apply _ _ φ w.1 w.2]
    refine (m.preservesOrientationAt_collarLow _).comp ?_ (hd _)
      ((collarTurn φ).mdifferentiable (by simp) _)
    rw [preservesOrientationAt_neg_left_iff]
    exact preservesOrientationAt_collarTurn hφ z
  exact ((preservesOrientationAt_neg_neg_iff).2
    (m.preservesOrientationAt_collarLow z)).of_comp_right
    hcomp (Φ.mdifferentiableAt (by simp) (by rw [collarMap_source]; exact mem_range_self z)) (hd _)

variable (m φ)

/-- The lower part glued to itself by `(p, t) ↦ (φ p, -t)`. -/
def regluing (hφ : IsOrientationPreserving m.surface.orientation m.surface.orientation φ) :
    ClosedOrientedManifold 3 :=
  haveI := m.connectedSpace
  haveI := m.isCollar_collarLow.t2Space_openGluing m.isCollar_collarLow φ
  haveI := m.isCollar_collarLow.compactSpace_openGluing m.isCollar_collarLow
    m.isCompact_lowerPart_collarLow m.isCompact_lowerPart_collarLow φ
  { carrier := OpenGluing (collarMap m.isCollar_collarLow m.isCollar_collarLow φ)
    orientation := OpenGluing.orientation fun _ hb => preservesOrientationAt_collarMap hφ hb }

/-- The glued manifold is glued along its map. -/
theorem isGluedAlong_regluing
    (hφ : IsOrientationPreserving m.surface.orientation m.surface.orientation φ) :
    IsGluedAlong (m.regluing φ hφ) (M.orientation.restrict H.lowPart)
      (-M.orientation.restrict H.lowPart) m.collarLow m.collarLow φ := by
  have := m.connectedSpace
  have := m.isCollar_collarLow.t2Space_openGluing m.isCollar_collarLow φ
  have := m.isCollar_collarLow.compactSpace_openGluing m.isCollar_collarLow
    m.isCompact_lowerPart_collarLow m.isCompact_lowerPart_collarLow φ
  exact m.isCollar_collarLow.isGluedAlong_openGluing m.isCollar_collarLow φ
    fun _ hb => preservesOrientationAt_collarMap hφ hb

end Canon.HeegaardFlow.MiddleSurface
