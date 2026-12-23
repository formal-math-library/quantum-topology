import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphOrientation
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.LowEquivCollar
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Regluing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.CollarShift

/-!
# Identifications of lower parts and glued manifolds

An identification of lower parts is a homeomorphism of open submanifolds, a diffeomorphism
preserving orientations off the source, and is a translation along the collars. So it may be used
to compare manifolds glued from lower parts.

## Main definitions

* `HeegaardFlow.LowEquiv.toHomeomorph e`: the identification, between the open lower parts;

## Main results

* `HeegaardFlow.LowEquiv.toHomeomorph_smooth_off_source`;
* `HeegaardFlow.MiddleSurface.preservesOrientationAt_neg_collarLow`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.HeegaardFlow

variable {M₁ M₂ : ClosedOrientedManifold 3} {H₁ : HeegaardFlow M₁} {H₂ : HeegaardFlow M₂}

namespace LowEquiv

variable (e : LowEquiv H₁ H₂)

/-- The identification of the open lower parts. -/
def toHomeomorph : H₁.lowPart ≃ₜ H₂.lowPart where
  toFun a := ⟨e.toFun a, e.mapsTo a.2⟩
  invFun b := ⟨e.invFun b, e.mapsTo_inv b.2⟩
  left_inv a := Subtype.ext (e.leftInvOn a.2)
  right_inv b := Subtype.ext (e.rightInvOn b.2)
  continuous_toFun := (e.continuousOn.comp_continuous continuous_subtype_val
    fun a => a.2).subtype_mk _
  continuous_invFun := (e.continuousOn_inv.comp_continuous continuous_subtype_val
    fun b => b.2).subtype_mk _

/-- Off the source the identification is a diffeomorphism preserving the orientations, and also
the reversed orientations. -/
theorem toHomeomorph_smooth_off_source (a : H₁.lowPart) (ha : (a : M₁.carrier) ≠ H₁.source) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ e.toHomeomorph a ∧
      PreservesOrientationAt (M₁.orientation.restrict H₁.lowPart)
        (M₂.orientation.restrict H₂.lowPart) e.toHomeomorph a ∧
      PreservesOrientationAt (-M₁.orientation.restrict H₁.lowPart)
        (-M₂.orientation.restrict H₂.lowPart) e.toHomeomorph a := by
  have hval : Subtype.val ∘ e.toHomeomorph = e.toFun ∘ Subtype.val := rfl
  have hd : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (e.toFun ∘ Subtype.val) a :=
    (H₁.lowPart.isLocalDiffeomorph_val a).comp (𝓡 3) M₂.carrier
      (e.isLocalDiffeomorphAt _ a.2 ha)
  have hl : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ e.toHomeomorph a :=
    (H₂.lowPart.isLocalDiffeomorph_val _).of_comp e.toHomeomorph.continuous.continuousAt
      (hval ▸ hd)
  have hp : PreservesOrientationAt (M₁.orientation.restrict H₁.lowPart)
      (M₂.orientation.restrict H₂.lowPart) e.toHomeomorph a := by
    refine (show PreservesOrientationAt (M₂.orientation.restrict H₂.lowPart) M₂.orientation
      Subtype.val (e.toHomeomorph a) from
      M₂.orientation.isOrientationPreserving_restrict _ _).of_comp_left ?_
      ((H₂.lowPart.isLocalDiffeomorph_val _).mdifferentiableAt (n := ∞) (by simp))
      (hl.mdifferentiableAt (by simp))
    rw [hval]
    exact (e.preservesOrientationAt _ a.2 ha).comp
      (M₁.orientation.isOrientationPreserving_restrict _ a)
      ((e.isLocalDiffeomorphAt _ a.2 ha).mdifferentiableAt (by simp))
      ((H₁.lowPart.isLocalDiffeomorph_val a).mdifferentiableAt (n := ∞) (by simp))
  exact ⟨hl, hp, preservesOrientationAt_neg_neg_iff.2 hp⟩

/-- The sources of the lower part, as a finite set of its points. -/
theorem finite_source : {a : H₁.lowPart | (a : M₁.carrier) = H₁.source}.Finite :=
  (Set.finite_singleton H₁.source).preimage Subtype.val_injective.injOn

end LowEquiv

/-- The collar preserves the reversed orientations. -/
theorem MiddleSurface.preservesOrientationAt_neg_collarLow (m : H₁.MiddleSurface)
    (z : m.surface.carrier × ℝ) :
    PreservesOrientationAt ((-m.surface.orientation).prod ManifoldOrientation.real)
      (-M₁.orientation.restrict H₁.lowPart) m.collarLow z := by
  have h := preservesOrientationAt_neg_neg_iff.2 (m.preservesOrientationAt_collarLow z)
  have e : (-m.surface.orientation).prod ManifoldOrientation.real =
      -(m.surface.orientation.prod ManifoldOrientation.real) :=
    ManifoldOrientation.ext (funext fun p => prodOrientation_neg_left _ _)
  rwa [e]

end Canon.HeegaardFlow
