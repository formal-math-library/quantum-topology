import Canon.Other.Proofs.Knot.Sphere.Unknot

/-!
# Satellite knots

A satellite knot is the image of a pattern in the solid torus under a tube about a non-trivial
companion knot. The triple of pattern, companion and satellite is a notion of its own.
-/

noncomputable section

namespace Canon

/-- A satellite pattern: a tame knot in the open solid torus that lies in no ball of the solid
torus and is not isotopic there to the core circle.

-/
structure IsSatellitePattern (P : Set SolidTorus) : Prop where
  isTameKnot : IsTameKnot P
  subset_openPart : P ⊆ SolidTorus.openPart
  not_subset_ball : ¬∃ b : EuclideanSpace ℝ (Fin 3) → SolidTorus,
    Topology.IsOpenEmbedding b ∧ P ⊆ Set.range b
  not_isotopic_core : ¬AreAmbientIsotopic P (Set.range SolidTorus.core)

/-- A tube about `C`, of any framing and either orientation, carries `P` onto `K`, so that the
meridian disc of the solid torus goes to a meridian disc of `C`. This is the gluing step of the
satellite construction, with no condition on `P`, nor on `C` beyond having a tube; the conditions
that make `K` a satellite knot are in `IsSatelliteOf`. -/
def IsTubeImageOf (P : Set SolidTorus) (C K : Set SphereThree) : Prop :=
  ∃ τ : SolidTorus → SphereThree, IsTube τ ∧ tubeCore τ = C ∧ τ '' P = K

/-- `K` is a satellite knot with companion `C` and pattern `P`: the pattern is a satellite pattern,
the companion is knotted and a tube about the companion carries the pattern onto `K`.

-/
structure IsSatelliteOf (P : Set SolidTorus) (C K : Set SphereThree) : Prop where
  isSatellitePattern : IsSatellitePattern P
  companion_knotted : ¬IsUnknotInSphere C
  isTubeImageOf : IsTubeImageOf P C K

/-- A satellite knot: a satellite of some non-trivial companion knot by some satellite pattern.

-/
def IsSatelliteKnot (K : Set SphereThree) : Prop :=
  ∃ (P : Set SolidTorus) (C : Set SphereThree), IsSatelliteOf P C K

lemma IsTubeImageOf.isTameKnot_companion {P : Set SolidTorus} {C K : Set SphereThree}
    (h : IsTubeImageOf P C K) : IsTameKnot C :=
  h.elim fun τ hτ => ⟨τ, hτ.1, hτ.2.1⟩

lemma IsTubeImageOf.image {P : Set SolidTorus} {C K : Set SphereThree} (h : IsTubeImageOf P C K)
    (f : SphereThree ≃ₜ SphereThree) : IsTubeImageOf P (f '' C) (f '' K) := by
  obtain ⟨τ, ⟨g, hg, hτ⟩, rfl, rfl⟩ := h
  refine ⟨f ∘ τ, ⟨f ∘ g, f.isOpenEmbedding.comp hg, fun p => congrArg f (hτ p)⟩, ?_, ?_⟩
  · simp [tubeCore, ← Set.range_comp, Function.comp_assoc]
  · exact Set.image_comp f τ P

end Canon
