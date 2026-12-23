import Canon.Manifold3.ProductDisc

/-!
# The number of complex discs

## Main results

* `Manifold3.existsUnique_hasComplexDiscNumber_iff`: a characteristic submanifold has one number of
  complex discs as soon as essential product discs span its interval bundles.
-/

open scoped Manifold

namespace Manifold3

/-- **The number of complex discs is well defined.**  The set `C` has exactly one number of complex
discs when it is a characteristic submanifold whose interval bundles are spanned by some family of
essential product discs, and otherwise it has none. -/
theorem existsUnique_hasComplexDiscNumber_iff {n : ℕ} {D : Diagram.PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))} (hF : D.IsAllAStateSurface L F)
    {E : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hE : L.toSphere.IsExteriorAdaptedTo (Knot.stereoInv '' F) E) {X : Type*}
    [TopologicalSpace X] {π : X → E}
    (hπ : IsCutAlongSurface (Subtype.val ⁻¹' (Knot.stereoInv '' F)) π) (C : Set X) :
    (∃! m, HasComplexDiscNumber hF hE hπ C m) ↔
      IsCharacteristicSubmanifold (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' F))) C ∧
        ∃ Q, Spans (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' F)))
          (intervalBundlePart (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' F))) C) Q := by
  constructor
  · rintro ⟨m, ⟨hC, ⟨Q, hQ, -⟩, -⟩, -⟩
    exact ⟨hC, Q, hQ⟩
  · rintro ⟨hC, Q, hQ⟩
    have hne : {k | ∃ Q, Spans (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' F)))
        (intervalBundlePart (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' F))) C) Q ∧
          k = (complexDiscs (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' F)))
            (Knot.lowerPolyhedra hF hE hπ) Q).ncard}.Nonempty := ⟨_, Q, hQ, rfl⟩
    exact ⟨_, ⟨hC, Nat.sInf_mem hne, fun _ => Nat.sInf_le⟩, fun m hm =>
      hm.2.unique ⟨Nat.sInf_mem hne, fun _ => Nat.sInf_le⟩⟩

end Manifold3
