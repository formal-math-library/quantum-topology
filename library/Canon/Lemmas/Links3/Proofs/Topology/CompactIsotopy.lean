import Canon.Lemmas.LowDimensionalTopology.Topology.MovedWithin
import Canon.Published3.Topology.CompactIsotopy

/-!
# Isotopies with compact support in an open set

The homeomorphisms that the proofs call moved within a set are exactly those that are officially
isotopic to the identity with compact support in it.

## Main results

* `Published3.Links.CompactIsotopy.isMovedWithin_iff`
-/

namespace Published3.Links.CompactIsotopy

/-- **The homeomorphisms moved within a set agree.** -/
theorem isMovedWithin_iff {X : Type*} [TopologicalSpace X] {U : Set X} {f : X ≃ₜ X} :
    LowDimensionalTopology.IsMovedWithin U f ↔ IsCompactlyIsotopicToOne U f := by
  constructor
  · rintro ⟨F, K, hK, hKU, hc, h0, rfl, hfix⟩
    exact ⟨K, hKU, hK, Homeomorph.isotopicThrough_iff.2 ⟨⟨_, hc⟩,
      fun x => congrArg (fun k : X ≃ₜ X => k x) h0, fun _ => rfl,
      fun t => ⟨F t, hfix t, fun _ => rfl⟩⟩⟩
  · rintro ⟨K, hKU, hK, hf⟩
    obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 hf
    choose h hh hhF using hF
    exact ⟨h, K, hK, hKU, F.continuous.congr fun p => (hhF p.1 p.2).symm,
      Homeomorph.ext fun x => (hhF 0 x).trans (h0 x),
      Homeomorph.ext fun x => (hhF 1 x).trans (h1 x), hh⟩

end Published3.Links.CompactIsotopy
