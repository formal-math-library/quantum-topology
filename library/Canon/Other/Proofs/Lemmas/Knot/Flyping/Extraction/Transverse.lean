import Canon.Other.Proofs.Lemmas.Manifold.PL.GenericMotion
import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.Complex

/-!
# Moving a complex into general position off a set

Of two complexes that are full along a set, one moves by little, keeping its vertices in the set,
until away from the set its faces cross those of the other in general position.

## Main results

* `Canon.Flyping.exists_crossingMotion`: the motion against any second complex.
-/

noncomputable section

namespace Canon.Flyping

open Finset PLDisc Filter Module
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E]

/-- **General position off a fixed set.** The vertices of a finite complex outside `Q` move as
little as a condition requires, avoiding the zeros of given affine functions, so that wherever an
open moved face meets an open face of a second complex outside `Q` the two have enough vertices
and span space; the condition on the first complex is that a face with all vertices in `Q` lies
in `Q`. The conclusion is symmetric in the two complexes. -/
theorem exists_crossingMotion {K K₂ : Geometry.SimplicialComplex ℝ E} (hK : K.faces.Finite)
    (hK₂ : K₂.faces.Finite) (hdim : 0 < finrank ℝ E) {Q : Set E}
    (Φ : Finset (E →ᴬ[ℝ] ℝ)) (hΦ : ∀ l ∈ Φ, ∃ x, l x ≠ 0) {A : (E → E) → Prop}
    (hA : ∀ᶠ q in 𝓝 (id : E → E), (∀ v ∈ Q, q v = v) → A q) :
    ∃ q : E → E, A q ∧ (∀ v ∈ Q, q v = v) ∧ ComplexCarries hK.toFinset id q ∧
      (∀ v ∈ K.vertices, v ∉ Q → ∀ l ∈ Φ, l (q v) ≠ 0) ∧
      ∀ a ∈ K.faces, ((a : Set E) ⊆ Q → convexHull ℝ (a : Set E) ⊆ Q) → ∀ f ∈ K₂.faces,
        ∀ x ∈ openFace (a.image q), x ∈ openFace f → x ∉ Q →
          finrank ℝ E + 2 ≤ (a.image q).card + f.card ∧
          affineSpan ℝ (↑(a.image q ∪ f) : Set E) = ⊤ := by
  obtain ⟨q, hq, hfix, hcarry, hav, hgen⟩ := exists_genericMotion hK hK₂ hdim Q Φ hΦ hA
  refine ⟨q, hq hfix, hfix, hcarry, hav, fun a ha hfull f hf x hxa hxf hxQ => ?_⟩
  have haQ : ¬ (a : Set E) ⊆ Q := fun h => by
    rw [show a.image q = a from
      (Finset.image_congr fun v hv => hfix v (h hv)).trans Finset.image_id] at hxa
    exact hxQ (hfull h (openFace_subset_convexHull a hxa))
  obtain ⟨hcard, hspan⟩ := hgen a ha haQ f hf ⟨x, hxa, hxf⟩
  exact ⟨hcard, hspan _ _ (Finset.Subset.refl _) (Finset.Subset.refl _)⟩

end Canon.Flyping
