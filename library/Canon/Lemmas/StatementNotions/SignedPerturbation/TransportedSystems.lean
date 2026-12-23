/-
Systems of orientations at the two ends of a deformation by small changes.
-/
import Canon.Lemmas.StatementNotions.SignedPerturbation.SmallDeformation

/-!
# Systems of orientations at the ends of a deformation

Small changes of the complex structure of a Heegaard surface and of the path of almost complex
structures carry a system of orientations along.  The system at the end is the one at the beginning,
transported along paths of almost complex structures and then carried over by an identification of
the two symmetric products.

## Main definition

* `StatementNotions.IsTransportedImage`: systems that are transported and carried over.

## Main results

* `StatementNotions.IsSmallDeformation.areJoinedBySmallChanges`: the choices at the two ends.
* `StatementNotions.IsCarriedAlong.exists_isTransportedImage`: the systems at the two ends.
* `StatementNotions.IsSignedStripCount.mono`: counts of strips in more structures.
-/

open FarFloer.ContactIndependence FloerAnalysis HeegaardFloer Set

open scoped Manifold ContDiff Polynomial

namespace StatementNotions

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}

/-- The system `o'` for the path `J'` is the system `o`, *transported* along paths of almost complex
structures that begin with `J`, and then *carried over* by `Φ`. -/
def IsTransportedImage {D D' : AnalyticDiagram X.orientation}
    (Φ : D.SymProduct ≃ₘ^∞⟮𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ),
      𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ)⟯ D'.SymProduct)
    (J : D.StructurePath) (J' : D'.StructurePath) (o : D.Orientations) (o' : D'.Orientations) :
    Prop :=
  ∃ (L : ℝ → D.StructurePath)
    (O : CoherentOrientation {L 1} (torus (range ∘ D.lower)) (torus (range ∘ D.upper))),
    L 0 = J ∧ IsTransportAlong L o O ∧ IsImageOrientation Φ (L 1) J' O o'

section Deformation

variable {E : ℝ → AnalyticDiagram X.orientation} {K : ∀ t, (E t).StructurePath}
  {h : ∀ t, (E 0).Surface ≃ₜ (E t).Surface}

/-- A deformation by small changes joins the choices at its ends. -/
theorem IsSmallDeformation.areJoinedBySmallChanges (small : IsSmallDeformation f s K h) :
    AreJoinedBySmallChanges f s (K 0) (K 1) :=
  let ⟨F, V, hV, hV', H⟩ := small
  ⟨E, K, h, F, V, hV, hV', rfl, rfl, H⟩

/-- **The system at the end** of a deformation is the one at the beginning, transported and carried
over. -/
theorem IsCarriedAlong.exists_isTransportedImage {o : (E 0).Orientations} {o' : (E 1).Orientations}
    (ho : IsCarriedAlong K h o o') :
    ∃ Φ : (E 0).SymProduct ≃ₘ^∞⟮𝓘(ℝ, Fin ((E 0).genus + 1 - 1) → ℂ),
      𝓘(ℝ, Fin ((E 1).genus + 1 - 1) → ℂ)⟯ (E 1).SymProduct,
      IsIdentificationOver (h 1) Φ ∧ IsTransportedImage Φ (K 0) (K 1) o o' :=
  let ⟨Φ, L, O, hΦ, hL, hO, hi⟩ := ho
  ⟨Φ 1, (hΦ 1 (right_mem_Icc.2 zero_le_one)).1, L, O, hL, hO, hi⟩

end Deformation

/-- Signed counts of strips in a set of structures are counts in every larger one. -/
theorem IsSignedStripCount.mono {D : AnalyticDiagram X.orientation} {o : D.Orientations}
    {J J' : D.StructurePath} {m : D.integralHomology o J f (D.spinGenerators s) →ₗ[ℤ[X]]
      D.integralHomology o J' f (D.spinGenerators s)}
    {U V : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)}
    (h : IsSignedStripCount o J J' m U) (hUV : U ⊆ V) : IsSignedStripCount o J J' m V :=
  let ⟨T, K, hK, hr, hm⟩ := h
  ⟨T, K, ⟨hK.1, fun r hr t => ⟨(hK.2 r hr t).1.imp_right fun h => hUV h, (hK.2 r hr t).2⟩⟩, hr, hm⟩

end StatementNotions
