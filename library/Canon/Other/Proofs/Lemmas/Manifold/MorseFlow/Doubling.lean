import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.LowEquivGluing
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.ReversedRegluing

/-!
# Comparisons with the double of the lower part

A manifold with a flow with one source and one sink is, off finitely many points, its lower part
reglued by some map, as soon as the lower parts of the flow and of the reversed flow are
identified. A regluing map which extends over the lower part gives the double, and doubles of
identified lower parts agree.

## Main definitions

* `HeegaardFlow.MiddleSurface.double m`: the double of the lower part.

## Main results

* `HeegaardFlow.MiddleSurface.exists_isHomeomorphicOffPoints_regluing`;
* `HeegaardFlow.MiddleSurface.isHomeomorphicOffPoints_double`;
* `HeegaardFlow.MiddleSurface.isHomeomorphicOffPoints_double_double`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.HeegaardFlow.MiddleSurface

variable {M M' : ClosedOrientedManifold 3} {H : HeegaardFlow M} {H' : HeegaardFlow M'}

/-- The double of the lower part. -/
def double (m : H.MiddleSurface) : ClosedOrientedManifold 3 :=
  m.regluing (Diffeomorph.refl (𝓡 2) m.surface.carrier ∞) fun x => isOrientationPreserving_id _ x

/-- The double is glued by the identity. -/
theorem isGluedAlong_double (m : H.MiddleSurface) :
    IsGluedAlong m.double (M.orientation.restrict H.lowPart) (-M.orientation.restrict H.lowPart)
      m.collarLow m.collarLow (Diffeomorph.refl (𝓡 2) m.surface.carrier ∞) :=
  m.isGluedAlong_regluing _ _

/-- A manifold is, off finitely many points, its lower part reglued, if the lower part of the
reversed flow is identified with it. -/
theorem exists_isHomeomorphicOffPoints_regluing (m : H.MiddleSurface)
    (e : LowEquiv H.reverse H) :
    ∃ (φ : m.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ m.surface.carrier)
      (hφ : IsOrientationPreserving m.surface.orientation m.surface.orientation φ),
      IsHomeomorphicOffPoints M (m.regluing φ hφ) := by
  obtain ⟨ψ, δ, hδ, hψ, hc⟩ := e.exists_collar m.reverse m
  have hψ' : IsOrientationPreserving m.surface.orientation m.surface.orientation ψ.symm :=
    hψ.symm_diffeomorph
  refine ⟨ψ.symm, hψ', ?_⟩
  have := m.connectedSpace
  exact IsGluedAlong.isHomeomorphicOffPoints (φ := Diffeomorph.refl (𝓡 2) m.surface.carrier ∞)
    m.isGluedAlong_reverse (m.isGluedAlong_regluing ψ.symm hψ')
    m.isCollar_collarLow m.reverse.isCollar_collarLow
    m.preservesOrientationAt_collarLow m.reverse.preservesOrientationAt_neg_collarLow
    (Homeomorph.refl _) e.toHomeomorph (Pa := ∅) finite_empty LowEquiv.finite_source
    (fun a _ => ⟨(Diffeomorph.refl (𝓡 3) H.lowPart ∞).isLocalDiffeomorph a,
      preservesOrientationAt_id a⟩)
    (fun b hb => ⟨(e.toHomeomorph_smooth_off_source b hb).1,
      (e.toHomeomorph_smooth_off_source b hb).2.2⟩)
    (ψa := id) (ψb := ψ) (δa := fun _ => 0) ψ.surjective contMDiff_const hδ
    (fun p t => by simp)
    (fun p t => Subtype.ext (hc p t))
    (fun p => ψ.symm_apply_apply p)

/-- Regluing by a map which extends over the lower part gives the double. -/
theorem isHomeomorphicOffPoints_double (m : H.MiddleSurface)
    {φ : m.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ m.surface.carrier} {N : ClosedOrientedManifold 3}
    (hN : IsGluedAlong N (M.orientation.restrict H.lowPart) (-M.orientation.restrict H.lowPart)
      m.collarLow m.collarLow φ)
    (e : LowEquiv H H) {δ : m.surface.carrier → ℝ} (hδ : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ δ)
    (he : ∀ p t, e.toFun (m.collar (p, t)) = m.collar (φ p, t + δ p)) :
    IsHomeomorphicOffPoints N m.double := by
  have := m.connectedSpace
  exact IsGluedAlong.isHomeomorphicOffPoints hN m.isGluedAlong_double
    m.isCollar_collarLow m.isCollar_collarLow
    m.preservesOrientationAt_collarLow m.preservesOrientationAt_neg_collarLow
    (Homeomorph.refl _) e.toHomeomorph (Pa := ∅) finite_empty LowEquiv.finite_source
    (fun a _ => ⟨(Diffeomorph.refl (𝓡 3) H.lowPart ∞).isLocalDiffeomorph a,
      preservesOrientationAt_id a⟩)
    (fun b hb => ⟨(e.toHomeomorph_smooth_off_source b hb).1,
      (e.toHomeomorph_smooth_off_source b hb).2.2⟩)
    (ψa := id) (ψb := φ) (δa := fun _ => 0) φ.surjective contMDiff_const hδ
    (fun p t => by simp)
    (fun p t => Subtype.ext (he p t))
    (fun p => rfl)

/-- Doubles of identified lower parts are homeomorphic off finitely many points. -/
theorem isHomeomorphicOffPoints_double_double (m : H.MiddleSurface) (m' : H'.MiddleSurface)
    (e : LowEquiv H H') : IsHomeomorphicOffPoints m.double m'.double := by
  obtain ⟨ψ, δ, hδ, -, hc⟩ := e.exists_collar m m'
  have := m.connectedSpace
  exact IsGluedAlong.isHomeomorphicOffPoints m.isGluedAlong_double m'.isGluedAlong_double
    m.isCollar_collarLow m.isCollar_collarLow
    m.preservesOrientationAt_collarLow m.preservesOrientationAt_neg_collarLow
    e.toHomeomorph e.toHomeomorph LowEquiv.finite_source LowEquiv.finite_source
    (fun a ha => ⟨(e.toHomeomorph_smooth_off_source a ha).1,
      (e.toHomeomorph_smooth_off_source a ha).2.1⟩)
    (fun b hb => ⟨(e.toHomeomorph_smooth_off_source b hb).1,
      (e.toHomeomorph_smooth_off_source b hb).2.2⟩)
    (ψa := ψ) (ψb := ψ) ψ.surjective hδ hδ
    (fun p t => Subtype.ext (hc p t))
    (fun p t => Subtype.ext (hc p t))
    (fun p => rfl)

end Canon.HeegaardFlow.MiddleSurface
