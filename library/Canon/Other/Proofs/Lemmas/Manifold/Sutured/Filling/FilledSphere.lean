import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.CappedComponent
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.SphereEdge
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Normal.Bands

/-!
# Fillings of pieces with a sphere in the capped edge

When the capped edge has a sphere a filling with classes outside is a ball, whose maps to the
circle lift; so there is none if some class of the piece vanishes on the filled sutures.

## Main results

* `Canon.Sutured.claim_of_hasFilledSphere`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N M : Type} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {γ : ℝ → M} {P : Piece N}

/-- If the capped edge has a sphere and a class is zero on the filled sutures, no filling has
classes outside. -/
theorem claim_of_hasFilledSphere (hM : Chartwise.SpheresBoundBalls (univ : Set M))
    (o : ManifoldOrientation (𝓡 3) M) (hs : P.HasFilledSphere) (hc : HasClassOffFilled P) :
    Claim γ P := by
  intro ι Q hQ hI
  obtain ⟨g, hg, hgf, hgP⟩ := hc
  refine absurd ?_ hgP
  obtain ⟨y, hy, hy2⟩ := hs
  obtain ⟨b', hb', hK, hn⟩ := P.exists_bands_of_component hy
  obtain ⟨b, x, hb, hx, hchar⟩ := hQ.exists_cappedComponent o (y := y)
    ⟨hy.1, fun h => hy.2 ⟨y, h, mem_connectedComponentIn
      ⟨hy.1, by simp [show P.sign y = 0 from (P.filled_subset h).2]⟩⟩⟩
  have := P.finite_filledCircles.to_subtype
  -- the component of the edge of the filling is a sphere
  obtain ⟨e, -⟩ := hb.exists_homotopyEquiv (y := y)
  obtain ⟨e', -⟩ := hb'.exists_homotopyEquiv (y := y)
  simp only at hy2
  rw [hn, hK, eulerCharacteristic_eq_of_homotopyEquiv (e'.trans e.symm),
    ← hb.bandSides_eq hb', hchar] at hy2
  obtain ⟨k, hk, hk0⟩ := Q.isCompactSide.exists_genus_component o
    (show Q.height x = 0 from hx)
  have h2 : eulerCharacteristic ↥(connectedComponentIn Q.edge x) = 2 - 2 * (k : ℤ) :=
    hk.eulerCharacteristic_eq
  obtain ⟨G, hG, hGg⟩ := hQ.exists_extension hg hgf
  obtain ⟨θ, hθ, hθG⟩ := hI.hasLiftOn_side hM hx (hk0 (by omega)) hG
  obtain ⟨U, -, hPU, hιe, -, -⟩ := hQ.exists_nhds
  have hιc : ContinuousOn ι P.side :=
    (continuousOn_iff_continuous_domRestrict.2 hιe.continuous).mono hPU
  have hsub : MapsTo ι P.side Q.side := fun z hz => hQ.subset (mem_image_of_mem ι hz)
  exact ⟨θ ∘ ι, hθ.comp hιc hsub, fun z hz => (hθG _ (hsub hz)).trans (hGg z hz)⟩

end Canon.Sutured

end
