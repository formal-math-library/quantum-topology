/-
Proofs of the theorem of Casson and Gordon.
-/
import Canon.Bridge.Proofs.CassonGordon.Copy
import Canon.Bridge.Proofs.CassonGordon.Dichotomy
import Canon.Bridge.Proofs.Skein.Transfer
import Canon.Lemmas.Manifold3.StabilisationImage
import Canon.Manifold3.CassonGordon.Statements

/-!
# Proof of the theorem of Casson and Gordon

The manifold is moved to a copy in `Type`, where the splitting becomes a free splitting given by a
regular function.  A pair of disc systems on opposite sides, least in weight, is then taken; if
the splitting does not reduce, the doubly surgered surface has no loop null in the manifold and
essential in it, so a component with an essential loop is incompressible.  The same pairs show by
induction that every smooth sphere bounds a ball.

## Main results

* `Manifold3.exists_incompressible_of_weaklyReducible_proved`
* `Manifold3.haken_of_irreducible_weaklyReducible_proved`
* `Manifold3.stronglyIrreducible_of_nonHaken_proved`
-/

open Set
open scoped Manifold ContDiff

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- **Casson–Gordon**: the incompressible surface.

Route: as in the source, disjoint systems of discs on the two sides are chosen least in weight
(`WaldhausenSphere.SystemPair.exists_isMinimal`). If they cut the surface into spheres, the
splitting is reducible (`WaldhausenSphere.isReducible_of_loops_null`); if not, it is reducible or
the cut surface is incompressible (`WaldhausenSphere.isReducible_or_exists_injectsIn`). Departure:
the relative version of Haken's lemma, which the source uses here, is replaced by an induction on
the weight (`WaldhausenSphere.resolves`), and the weight takes the place of the complexity. -/
theorem exists_incompressible_of_weaklyReducible_proved (hM : Manifold.IsOrientableB (𝓡 3) M)
    {g : ℕ} {H₁ H₂ : Set M} (h : IsSmoothHeegaardSplitting g H₁ H₂)
    (hw : IsWeaklyReducibleSplitting H₁ H₂) (hr : ¬ IsReducibleSplitting H₁ H₂) :
    ∃ S : Set M, IsClosedIncompressibleSurface S := by
  obtain ⟨o⟩ := hM
  obtain ⟨N, _, _, _, _, _, o', Φ, -⟩ :=
    Skein.OtherBridge.exists_euclidean_model (I := 𝓡 3) (by simp) o
  have : ConnectedSpace N := Φ.surjective.connectedSpace Φ.continuous
  obtain ⟨S, hS⟩ := CassonGordon.exists_isClosedIncompressibleSurface_of_splitting o'
    (h.image Φ) (hw.image Φ) fun h' => hr (by
      have h2 := h'.image Φ.symm
      simpa [image_image] using h2)
  exact ⟨_, hS.image Φ.symm⟩

/-- **Casson–Gordon, Haken form.**

Route: the surface comes from the argument the source sketches, a least pair of disc systems on
opposite sides (`Manifold3.exists_incompressible_of_weaklyReducible_proved`).  Irreducibility, which
the source does not state, is the lemma of Haken in this setting
(`CassonGordon.ballsIn_univ_of_splitting`): a sphere of a piece without such a pair is moved into
one of its parts, and a sphere crossing the doubly surgered surface is cut along it.  Departure: the
relative version of Haken's lemma, from which the source gets incompressibility, is replaced by an
induction on the weight of the surface. -/
theorem haken_of_irreducible_weaklyReducible_proved (hM : Manifold.IsOrientableB (𝓡 3) M)
    {g : ℕ} {H₁ H₂ : Set M} (h : IsSmoothHeegaardSplitting g H₁ H₂)
    (hr : ¬ IsReducibleSplitting H₁ H₂) (hw : IsWeaklyReducibleSplitting H₁ H₂) :
    IsClosedHaken M := by
  refine ⟨inferInstance, inferInstance, hM, ?_,
    exists_incompressible_of_weaklyReducible_proved hM h hw hr⟩
  obtain ⟨o⟩ := hM
  obtain ⟨N, _, _, _, _, _, o', Φ, -⟩ :=
    Skein.OtherBridge.exists_euclidean_model (I := 𝓡 3) (by simp) o
  have : ConnectedSpace N := Φ.surjective.connectedSpace Φ.continuous
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  exact CassonGordon.isIrreducible_of_ballsIn_univ o'
    (CassonGordon.ballsIn_univ_of_splitting o' (h.image Φ) (hw.image Φ) fun h' => hr (by
      have h2 := h'.image Φ.symm
      simpa [image_image] using h2)) Φ.toHomeomorph

/-- **Irreducible splittings of non-Haken manifolds are strongly irreducible.**

Route: the source's corollary, the contrapositive of the theorem of Casson and Gordon
(`Manifold3.exists_incompressible_of_weaklyReducible_proved`). -/
theorem stronglyIrreducible_of_nonHaken_proved (hM : Manifold.IsOrientableB (𝓡 3) M)
    (hS : ¬ ∃ S : Set M, IsClosedIncompressibleSurface S)
    {g : ℕ} {H₁ H₂ : Set M} (h : IsSmoothHeegaardSplitting g H₁ H₂)
    (hr : ¬ IsReducibleSplitting H₁ H₂) :
    ¬ IsWeaklyReducibleSplitting H₁ H₂ :=
  fun hw => hS (exists_incompressible_of_weaklyReducible_proved hM h hw hr)

end Manifold3
