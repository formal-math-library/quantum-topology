import Canon.Bridge.Proofs.WRT.LinkTracePresentation
import Canon.Bridge.Proofs.WRT.LinkTraceValue

/-!
# The normalised trace of a banded link: two versions that agree

A proof in the library reads the quotient `Z_p(M, L) / Z_p(M, ∅)` of the invariants of a closed
oriented 3-manifold with and without a banded link from a blackboard diagram that presents the pair
(`Canon.LinkDiagram.IsNormalisedTrace`), with one colour on all components of the link. The official
`WRT.IsColouredLinkTrace` allows different colours and is defined on the banded link, not on a
diagram of it. With one colour they agree, for every diagram that presents the banded link.
-/

open scoped Manifold ContDiff
open Canon WRT

namespace Published3.Links

/-- **The normalised trace.** Let the diagram `D` with surgery components `S` present the banded
link in the closed connected oriented 3-manifold `M` that is given by the tube `T` of a link. Then
the official values of the normalised trace of level `p = 2r` with the colour `c ≥ 1` on all
components are those that the proof reads from the diagram. -/
theorem isColouredLinkTrace_iff_isNormalisedTrace {M : ClosedOrientedManifold 3}
    [ConnectedSpace M.carrier] {k : ℕ} {K : Knot.Link (𝓡 3) M.carrier k} {T : Knot.Tube K}
    {D : LinkDiagram} {S : Finset D.Component} (hD : M.IsLinkPresentedBy T.radiusLink D S) {A : ℂˣ}
    {r c : ℕ} (hc : 1 ≤ c) {t : ℂ} :
    IsColouredLinkTrace A r (Manifold.Orientation.ofOther M.orientation) T (fun _ => c) t ↔
      D.IsNormalisedTrace S c (2 * r) A t := by
  refine ⟨fun h => h.isNormalisedTrace hc hD (RingHom.id ℂ), fun h => ?_⟩
  obtain ⟨⟨-, hr, -, ha⟩, hne, ht⟩ := h
  have hr' : 2 ≤ r := by omega
  obtain ⟨n, L, T', g, P, o, lab, hlink, hsur, hcarry, hmatch⟩ := exists_tracePresentation T
  obtain ⟨Φ, hΦ, -⟩ := M.exists_pairFunctional (p := 2 * r) (by omega) ha
  obtain ⟨N, -, hN⟩ := exists_apply_threadEach_eq_traceBracket hr' hlink hsur hcarry hmatch
    (RingHom.id ℂ) (a := A) (Units.ext rfl) ha Φ hΦ
  obtain ⟨N₀, hN₀, hN₀'⟩ := hD.exists_apply_threadEach_eq hr' ha Φ hΦ
  have h1 : traceBracket A r P o lab L.framing (fun _ => 1) ≠ 0 := fun h0 => by
    have h := (hN₀' 0).symm.trans (hN 1)
    rw [h0] at h
    exact mul_ne_zero hN₀ hne (h.trans (by simp))
  have h' : IsColouredLinkTrace A r (Manifold.Orientation.ofOther M.orientation) T (fun _ => c)
      (traceBracket A r P o lab L.framing (fun _ => c) /
        traceBracket A r P o lab L.framing fun _ => 1) :=
    ⟨hr', (show 2 * (2 * r) = 4 * r by ring) ▸ ha.isRoot_cyclotomic (by omega), n, L, T', g, P, o,
      lab, hlink, hsur, hcarry, hmatch, h1.isUnit, div_mul_cancel₀ _ h1⟩
  exact ht.trans (h'.isNormalisedTrace hc hD (RingHom.id ℂ)).2.2.symm ▸ h'

end Published3.Links
