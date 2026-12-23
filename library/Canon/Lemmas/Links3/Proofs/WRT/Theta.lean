import Canon.Bridge.Proofs.WRT.Manifold
import Canon.Published3.QuantumInvariant.ThetaInvariant

/-!
# The invariant `θ_p` of Blanchet, Habegger, Masbaum and Vogel: two versions that agree

A proof in the library reads `θ_p` of a closed oriented 3-manifold from the blackboard diagrams of
framed links on which surgery gives the manifold (`Canon.LinkDiagram.thetaValue`,
`Canon.ClosedOrientedManifold.IsThetaInvariant`). The official `Published3.IsThetaValue` allows a
diagram with any integers as framings. They have the same values.

## Main results

In the namespace `Published3.Links.Theta`:

* `isThetaInvariant_iff_isThetaValue`: the two invariants of a manifold have the same values.
* `diagramInvariant_eq_thetaValue`: the two numbers of a diagram are equal.
-/

noncomputable section

open scoped Manifold ContDiff
open Metric Canon Diagram WRT

namespace Published3.Links.Theta

variable {p : ℕ} {a : ℂˣ}

/-- **The number of a diagram.** Let `D` be a diagram of the proof whose blackboard framing is that
of the framed link `F` in space, and let `(P, o)` with the integers `f` be an official diagram of
the same framed link, moved to the 3-sphere. For `p ≥ 3` the two numbers `θ_p` are equal. -/
theorem diagramInvariant_eq_thetaValue {n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {P : PD}
    {o : P.Orientation} {f : P.Component → ℤ} (hP : P.IsFramedDiagramOfSphere o f L)
    {F : SpatialFramedLink} {e : Fin n ≃ Fin F.numComponents}
    (hL : L.toLink.IsotopicB (Knot.Link.ofPeriodOne F.toLink e).toSphere)
    (hf : ∀ i, F.framingNumber (e i) = L.framing i) {D : LinkDiagram} (hD : D.RepresentsFramed F)
    (hp : 3 ≤ p) : diagramInvariant a ((p + 1) / 2) P o f = D.thetaValue p a := by
  obtain ⟨G, b, D', hG, hfG, hD', hs, hpos, hneg⟩ := exists_colouredSum_and_inertia_eq hP
  rw [← hD'.thetaValue_eq hD (isIsotopicUnoriented_of_isotopicB_toSphere hG hL hfG hf) p a,
    diagramInvariant_of_ne_one _ (by omega), LinkDiagram.thetaValue,
    show (p + 1) / 2 - 1 = (p - 1) / 2 by omega, hs, hpos, hneg,
    (colouredStabilizer_eq_kirbyBracket_curl _ _).1,
    (colouredStabilizer_eq_kirbyBracket_curl _ _).2]

variable {M : BordismB.ClosedOrientedManifold 3} {t : ℂ}

/-- **The invariant of a manifold.** The values of the proof's invariant `θ_p` of a closed oriented
3-manifold are the official ones, for all `p` and `a`. -/
theorem isThetaInvariant_iff_isThetaValue :
    M.toOther.IsThetaInvariant p a t ↔ IsThetaValue p a M.carrier M.orientation t := by
  constructor
  · rintro ⟨⟨hp, ha⟩, F, ⟨N, hN, hNM⟩, D, hD, rfl⟩
    let L := (Knot.IntFramedLink.ofPeriodOne F (Equiv.refl _)).toSphere
    obtain ⟨P, o, f, hP⟩ := exists_isFramedDiagramOfSphere L
    have hS : Kirby.IsSurgery L M.carrier M.orientation := by
      have hS := hN.isSurgery_ofPeriodOne (Equiv.refl _)
      have : ConnectedSpace N.carrier := hS.connectedSpace
      obtain ⟨g, hg⟩ := hNM
      have : ConnectedSpace M.toOther.carrier := g.surjective.connectedSpace g.continuous
      obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_of_homeomorph _ _ g hg
      exact hS.of_diffeomorphic
        ⟨Φ, (Manifold.Orientation.preserves_toOther_iff _ _ Φ).1 hΦ⟩
    refine ⟨hp, IsPrimitiveRoot.coe_units_iff.1 ha, _, L, hS,
      (isLinkValue_iff_of_two_le (by omega)).2 ⟨P, o, f, hP, ?_⟩⟩
    exact (diagramInvariant_eq_thetaValue hP (Knot.Link.IsotopicB.refl _) (fun _ => rfl) hD hp).symm
  · rintro ⟨hp, ha, n, L, hS, hv⟩
    obtain ⟨P, o, f, hP, rfl⟩ := (isLinkValue_iff_of_two_le (by omega)).1 hv
    obtain ⟨F, e, D, hL, hf, hD, -⟩ := exists_colouredSum_and_inertia_eq hP
    obtain ⟨N, hN⟩ := F.exists_isSurgeryPresentation
    refine ⟨⟨hp, IsPrimitiveRoot.coe_units_iff.2 ha⟩, F, ⟨N, hN,
      (hS.areOrientedHomeomorphic_of_isSurgeryPresentation hN
        (Knot.IntFramedLink.isotopicB_of_toLink hL hf)).symm⟩, D, hD,
      diagramInvariant_eq_thetaValue hP hL hf hD hp⟩

end Published3.Links.Theta
