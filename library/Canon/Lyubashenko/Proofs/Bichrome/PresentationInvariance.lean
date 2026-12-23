import Canon.Bridge.Proofs.CGP.PresentationGluing
import Canon.Lyubashenko.Proofs.Bichrome.PresentedColours
import Canon.Lyubashenko.Proofs.Bichrome.Presentations

/-!
# The normalised red value does not depend on the presentation

The signature of the linking matrix of a presentation is that of the framed link of its annuli.
So the surgery formula gives presentations of diffeomorphic manifolds with graphs one value
`D^(-1-n) δ^(-σ) Z` of the rest with the link in red, for `δ = D / dm`.

## Main results

* `Lyubashenko.normalisation_eq`: the normalisation as one of the framed link.
* `Lyubashenko.normalisedValue_eq_of_isPairDiffeomorphism`: one normalised value for presentations
  of diffeomorphic pairs.
-/

open CategoryTheory MonoidalCategory Set Function Metric
open scoped Manifold ContDiff

noncomputable section

universe w x v u

namespace Lyubashenko

open CGP Canon.Skein.RibbonLevel

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {M : Type x} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {k : Type w} [Field k]

/-- **The normalisation of a presentation** is that of the framed link of its annuli. -/
theorem normalisation_eq [RightRigidCategory C]
    {G : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
      RibbonGraphB.Boundary.empty}
    {κ : Fin n → Fin G.graph.ribbons} {T : RibbonGraphB.InManifold C o}
    (h : IsSurgeryPresentation Tb φ G κ T) (D dm : k) :
    D ^ (-1 - (n : ℤ)) * (D / dm) ^ (-((L.linkingMatrix fun j =>
        (Tb.corePair j).sphereLinkingNumber 0 1).map (Int.cast : ℤ → ℝ)).signature) =
      (D ^ (n + 1))⁻¹ *
        (dm / D) ^ (((G.annuliLink h.2.1 fun j => (h.2.2.1 j).1).sigmaPos : ℤ) -
          (G.annuliLink h.2.1 fun j => (h.2.2.1 j).1).sigmaNeg) := by
  rw [Matrix.signature, h.inertia_eq.1, h.inertia_eq.2, zpow_neg (D / dm), ← inv_zpow, inv_div,
    show -1 - (n : ℤ) = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]

variable [RigidCategory C]
  {G : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
    RibbonGraphB.Boundary.empty}
  {κ : Fin n → Fin G.graph.ribbons} {T : RibbonGraphB.InManifold C o}
  {M' : Type x} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
  [IsManifold (𝓡 3) ∞ M'] {o' : Manifold.Orientation (𝓡 3) M'}
  {T' : RibbonGraphB.InManifold C o'} {f : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M'}
  {n' : ℕ} {L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n'}
  {Tb' : Knot.Tube L'} {φ' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M'}
  {G' : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
    RibbonGraphB.Boundary.empty}
  {κ' : Fin n' → Fin G'.graph.ribbons}
  {Z : ClosedGraph C → k} {ρ : C} {Adm : ClosedGraph C → Prop} {dp dm D : k}

/-- **Presentations of diffeomorphic pairs have one normalised value** under the laws of the
surgery formula. -/
theorem normalisedValue_eq_of_isPairDiffeomorphism [T2Space M'] [CompactSpace M'] [Nonempty M']
    (hZ : Canon.RibbonValue.RedLaws Z ρ Adm dp dm) (hD : D ^ 2 = dp * dm)
    (hf : IsPairDiffeomorphism f T T') (h : IsSurgeryPresentation Tb φ G κ T)
    (h' : IsSurgeryPresentation Tb' φ' G' κ' T') (R : h.rest.Realisation)
    (R' : h'.rest.Realisation) (hA : Adm (restGraph h R)) :
    D ^ (-1 - (n : ℤ)) * (D / dm) ^ (-((L.linkingMatrix fun j =>
        (Tb.corePair j).sphereLinkingNumber 0 1).map (Int.cast : ℤ → ℝ)).signature) *
        Z (Canon.RibbonValue.withLoops (restGraph h R)
          (G.annuliLink h.2.1 fun j => (h.2.2.1 j).1).toFramedLink (fun _ => ρ)
          (disjoint_framedLink_restGraph h R)) =
      D ^ (-1 - (n' : ℤ)) * (D / dm) ^ (-((L'.linkingMatrix fun j =>
        (Tb'.corePair j).sphereLinkingNumber 0 1).map (Int.cast : ℤ → ℝ)).signature) *
        Z (Canon.RibbonValue.withLoops (restGraph h' R')
          (G'.annuliLink h'.2.1 fun j => (h'.2.2.1 j).1).toFramedLink (fun _ => ρ)
          (disjoint_framedLink_restGraph h' R')) := by
  obtain ⟨X, Y, τ, ψ, σ, τ', ψ', σ', ⟨hτ, hg, hc⟩, hτ', hg', hc'⟩ :=
    exists_reading_of_isPairDiffeomorphism hf h h' R R'
  rw [normalisation_eq h, normalisation_eq h']
  exact hZ.normalised_eq_of_gluings hτ hg hτ' hg' hA _ _ hc hc' ((sq D).symm.trans hD)

end Lyubashenko

end
