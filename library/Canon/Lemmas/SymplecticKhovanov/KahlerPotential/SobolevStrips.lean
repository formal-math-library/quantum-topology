/-
Regular paths for a Kähler potential in terms of Sobolev spaces.
-/
import Canon.Lemmas.FurtherNotions.KahlerFloer.SobolevStrips
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.Degrees

/-!
# Regular paths for a Kähler potential and Sobolev spaces

A path of almost complex structures compatible with the form of a Kähler potential is regular when
every holomorphic strip is cut out transversally, which is asked in terms of smooth sections that
decay exponentially.  It says the same for sections of class `W^{1,p}` and right-hand sides in
`L^p`, for every `2 < p < ∞`.

## Main results

* `KahlerPotential.IsKahlerPotential.isRegularPath_iff_sobolev`
-/

open scoped Manifold ContDiff ENNReal
open Set MeasureTheory HeegaardFloer FloerAnalysis EmbeddedKahler

noncomputable section

namespace KahlerPotential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {Φ : E → ℝ} {ι : M → E}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {L₀ L₁ : Set E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Regular paths in terms of Sobolev spaces.**  Let `2 < p < ∞`, and let `L₀`, `L₁` be Lagrangian
for the form of a Kähler potential.  An admissible path is regular exactly when they are transverse
and at every holomorphic strip `u` between them the linearised equation
`∂ξ/∂s + J ∂ξ/∂t + (D_ξ J) ∂u/∂t = g` has, for every `g` of class `L^p`, a solution `ξ` of class
`W^{1,p}` that is tangent to the two submanifolds on the edges of the strip.  The equation is
written in a frame of the tangent spaces along `u`, in which the tangent spaces of the submanifolds
are `ℝ^d`. -/
theorem IsKahlerPotential.isRegularPath_iff_sobolev (hΦ : IsKahlerPotential Φ) (hp : 2 < p)
    (hp' : p ≠ ⊤)
    (hL : ∀ L ∈ ({L₀, L₁} : Set (Set E)), HigherBord.IsSubmanifold d L ∧ L ⊆ range ι ∧
      ∀ y ∈ L, ∀ v ∈ tangent L y, ∀ w ∈ tangent L y, kahlerForm Φ y v w = 0) :
    IsRegularPath Φ ι J L₀ L₁ ↔ IsFloerPath Φ ι J ∧
      (∀ y ∈ L₀ ∩ L₁, tangent L₀ y ⊓ tangent L₁ y = ⊥) ∧
      ∀ x ∈ ι ⁻¹' (L₀ ∩ L₁), ∀ y ∈ ι ⁻¹' (L₀ ∩ L₁),
      ∀ φ : WhitneyClass (ι ⁻¹' L₀) (ι ⁻¹' L₁) x y,
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J (ι ⁻¹' L₀) (ι ⁻¹' L₁) x y φ, ∃ r : StripRep d M,
        r.IsOver φ ∧ (∀ q ∈ strip, r.map q = diskExtension u (stripPoint q)) ∧
        r.IsLinearization J ∧ ∀ g : Lp (Fin d → ℂ) p (volume.restrict strip),
          ∃ ξ ∈ stripBoundarySpace (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d) p,
            ∀ᵐ q ∂volume.restrict strip,
              (ξ q).2.1 + r.coframe q (J q.1 (r.map q) (r.frame q (ξ q).2.2)) +
                r.potential q (ξ q).1 = g q :=
  and_congr_right fun hJ => and_congr_right fun htr => forall₂_congr fun _ hx =>
    forall₂_congr fun _ hy => forall_congr' fun _ => forall₂_congr fun u _ =>
      exists_isCutOutWithIndex_iff_sobolev hp hp' hJ.2.2.2
        (hΦ.isTamedPath hJ (hL L₀ (by simp)).2.2 (hL L₁ (by simp)).2.2)
        (fun L h => ⟨(hL L h).1, (hL L h).2.1⟩) htr hx hy u

end KahlerPotential
