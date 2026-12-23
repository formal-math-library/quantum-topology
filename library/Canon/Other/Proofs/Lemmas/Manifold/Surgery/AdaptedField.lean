import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.StrandSlide
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeDirection
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.GluingCores

/-!
# Fields adapted to a surgery gluing

Every smooth Euler structure of a surgered manifold has a representative that runs backwards along
the new solid tori: the first step towards a charge of the structure.

## Main results

* `Canon.Link.IsSurgeryGluing.exists_areHomotopicOn_adapted`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

/-- A tube with invertible derivative respects or reverses the orientation of space. -/
theorem Link.IsOpenTubeFamily.tubeSign_ne_zero {L : Link}
    {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} (h : L.IsOpenTubeFamily τ)
    (i : Fin L.numComponents) : tubeSign (τ i) ≠ 0 := by
  refine fun e => tripleProduct_ne_zero_of_linearIndependent ?_ (Real.sign_eq_zero_iff.1 e)
  have hb : LinearIndependent ℝ ![((1 : ℝ), (0 : ℂ)), (0, 1), (0, Complex.I)] := by
    refine Fintype.linearIndependent_iff.2 fun a ha => ?_
    simp [Fin.sum_univ_three, Prod.ext_iff, Complex.ext_iff] at ha
    intro j
    fin_cases j <;> simp [ha]
  have := hb.map' (fderiv ℝ (τ i) (0, 0)).toLinearMap
    (LinearMap.ker_eq_bot.2 (h.deriv_bijective i (0, 0)).1)
  rwa [← show ⇑(fderiv ℝ (τ i) (0, 0)).toLinearMap ∘ ![((1 : ℝ), (0 : ℂ)), (0, 1), (0, Complex.I)]
      = ![fderiv ℝ (τ i) (0, 0) (1, 0), fderiv ℝ (τ i) (0, 0) (0, 1),
        fderiv ℝ (τ i) (0, 0) (0, Complex.I)] from funext fun j => by fin_cases j <;> rfl]

namespace Link.IsSurgeryGluing

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {L : Link} {o : ManifoldOrientation (𝓡 3) M}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

/-- A nonsingular field on the result of surgery is homotopic through nonsingular fields to one
that runs against the positive meridians of the link on the new open solid tori. -/
theorem exists_areHomotopicOn_adapted (g : L.IsSurgeryGluing o τ ψ σ)
    (u : NonsingularVectorField 3 M) :
    ∃ v : NonsingularVectorField 3 M, AreHomotopicOn univ u v ∧
      ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → (v (σ i p) : EuclideanSpace ℝ (Fin 3)) =
        -tubeSign (τ i) • differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (1, 0) := by
  have := g.t2Space
  obtain ⟨v, hv, hdir⟩ := g.isTubeSystem_solid.exists_areHomotopicOn_direction u
    (fun i => -tubeSign (τ i) • ((1 : ℝ), (0 : ℂ))) fun i =>
      smul_ne_zero (neg_ne_zero.2 (g.tubes.tubeSign_ne_zero i)) (by simp)
  exact ⟨v, hv, fun i p hp => (hdir i p hp).trans (map_smul _ _ _)⟩

end Link.IsSurgeryGluing

end Canon

end
