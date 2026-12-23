import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.IsotopyMovie
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.RelabelledMap
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.MovieMatrices
import Canon.Other.Proofs.Lemmas.LinkHomology.MovieTransport

/-!
# Matrices of stretches of movies

Matrices of movies that meet multiply to one of the two run one after the other, and the entries
of a relabelling form a matrix of its step.

## Main results

* `Canon.LinkHomology.MovieStep.hasMatrix_relabel`;
* `Canon.LinkHomology.Movie.HasMatrix.append`;
* `Canon.LinkHomology.Movie.HasNoMorseStep.append`, `Canon.LinkHomology.Movie.HasNoMorseStep.cons`.
-/

noncomputable section

namespace Canon.LinkHomology

open CategoryTheory BarNatan UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram)

variable {D E H : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar}
  {hE : (ofLinkDiagram E).IsPlanar} {hH : (ofLinkDiagram H).IsPlanar}

/-- The entries of a relabelling are a matrix of the step. -/
theorem MovieStep.hasMatrix_relabel (M : D.Relabelling E) :
    (MovieStep.relabel M).HasMatrix
      (MovieStep.relabelEntry ℤ hD hE M : allStates ℤ hD ⟶ allStates ℤ hE) := by
  obtain ⟨φ, hφ⟩ := exists_isFormalStepMap_relabel ℤ hD hE M
  refine ⟨fun B C hne => if_neg fun e => hne ?_, φ, hφ, hφ⟩
  subst e
  have hn : (ofLinkDiagram E).numNegative = (ofLinkDiagram D).numNegative :=
    numNegative_eq_of_relabelling M
  rw [add_zero]
  exact congrArg₂ (fun m n : ℕ => (m : ℤ) - n)
    (Finset.card_image_of_injective _ M.crossing.injective) hn

namespace Movie

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {L L' L'' : Link} {a b c : ℝ}
  {V : D.Drawing L} {W : E.Drawing L'} {V' : H.Drawing L''}

/-- A stretch of isotopy steps followed by one more has no Morse step. -/
theorem HasNoMorseStep.cons {init : Movie T a V b W} (h : init.HasNoMorseStep)
    {step : MovieStep E H} (hs : step.IsIsotopyStep) (lt : b < c) (hc : T.IsSliceAt c L'')
    (hsw : step.IsSweptOut T b c W V') : (init.cons step lt hc hsw).HasNoMorseStep := by
  simp only [HasNoMorseStep]
  exact ⟨h, hs⟩

/-- Two stretches of isotopy steps make one. -/
theorem HasNoMorseStep.append {J : Movie T a V b W} (hJ : J.HasNoMorseStep) :
    ∀ {H : LinkDiagram} {L'' : Link} {c : ℝ} {V' : H.Drawing L''} {J' : Movie T b W c V'},
      J'.HasNoMorseStep → (J.append J').HasNoMorseStep
  | _, _, _, _, .nil _, _ => hJ
  | _, _, _, _, .cons init step lt hs hsw, h => by
    simp only [HasNoMorseStep] at h
    simp only [Movie.append]
    exact (HasNoMorseStep.append hJ h.1).cons h.2 lt hs hsw

/-- Matrices of movies that meet multiply. -/
theorem HasMatrix.append {J : Movie T a V b W} {J' : Movie T b W c V'}
    {F : allStates ℤ hD ⟶ allStates ℤ hE} (hF : J.HasMatrix F)
    {G : allStates ℤ hE ⟶ allStates ℤ hH} (hG : J'.HasMatrix G) :
    (J.append J').HasMatrix (F ≫ G) := by
  obtain ⟨hF₀, ψ, hψ, hψF⟩ := hF
  obtain ⟨hG₀, χ, hχ, hχG⟩ := hG
  refine ⟨hF₀.comp hG₀, ψ ≫ χ,
    (isFormalMovieMap_append_iff J J' hD hH _).2 ⟨hE, ψ, χ, hψ, hχ, rfl⟩, fun r S S' => ?_⟩
  rw [chainEntry_comp]
  exact (Finset.sum_congr rfl fun A _ => by rw [hψF, hχG]).trans
    (sum_layer_comp G hF₀ S (layerState S'))

end Movie

end Canon.LinkHomology

end
