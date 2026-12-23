import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.InverseComposite
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.Twin

/-!
# Matrices of movies

A matrix between all states is a matrix of a movie if it has degree zero and gives a formal map of
the movie. Matrices of the steps multiply to one of the movie, so twin matrices of the steps of
two movies multiply to twins; if nothing is switched at the ends, the formal maps of the movies
are equal up to sign.

## Main definitions

* `Canon.LinkHomology.MovieStep.HasMatrix`, `Canon.LinkHomology.Movie.HasMatrix`.

## Main results

* `Canon.LinkHomology.Movie.HasMatrix.cons`;
* `Canon.LinkHomology.Movie.exists_map_eq_of_twin`.
-/

noncomputable section

namespace Canon.LinkHomology

open CategoryTheory BarNatan UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram)

variable {D E H : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar}
  {hE : (ofLinkDiagram E).IsPlanar} {hH : (ofLinkDiagram H).IsPlanar}

/-- The matrix has degree zero and gives a formal map of the step. -/
def MovieStep.HasMatrix (s : MovieStep D E) (F : allStates ℤ hD ⟶ allStates ℤ hE) : Prop :=
  IsDegreeZero ℤ hD hE F ∧ ∃ φ, s.IsFormalStepMap ℤ hD hE φ ∧
    ∀ r S S', chainEntry ℤ hD hE φ r S S' = F (layerState S) (layerState S')

namespace Movie

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {L L' L'' : Link} {a b c : ℝ}
  {V : D.Drawing L} {W : E.Drawing L'} {V' : H.Drawing L''}

/-- The matrix has degree zero and gives a formal map of the movie. -/
def HasMatrix (J : Movie T a V b W) (F : allStates ℤ hD ⟶ allStates ℤ hE) : Prop :=
  IsDegreeZero ℤ hD hE F ∧ ∃ φ, J.IsFormalMovieMap ℤ hD hE φ ∧
    ∀ r S S', chainEntry ℤ hD hE φ r S S' = F (layerState S) (layerState S')

/-- The identity is the matrix of the movie without steps. -/
theorem hasMatrix_nil :
    (Movie.nil (T := T) (a := a) V).HasMatrix (𝟙 (allStates ℤ hD)) := by
  refine ⟨fun B B' h => Mat_.id_apply_of_ne _ _ _ fun e => h (by rw [e, add_zero]), 𝟙 _,
    by simp only [IsFormalMovieMap], fun r S S' => chainEntry_id S S'⟩

/-- Matrices multiply along a movie. -/
theorem HasMatrix.cons {init : Movie T a V b W} {F : allStates ℤ hD ⟶ allStates ℤ hE}
    (hF : init.HasMatrix F) {step : MovieStep E H} {G : allStates ℤ hE ⟶ allStates ℤ hH}
    (hG : step.HasMatrix G) (lt : b < c) (hs : T.IsSliceAt c L'')
    (hsw : step.IsSweptOut T b c W V') :
    (Movie.cons init step lt hs hsw).HasMatrix (F ≫ G) := by
  obtain ⟨hF₀, ψ, hψ, hψF⟩ := hF
  obtain ⟨hG₀, χ, hχ, hχG⟩ := hG
  refine ⟨hF₀.comp hG₀, ψ ≫ χ, ?_, fun r S S' => ?_⟩
  · simp only [IsFormalMovieMap]
    exact ⟨hE, ψ, χ, hψ, hχ, rfl⟩
  · rw [chainEntry_comp]
    exact (Finset.sum_congr rfl fun A _ => by rw [hψF, hχG]).trans
      (sum_layer_comp G hF₀ S (layerState S'))

/-- **Movies with twin matrices between ends where nothing is switched have formal maps equal up
to sign.** -/
theorem exists_map_eq_of_twin {L₀' L₁' : Link} {T' : LinkCobordism L₀' L₁'} {a' b' : ℝ}
    {J : Movie T a V b W} {J' : Movie T' a' V b' W} {F F' : allStates ℤ hD ⟶ allStates ℤ hE}
    (hF : J.HasMatrix F) (hF' : J'.HasMatrix F')
    (h : Twin.IsTwinMap (Twin.refl D) (Twin.refl E) ℤ F F')
    (hn : (ofLinkDiagram E).numNegative = (ofLinkDiagram D).numNegative) :
    ∃ φ φ', J.IsFormalMovieMap ℤ hD hE φ ∧ J'.IsFormalMovieMap ℤ hD hE φ' ∧
      (toKobUpToSign ℤ).map φ = (toKobUpToSign ℤ).map φ' := by
  obtain ⟨-, φ, hφ, hφF⟩ := hF
  obtain ⟨-, φ', hφ', hφF'⟩ := hF'
  refine ⟨φ, φ', hφ, hφ', ?_⟩
  rcases h.eq_or_eq_neg hn hφF hφF' with rfl | rfl
  · rfl
  · exact (Quotient.functor_map_eq_iff (signRel _) _ _).2 (.inr (by simp))

end Movie

end Canon.LinkHomology

end
