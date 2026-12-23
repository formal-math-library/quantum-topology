/-
Signs of discs that are transported along paths of structures and carried by diffeomorphisms.
-/
import Canon.Lemmas.FloerApplications.Sutured.RepPushforward
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.StripModel

/-!
# Signs carried over a class of discs

Two manifolds with pairs of tori are identified by a diffeomorphism.  A path of paths of almost
complex structures leads from one on the first manifold to that which the diffeomorphism carries to
one on the second.  Where the operators over some representative of a class of discs are a path of
Fredholm operators, transport along it compares the signs of two systems of orientations.

## Main definitions

* `RefinedNotions.SignedNaturality.IsRealisedPath`: paths of Fredholm operators.
* `RefinedNotions.SignedNaturality.CarriesSignOver`: the signs over a class of discs are carried.

## Main result

* `RefinedNotions.SignedNaturality.IsRealisedPath.exists_transportSign`: transport exists.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer SingularInstanton FloerAnalysis.Orientation FarFloer.Sutured

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {d : ℕ}

/-- The operators `D τ`, `0 ≤ τ ≤ 1`, are realised by Fredholm operators that depend continuously on
the parameter. -/
def IsRealisedPath (D : ℝ → (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ) : Prop :=
  ∃ K : ℝ → StripW d →L[ℝ] StripE d, ContinuousOn K (Icc 0 1) ∧
    ∀ τ ∈ Icc (0 : ℝ) 1, (realisation d).Realises (D τ) (K τ) ∧ (K τ).IsFredholm

/-- Transport along such a path compares all framings of the ends. -/
theorem IsRealisedPath.exists_transportSign
    {D : ℝ → (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ} (h : IsRealisedPath D) (f g : StripBorder d) :
    ∃ σ : ℤ, TransportSign D (stripSections d) (stripTargets d) (stripForms d) f g σ := by
  obtain ⟨K, hc, hK⟩ := h
  exact (realisation d).exists_transportSign (fun τ hτ => (hK τ hτ).1) (fun τ hτ => (hK τ hτ).2) hc
    f g

/-- Other parameters of the path. -/
theorem IsRealisedPath.comp {D : ℝ → (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ}
    (h : IsRealisedPath D) {e : ℝ → ℝ} (he : ContinuousOn e (Icc 0 1))
    (hm : MapsTo e (Icc 0 1) (Icc 0 1)) : IsRealisedPath fun τ => D (e τ) := by
  obtain ⟨K, hc, hK⟩ := h
  exact ⟨fun τ => K (e τ), hc.comp he hm, fun τ hτ => hK _ (hm hτ)⟩

variable {X X' : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [TopologicalSpace X'] [ChartedSpace (Fin d → ℂ) X']
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X')} {Tα Tβ : Set X} {Tα' Tβ' : Set X'}

/-- Over some representative of the class `φ` the operators for the paths `L τ` are a path of
Fredholm operators, and transport along it and the diffeomorphism `Φ` carry the signs that `o` gives
for `L 0` to those that `o'` gives for `J'` over the class `φ'`. -/
def CarriesSignOver (o : CoherentOrientation 𝒥 Tα Tβ) (o' : CoherentOrientation 𝒥' Tα' Tβ')
    (L : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X') (J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X')
    {x y : ↥(Tα ∩ Tβ)} {x' y' : ↥(Tα' ∩ Tβ')} (φ : WhitneyClass Tα Tβ (x : X) y)
    (φ' : WhitneyClass Tα' Tβ' (x' : X') y') : Prop :=
  ∃ r : StripRep d X, r.IsOver φ ∧ IsRealisedPath (fun τ => r.operator (L τ)) ∧
    ∀ (f g : StripBorder d) (σ : ℤ),
      f.IsFraming (r.operator (L 0)) (stripSections d) (stripTargets d) (stripForms d) →
      g.IsFraming (r.operator (L 1)) (stripSections d) (stripTargets d) (stripForms d) →
      TransportSign (fun τ => r.operator (L τ)) (stripSections d) (stripTargets d) (stripForms d)
        f g σ → o'.sign φ' J' (pushRep Φ r) g = σ * o.sign φ (L 0) r f

end RefinedNotions.SignedNaturality

end
