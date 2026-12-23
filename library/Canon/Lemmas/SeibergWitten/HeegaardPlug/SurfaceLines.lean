/-
Solutions for the moving field of a rigid surface that follow its disc.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageMeans
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RigidLines
import Canon.Lemmas.SeibergWitten.MovingPath.LargeSequence

/-!
# Lines along a rigid surface

The surface of a holomorphic disc has a moving field that follows it. We consider solutions for
larger and larger multiples of this field which follow the disc, too: their curvature over the pages
has nearly the means of the disc.

## Main definition

* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.IsFollowedBy R ε₀ c₀ D q C₀ V u' y y' r z`:
  the solutions `z i` follow the disc `u'`.
-/

open HeegaardFloer Manifold Metric MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.MovingPath
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {K κ ℓ η δ₁ η₁ : ℝ} {C : ℕ → ℝ} {f : ℂ → SymmetricProductSpace S g}
  {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {x : SymmetricProductSpace S g}
  {k m n : ℕ}

/-- The paths `z i` solve the equations for the moving field of the surface, multiplied by `r i`.
Their energy is at most `D * r i`, and they follow the disc `u'` in the sense of `V`. -/
structure AlignedField.RigidSurface.IsFollowedBy
    (R : N.RigidSurface K κ ℓ C η f u G₁ G₂ x k m n δ₁ η₁) (ε₀ c₀ D : ℝ) {J : Type*}
    (q : J → SymmetricProductSpace S g) (C₀ : PageFunction c → ℝ)
    (V : Set ((Weight × PageFunction c → ℝ) × (Weight × PageFunction c → ℝ)))
    (u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)) (y y' : J × ℕ) (r : ℕ → ℝ)
    (z : ℕ → ℝ → MonopoleFloer.Field M) : Prop where
  exists_followDisc : ∃ E Q, F.FollowDisc A (direction N.isFrame u) ε₀ c₀ D E q C₀ V u' y y' Q ∧
    Q.strength = r ∧ ∀ i, Q.path i = scaledPath (r i) (z i)
  isFlowOn (i : ℕ) : IsFlowOn N.isFrame u (fun t _ => (R.perturbation (r i) t, 0)) univ (z i)
  integral_le (i : ℕ) (s t : ℝ) (h : s ≤ t) :
    ∫ t in s..t, fieldNorm N.frame 0 (timeDeriv 1 (z i) t) ^ 2 ≤ D * r i

end SeibergWitten.HeegaardPlug
