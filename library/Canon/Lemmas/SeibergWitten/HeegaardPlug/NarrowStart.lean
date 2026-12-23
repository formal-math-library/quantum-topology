/-
The start lines of fine fields follow the disc of their surface.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineSizes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StartDisc

/-!
# Start lines that follow a disc

The surface of a holomorphic disc lies in the pages of a plug. The zeros of the start lines of the
surface tend to the points of the disc, for all fine fields.

## Main result

* `SeibergWitten.HeegaardPlug.holds_isDiscStart`
-/

open FloerAnalysis HeegaardFloer Manifold MeasureTheory Metric MonopoleFloer Set
open SymmetricProductSpace
open SeibergWitten.MovingPath (scaledPath)
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [CompactSpace M] [RiemannSurface S] [CompactSpace S] [ConnectedSpace S] {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {w δ₀ : ℝ}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}

/-- **The start lines of fine fields** follow the disc of their surface. -/
theorem holds_isDiscStart (hD : IsPlugDiagram a b c T) (hF : IsThinning F)
    (hshort : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
    (hA : IsAligning F w A P ν ε δ δ₀) {d : M → Fin 3 → ℝ}
    (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ x, d x ⬝ᵥ d x = 1)
    {x y : SymmetricProductSpace S g} {f : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    (hf : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) x y f)
    (hf' : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) f) {ε₀ : ℝ}
    (hfine : (F 0).IsFine ε₀) {κ ℓ : ℝ} (hκ : 0 < κ) (hℓ : 0 < ℓ) (C : ℕ → ℝ) :
    HoldsForFineFields F w A P ν ε δ fun {n _ _ μ _} η N =>
      ∀ (K : ℝ) (u : (y : M) → TangentSpace (𝓡 3) y) (G₁ G₂ : ExactField o) (k m l : ℕ) (δ₁ η₁ : ℝ)
        (σ₀ : Option ℂ) (R : N.RigidSurface K κ ℓ C η (fun ζ => stripForm f (ζ.re, ζ.im)) u G₁ G₂
          x k m l δ₁ η₁ σ₀), direction N.isFrame u = d → m < T →
        ∀ x₁ x₂ z, R.AreLines y ε₀ x₁ x₂ z →
          IsDiscStart (F n) d x y (squeezedDisc (ε n - μ) f) fun r => scaledPath r (z r) := by
  refine ((hA.holds_sizes hF hD hshort (show (0 : ℝ) < 1 / 8 by norm_num)).and
    (.of_eventually (Q := fun {n _ _ _ _} _ _ => (F n).IsThin)
      ((hF.eventually_isThin hD.lt).mono fun n hn _ => hn))).mono ?_
  rintro n d' H μ B η N - ⟨⟨hd', hB, hμ, hε, hH, hpage, hAt, hAi⟩, hthin⟩ K u G₁ G₂ k m l δ₁ η₁ σ₀ R
    rfl hm x₁ x₂ z hz
  have hs : ∀ y ∈ (F n).short.image (F n).short.radius, ‖(F n).winding y‖ < 1 / 2 := by
    have h1 : (F n).short.image (F n).short.radius = (F 0).short.image (F 0).short.radius := by
      rw [(hF.short_eq n).1]
      exact image_congr fun p _ => (hF.short_eq n).2 p
    rwa [h1, hF.winding_eq n]
  exact hz.isDiscStart hd hd1 hD (hA.isClosed n) ((hA.handles_subset n).trans interior_subset)
    (hAi.mono_right (PlugField.middle_subset_inner _ (by linarith))) hAi hAt hpage hκ hℓ hμ hd'
    ⟨hμ.1.trans hμ.2, hε⟩ hB hH hs hthin ((hF.isFine_iff n).2 hfine) hf hf' hm

end SeibergWitten.HeegaardPlug
