/-
Linear forms on the motions of the tuples of a disc, as vectors along its surface.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.PointMotion
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugSequence
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SheetChart
import Canon.Lemmas.SeibergWitten.VortexSurface.DiscField

/-!
# Forms on the motions of tuples

In the pages of a plug the surface of a disc in the symmetric product runs through the points of its
tuples. When the points of a tuple move, the surface moves, too. So the normal fields of the surface
are motions of the tuples, and the products with a normal field are linear forms on these motions.

## Main definition

* `SeibergWitten.HeegaardPlug.PlugField.IsTupleForm`
-/

open FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Manifold Metric SymmetricProductSpace
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}

/-- The form `l` on the motions of the tuple over `ζ` gives the vectors `f p h` along the surface of
the disc `u`: if a point `p` of the surface over `ζ` moves, and no other point, then the value of
`l` is the product of `f p h` with the normal velocity of the surface. Here `h` is the tangent
vector of the surface at `p` over the real direction of the strip. -/
def PlugField.IsTupleForm (F : PlugField o ι a b c thin T L) (ε μ : ℝ)
    (e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y) (σ : ℝ → M → ℍ[ℝ])
    (Ψ : (ℝ × ℝ) × SymmetricProductSpace S g → Fin g → ℂ)
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)) (ζ : ℂ) (l : (Fin g → ℂ) →L[ℝ] ℝ)
    (f : ℝ × M → ℍ[ℝ] → ℍ[ℝ]) : Prop :=
  ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ (c' : ℂ) (r : ℝ), closedBall c' r ⊆ φ.target →
    stripForm u (ζ.re, ζ.im) ∈ onePoint φ c' r g →
    let s (ζ : ℂ) : ℂ := c' + coordinate φ c' r (stripForm u (ζ.re, ζ.im))
    let G (y : ℂ × ℂ) : ℝ × M := F.pageMap (narrowPoint ε μ (y.1, φ.symm y.2))
    let p (ζ : ℂ) : ℝ × M := G (ζ, s ζ)
    φ.symm (s ζ) ≠ c.symm 0 → ∀ (b : ℂ) (h w : ℍ[ℝ]),
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) p ζ (1 : ℂ) = tangentVector e (p ζ) h →
      mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (ζ, s ζ) ((0 : ℂ), b) = tangentVector e (p ζ) w →
        ⟪f (p ζ) h, derivMap e σ (p ζ) w⟫ = l (pointMotion Ψ u φ c' r (ζ.re, ζ.im) b)

end SeibergWitten.HeegaardPlug
