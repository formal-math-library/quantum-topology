/-
The points of the models of elliptic crossings on the chain.
-/
import Canon.Lemmas.SkeinCount.Adapted.Hits
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The models of elliptic crossings and the chain

In an adapted chart the smoothing of an elliptic crossing does not meet the chain in the interior
of a transverse curve; the branch of an elliptic crossing at parameter `t`
meets it once, with `-sgn t`.

## Main statements

* `SkeinsOnBranes.NodalMap.finsum_chain_hits_ellipticBranch`,
  `SkeinsOnBranes.NodalMap.finsum_chain_hits_ellipticSmoothing`
-/

open Set Module
open scoped Manifold ContDiff Classical

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ IM M} {s : ℝ} {U : Set X}
  {Φ : X → Fin 3 → ℂ} {u : NodalMap E X}

namespace NodalMap

variable (h : B.IsAdaptedChart s U Φ) (hu : u.IsTransverse B s)
include h hu

/-- The smoothing of an elliptic crossing adds nothing to the intersection with the chain. -/
theorem finsum_chain_hits_ellipticSmoothing {r : ℝ}
    (hD : u.IsModelPiece U Φ (ellipticDomain r) fun _ : Unit => ellipticSmoothing r) :
    (∑ᶠ q ∈ {q : u.carrier × B.Chain | u.toFun q.1 ∈ U},
      if q.1 ∈ (𝓡∂ 2).interior u.carrier then
        B.chainWeight q.2 * Manifold.intersectionSign u.orientation B.chainOrientation
          B.ambientOrientation u.toFun (B.chainMap s) q.1 q.2
      else 0) = 0 :=
  finsum_chain_hits_eq_zero h hu hD fun i z _ _ _ => by simp [ellipticSmoothing]

/-- The branch of an elliptic crossing at parameter `t` adds `-sgn t` to the intersection with
the chain. -/
theorem finsum_chain_hits_ellipticBranch {t : ℝ}
    (hD : u.IsModelPiece U Φ univ fun _ : Unit => ellipticBranch t) :
    (∑ᶠ q ∈ {q : u.carrier × B.Chain | u.toFun q.1 ∈ U},
      if q.1 ∈ (𝓡∂ 2).interior u.carrier then
        B.chainWeight q.2 * Manifold.intersectionSign u.orientation B.chainOrientation
          B.ambientOrientation u.toFun (B.chainMap s) q.1 q.2
      else 0) = -(SignType.sign t : ℤ) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [finsum_chain_hits_eq_zero h hu hD fun i z _ _ _ => by simp [ellipticBranch]]
    simp
  have hd : ∀ v : ℂ, fderiv ℝ (ellipticBranch t) 0 v = ![v, -Complex.I * v, 0] := by
    intro v
    have h' : HasDerivAt (ellipticBranch t) ![1, -Complex.I, 0] (0 : ℂ) := by
      refine hasDerivAt_pi.2 fun i => ?_
      fin_cases i
      · simp [ellipticBranch]
        exact hasDerivAt_id' (0 : ℂ)
      · simp [ellipticBranch]
        simpa using (hasDerivAt_id' (0 : ℂ)).const_mul (-Complex.I)
      · simp [ellipticBranch]
        exact hasDerivAt_const (0 : ℂ) (Complex.I * (t : ℂ))
    rw [(h'.hasFDerivAt.restrictScalars ℝ).fderiv]
    funext i
    fin_cases i <;> simp [mul_comm]
  rw [finsum_chain_hits_eq h hu hD (i₀ := ()) (z₀ := 0) (by simp) (by simp [ellipticBranch])
    (by simp [ellipticBranch]) (by simpa [ellipticBranch] using ht)
    fun i z _ h0 h1 _ => ⟨rfl, Complex.ext (by simpa [ellipticBranch] using h1)
      (by simpa [ellipticBranch] using h0)⟩]
  simp [hd, ellipticBranch]

end NodalMap

end SkeinsOnBranes
