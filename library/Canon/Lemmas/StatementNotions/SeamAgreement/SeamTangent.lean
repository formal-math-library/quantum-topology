/-
The tangent vectors of a seam in the glued manifold and in its pieces.
-/
import Canon.FieldTheory.BVBFV.BoundaryGluing
import Canon.Lemmas.Manifold.LocalCohomology.BoundaryPullback
import Canon.Lemmas.Manifold.SphereTangent
import Canon.StatementNotions.AngularForm

/-!
# The tangent vectors of a seam

## Main definitions

* `StatementNotions.seamTangent`: the differential of a seam.

## Main results

* `StatementNotions.mfderiv_piece`: the differential of a piece on the vectors along the seam.
* `StatementNotions.inner_differentialAt_piece`: the height of a piece over the seam, to first order.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology RealInnerProductSpace
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions

variable {n N : ℕ} {P₁ P₂ P Q : PolarisedManifold n}

/-- The differential of the seam. -/
def seamTangent (G : BoundaryGluing P₁ P₂ P) (s : G.S) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  mfderiv (𝓡 n) (𝓡∂ (n + 1)) G.seam s

variable {G : BoundaryGluing P₁ P₂ P} {e : P.M → EuclideanSpace ℝ (Fin N)}
  {ν : EuclideanSpace ℝ (Fin N)} {s : G.S}

/-- The seam is orthogonal to the normal direction. -/
theorem inner_seamTangent (he : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e)
    (hν0 : ∀ s, ⟪ν, e (G.seam s)⟫ = 0) (w : EuclideanSpace ℝ (Fin n)) :
    ⟪ν, differentialAt e (G.seam s) (seamTangent G s w)⟫ = 0 := by
  have hsd : MDifferentiableAt (𝓡 n) (𝓡∂ (n + 1)) G.seam s :=
    G.isCutAlong.2.1.1.mdifferentiableAt (by simp)
  have hed : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e (G.seam s) :=
    he.mdifferentiableAt (by simp)
  have h1 := DFunLike.congr_fun (Manifold.mvfderiv_clm_comp (innerSL ℝ ν) (g := e ∘ G.seam)
    (hed.comp s hsd)) w
  have h2 := DFunLike.congr_fun (Manifold.mvfderiv_comp_mfderiv hed hsd) w
  have h3 : mvfderiv (𝓡 n) (fun y => innerSL ℝ ν ((e ∘ G.seam) y)) s w = 0 := by
    rw [show (fun y => innerSL ℝ ν ((e ∘ G.seam) y)) = fun _ => 0 from funext hν0, mvfderiv,
      mfderiv_const]
    rfl
  exact (congrArg (inner ℝ ν) h2).symm.trans (h1.symm.trans h3)

variable {f : Q.M → P.M} (hf : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f) {j : G.S → Q.M}
  (hj : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ j) (hfj : ∀ s, f (j s) = G.seam s)
  {D : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
  (hD : mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f (j s) = D)
include hf hj hfj hD

/-- The differential of a piece on the vectors along the seam. -/
theorem mfderiv_piece (w : EuclideanSpace ℝ (Fin n)) :
    D (mfderiv (𝓡 n) (𝓡∂ (n + 1)) j s w) = seamTangent G s w := by
  subst hD
  have h := DFunLike.congr_fun (mfderiv_comp s (g := f) (f := j) (hf.mdifferentiableAt (by simp))
    (hj.mdifferentiableAt (by simp))) w
  rw [show f ∘ j = G.seam from funext hfj] at h
  exact h.symm

/-- **The height of a piece over the seam**, to first order. -/
theorem inner_differentialAt_piece
    (he : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e)
    (hν0 : ∀ s, ⟪ν, e (G.seam s)⟫ = 0) (hjb : ∀ s, (𝓡∂ (n + 1)).IsBoundaryPoint (j s))
    (v : EuclideanSpace ℝ (Fin (n + 1))) :
    ⟪ν, differentialAt e (G.seam s) (D v)⟫ =
      v 0 * ⟪ν, differentialAt e (G.seam s) (D (EuclideanSpace.single 0 1))⟫ := by
  have hinj : Injective (mfderiv (𝓡 n) (𝓡∂ (n + 1)) j s) := fun a b hab =>
    G.isCutAlong.2.1.2.2.1 s ((mfderiv_piece hf hj hfj hD a).symm.trans
      ((congrArg D hab).trans (mfderiv_piece hf hj hfj hD b)))
  obtain ⟨w, hw⟩ := Manifold.LocalCohomology.exists_mfderiv_eq_of_apply_zero
    (hj.mdifferentiableAt (by simp)) (hjb s) hinj
    (u := v - v 0 • EuclideanSpace.single 0 1) (by
      show v 0 - v 0 * (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) 0 = 0
      simp)
  have h := (congrArg (fun u => ⟪ν, differentialAt e (G.seam s) (D u)⟫) hw).symm.trans
    ((congrArg (fun u => ⟪ν, differentialAt e (G.seam s) u⟫)
      (mfderiv_piece hf hj hfj hD w)).trans (inner_seamTangent he hν0 w))
  simp only [map_sub, map_smul, inner_sub_right, inner_smul_right] at h
  exact sub_eq_zero.1 h

end StatementNotions
