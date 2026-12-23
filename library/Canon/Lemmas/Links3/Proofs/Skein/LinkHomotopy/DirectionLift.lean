/-
The curves of a diagram on a marked surface with their tangent lines.
-/
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Reparam
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# The curves of a diagram with their tangent lines

Let a marked surface be immersed in a Euclidean space. A curve of a diagram, taken together with
its tangent lines, no longer meets itself or another curve of the diagram at a crossing.

## Main definitions and results

* `Published3.Links.MarkedLink.lineEntries`: the line spanned by a vector.
* `Published3.Links.MarkedLink.lift`: a curve of a diagram with its tangent lines.
* `Published3.Links.MarkedLink.lift_eq_iff`: two lifts agree when the points and the tangent lines
  do.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.MarkedLink

open Canon.MarkedSurface

variable {S : Canon.MarkedSurface} {m : ℕ}

/-- The entries of the orthogonal projection to the line of a vector. -/
def lineEntries (w : EuclideanSpace ℝ (Fin m)) : Fin m → Fin m → ℝ :=
  fun a b => w a * w b / ‖w‖ ^ 2

/-- The line of a vector depends smoothly on it. -/
theorem contDiffAt_lineEntries {w : EuclideanSpace ℝ (Fin m)} (hw : w ≠ 0) :
    ContDiffAt ℝ ∞ (lineEntries (m := m)) w := by
  refine contDiffAt_pi.2 fun a => contDiffAt_pi.2 fun b => ?_
  exact (((EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.mul
    (EuclideanSpace.proj (𝕜 := ℝ) b).contDiff).contDiffAt).div
    (contDiff_norm_sq ℝ).contDiffAt (pow_ne_zero _ (norm_ne_zero_iff.2 hw))

/-- Vectors have one line when they are multiples of each other. -/
theorem lineEntries_eq_iff {w w' : EuclideanSpace ℝ (Fin m)} (hw : w ≠ 0) (hw' : w' ≠ 0) :
    lineEntries w = lineEntries w' ↔ ∃ r : ℝ, w = r • w' := by
  have h0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hw)
  have h0' := pow_ne_zero 2 (norm_ne_zero_iff.2 hw')
  constructor
  · intro h
    obtain ⟨b, hb⟩ : ∃ b, w b ≠ 0 := by
      by_contra! h
      exact hw (by ext b; simp [h])
    refine ⟨‖w‖ ^ 2 / w b * (w' b / ‖w'‖ ^ 2), ?_⟩
    ext a
    have := congrFun (congrFun h a) b
    simp only [lineEntries] at this
    rw [PiLp.smul_apply, smul_eq_mul]
    field_simp at this ⊢
    linarith
  · rintro ⟨r, rfl⟩
    have hr : r ≠ 0 := fun h => hw (by simp [h])
    ext a b
    simp only [lineEntries, PiLp.smul_apply, smul_eq_mul, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs]
    field_simp

section Lift

variable (ι : S.carrier → EuclideanSpace ℝ (Fin m)) (D D' : CurveDiagram S)

/-- A curve of a diagram together with its tangent lines in the ambient Euclidean space. -/
def lift (i : Fin D.numCurves) (t : ℝ) : S.carrier × (Fin m → Fin m → ℝ) :=
  (D.curve i t, lineEntries (derivWithin (ι ∘ D.curve i) (paramDomain (D.isArc i)) t))

variable {ι D D'} {i : Fin D.numCurves} {j : Fin D'.numCurves} {t u : ℝ}
  (hι : ContMDiff (𝓡∂ 2) (𝓡 m) ∞ ι)

include hι

/-- The velocity of a curve in the ambient space. -/
theorem hasDerivWithinAt_comp_curve (ht : t ∈ paramDomain (D.isArc i)) :
    HasDerivWithinAt (ι ∘ D.curve i) (mfderiv (𝓡∂ 2) (𝓡 m) ι (D.curve i t)
      (curveVelocityWithin S (D.isArc i) (D.curve i) t)) (paramDomain (D.isArc i)) t := by
  have h := (hι.mdifferentiableAt (by simp) (x := D.curve i t)).hasMFDerivAt.comp_hasMFDerivWithinAt
    t ((D.isTransverse.contMDiffOn i t ht).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  let A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin m) := (mfderiv (𝓡∂ 2) (𝓡 m) ι (D.curve i t)).comp
    (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (D.curve i) (paramDomain (D.isArc i)) t)
  have h2 : HasFDerivWithinAt (ι ∘ D.curve i) A (paramDomain (D.isArc i)) t :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h
  exact h2.hasDerivWithinAt

/-- The curves are smooth in the ambient space. -/
theorem contDiffOn_comp_curve : ContDiffOn ℝ ∞ (ι ∘ D.curve i) (paramDomain (D.isArc i)) :=
  contMDiffOn_iff_contDiffOn.1 (hι.comp_contMDiffOn (D.isTransverse.contMDiffOn i))

variable (hι' : ∀ x, Function.Injective (mfderiv (𝓡∂ 2) (𝓡 m) ι x))

include hι'

/-- The velocity of a curve in the ambient space is not zero. -/
theorem derivWithin_comp_curve_ne_zero (ht : t ∈ paramDomain (D.isArc i)) :
    derivWithin (ι ∘ D.curve i) (paramDomain (D.isArc i)) t ≠ 0 := by
  rw [(hasDerivWithinAt_comp_curve hι ht).derivWithin (uniqueDiffOn_paramDomain _ t ht)]
  exact fun h => D.isTransverse.2.2.1 i t ht (hι' _ (h.trans (map_zero _).symm))

/-- Lifts agree when the points agree and the velocities are parallel. -/
theorem lift_eq_iff (ht : t ∈ paramDomain (D.isArc i)) (hu : u ∈ paramDomain (D'.isArc j)) :
    lift ι D i t = lift ι D' j u ↔ D.curve i t = D'.curve j u ∧
      ∃ r : ℝ, curveVelocityWithin S (D.isArc i) (D.curve i) t =
        r • curveVelocityWithin S (D'.isArc j) (D'.curve j) u := by
  rw [lift, lift, Prod.mk.injEq, lineEntries_eq_iff (derivWithin_comp_curve_ne_zero hι hι' ht)
    (derivWithin_comp_curve_ne_zero hι hι' hu),
    (hasDerivWithinAt_comp_curve hι ht).derivWithin (uniqueDiffOn_paramDomain _ t ht),
    (hasDerivWithinAt_comp_curve hι hu).derivWithin (uniqueDiffOn_paramDomain _ u hu)]
  refine and_congr_right fun h => exists_congr fun r => ?_
  rw [h]
  constructor
  · exact fun e => hι' _ (e.trans (map_smul _ r _).symm)
  · intro e
    rw [e]
    exact map_smul _ r _

end Lift

end Published3.Links.MarkedLink
