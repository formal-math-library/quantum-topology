/-
The field of a gluing along tori.
-/
import Canon.Lemmas.Links3.Proofs.Manifold3.OutwardField
import Canon.Lemmas.Links3.Proofs.Manifold3.TorusGluing
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.SeamField
import Canon.Published3.Manifold3.GluedField

/-!
# The field of a gluing

The proofs pass from an outward field of the first piece of a gluing to one of the second by
cut-off functions, with a field turning the tori where both are cut.  The result is a gluing of the
two fields in the official sense.

## Main results

* `Published3.Links.GluedField.isGluedField_seamField`: the field of the proofs is a glued field.
-/

namespace Published3.Links.GluedField

open SeibergWitten.TorsionSide OutwardField TorusGluings
open scoped Manifold ContDiff

/-- The official direction of the first circle is the image of the one of the thickened torus. -/
theorem circleDirection_eq (E : TorusManifold) (i : Fin E.numEnds) (p : Torus × ℝ) :
    (TorusEnds.equiv E).2.circleDirection i p = mfderiv endModel (𝓡 3) (E.torusEnd i) p
      ((((circleDirection p.1.1 : EuclideanSpace ℝ (Fin 1)), 0), 0) :
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℝ) := by
  have hγ : HasMFDerivAt 𝓘(ℝ) endModel (fun r => ((Circle.exp r * p.1.1, p.1.2), p.2)) (0 : ℝ)
      (((mfderiv 𝓘(ℝ) (𝓡 1) (fun r => Circle.exp r * p.1.1) 0).prod 0).prod 0) :=
    (((contMDiff_circleExp.mul contMDiff_const).mdifferentiableAt
      (by simp : (∞ : ℕ∞ω) ≠ 0)).hasMFDerivAt.prodMk (hasMFDerivAt_const p.1.2 (0 : ℝ))).prodMk
        (hasMFDerivAt_const p.2 (0 : ℝ))
  have hE : HasMFDerivAt endModel (𝓡 3) (E.torusEnd i) ((Circle.exp 0 * p.1.1, p.1.2), p.2)
      (mfderiv endModel (𝓡 3) (E.torusEnd i) p) := by
    rw [Circle.exp_zero, one_mul]
    exact ((E.isLocalDiffeomorph_torusEnd i p).mdifferentiableAt (by simp)).hasMFDerivAt
  rw [circleDirection, show (fun t => p.1.1 * Circle.exp t) = fun t => Circle.exp t * p.1.1 from
    funext fun t => mul_comm _ _]
  exact DFunLike.congr_fun (hE.comp (0 : ℝ) hγ).mfderiv (1 : ℝ)

variable {E₁ E₂ M : TorusManifold}

/-- **The field of a gluing** is a gluing of the fields of the two pieces. -/
theorem isGluedField_seamField (f : TorusGluing E₁ E₂ M) (Q₁ : E₁.OutwardField)
    (Q₂ : E₂.OutwardField) (h₁ : Q₁.bound ≤ -1) (h₂ : Q₂.bound ≤ -1) :
    (toSplitting f).IsGluedField (fun | false => Q₁.toFun | true => Q₂.toFun)
      (f.seamField Q₁ Q₂ h₁ h₂).toFun where
  isOutwardField_piece
    | false => OutwardField.isOutwardField Q₁
    | true => OutwardField.isOutwardField Q₂
  piece_eq
    | s, false, p, hp => (Q₁.apply_torusEnd _ p (h₁.trans hp)).trans (endDirection_eq E₁ _ p).symm
    | s, true, p, hp => (Q₂.apply_torusEnd _ p (h₂.trans hp)).trans (endDirection_eq E₂ _ p).symm
  isOutwardField := OutwardField.isOutwardField (f.seamField Q₁ Q₂ h₁ h₂)
  eq_push
    | ⟨false, y⟩, hx => f.seamField_incl₁ Q₁ Q₂ h₁ h₂ fun k ⟨p, hp, hy⟩ =>
      not_lt.2 (hx k false p (congrArg (Sigma.mk false) hy)) hp
    | ⟨true, z⟩, hx => f.seamField_incl₂ Q₁ Q₂ h₁ h₂ fun k ⟨p, hp, hz⟩ =>
      not_lt.2 (hx k true p (congrArg (Sigma.mk true) hz)) hp
  exists_eq_push s p hp := by
    refine ⟨Real.smoothTransition (1 / 2 - p.2) - Real.smoothTransition (1 / 2 + p.2),
      seamBump p.2, fun h => sub_nonneg.2 (Real.smoothTransition.monotone (by linarith)),
      fun h => sub_nonpos.2 (Real.smoothTransition.monotone (by linarith)), seamBump.nonneg, ?_⟩
    refine (f.seamFun_seamChart Q₁ Q₂ h₁ h₂ s hp).trans ?_
    rw [TorusGluing.seamChart, mfderiv_comp p
      ((f.isLocalDiffeomorph_incl₁ _).mdifferentiableAt (by simp))
      ((E₁.isLocalDiffeomorph_torusEnd _ p).mdifferentiableAt (by simp))]
    refine congrArg (mfderiv (𝓡 3) (𝓡 3) f.incl₁ (E₁.torusEnd (f.slot₁ s) p))
      (((map_add _ _ _).trans (congrArg₂ (· + ·) (map_smul _ _ _) (map_smul _ _ _))).trans ?_)
    exact congrArg₂ (· + ·) (congrArg _ (endDirection_eq E₁ _ p).symm)
      (congrArg _ (circleDirection_eq E₁ _ p).symm)

end Published3.Links.GluedField
