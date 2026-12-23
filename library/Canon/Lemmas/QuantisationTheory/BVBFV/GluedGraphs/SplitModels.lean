/-
The interactions of BF and split Chern–Simons theory on the pieces of a gluing.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.SplitData

/-!
# Interactions with constant coefficients glue

Constant forms pull back to themselves along the folding map, so the interactions of BF and split
Chern–Simons theory on a glued manifold are those of the pieces.

## Main results

* `QuantisationTheory.BVBFV.nonempty_gluedInteraction_bf`
* `QuantisationTheory.BVBFV.nonempty_gluedInteraction_splitChernSimons`
-/

open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {ι : Type} [Fintype ι] {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]

/-- **BF theory on a glued manifold is BF theory on the pieces.** -/
theorem nonempty_gluedInteraction_bf {n : ℕ} {P₁ P₂ P : PolarisedManifold n}
    (G : BoundaryGluing P₁ P₂ P) (b : Module.Basis ι ℝ 𝔤) :
    Nonempty (GluedInteraction G (Interaction.bf n P.M b) (Interaction.bf n P₁.M b)
      (Interaction.bf n P₂.M b)) :=
  ⟨{  toFst := Equiv.refl _
      toSnd := Equiv.refl _
      arity_fst := fun _ => rfl
      arity_snd := fun _ => rfl
      field_fst := fun _ _ => rfl
      field_snd := fun _ _ => rfl
      degree_fst := fun _ => rfl
      degree_snd := fun _ => rfl
      coeff_fst := fun _ _ _ =>
        congrArg (Sigma.mk 0) (ContinuousAlternatingMap.ext fun _ => rfl)
      coeff_snd := fun _ _ _ =>
        congrArg (Sigma.mk 0) (ContinuousAlternatingMap.ext fun _ => rfl) }⟩

/-- **Split Chern–Simons theory on a glued manifold is that theory on the pieces.** -/
theorem nonempty_gluedInteraction_splitChernSimons {P₁ P₂ P : PolarisedManifold 2}
    (G : BoundaryGluing P₁ P₂ P) (B : LinearMap.BilinForm ℝ 𝔤)
    (e : Module.Basis (ι ⊕ ι) ℝ 𝔤) :
    Nonempty (GluedInteraction G (Interaction.splitChernSimons P.M B e)
      (Interaction.splitChernSimons P₁.M B e) (Interaction.splitChernSimons P₂.M B e)) :=
  ⟨{  toFst := Equiv.refl _
      toSnd := Equiv.refl _
      arity_fst := fun _ => rfl
      arity_snd := fun _ => rfl
      field_fst := fun _ _ => rfl
      field_snd := fun _ _ => rfl
      degree_fst := fun _ => rfl
      degree_snd := fun _ => rfl
      coeff_fst := fun _ _ _ =>
        congrArg (Sigma.mk 0) (ContinuousAlternatingMap.ext fun _ => rfl)
      coeff_snd := fun _ _ _ =>
        congrArg (Sigma.mk 0) (ContinuousAlternatingMap.ext fun _ => rfl) }⟩

end QuantisationTheory.BVBFV

end
