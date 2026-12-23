import Canon.Lemmas.Soergel.Yified.TotalHomology
import Canon.Soergel.HochschildHomology

/-!
# The relation of labelled braid words that y-ified homology respects

Two labelled braid words are related when, after one shift of the three gradings, their y-ified
homologies with one variable for each label are isomorphic compatibly with the variables `y`,
every strand has a partner of the same label with corresponding `x` and `θ`, and their triply
graded homologies are isomorphic in the same way.

## Main definitions

* `Soergel.TotalRel M N lab lab' Δa Δj Δb`: the condition on the triply graded homologies.
* `Soergel.YifiedRel k x y`.
-/

noncomputable section

namespace Soergel

open BimoduleComplex TwistedAction

/-- The triply graded homologies of two complexes with labelled strands are isomorphic after a
shift, and every strand has a partner of the same label with corresponding `x` and `θ`. -/
def TotalRel {k : Type} [CommRing k] {ι : Type} {m n : ℕ} (M : BimoduleComplex k m)
    (N : BimoduleComplex k n) (lab : Fin m → ι) (lab' : Fin n → ι) (Δa Δj Δb : ℤ) : Prop :=
  ∃ e : M.TotalHomology ≃ₗ[k] N.TotalHomology,
    (∀ a j b : ℤ, (M.totalPiece a j b).map e.toLinearMap =
      N.totalPiece (a + Δa) (j + Δj) (b + Δb)) ∧
    (∀ i, ∃ i', lab i = lab' i' ∧ e.toLinearMap ∘ₗ M.totalX i = N.totalX i' ∘ₗ e.toLinearMap ∧
      e.toLinearMap ∘ₗ M.totalTheta i = N.totalTheta i' ∘ₗ e.toLinearMap) ∧
    ∀ i', ∃ i, lab i = lab' i' ∧ e.toLinearMap ∘ₗ M.totalX i = N.totalX i' ∘ₗ e.toLinearMap ∧
      e.toLinearMap ∘ₗ M.totalTheta i = N.totalTheta i' ∘ₗ e.toLinearMap

/-- The relation of labelled braid words described in this file. -/
def YifiedRel (k : Type) [CommRing k] {ι : Type}
    (x y : (n : ℕ) × List (Fin (n - 1) × Bool) × (Fin n → ι)) : Prop :=
  let T := rouquierAction k x.1 x.2.1
  let T' := rouquierAction k y.1 y.2.1
  ∃ (Δa Δj Δb : ℤ) (e : T.LabelledHomology x.2.2 ≃ₗ[k] T'.LabelledHomology y.2.2),
    (∀ a j b : ℤ, (T.labelledPiece x.2.2 a j b).map e.toLinearMap =
      T'.labelledPiece y.2.2 (a + Δa) (j + Δj) (b + Δb)) ∧
    (∀ c, e.toLinearMap ∘ₗ T.labelledY x.2.2 c = T'.labelledY y.2.2 c ∘ₗ e.toLinearMap) ∧
    (∀ i, ∃ i', x.2.2 i = y.2.2 i' ∧
      e.toLinearMap ∘ₗ T.labelledX x.2.2 i = T'.labelledX y.2.2 i' ∘ₗ e.toLinearMap ∧
      e.toLinearMap ∘ₗ T.labelledTheta x.2.2 i =
        T'.labelledTheta y.2.2 i' ∘ₗ e.toLinearMap) ∧
    (∀ i', ∃ i, x.2.2 i = y.2.2 i' ∧
      e.toLinearMap ∘ₗ T.labelledX x.2.2 i = T'.labelledX y.2.2 i' ∘ₗ e.toLinearMap ∧
      e.toLinearMap ∘ₗ T.labelledTheta x.2.2 i =
        T'.labelledTheta y.2.2 i' ∘ₗ e.toLinearMap) ∧
    (∀ a j b : ℤ, Nonempty (HHH (rouquierEH k x.1 x.2.1) a j b ≃ₗ[k]
      HHH (rouquierEH k y.1 y.2.1) (a + Δa) (j + Δj) (b + Δb))) ∧
    TotalRel (rouquierEH k x.1 x.2.1) (rouquierEH k y.1 y.2.1) x.2.2 y.2.2 Δa Δj Δb

end Soergel
