import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.TautChildren
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.CompetitorEuler
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Glue
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.StepSheet
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalOrientability

/-!
# The children of a step sheet

Competitors in the children of a representative, glued, are a representative with one more copy of
`R₊`. If none of those beats the given one by more than the Euler characteristic of `R₊`, then,
with `R₊` or `R₋` pushed in as competitors of all children but one, the remaining child is taut,
provided that its parts and those of the others have no spheres.

## Main results

* `Canon.Sutured.Piece.sum_eulerCharacteristic_competitors_le`
* `Canon.Sutured.Piece.IsStepSheet.isTaut_of_sphereFree`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]
variable {P P' : Piece N} {φ₀ φ : N → ℂ} {o : N → ℝ} {δ ε : ℝ} {k : ℕ}

/-- If no representative with one more copy gains more than `χ R₊`, competitors in all children
have in total no more than `χ R₊ + χ S`. -/
theorem sum_eulerCharacteristic_competitors_le (O : ManifoldOrientation (𝓡 3) N) (hδ : 0 < δ)
    (ho : P.IsSideChoice δ o) (hφ : P.IsRepresentative φ₀ δ o k φ)
    (hnext : ∀ φ', P.IsRepresentative φ₀ δ o (k + 1) φ' → eulerCharacteristic ↥(P.sheet φ') ≤
      eulerCharacteristic P.rPlus + eulerCharacteristic ↥(P.sheet φ))
    (hε : P.IsAdmissibleWidth φ ε) {m : ℕ} {Q : Fin m → Piece N}
    (hQ : ∀ i, P.IsChildOfWidth φ ε (Q i)) (hd : Pairwise (Disjoint on fun i => (Q i).side))
    (hcover : ⋃ i, (Q i).side = {x | 0 ≤ P.cutHeight φ ε x})
    {g : Fin m → N → ℝ} (hg : ∀ i, (Q i).IsCompetitor (g i)) :
    ∑ i, eulerCharacteristic ↥((Q i).side ∩ g i ⁻¹' {0}) ≤
      eulerCharacteristic P.rPlus + eulerCharacteristic ↥(P.sheet φ) := by
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨φ', hφ', ⟨e⟩⟩ := exists_isRepresentative_succ hφ hδ ho hε hQ hd hcover hg
  rw [← IsCompetitor.eulerCharacteristic_iUnion (isOrientableManifold_of_manifoldOrientation O)
    hd hg, eulerCharacteristic_eq_of_homotopyEquiv e]
  exact hnext φ' hφ'

/-- A child of a step sheet of a taut piece is taut if the parts of all children of its width are
free of spheres. -/
theorem IsStepSheet.isTaut_of_sphereFree (O : ManifoldOrientation (𝓡 3) N) (hP : P.IsTaut)
    (h : P.IsStepSheet φ) (hc : P.IsChildOfWidth φ ε P')
    (hfree : ∀ Q, P.IsChildOfWidth φ ε Q → SphereFree Q.rPlus ∧ SphereFree Q.rMinus) :
    P'.IsTaut := by
  obtain ⟨hm, -, φ₀, δ, o, k, hs, ho, hφ, hnext⟩ := h
  exact hP.isTaut_child_of_sum_le O hφ.isSheet hm hc hfree fun _ _ _ hQ hd hcover hg =>
    sum_eulerCharacteristic_competitors_le O hs.1 ho hφ hnext hc.1 hQ hd hcover hg

end Canon.Sutured.Piece

end
