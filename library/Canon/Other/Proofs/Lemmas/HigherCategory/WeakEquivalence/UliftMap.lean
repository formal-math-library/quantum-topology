import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.RightFibrationContractible
import Canon.Other.Proofs.Lemmas.HigherCategory.Diagram.Ulift

/-!
# Weak equivalences in a larger universe

A right anodyne map into a right fibration over the point is a fibrant replacement which the
larger universe keeps, so that it keeps all weak equivalences.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace Canon

/-- A weak equivalence of small simplicial sets stays one in a larger universe. -/
theorem IsWeakEquivalence.uliftFunctor_map {A B : SSet.{0}} {f : A ⟶ B}
    (hf : IsWeakEquivalence f) :
    IsWeakEquivalence (SSet.uliftFunctor.{u, 0}.map f) := by
  let U := SSet.uliftFunctor.{u, 0}
  have key : ∀ {X X' : SSet.{0}} {j : X ⟶ X'}, SSet.rightAnodyne j →
      IsWeakEquivalence j ∧ IsWeakEquivalence (U.map j) := fun hj ↦
    ⟨.of_anodyne (SSet.anodyneExtensions_of_rightAnodyne hj),
      .of_anodyne (SSet.anodyneExtensions_of_rightAnodyne (SSet.rightAnodyne_uliftFunctor_map hj))⟩
  obtain ⟨A', a, qA, -, ha, hA', -⟩ := SSet.exists_rightAnodyne_comp_isRightFibration (SSet.toPt_o A)
  obtain ⟨B', b, qB, -, hb, hB', -⟩ := SSet.exists_rightAnodyne_comp_isRightFibration (SSet.toPt_o B)
  rw [SSet.stdSimplex.isTerminalObj₀.hom_ext qA (SSet.toPt_o A')] at hA'
  rw [SSet.stdSimplex.isTerminalObj₀.hom_ext qB (SSet.toPt_o B')] at hB'
  have : SSet.KanComplex A' := SSet.kanComplex_of_isRightFibration hA'
  have : SSet.KanComplex B' := SSet.kanComplex_of_isRightFibration hB'
  obtain ⟨f', hf'⟩ := SSet.exists_extension ha hB' (f ≫ b)
  have h' : IsWeakEquivalence f' :=
    (key ha).1.comp_iff_right.1 (hf' ▸ hf.comp (key hb).1)
  refine (IsWeakEquivalence.comp_iff_left (key hb).2).1 ?_
  rw [← U.map_comp, ← hf', U.map_comp]
  exact (key ha).2.comp h'.ulift

end Canon
