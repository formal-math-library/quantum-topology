import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.Matching
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.PureExtension

/-!
# Tangles outside carried along a replacement

A tangle outside the replacement in the first diagram is matched to a tangle of the same code in
the second, and every map linear over the outside carries its operators along.

## Main definitions

* `DiagramMatching.Carries`: the crossings, arcs, marks and boundary points are matched.

## Main results

* `DiagramMatching.Carries.intertwines`.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky.DiagramMatching

open MvPolynomial

variable {D D' : LinkDiagram} {L : DiagramMatching D D'} {b : ℕ} {T : VirtualTangleDiagram b}
  {ν : Marking T} {ι : TangleEmbedding L.marking ν} {ι' : TangleEmbedding L.marking' ν}

/-- The crossings, arcs, marks and boundary points of one tangle are matched to those of the
other. -/
def Carries (L : DiagramMatching D D') (ι : TangleEmbedding L.marking ν)
    (ι' : TangleEmbedding L.marking' ν) : Prop :=
  (∀ x, ι'.crossing x ∈ L.crossings (ι.crossing x)) ∧
    (∀ j, ι'.arc j ∈ L.arcs (ι.arc j)) ∧ ∀ m, ι'.mark m ∈ L.marks (ι.mark m)

lemma Carries.rowsMatch (h : L.Carries ι ι') (r : Fin ν.numRows) :
    L.RowsMatch (ι.row r) (ι'.row r) := by
  induction r using Fin.addCases with
  | left u =>
    obtain ⟨⟨x, t⟩, rfl⟩ := finProdFinEquiv.surjective u
    exact .inl ⟨_, _, t, h.1 x, ι.row_crossing x t, ι'.row_crossing x t⟩
  | right j => exact .inr ⟨_, _, h.2.1 j, ι.row_arc j, ι'.row_arc j⟩

/-- A map linear over the outside carries the operators of a carried tangle along. -/
theorem Carries.intertwines (h : L.Carries ι ι') {p k : ZMod 2}
    {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain} (hf : L.IsOutsideLinear p k f) :
    ι.Intertwines ι' p k f := by
  refine ⟨fun P => ?_, fun r v => LinearMap.congr_fun (hf.2.1 _ _ (h.rowsMatch r)).1 v,
    fun x v => LinearMap.congr_fun (hf.2.2 _ _ (h.1 x)).1 v⟩
  induction P using MvPolynomial.induction_on with
  | C Q =>
    induction Q using MvPolynomial.induction_on with
    | C q =>
      intro v
      simp only [TangleEmbedding.eval, Marking.evalMarks, coe_eval₂Hom, eval₂_C, algebraMap_smul,
        map_smul]
    | add P Q hP hQ =>
      intro v
      simp only [map_add, add_smul, hP, hQ]
    | mul_X P j hP =>
      intro v
      rw [C_mul, map_mul, map_mul, mul_smul, mul_smul, hP]
      exact congrArg _ (by
        rw [TangleEmbedding.eval_C_X, TangleEmbedding.eval_C_X]
        exact hf.1 _ _ (h.2.2 (.inr j)) v)
  | add P Q hP hQ =>
    intro v
    simp only [map_add, add_smul, hP, hQ]
  | mul_X P m hP =>
    intro v
    rw [map_mul, map_mul, mul_smul, mul_smul, hP]
    exact congrArg _ (by
      rw [TangleEmbedding.eval_X, TangleEmbedding.eval_X]
      exact hf.1 _ _ (h.2.2 (.inl m)) v)

end Canon.LinkHomology.KhovanovRozansky.DiagramMatching

end
