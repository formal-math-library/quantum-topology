import Canon.Models.SlTwoBraidGroupRep.Consequences

noncomputable section

namespace StatementsBRows

open QuantumSlTwo

theorem append_pair {m : ℕ} (u v : List (Fin (m - 1) × Bool)) (a b : Fin (m - 1) × Bool) :
    u ++ [a, b] ++ v = u ++ a :: b :: v := by
  simp

theorem matrixCoord_braidWordRep_append_cons_cons_not {m : ℕ} (c : Fin m → ℕ)
    (u v : List (Fin (m - 1) × Bool)) (i : Fin (m - 1)) (ε : Bool) :
    matrixCoord (RatFunc ℚ) (braidWordRep c (u ++ (i, ε) :: (i, !ε) :: v)) =
      matrixCoord (RatFunc ℚ) (braidWordRep c (u ++ v)) := by
  have h := BraidWordCoord.congr m [(i, ε), (i, !ε)] []
    (fun c' => GeneratorCancel.generatorCancel m c' i ε) c u v
  rw [append_pair, List.append_nil] at h
  exact h

theorem matrixCoord_braidWordRep_append_far_comm {m : ℕ} (c : Fin m → ℕ)
    (u v : List (Fin (m - 1) × Bool)) (i j : Fin (m - 1)) (hij : (i : ℕ) + 2 ≤ j) :
    matrixCoord (RatFunc ℚ) (braidWordRep c (u ++ (i, true) :: (j, true) :: v)) =
      matrixCoord (RatFunc ℚ) (braidWordRep c (u ++ (j, true) :: (i, true) :: v)) := by
  have h := BraidWordCoord.congr m [(i, true), (j, true)] [(j, true), (i, true)]
    (fun c' => GeneratorFarComm.farComm m c' i j hij) c u v
  rw [append_pair, append_pair] at h
  exact h

end StatementsBRows


noncomputable section

namespace StatementsBRows

open QuantumSlTwo

theorem append_triple {m : ℕ} (u v : List (Fin (m - 1) × Bool)) (a b d : Fin (m - 1) × Bool) :
    u ++ [a, b, d] ++ v = u ++ a :: b :: d :: v := by
  simp

theorem matrixCoord_braidWordRep_yangBaxter (c : Fin 3 → ℕ) :
    matrixCoord (RatFunc ℚ) (braidWordRep c [((0 : Fin 2), true), (1, true), (0, true)]) =
      matrixCoord (RatFunc ℚ) (braidWordRep c [((1 : Fin 2), true), (0, true), (1, true)]) :=
  SlTwoYangBaxter.yangBaxter c

theorem matrixCoord_braidWordRep_append_braid_rel {m : ℕ} (c : Fin m → ℕ)
    (u v : List (Fin (m - 1) × Bool)) (i j : Fin (m - 1)) (hij : (j : ℕ) = i + 1) :
    matrixCoord (RatFunc ℚ) (braidWordRep c (u ++ (i, true) :: (j, true) :: (i, true) :: v)) =
      matrixCoord (RatFunc ℚ)
        (braidWordRep c (u ++ (j, true) :: (i, true) :: (j, true) :: v)) := by
  have h := BraidWordCoord.congr m [(i, true), (j, true), (i, true)]
    [(j, true), (i, true), (j, true)]
    (fun c' => BraidRelation.generatorBraidRel m c' i j hij) c u v
  rw [append_triple, append_triple] at h
  exact h

end StatementsBRows


noncomputable section

namespace BraidGroupRepClosed

open QuantumSlTwo SlTwoBraidRep

def coloredBraidRep (m : ℕ) : ColoredBraidRep m :=
  ColoredBraidLift.coloredBraidRep BraidRelation.generatorBraidRel m

theorem coloredBraidRep_toHom (m : ℕ) : (coloredBraidRep m).toHom = QuantumSlTwo.braidGroupRep m :=
  rfl

theorem braidGroupRep : BraidGroupRepStatement :=
  ColoredBraidLift.braidGroupRep_of_generatorBraidRel BraidRelation.generatorBraidRel

theorem braidGroupRep_iff : BraidGroupRepStatement ↔ ∀ m : ℕ, Nonempty (ColoredBraidRep m) :=
  Iff.rfl

theorem braidGroupRepUnique : BraidGroupRepUniqueStatement := BraidGroupRepUnique.unique

theorem braidGroupRepUnique_iff : BraidGroupRepUniqueStatement ↔
    ∀ (m : ℕ) (R R' : ColoredBraidRep m), R.toHom = R'.toHom :=
  Iff.rfl

theorem toHom_eq (m : ℕ) (R : ColoredBraidRep m) : R.toHom = (coloredBraidRep m).toHom :=
  BraidGroupRepUnique.unique m R (coloredBraidRep m)

theorem wellDefined : WellDefinedStatement :=
  ColoredBraidMend.wellDefinedOfGeneratorBraidRel BraidRelation.generatorBraidRel

theorem braidColoringRep : BraidColoringRepStatement :=
  ColoredBraidMend.braidColoringRepOfGeneratorBraidRel BraidRelation.generatorBraidRel

def braidColoringRepOf (m : ℕ) : BraidColoringRep m :=
  BraidGroupRepConsequences.toBraidColoringRep (coloredBraidRep m)

theorem wordBraidSurjective : WordBraidSurjectiveStatement :=
  BraidWordColoring.wordBraid_surjective

theorem braidingLeftInverse' : BraidingLeftInverseStatement' :=
  braidingLeftInverseStatement'_iff.mpr braiding_false_comp_braiding_true

theorem braidingLeftInverse : BraidingLeftInverseStatement := braiding_false_comp_braiding_true

theorem braidingRightInverse' : BraidingRightInverseStatement' :=
  braidingRightInverseStatement'_iff.mpr braiding_true_comp_braiding_false

theorem braidingRightInverse : BraidingRightInverseStatement := braiding_true_comp_braiding_false

theorem coloring' : ColoringStatement' := BraidWordColoring.coloring'

theorem coloring : ColoringStatement := BraidWordColoring.coloring

theorem generatorCancel : GeneratorCancelStatement := GeneratorCancel.generatorCancel

theorem generatorFarComm : GeneratorFarCommStatement := GeneratorFarComm.farComm

theorem yangBaxter : YangBaxterStatement := SlTwoYangBaxter.yangBaxter

theorem generatorBraidRel : GeneratorBraidRelStatement := BraidRelation.generatorBraidRel

theorem congr : CongrStatement := BraidWordCoord.congr

theorem coloringOfCoord : ColoringOfCoordStatement := BraidWordCoord.coloringOfCoord

end BraidGroupRepClosed
