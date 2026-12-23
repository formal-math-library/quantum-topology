/-
The characters of a simple Lie algebra at the points of a level.
-/
import Canon.Bridge.Proofs.QuantumGroup.LevelAlcove
import Canon.Lemmas.QuantumGroup.HighestWeight.WeylFiniteType
import Canon.Lemmas.RootSystem.Walls.AlcoveWeights
import Canon.Lemmas.RootSystem.WeylCharacter
import Canon.Other.Proofs.Lemmas.QuantumGroup.CharacterEvaluation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LevelKirby.Root
import Canon.Verlinde.Basic

/-!
# The characters of a simple Lie algebra at the points of a level

The proofs evaluate the character of a module of the quantum group at a root of unity, one value for
every weight of the level.  The Verlinde ring consists of the values of the classical characters at
points of the maximal torus.

## Main results

* `Published3.Links.LevelCharacter.weylGroup_toOther`: the Weyl groups are the same.
* `Published3.Links.LevelCharacter.weylCharacter_toOther`: the characters are the same.
* `Published3.Links.LevelCharacter.levelCharacter_eq_simpleClass`: so are their values at a level.
-/

namespace Published3.Links.LevelCharacter

open QuantumGroup CartanDatum

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}

omit [Fintype I] [DecidableEq I] in
/-- The two Weyl groups of the weight lattice are equal. -/
theorem weylGroup_toOther (C : CartanDatum I) :
    C.toOther.weightLattice.weylGroup = C.weylGroup := by
  refine congrArg Subgroup.closure (Set.ext fun s => ?_)
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, fun x => rfl⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, LinearEquiv.ext fun x => (hi x).symm⟩

omit [DecidableEq I] in
/-- **The Weyl characters** of a dominant weight are equal. -/
theorem weylCharacter_toOther (hC : C.IsFiniteType) (n : I → ℕ) :
    C.toOther.weylCharacter (fun i => (n i : ℤ)) = C.weylCharacter fun i => (n i : ℤ) := by
  have halt : ∀ x, C.toOther.alternatingSum x = C.weylAlternant x := fun x => by
    rw [Canon.CartanDatum.alternatingSum, weylGroup_toOther]
    rfl
  have h := (C.isFiniteType_toOther hC).weylCharacter_spec (l := fun i => (n i : ℤ))
    fun i => Int.natCast_nonneg _
  refine (C.weylCharacter_eq_of_weylAlternant_mul_eq hC.weylAlternant_rho_ne_zero ?_).symm
  rw [mul_comm, ← halt, ← halt]
  exact h.2.2

/-- The monodromy character of the proofs at a point of a level is the character of the torus. -/
theorem monodromyCharacter_eq (hC : C.IsSimple) (k : ℕ) (μ σ : I → ℤ) :
    C.toOther.monodromyCharacter (C.toOther.rMatrixRoot (C.toOther.kirbyLevelRoot
        (C.lacingNumber * (k + C.dualCoxeterNumber)))) (σ + C.toOther.weylVector) (.ofAdd μ) =
      Verlinde.torusCharacter C k μ σ := by
  have h1 := C.weightExponent_mul_index_div hC.1 hC.2.2 (σ + C.toOther.weylVector) μ
  rw [← C.natCast_connectionIndex_toOther hC.1, ← Int.natCast_div] at h1
  have h2 : C.toOther.monodromyCharacter (C.toOther.rMatrixRoot (C.toOther.kirbyLevelRoot
      (C.lacingNumber * (k + C.dualCoxeterNumber)))) (σ + C.toOther.weylVector) (.ofAdd μ) =
      ((C.toOther.kirbyLevelRoot (C.lacingNumber * (k + C.dualCoxeterNumber)) ^
        (2 * C.scaledWeightForm (σ + C.toOther.weylVector) μ) : ℂˣ) : ℂ) := by
    rw [← h1, mul_left_comm, zpow_mul, zpow_natCast]
    rfl
  rw [h2, Verlinde.torusCharacter, hC.rootNorm_highestRoot, Units.val_zpow_eq_zpow_val,
    Canon.CartanDatum.kirbyLevelRoot, Units.val_mk0, ← Complex.exp_int_mul, scaledWeightForm_comm,
    ← C.natCast_connectionIndex_toOther hC.1, weylVector_toOther]
  congr 1
  push_cast
  field_simp

/-- **The characters at a level.**  The value that the proofs give to a character at a weight of the
level `k` is that of the official class in the Verlinde ring. -/
theorem levelCharacter_eq_simpleClass (hC : C.IsSimple) (k : ℕ) (w b : I → ℕ)
    (hb : (fun i => (b i : ℤ)) ∈ Verlinde.levelWeights C k) :
    C.toOther.levelCharacter (C.lacingNumber * (k + C.dualCoxeterNumber)) w b =
      Verlinde.simpleClass C k (fun i => (w i : ℤ)) ⟨fun i => (b i : ℤ), hb⟩ := by
  have hD := C.isFiniteType_toOther hC.1
  have := Canon.LusztigSpecialisation.finite_weylModule_of_isFiniteType
    (ζ := C.toOther.quantumParameter (C.toOther.kirbyLevelRoot
      (C.lacingNumber * (k + C.dualCoxeterNumber)))) hD w
  rw [Canon.CartanDatum.levelCharacter,
    Canon.LusztigSpecialisation.weightedCharacterSum_eq_characterEval,
    Canon.LusztigSpecialisation.formalCharacter_weylModule hD, weylCharacter_toOther hC.1,
    Canon.CartanDatum.characterEval_apply, Verlinde.simpleClass]
  exact Finsupp.sum_congr fun μ _ => congrArg _ (monodromyCharacter_eq hC k μ _)

end Published3.Links.LevelCharacter
