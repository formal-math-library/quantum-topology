import Canon.Lemmas.QuantumAffine.CategoryO.Weights
import Canon.QuantumGroup.QuantumAffineBorelClasses
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Restrictions of type one modules lie in category O

A type one module restricted to the Borel algebra is the sum of its weight spaces, finitely many of
which are nonzero.

## Main statements

* `QuantumGroup.QuantumAffine.CategoryO.isCategoryO_restrict`.
-/

open Module
open scoped ModuleCat

namespace QuantumGroup.QuantumAffine.CategoryO

open _root_.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- A vector of a type one module in its restriction to the Borel algebra. -/
noncomputable def restrictEquiv (V : TypeOneModule C q) : V ≃ₗ[ℂ] Borel.restrict C q V where
  toFun v := v
  invFun v := v
  map_add' _ _ := rfl
  map_smul' c v := by
    show c • v = V.loopEnd (algebraMap ℂ (borel C q) c : QuantumLoop C q) v
    rw [Subalgebra.coe_algebraMap, AlgHom.commutes, Module.algebraMap_end_apply]
  left_inv _ := rfl
  right_inv _ := rfl

/-- The action of the Borel algebra on the restriction. -/
theorem smul_restrictEquiv (V : TypeOneModule C q) (b : borel C q) (v : V) :
    b • restrictEquiv V v = restrictEquiv V (V.loopEnd (b : QuantumLoop C q) v) :=
  rfl

/-- The generators of the torus on the restriction. -/
theorem k_smul_restrictEquiv (V : TypeOneModule C q) (s : ℤˣ) (i : I) (v : V) :
    Borel.k C q s i • restrictEquiv V v = restrictEquiv V (k C q s i • v) := by
  rw [smul_restrictEquiv]
  exact congrArg _ (LinearMap.congr_fun (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _) v)

/-- The weight spaces of a type one module map into those of the restriction. -/
theorem map_weightSpace_le (V : TypeOneModule C q) (y : I → ℤ) :
    (weightSpace C q V y).map (restrictEquiv V).toLinearMap ≤
      Borel.weightSpace C q (Borel.restrict C q V) (Borel.weightCharacter C q y) := by
  rintro _ ⟨v, hv, rfl⟩
  refine mem_weightSpace.2 fun i => ?_
  rw [LinearEquiv.coe_coe, k_smul_restrictEquiv, hv i, map_smul]
  rfl

/-- **A restriction of a type one module lies in category O.** -/
theorem isCategoryO_restrict (V : TypeOneModule C q) :
    Borel.IsCategoryO C q (Borel.restrict C q V) := by
  classical
  have hfin : Module.Finite ℂ (Borel.restrict C q V) := Module.Finite.equiv (restrictEquiv V)
  have hweights : {ω | Borel.weightSpace C q (Borel.restrict C q V) ω ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep iSupIndep_weightSpace
  refine ⟨eq_top_iff.2 ?_, fun ω => inferInstance, hweights.toFinset, fun ω hω =>
    ⟨ω, hweights.mem_toFinset.2 hω, 0, by simp⟩⟩
  rintro x -
  obtain ⟨v, rfl⟩ := (restrictEquiv V).surjective x
  have h : (⨆ y : I → ℤ, weightSpace C q V y).map (restrictEquiv V).toLinearMap ≤
      ⨆ ω, Borel.weightSpace C q (Borel.restrict C q V) ω := by
    rw [Submodule.map_iSup]
    exact iSup_le fun y => (map_weightSpace_le V y).trans (le_iSup _ _)
  exact h ⟨v, V.typeOne.2.symm ▸ Submodule.mem_top, rfl⟩

end QuantumGroup.QuantumAffine.CategoryO
