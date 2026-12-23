import Canon.Bridge.Proofs.CGP.Colours
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Doublet
import Canon.QuantumGroup.StandardSimple

/-!
# Small modules of the unrolled quantum group: two versions that agree

Proofs in the library work with the characters `Canon.UnrolledQuantumGroup.lineCharacter r k` and
with the two-dimensional module `Canon.UnrolledWeightModule.doublet r` of the unrolled quantum group
of `sl(2)`. They are the official one-dimensional modules
`QuantumGroup.UnrolledSl2.oneDimModule r k` and the official standard simple module `S_1`. The
proofs take modules over the quotient of the algebra by `E ^ r` and `F ^ r`; the passage between the
two kinds of weight modules is the bijection `CGP.Bridge.moduleEquiv r`, which keeps the vector
space and the action.

## Main results

In the namespace `Published3.Links.UnrolledModules`:

* `oneDimModule_action_eq_iff`: the characters and the one-dimensional modules agree.
* `moduleEquiv_standardSimple_one`: the two-dimensional modules agree.
-/

noncomputable section

open QuantumGroup UnrolledSl2 CGP.Bridge CategoryTheory

namespace Published3.Links.UnrolledModules

variable (r : ℕ) [r.AtLeastTwo]

/-- An element of the unrolled quantum group acts on the official one-dimensional module of weight
`k r` as the scalar that the character `lineCharacter r k` gives it. -/
theorem oneDimModule_action (k : ℤ) (u : UnrolledSl2 ℂ (rootQ r)) (x : (oneDimModule r k).obj.V) :
    (oneDimModule r k).obj.ρ u x =
      Canon.UnrolledQuantumGroup.lineCharacter r k (restrictedMap r u) • x := by
  have h : (oneDimModule r k).obj.ρ = (Algebra.ofId ℂ (Module.End ℂ (Fin 1 → ℂ))).comp
      ((Canon.UnrolledQuantumGroup.lineCharacter r k).comp (restrictedMap r)) := by
    apply UnrolledSl2.hom_ext
    · rw [highestWeightRep_E]
      ext i j
      simp [Canon.UnrolledQuantumGroup.lineCharacter, hwE]
    · rw [highestWeightRep_F]
      ext i j
      simp [Canon.UnrolledQuantumGroup.lineCharacter, hwF]
    · rw [highestWeightRep_K]
      ext i j
      obtain rfl := Subsingleton.elim i j
      simp [Canon.UnrolledQuantumGroup.lineCharacter, hwK]
      rfl
    · rw [highestWeightRep_Kinv]
      ext i j
      obtain rfl := Subsingleton.elim i j
      simp [Canon.UnrolledQuantumGroup.lineCharacter, hwKinv]
      rfl
    · rw [highestWeightRep_H]
      ext i j
      obtain rfl := Subsingleton.elim i j
      simp [Canon.UnrolledQuantumGroup.lineCharacter, hwH]
  exact LinearMap.congr_fun (DFunLike.congr_fun h u) x

/-- **One-dimensional modules.** For every integer `k` the character `lineCharacter r k` is the only
character by whose values the unrolled quantum group acts on the official one-dimensional module of
weight `k r`. -/
theorem oneDimModule_action_eq_iff (k : ℤ)
    (χ : Canon.UnrolledQuantumGroup.Carrier r →ₐ[ℂ] ℂ) :
    (∀ (u : UnrolledSl2 ℂ (rootQ r)) (x : (oneDimModule r k).obj.V),
        (oneDimModule r k).obj.ρ u x = χ (restrictedMap r u) • x) ↔
      χ = Canon.UnrolledQuantumGroup.lineCharacter r k := by
  refine ⟨fun h => AlgHom.ext fun a => ?_, fun h => h ▸ oneDimModule_action r k⟩
  obtain ⟨u, rfl⟩ := restrictedMap_surjective a
  have h1 := congrFun ((h u fun _ => 1).symm.trans (oneDimModule_action r k u fun _ => 1)) 0
  simpa using h1

/-- **The two-dimensional module.** The bijection of weight modules sends the official standard
simple module `S_1`, of highest weight `1` and dimension `2`, to the module `doublet r` of the
proofs. -/
theorem moduleEquiv_standardSimple_one :
    moduleEquiv r (standardSimple r ⟨1, Nat.AtLeastTwo.prop⟩) =
      Canon.UnrolledWeightModule.doublet r := by
  refine ObjectProperty.FullSubcategory.ext ?_
  refine congrArg (fun σ => Canon.FinDimModule.mk (FGModuleCat.of ℂ (Fin 2 → ℂ)) σ) ?_
  have h1 : CGP.qBrace r 1 ≠ 0 := Canon.qBracket_one_ne_zero
  have h2 : (1 : ℂ) - 2 = -1 := by norm_num
  have h3 : (2 : ℂ) - 1 = 1 := by norm_num
  ext1 <;> simp only [restrictedAction, Canon.UnrolledQuantumGroup.lift_E,
    Canon.UnrolledQuantumGroup.lift_F, Canon.UnrolledQuantumGroup.lift_H,
    Canon.UnrolledQuantumGroup.lift_K, Canon.UnrolledQuantumGroup.lift_Kinv]
  · refine (highestWeightRep_E _).trans
      (Eq.trans ?_ (Canon.UnrolledQuantumGroup.lift_E _ _ _ _ _ _).symm)
    refine LinearMap.ext fun v => funext fun i => ?_
    fin_cases i <;> simp [hwE, hwCoeff, Matrix.mulVec, dotProduct,
      Canon.UnrolledQuantumGroup.doubletE, sq, h1]
  · refine (highestWeightRep_F _).trans
      (Eq.trans ?_ (Canon.UnrolledQuantumGroup.lift_F _ _ _ _ _ _).symm)
    refine LinearMap.ext fun v => funext fun i => ?_
    fin_cases i <;> simp [hwF, Matrix.mulVec, dotProduct,
      Canon.UnrolledQuantumGroup.doubletF]
  · refine (highestWeightRep_H _).trans
      (Eq.trans ?_ (Canon.UnrolledQuantumGroup.lift_H _ _ _ _ _ _).symm)
    refine LinearMap.ext fun v => funext fun i => ?_
    fin_cases i <;> simp [hwH, Matrix.mulVec, dotProduct,
      Canon.UnrolledQuantumGroup.doubletWeight, h2]
  · refine (highestWeightRep_K _).trans
      (Eq.trans ?_ (Canon.UnrolledQuantumGroup.lift_K _ _ _ _ _ _).symm)
    refine LinearMap.ext fun v => funext fun i => ?_
    fin_cases i <;> simp [hwK, Matrix.mulVec, dotProduct,
      Canon.UnrolledQuantumGroup.doubletWeight, h2] <;> exact Or.inl rfl
  · refine (highestWeightRep_Kinv _).trans
      (Eq.trans ?_ (Canon.UnrolledQuantumGroup.lift_Kinv _ _ _ _ _ _).symm)
    refine LinearMap.ext fun v => funext fun i => ?_
    fin_cases i <;> simp [hwKinv, Matrix.mulVec, dotProduct,
      Canon.UnrolledQuantumGroup.doubletWeight, h3] <;> exact Or.inl rfl

end Published3.Links.UnrolledModules
