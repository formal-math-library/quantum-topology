import Canon.Lemmas.SatakeTheory.ClosedCohomology.PairedClasses

/-!
# Cup product with the fundamental class

The identity of the structure module of the components of dimension `n` is their class of degree
`-n`. Its cup product with a class `x` of a closed subset is `x`, with no sign.

## Main results

* `SatakeTheory.closedCupPart_fundamental`
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
open ClassicalLanglands LanglandsStatement

noncomputable section

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [IsProper X.hom] {Z : Set X.left} {hZ : IsClosed Z}

omit [CharZero k] [Smooth X.hom] [IsProper X.hom] in
/-- **The cup product of a class with the fundamental class is the class**: no sign enters in the
odd degree `-n`. -/
theorem closedCupPart_fundamental {a : ℕ} (x : Paired.closedCohomology X hZ a) (n : ℕ)
    (h : IntExt (structureModuleOfDim X n) (structureModuleOfDim X n) ((n : ℤ) + -(n : ℤ)))
    (hh : h ⟨0, by omega⟩ = Ext.mk₀ (𝟙 _))
    (b : IntExt ((extendByZero (R := differentialOperatorSheaf X) hZ.isLocallyClosed).obj
      (structureModuleOfDim X n)) (structureModuleOfDim X n) ((n : ℤ) - (-(n : ℤ) + a))) :
    (Paired.closedCupPart x (-(n : ℤ)) n (structureModuleOfDim X n) h).1 b =
      (x n).1 fun m => b ⟨m.1, by have := m.2; omega⟩ := by
  have := (exact_extendByZero X hZ).1
  have := (exact_extendByZero X hZ).2
  refine congrArg (x n).1 (funext fun ⟨m, hm⟩ => ?_)
  simp only [intComp, intMap, LinearMap.mk₂_apply, LinearMap.pi_apply, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.proj_apply]
  rw [dif_pos ⟨by omega, by omega⟩]
  have key : ∀ (j t : ℕ) (hj : (j : ℤ) = (n : ℤ) + -(n : ℤ))
      (ht : (t : ℤ) = (n : ℤ) - (-(n : ℤ) + a)) (hjt : j + t = m),
      (((extendByZero (R := differentialOperatorSheaf X) hZ.isLocallyClosed).mapExtLinearMap k
        (structureModuleOfDim X n) (structureModuleOfDim X n) j) (h ⟨j, hj⟩)).comp
          (b ⟨t, ht⟩) hjt = b ⟨m, by omega⟩ := by
    intro j t hj ht hjt
    obtain rfl : j = 0 := by omega
    obtain rfl : t = m := by omega
    rw [hh, Functor.mapExtLinearMap_apply, Ext.mapExactFunctor_mk₀, CategoryTheory.Functor.map_id,
      Ext.mk₀_id_comp]
  exact key _ _ _ _ _

end SatakeTheory

end
