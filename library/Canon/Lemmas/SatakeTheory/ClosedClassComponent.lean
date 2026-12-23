import Canon.Lemmas.SatakeTheory.ClosedClassWhole

/-!
# A class on the component of positive dimension that survives restriction

On a non-empty variety of pure dimension `d` the identity of `O_d` is a class in the degree `-d`
whose restriction to the whole variety is non-zero at the components of dimension `d`. For the
projective line this is a class that the components of dimension zero do not see.

## Main results

* `SatakeTheory.exists_deRhamRestriction_apply_ne_zero`
* `SatakeTheory.exists_deRhamRestriction_projectiveLine_apply_ne_zero`
-/

universe u

open CategoryTheory Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement

noncomputable section

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom] [IsProper X.hom]

/-- The identity of the structure module of the top dimension restricts to a non-zero class at
that dimension. -/
theorem exists_deRhamRestriction_apply_ne_zero {d : ℕ} [SmoothOfRelativeDimension d X.hom]
    [Nonempty X.left] :
    ∃ h : (pointPushforward X (-(d : ℤ))).obj (structureModuleOfDim X d),
      ((deRhamRestriction X (isClosed_univ (X := X.left)) (-(d : ℤ))).app _).hom h d ≠ 0 := by
  classical
  let F : ℕ → Type u := fun n =>
    IntExt (structureModuleOfDim X n) (structureModuleOfDim X d) ((n : ℤ) + -(d : ℤ))
  let one : F d := fun m => (show 0 = m.1 by have := m.2; omega) ▸ Ext.mk₀ (𝟙 _)
  let h : (pointPushforward X (-(d : ℤ))).obj (structureModuleOfDim X d) :=
    (Pi.single d one : ∀ n, F n)
  have hd : ∀ n, n ≠ d → h n = 0 := fun n hn => Pi.single_eq_of_ne (M := F) hn one
  refine ⟨h, fun h0 => ?_⟩
  have hz : ((deRhamRestriction X (isClosed_univ (X := X.left)) (-(d : ℤ))).app _).hom h = 0 :=
    funext fun n => by
      by_cases hn : n = d
      · subst hn
        exact h0
      · exact (congrArg ((SupportDual.equivariantOfExt (k := k)
          (R := differentialOperatorSheaf X) (structureModuleOfDim X n)
          (isClosed_univ (X := X.left)) n (-(d : ℤ))).app (structureModuleOfDim X d)).hom
            (hd n hn)).trans (map_zero _)
  have e := congrFun ((bijective_deRhamRestriction_univ X
    (isHolonomicDModule_structureModuleOfDim (X := X) d) isClosed_univ rfl _).1
      (hz.trans (map_zero _).symm)) d
  have e₁ := congrFun ((Pi.single_eq_same (M := F) d one).symm.trans e) ⟨0, by simp⟩
  exact id_structureModuleOfDim_ne_zero X
    ((Ext.mk₀_bijective _ _).1 (e₁.trans (Ext.mk₀_zero _ _).symm))

variable (k) in
/-- **On the projective line some class is non-zero off the components of dimension zero.** -/
theorem exists_deRhamRestriction_projectiveLine_apply_ne_zero :
    haveI : Smooth (projectiveLine k).hom := SmoothOfRelativeDimension.smooth 1 _
    ∃ h : (pointPushforward (projectiveLine k) (-1)).obj
        (structureModuleOfDim (projectiveLine k) 1),
      ((deRhamRestriction (projectiveLine k) (isClosed_univ (X := (projectiveLine k).left))
        (-1)).app _).hom h 1 ≠ 0 := by
  have : Smooth (projectiveLine k).hom := SmoothOfRelativeDimension.smooth 1 _
  have : Nonempty (projectiveLine k).left :=
    ⟨projectiveLine.chart k 0 (Classical.arbitrary _)⟩
  exact exists_deRhamRestriction_apply_ne_zero (projectiveLine k) (d := 1)

end SatakeTheory

end
