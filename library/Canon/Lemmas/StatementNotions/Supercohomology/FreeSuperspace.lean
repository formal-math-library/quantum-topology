import Canon.Lemmas.StatementNotions.Supercohomology.FreeSpace

/-!
# The free superspace over a simplicial set
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory HigherFusion HigherCat

namespace StatementNotions

/-- The free superspace over a simplicial set `K`: the product of `Bℤ/2` with `K`, on which fermion
parity acts by translations of the first factor. -/
noncomputable def freeSuperspace (K : SSet.{0}) : Superspace.{0} where
  X := BZTwo.{0}.X ⊗ K
  mod := { smul := (α_ _ _ _).inv ≫ MonObj.mul ▷ K }

/-- Each simplex of the free superspace has exactly one translate in `K`. -/
noncomputable def freeSpace (K : SSet.{0}) : FreeSpace (freeSuperspace K) K where
  incl := CartesianMonoidalCategory.lift (toUnit K ≫ MonObj.one) (𝟙 K)
  proj := snd _ _
  back := fst _ _
  proj_incl _ := rfl
  proj_smul _ _ := rfl
  back_smul _ _ := rfl
  smul_back x := Prod.ext (mulApp_self x.1) rfl

end StatementNotions
