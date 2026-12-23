/-
The two categories of local modules over a separable commutative algebra.
-/
import Canon.Lemmas.Links5.Proofs.LocalModules.Retracts
import Canon.Lemmas.TensorCat.LocalBridge.Equivalence
import Canon.Other.Proofs.Lemmas.Category.CentralAlgebra.LocalModules

/-!
# Local modules as objects with an action and as retracts of free modules

Let `A` be a separable commutative algebra of a braided monoidal category `C`.  The objects of
`TensorCat.LocalMod A` are objects of `C` with a local action of `A`, those of
`Canon.LocalModules A` are idempotents of free modules that absorb the double braiding with `A`.
A local module `M` is the image of an idempotent of the free module `M ⊗ A`, and this makes the
first category a full subcategory of the second, with the same tensor product and the same
braiding.  When idempotents split in `C` the two are equivalent.

## Main definitions

* `Links5.localToRetract hA`: the functor from the first category to the second, braided, full
  and faithful, and an equivalence when idempotents split in `C`.
-/

universe v u

open CategoryTheory CategoryTheory.Idempotents MonoidalCategory MonObj Limits

namespace Links5

open Canon Canon.CentralAlgebra TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {A : C} [MonObj A] [IsCommMonObj A]

omit [IsCommMonObj A] in
/-- The idempotent of the free module on a local module absorbs the double braiding with the
algebra. -/
theorem absorbsMonodromy_toProjMod (hA : IsSeparableAlgebra A) (M : LocalMod A) :
    isLocalModule A ((extendProj A).obj ((LocalMod.toProjMod hA).obj M)) := by
  change ((β_ M.X A).hom ≫ (β_ A M.X).hom) ≫ (LocalMod.sec hA M) ▷ A ≫ FreeMod.act A M.X =
    LocalMod.sec hA M ▷ A ≫ FreeMod.act A M.X
  have h : M.act ≫ LocalMod.sec hA M = LocalMod.sec hA M ▷ A ≫ FreeMod.act A M.X :=
    LocalMod.act_sec hA M
  rw [← h, Category.assoc, reassoc_of% M.act_local]

/-- A local module over a separable algebra as a retract of a free module whose idempotent
absorbs the double braiding. -/
noncomputable def localToRetract (hA : IsSeparableAlgebra A) : LocalMod A ⥤ LocalModules A :=
  (isLocalModule A).lift (LocalMod.toProjMod hA ⋙ extendProj A) (absorbsMonodromy_toProjMod hA)

instance (hA : IsSeparableAlgebra A) : (localToRetract hA).Faithful :=
  inferInstanceAs ((isLocalModule A).lift _ _).Faithful

instance (hA : IsSeparableAlgebra A) : (localToRetract hA).Full :=
  inferInstanceAs ((isLocalModule A).lift _ _).Full

instance [IsIdempotentComplete C] (hA : IsSeparableAlgebra A) :
    (localToRetract hA).EssSurj where
  mem_essImage P := by
    let U : ProjMod A := (extendProj A).objPreimage P.obj
    let e : (extendProj A).obj U ≅ P.obj := (extendProj A).objObjPreimageIso P.obj
    have hU : isLocalModule A ((extendProj A).obj U) :=
      (isLocalModule A).prop_of_iso e.symm P.property
    have hloc : (β_ U.X.obj A).hom ≫ (β_ A U.X.obj).hom ≫ FreeMod.undMap U.p =
        FreeMod.undMap U.p := (Category.assoc _ _ _).symm.trans hU
    have hidem : FreeMod.undMap U.p ≫ FreeMod.undMap U.p = FreeMod.undMap U.p := by
      rw [← FreeMod.undMap_comp, U.idem]
    obtain ⟨M₀, ι, π, hιπ, hπι⟩ := IsIdempotentComplete.idempotents_split _ _ hidem
    have hmod : FreeMod.act A U.X.obj ≫ π ≫ ι = (π ≫ ι) ▷ A ≫ FreeMod.act A U.X.obj := by
      rw [hπι]
      exact FreeMod.act_comp_undMap _
    have hloc' : (β_ U.X.obj A).hom ≫ (β_ A U.X.obj).hom ≫ π ≫ ι = π ≫ ι := by
      rw [hπι]
      exact hloc
    exact ⟨LocalMod.ofFreeSplit _ ι π hιπ hmod hloc', ⟨(isLocalModule A).isoMk
      ((extendProj A).mapIso (LocalMod.toProjModIsoOfSplit hA U
        (LocalMod.ofFreeSplit _ ι π hιπ hmod hloc') ι π hιπ hπι rfl) ≪≫ e)⟩⟩

instance [IsIdempotentComplete C] (hA : IsSeparableAlgebra A) :
    (localToRetract hA).IsEquivalence where

end Links5
