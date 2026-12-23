/-
The half-braidings of a local module in the two categories of retracts of free modules.
-/
import Canon.Lemmas.Links5.Proofs.LocalModules.Equivalence
import Canon.Lemmas.TensorCat.LocalBridge.HalfBraiding
import Canon.Other.Proofs.Lemmas.Category.CentralAlgebra.CentralImage

/-!
# Local modules in the centre of the category of modules

Let `A` be a separable commutative algebra of a braided monoidal category `C` and `M` a local
`A`-module.  Both `TensorCat.LocalMod.halfBraiding hA M` and `Canon.LocalModules.centre` make `M`
an object of the Drinfeld centre of the category of modules, the retracts of free modules, by the
inverse braiding of `C`.  The monoidal equivalence `Links5.extendProj A` of the two categories of
retracts carries the one half-braiding to the other.
-/

universe v u

open CategoryTheory CategoryTheory.Idempotents MonoidalCategory MonObj

namespace Links5

open Canon Canon.CentralAlgebra TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {A : C} [MonObj A] [IsCommMonObj A]

/-- **The two half-braidings of a local module agree.**  The equivalence between the two categories
of retracts of free modules carries the half-braiding of a local module to that of its retract. -/
theorem centre_β_comp_extendProj_μ (hA : IsSeparableAlgebra A) (M : LocalMod A) (U : ProjMod A) :
    ((LocalModules.centre ((localToRetract hA).obj M)).2.β ((extendProj A).obj U)).hom ≫
        Functor.LaxMonoidal.μ (extendProj A) U ((LocalMod.toProjMod hA).obj M) =
      Functor.LaxMonoidal.μ (extendProj A) ((LocalMod.toProjMod hA).obj M) U ≫
        (extendProj A).map ((LocalMod.halfBraiding hA M).β U).hom := by
  apply Karoubi.hom_ext
  let p := (extendFree A).map U.p
  let q := (extendFree A).map (LocalMod.idem hA M)
  let b := (FreeModule.free (centralOf A)).map (β_ U.X.obj M.X).inv
  have hp : p ≫ p = p := ((extendProj A).obj U).idem
  have hq : q ≫ q = q := ((extendProj A).obj ((LocalMod.toProjMod hA).obj M)).idem
  have hqp : (q ⊗ₘ p) ≫ (q ⊗ₘ p) = q ⊗ₘ p := by rw [tensorHom_comp_tensorHom, hp, hq]
  have h1 : ((extendProj A).map ((LocalMod.halfBraiding hA M).β U).hom).f = (q ⊗ₘ p) ≫ b :=
    (congrArg (extendFree A).map (LocalMod.halfBraiding_β_hom_f hA M _)).trans
      (((extendFree A).map_comp (LocalMod.idem hA M ⊗ₘ U.p)
        (FreeMod.inc (β_ U.X.obj M.X).inv)).trans
          (congrArg₂ (· ≫ ·) (extendFree_map_tensorHom A _ _) (extendFree_map_inc A _)))
  have h2 := Karoubi.comp_p
    ((LocalModules.centre ((localToRetract hA).obj M)).2.β ((extendProj A).obj U)).hom
  refine (congrArg (_ ≫ ·) (extendProj_μ_f A _ _)).trans
    (Eq.trans ?_ (congrArg₂ (· ≫ ·) (extendProj_μ_f A _ _) h1).symm)
  exact h2.trans ((congrArg (· ≫ b) hqp).symm.trans (Category.assoc _ _ _))

end Links5
