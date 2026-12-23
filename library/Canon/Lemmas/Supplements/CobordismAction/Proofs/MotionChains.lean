import Canon.Lemmas.Supplements.CobordismAction.PictureMotion
import Canon.Lemmas.Supplements.CobordismAction.Proofs.NaturalHomotopies

/-!
# Chains of motions of bordisms with pictures

When a chain of motions of bordisms with pictures begins at the identity, its end is an equivalence
for every target.

## Main definitions

* `Supplements.PictureMotion.after`: a motion of the bordisms at the end of another one.

## Main results

* `Supplements.PictureMotion.isEquivFor_of_zero`: the end of a motion that begins at the identity.
* `Supplements.PictureMotion.isEquivFor_of_eq`: the end of a motion that begins at the end of
  another one.
-/

open CategoryTheory HigherCat CobordismLow.Local CobordismProgram.Retract

noncomputable section

namespace Supplements.PictureMotion

variable {J : HigherFusion.Cell} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- The motion `M` of the bordisms at the end of the motion `N`. -/
def after (M N : PictureMotion J) : PictureMotion J where
  move θ q := M.move θ (N.move (OrderHom.const _ 1) q)
  spatial f θ q := (M.spatial f θ _).trans (congrArg _ (N.spatial f (OrderHom.const _ 1) q))
  reindex g θ q := (M.reindex g θ _).trans (congrArg _ (N.reindex g (OrderHom.const _ 1) q))
  gamma f θ q := (M.gamma f θ _).trans (congrArg _ (N.gamma f (OrderHom.const _ 1) q))

/-- The map at a vertex of the interval is determined by its values. -/
theorem atVertex_eq {M : PictureMotion J} {i : Fin 2} {f : pictureGamma J ⟶ pictureGamma J}
    (h : ∀ N K L q, M.move (OrderHom.const _ i) q = ((f.app N).app K).app L q) :
    M.atVertex i = f := by
  refine NatTrans.ext (funext fun N => NatTrans.ext (funext fun K => NatTrans.ext (funext fun L =>
    ConcreteCategory.hom_ext _ _ fun q => h N K L q)))

/-- The end of a motion that begins at the identity is an equivalence for every target. -/
theorem isEquivFor_of_zero (hC : IsTarget C) (M : PictureMotion J)
    (h : ∀ {m k l} (q : PictureTuple J m k l), M.move (OrderHom.const _ 0) q = q) :
    IsEquivFor C (Functor.uncurry.map (M.atVertex 1)) := by
  have e : M.atVertex 0 = 𝟙 _ := atVertex_eq fun _ _ _ q => h q
  have e' : Functor.uncurry.map (M.atVertex 0) = 𝟙 _ := by
    rw [e, CategoryTheory.Functor.map_id]
  exact isEquivFor_of_homotopic_id hC (.symm _ _ (e' ▸ M.areNaturallyHomotopic))

/-- The end of a motion that begins where another one ends is an equivalence for a target when that
of the other one is. -/
theorem isEquivFor_of_eq (hC : IsTarget C) {M N : PictureMotion J}
    (h : ∀ {m k l} (q : PictureTuple J m k l),
      M.move (OrderHom.const _ 0) q = N.move (OrderHom.const _ 1) q)
    (hN : IsEquivFor C (Functor.uncurry.map (N.atVertex 1))) :
    IsEquivFor C (Functor.uncurry.map (M.atVertex 1)) := by
  have e : M.atVertex 0 = N.atVertex 1 := atVertex_eq fun _ _ _ q => h q
  rw [← e] at hN
  have := isEquivFor_comp_congr hC (𝟙 _) M.areNaturallyHomotopic
  rw [Category.id_comp, Category.id_comp] at this
  exact this.1 hN

end Supplements.PictureMotion
