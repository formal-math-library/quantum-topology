/-
The product of endofunctor categories is right exact in each variable.
-/
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.EndProduct
import Canon.Lemmas.TensorCat.KongZheng.General.Cokernel
import Mathlib.CategoryTheory.Functor.ReflectsIso.Limits

/-!
# Exactness of the product of endofunctors

Let `P` be a composite of `M` and `N`. A functor with values in the endofunctors of `P` is right
exact as soon as it is so at the objects `m ⊠ n`. There the endofunctor induced by `F` and `G` is
`F m ⊠ G n`, which is right exact in `F` and in `G`.

* `TensorCat.FinBimodCat.Composite.isRightExactBilinear_endProdFunctor_of_isLocallyFinite`: the
  bifunctor of induced endofunctors is right exact and linear in each variable.
-/

noncomputable section

namespace TensorCat.FinBimodCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

variable {k : Type w} [Field k] {A B C : FinTensorCat.{w, v, u} k} {M : FinBimodCat k A B}
  {N : FinBimodCat k B C} {P : FinBimodCat k A C}

namespace endCat

/-- The value of a bimodule endofunctor at an object. -/
def eval (m : M.carrier) : M.endCat ⥤ M.carrier :=
  toHom M ⋙ BimoduleCokernel.eval M M m

instance (m : M.carrier) : (eval m).Additive where

/-- The value of a bimodule endofunctor at an object is right exact in the endofunctor. -/
instance [IsLocallyFinite k M.endCat] (m : M.carrier) : PreservesFiniteColimits (eval m) := by
  let _ := IsLocallyFinite.toAbelian k M.endCat
  let _ := IsLocallyFinite.toAbelian k M.carrier
  have {x y : M.endCat} (f : x ⟶ y) : PreservesColimit (parallelPair f 0) (eval m) := by
    have : (toHom M).IsEquivalence := (MonoidalOpposite.unmopEquiv _).isEquivalence_functor
    let e : parallelPair ((toHom M).map f) 0 ≅ parallelPair f 0 ⋙ toHom M :=
      (diagramIsoParallelPair (parallelPair f 0 ⋙ toHom M)).symm
    have := preservesColimit_of_iso_diagram (BimoduleCokernel.eval M M m) e
    exact comp_preservesColimit _ _
  exact Functor.preservesFiniteColimits_of_preservesCokernels _

end endCat

namespace Composite

variable (c : Composite M N P)

/-- The values at the objects `m ⊠ n` detect isomorphisms of endofunctors. -/
theorem jointlyReflectIsomorphisms_eval : JointlyReflectIsomorphisms
    fun i : M.carrier × N.carrier => endCat.eval ((c.functor.functor.obj i.1).obj i.2) where
  isIso γ h :=
    have : IsIso γ.unmop := c.endHom_isIso γ.unmop fun m n => h (m, n)
    inferInstanceAs (IsIso ((mopFunctor P.oppositeEndCat.carrier).map γ.unmop))

variable [IsLocallyFinite k P.endCat]

/-- A functor with values in the endofunctors of `P` is right exact if it is so at the objects
`m ⊠ n`. -/
theorem preservesFiniteColimits_of_eval {X : Type*} [Category* X] (Φ : X ⥤ P.endCat)
    (h : ∀ (m : M.carrier) (n : N.carrier), PreservesFiniteColimits
      (Φ ⋙ endCat.eval ((c.functor.functor.obj m).obj n))) : PreservesFiniteColimits Φ := by
  let _ := IsLocallyFinite.toAbelian k P.endCat
  exact ⟨fun J _ _ => ⟨fun {K} => ⟨fun {s} hs =>
    ⟨c.jointlyReflectIsomorphisms_eval.jointlyReflectsColimit fun i =>
      isColimitOfPreserves (Φ ⋙ endCat.eval _) hs⟩⟩⟩⟩

/-- At an object `m ⊠ n` the endofunctor induced by `F` and `G` is `F m ⊠ G n`. -/
def endProdEvalIso (F : M ⟶ M) (m : M.carrier) (n : N.carrier) :
    c.endProdHom.obj F ⋙ BimoduleCokernel.eval P P ((c.functor.functor.obj m).obj n) ≅
      BimoduleCokernel.eval N N n ⋙ c.functor.functor.obj (F.toFunctor.obj m) :=
  NatIso.ofComponents (fun G => c.endProdIso F G m n) fun {G G'} β => by
    change (c.endProdMap (𝟙 F) β).1.app _ ≫ _ = _ ≫ (c.functor.functor.obj _).map (β.1.app n)
    rw [endProdMap_app, show (𝟙 F : F ⟶ F).1.app m = 𝟙 _ from rfl]
    simp

/-- At an object `m ⊠ n` the endofunctor induced by `F` and `G` is `F m ⊠ G n`. -/
def endProdFlipEvalIso (G : N ⟶ N) (m : M.carrier) (n : N.carrier) :
    c.endProdHom.flip.obj G ⋙ BimoduleCokernel.eval P P ((c.functor.functor.obj m).obj n) ≅
      BimoduleCokernel.eval M M m ⋙ c.functor.functor.flip.obj (G.toFunctor.obj n) :=
  NatIso.ofComponents (fun F => c.endProdIso F G m n) fun {F F'} α => by
    change (c.endProdMap α (𝟙 G)).1.app _ ≫ _ =
      _ ≫ (c.functor.functor.map (α.1.app m)).app (G.toFunctor.obj n)
    rw [endProdMap_app, show (𝟙 G : G ⟶ G).1.app n = 𝟙 _ from rfl]
    simp

/-- **Exactness.** The endofunctor of a composite induced by a pair of endofunctors is right exact
and linear in each of them. -/
theorem isRightExactBilinear_endProdFunctor_of_isLocallyFinite
    [IsLocallyFinite k M.endCat] [IsLocallyFinite k N.endCat] :
    IsRightExactBilinear k c.endProdFunctor := by
  refine ⟨fun F => ⟨⟨fun {_ _ f g} => ?_⟩, ⟨fun f r => ?_⟩, ?_⟩,
    fun G => ⟨⟨fun {_ _ f g} => ?_⟩, ⟨fun f r => ?_⟩, ?_⟩⟩
  · exact congrArg (mopFunctor (EndMonoidal P)).map (c.endProdMap_add_right _ f.unmop g.unmop)
  · exact congrArg (mopFunctor (EndMonoidal P)).map (c.endProdMap_smul_right r _ f.unmop)
  · refine c.preservesFiniteColimits_of_eval _ fun m n => ?_
    let T := c.functor.functor.obj (F.unmop.toFunctor.obj m)
    have : PreservesFiniteColimits T := (c.functor.isRightExactBilinear.1 _).2.2
    have : PreservesFiniteColimits (endCat.toHom N ⋙ BimoduleCokernel.eval N N n ⋙ T) :=
      comp_preservesFiniteColimits (endCat.eval n) T
    exact preservesFiniteColimits_of_natIso
      (Functor.isoWhiskerLeft (endCat.toHom N) (c.endProdEvalIso F.unmop m n)).symm
  · exact congrArg (mopFunctor (EndMonoidal P)).map (c.endProdMap_add_left f.unmop g.unmop _)
  · exact congrArg (mopFunctor (EndMonoidal P)).map (c.endProdMap_smul_left r f.unmop _)
  · refine c.preservesFiniteColimits_of_eval _ fun m n => ?_
    let T := c.functor.functor.flip.obj (G.unmop.toFunctor.obj n)
    have : PreservesFiniteColimits T := (c.functor.isRightExactBilinear.2 _).2.2
    have : PreservesFiniteColimits (endCat.toHom M ⋙ BimoduleCokernel.eval M M m ⋙ T) :=
      comp_preservesFiniteColimits (endCat.eval m) T
    exact preservesFiniteColimits_of_natIso
      (Functor.isoWhiskerLeft (endCat.toHom M) (c.endProdFlipEvalIso G.unmop m n)).symm

end Composite

end TensorCat.FinBimodCat
