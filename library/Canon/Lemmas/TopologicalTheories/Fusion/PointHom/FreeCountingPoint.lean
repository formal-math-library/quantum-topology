/-
The counting point and dominance of the free module 2-functor on augmented objects.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.LiftHom.CountingPoint
import Canon.Lemmas.TopologicalTheories.Fusion.PointHom.Dominant
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.ForgetModule
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Obstruction.Invertible
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.TransMonadLinear

/-!
# The free module 2-functor at an object with simple identity

In a braided fusion 2-category let the free module 2-functor at an augmented object with simple
identity have the forgetful one as right biadjoint.  Then it has a counting point and every
1-morphism between free objects is a retract of an image.

* `FarTopology.Fusion.hasCountingPoint_freeFunctor`: the counting point.
* `FarTopology.Fusion.exists_retract_freeFunctor_map`: dominance.
-/

universe w₀ w v u

open CategoryTheory Bicategory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction HigherFusion.ModuleTwoFunctor

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M} {k : Type w₀} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, CategoryTheory.Linear k (a ⟶ b)]
  [LocallyLinear k M] (hC : IsFusionTwoCategory k MC) {e : M} {a : e ⟶ e} {μ : a ≫ a ⟶ a}
  {η : 𝟙 e ⟶ a} [(algModule MC μ η).IsLinear k] (J : (endMonad MC.toTensorAssociator μ η).Alg)
  {u : ModuleTwoFunctor.id (ModuleTwoCategory.regular MC) ⟶
    ((algModule MC μ η).freeFunctor J).comp (forgetModule MC μ η)}
  {ε : (forgetModule MC μ η).comp ((algModule MC μ η).freeFunctor J) ⟶
    ModuleTwoFunctor.id (algModule MC μ η)}
  (h : IsBiadjunction (F := (algModule MC μ η).freeFunctor J) (G := forgetModule MC μ η) u ε)

include hC h in
/-- **The counting point of the free module 2-functor.** -/
theorem hasCountingPoint_freeFunctor
    (Br : BraidedMonoidalBicategory MC.toTensorAssociator MC.pentagonator MC.associahedron
      MC.tensorUnit MC.twoUnitors)
    (θ : MC.tensorUnit.lApp MC.tensorUnit.unit ≅ MC.tensorUnit.rApp MC.tensorUnit.unit) :
    HasCountingPoint k MC ((algModule MC μ η).freeFunctor J).toPseudofunctor := by
  obtain ⟨v, ⟨adj⟩⟩ :=
    (hC.isFiniteSemisimpleTwoCategory.hasAdjoints (u.trans.app MC.tensorUnit.unit)).1
  obtain ⟨a, η', r, h1, hb, hdim⟩ :=
    exists_free_point Br θ h ((algModule MC μ η).freeFunctor_isLinear J k) adj
  exact ⟨a, η', r, h1, hb, fun x y f f' => hdim f f'⟩

include hC h in
/-- **Images of the free module 2-functor dominate.** -/
theorem exists_retract_freeFunctor_map [Simple (𝟙 J)] {x y : M}
    (t : ((algModule MC μ η).freeFunctor J).obj x ⟶ ((algModule MC μ η).freeFunctor J).obj y) :
    ∃ f : x ⟶ y, Nonempty (Retract t (((algModule MC μ η).freeFunctor J).map f)) := by
  let F := (algModule MC μ η).freeFunctor J
  let I := MC.tensorUnit.unit
  have hp (z : M) : IsPresemisimple (z ⟶ z) :=
    (hC.isFiniteSemisimpleTwoCategory.isFiniteSemisimple z z).1.toIsPresemisimple
  have := hp J.obj
  have hJ : Simple (𝟙 J.obj) := (TransMonad.simple_id_iff J).1 ‹_›
  have hs : Simple (𝟙 (MC.tensorObj I J.obj)) := by
    obtain ⟨g, ⟨i⟩, ⟨j⟩⟩ := (ModuleTwoCategory.regular MC).freeFunctor_obj_unit J.obj
    exact @simple_id_of_equivalent _ _ _ _ _ hJ ⟨_, g, ⟨i⟩, ⟨j⟩⟩
  have : IsPresemisimple ((F.obj I).obj ⟶ (F.obj I).obj) := hp _
  have : Simple (𝟙 ((forgetModule MC μ η).obj (F.obj I))) := hs
  have : IsPresemisimple ((forgetModule MC μ η).obj (F.obj I) ⟶
      (forgetModule MC μ η).obj (F.obj I)) := hp _
  have hFI : Simple (𝟙 (F.obj I)) := (TransMonad.simple_id_iff (F.obj I)).2 hs
  have hne : (𝟙 (F.map (𝟙 I)) : F.map (𝟙 I) ⟶ _) ≠ 0 := fun h0 => Simple.not_isZero (𝟙 (F.obj I))
    (((IsZero.iff_id_eq_zero _).2 h0).of_iso (F.toPseudofunctor.mapId I).symm)
  obtain ⟨v, ⟨adj⟩⟩ := (hC.isFiniteSemisimpleTwoCategory.hasAdjoints (u.trans.app I)).1
  exact exists_retract_map h
    (exists_retract_unit h ((algModule MC μ η).freeFunctor_isLinear J k) hne adj y) t

end FarTopology.Fusion

end
