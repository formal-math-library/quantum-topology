import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.CentralAlong
import Canon.Lemmas.TensorCat.CentreLift
import Canon.TensorCat.SurfaceDefects.Defect

/-!
# Carrying functors to centres along equivalences

A monoidal equivalence of `W` and `W'` induces an equivalence of their Drinfeld centres
(`FurtherNotions.MugerFibre.centreAlong`).

* `TensorCat.isCarriedAlong_iff`: the equivalence carries `F` to `G` if and only if the induced
  equivalence of the centres takes `F` to `G`, up to a monoidal isomorphism.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open FurtherNotions.MugerFibre (centreAlong)

universe v v' u₁ u₂ u₃

variable {X : Type u₁} [Category.{v} X] [MonoidalCategory X]
  {W : Type u₂} [Category.{v} W] [MonoidalCategory W]
  {W' : Type u₃} [Category.{v'} W'] [MonoidalCategory W']
  {F : X ⥤ DrinfeldCenter W} [F.Monoidal] {G : X ⥤ DrinfeldCenter W'} [G.Monoidal]

/-- A monoidal equivalence carries a monoidal functor `F` to the centre of `W` to the monoidal
functor `G` to the centre of `W'` exactly if the composite of `F` with the induced equivalence of
the centres is isomorphic to `G` as a monoidal functor. -/
theorem isCarriedAlong_iff (e : W ≌ W') [e.functor.Monoidal] :
    IsCarriedAlong F e.functor G ↔ ∃ i : F ⋙ centreAlong e ≅ G, NatTrans.IsMonoidal i.hom := by
  have hβ (x : X) (U : W) {Y : W'} (f : e.functor.obj U ⊗ e.functor.obj (F.obj x).1 ⟶ Y) :
      μ e.functor ((DrinfeldCenter.forget W).obj (F.obj x)) U ≫
        e.functor.map (DrinfeldCenter.halfBraiding (F.obj x) U).hom ≫
          δ e.functor U ((DrinfeldCenter.forget W).obj (F.obj x)) ≫ f =
      (DrinfeldCenter.halfBraiding ((centreAlong e).obj (F.obj x)) (e.functor.obj U)).hom ≫ f :=
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm.trans
      (congrArg (· ≫ f) (CenterTransport.pushIso_functor_obj e (F.obj x).2 U).symm)
  have hμ (x y : X) : μ (F ⋙ DrinfeldCenter.forget W ⋙ e.functor) x y =
      (DrinfeldCenter.forget W').map (μ (F ⋙ centreAlong e) x y) :=
    congrArg (· ≫ e.functor.map ((DrinfeldCenter.forget W).map (μ F x y)))
      ((congrArg (μ e.functor _ _ ≫ ·) (e.functor.map_id _)).trans (Category.comp_id _))
  have hG (x y : X) : μ (G ⋙ DrinfeldCenter.forget W') x y =
      (DrinfeldCenter.forget W').map (μ G x y) := Category.id_comp _
  refine ⟨fun ⟨i, hi, hc⟩ => ?_, fun ⟨i, hi⟩ =>
    ⟨Functor.isoWhiskerRight i (DrinfeldCenter.forget W'),
      NatTrans.isMonoidal_of_tensor _ fun x y => ?_, fun x U => ?_⟩⟩
  · let j : F ⋙ centreAlong e ≅ G := NatIso.ofComponents (fun x => DrinfeldCenter.isoMk (i.app x)
      (CenterTransport.comm_of_functor_obj e ((centreAlong e).obj (F.obj x)).2 (G.obj x).2
        (i.hom.app x) fun U => (hc x U).trans (hβ x U _)))
      fun f => DrinfeldCenter.hom_ext (i.hom.naturality f)
    refine ⟨j, NatTrans.isMonoidal_of_tensor j fun x y => DrinfeldCenter.hom_ext ?_⟩
    exact ((congrArg (· ≫ i.hom.app (x ⊗ y)) (hμ x y)).symm.trans (hi.tensor x y)).trans
      (congrArg (_ ≫ ·) (hG x y))
  · exact ((congrArg (· ≫ _) (hμ x y)).trans
      (congrArg (DrinfeldCenter.forget W').map (hi.tensor x y))).trans
        (congrArg (_ ≫ ·) (hG x y).symm)
  · exact (DrinfeldCenter.halfBraiding_comm (i.hom.app x) (e.functor.obj U)).trans (hβ x U _).symm

end TensorCat
