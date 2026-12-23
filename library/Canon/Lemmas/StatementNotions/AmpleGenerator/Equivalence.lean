import Canon.Lemmas.ClassicalLanglands.SquareRoot.StackDet
import Canon.Lemmas.StatementNotions.AmpleGenerator.SchemeModule
import Canon.Lemmas.StatementNotions.AmpleGeneratorProduct.LineBundle
import Canon.Lemmas.StatementNotions.ModuliSpace.Equivalence
import Canon.StatementNotions.AmpleGenerator

/-!
# Ample generators on equivalent stacks

An ample generator pulls back along an equivalence of stacks to an ample generator.

## Main results

* `StatementNotions.nonempty_tensorPow_iso_pullback`
* `StatementNotions.IsAmpleGenerator.of_iso_pullback`
-/

noncomputable section

universe u v v' v'' w w' w''

open CategoryTheory Limits AlgebraicGeometry StackModule

namespace StatementNotions

section Modules

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {Z : Type w'} [Category.{v'} Z]
  {π : Z ⥤ Over B} {L : StackModule π}

/-- Inverse images compose. -/
private theorem pullback_pullback {W : Type w''} [Category.{v''} W] (L : StackModule π)
    (F : Y ⥤ Z) (G : W ⥤ Y) : (L.pullback F).pullback G = L.pullback (G ⋙ F) :=
  rfl

/-- The inverse image of a tensor product is the tensor product of the inverse images. -/
private def isoPullbackTensor (F : Y ⥤ Z) (L M : StackModule π) :
    (L.tensor M).pullback F ≅ (L.pullback F).tensor (M.pullback F) :=
  isoOfSquare (fun _ => Iso.refl _) fun _ => Scheme.Modules.isPullbackSquare_id _ _

/-- The class of the inverse image of a line bundle. -/
theorem map_pullback_class (hL : L.IsLineBundle) (F : Y ⥤ Z) :
    Units.map (IsoClass.pullback F) hL.class = (hL.pullback_coherent F).class :=
  Units.ext (congrArg (IsoClass.pullback F) (IsUnit.unit_spec _))

/-- Tensor powers commute with inverse images. -/
theorem nonempty_tensorPow_iso_pullback (hL : L.IsLineBundle) {F : Y ⥤ Z}
    {M : StackModule (F ⋙ π)} (i : M ≅ L.pullback F) (m : ℕ) :
    Nonempty (M.tensorPow m ≅ (L.tensorPow m).pullback F) := by
  have hM := isLineBundle_of_iso i (hL.pullback_coherent F)
  refine ((hM.tensorPow m).class_eq_iff ((hL.tensorPow m).pullback_coherent F)).1 ?_
  rw [hM.class_tensorPow, (hM.class_eq_iff (hL.pullback_coherent F)).2 ⟨i⟩, ← map_pullback_class,
    ← map_pullback_class (hL.tensorPow m), hL.class_tensorPow, map_pow]

/-- The inverse image of a module from a scheme comes from the scheme. -/
def pullbackOfSchemeIso {X : Over B} {q : ∀ z, π.obj z ⟶ X}
    (hq : ∀ {a b} (f : a ⟶ b), π.map f ≫ q b = q a) (F : Y ⥤ Z)
    (hq' : ∀ {a b} (f : a ⟶ b), (F ⋙ π).map f ≫ q (F.obj b) = q (F.obj a)) (M : X.left.Modules) :
    (ofScheme q @hq M).pullback F ≅ ofScheme (π := F ⋙ π) (fun y => q (F.obj y)) @hq' M :=
  eqToIso (pullback_ofScheme @hq F @hq' M)

open Scheme.Modules in
/-- A module isomorphic to the inverse image of one with a non-zero section along an equivalence has
a non-zero section. -/
theorem sections_ne_bot_of_iso_pullback (hL : L.sections ≠ ⊥) (e : Y ≌ Z)
    {M : StackModule (e.functor ⋙ π)} (i : M ≅ L.pullback e.functor) : M.sections ≠ ⊥ := by
  obtain ⟨s, hs, h0⟩ := (Submodule.ne_bot_iff _).1 hL
  refine (Submodule.ne_bot_iff _).2 ⟨fun y => (i.inv.app y).app ⊤ (s (e.functor.obj y)),
    fun a b f => ?_, fun h => h0 (funext fun z => ?_)⟩
  · refine (pullback_map_comp_pullbackSec _ (i.inv.app b) (M.map f) (U := ⊤) _).symm.trans ?_
    exact congr(($(i.inv.naturality f)).app ⊤ (pullbackSec (π.map (e.functor.map f)).left _ ⊤
      (s (e.functor.obj b)))).trans (congrArg ((i.inv.app a).app ⊤) (hs _ _ (e.functor.map f)))
  · let y := e.inverse.obj z
    have h₁ : s (e.functor.obj y) = 0 :=
      congr((($(i.inv_hom_id)).app y).app ⊤ (s (e.functor.obj y))).symm.trans
        ((congrArg ((i.hom.app y).app ⊤) (congrFun h y)).trans (map_zero _))
    refine (hs _ _ (e.counitIso.inv.app z)).symm.trans ((congrArg (fun t =>
      (L.map (e.counitIso.inv.app z)).app ⊤ (pullbackSec _ _ ⊤ t)) h₁).trans ?_)
    exact (congrArg _ (map_zero _)).trans (map_zero _)

end Modules

variable {k : Type u} [Field k] {Y : Type w} [Category.{v} Y] {Z : Type w'} [Category.{v'} Z]
  {π : Z ⥤ Over (Spec (CommRingCat.of k))} {P : ObjectProperty Z} {L : StackModule π}

/-- **An ample generator pulls back along an equivalence of stacks to one** if all line bundles come
from the target. The stacks are fibred in groupoids. -/
theorem IsAmpleGenerator.of_iso_pullback (hL : IsAmpleGenerator P L) (e : Y ≌ Z)
    [∀ {a b : Z} (f : a ⟶ b), π.IsStronglyCartesian (π.map f) f]
    [∀ {a b : Y} (f : a ⟶ b), (e.functor ⋙ π).IsStronglyCartesian ((e.functor ⋙ π).map f) f]
    (he : ∀ N : StackModule (e.functor ⋙ π), N.IsLineBundle →
      ∃ N' : StackModule π, N'.IsLineBundle ∧ Nonempty (N ≅ N'.pullback e.functor))
    {M : StackModule (e.functor ⋙ π)} (i : M ≅ L.pullback e.functor) :
    IsAmpleGenerator (P.inverseImage e.functor) M := by
  obtain ⟨hL, hg, ⟨z, hz, ⟨x⟩⟩, hU, c, m, N, hc, hm, hs, hN, ⟨j⟩⟩ := hL
  have : P.IsClosedUnderIsomorphisms := ⟨fun {y z} i hy => by
    obtain ⟨U, hU⟩ := hU z
    refine (hU (𝟙 z)).2 ?_
    rw [← i.inv_hom_id, π.map_comp]
    exact congrArg ((π.map i.inv).left ⁻¹ᵁ ·) ((hU i.hom).1 hy)⟩
  let E : (P.inverseImage e.functor).FullSubcategory ≌ P.FullSubcategory :=
    e.congrFullSubcategory rfl
  have i' (m : ℕ) := nonempty_tensorPow_iso_pullback hL i m
  refine ⟨isLineBundle_of_iso i (hL.pullback_coherent _), fun N hN => ?_,
    ⟨e.inverse.obj z, P.prop_of_iso (e.counitIso.symm.app z) hz,
      ⟨(π.map (e.counitIso.inv.app z)).left x⟩⟩,
    fun y => (hU (e.functor.obj y)).imp fun U h _ f => h (e.functor.map f), c.whisker E.functor,
    m, N, hc.whisker E (fun f => isStronglyCartesian_ι_comp f)
      fun f => isStronglyCartesian_ι_comp (p := e.functor ⋙ π) f, hm,
    sections_ne_bot_of_iso_pullback hs e (i' m).some, hN, ⟨(pullbackOfSchemeIso c.w E.functor
      (fun f => c.w (E.functor.map f)) N).symm ≪≫ (pullbackFunctor E.functor).mapIso j ≪≫
        eqToIso ((pullback_pullback (L.tensorPow m) P.ι E.functor).trans
          (pullback_pullback (L.tensorPow m) e.functor (P.inverseImage e.functor).ι).symm) ≪≫
        (pullbackFunctor (P.inverseImage e.functor).ι).mapIso (i' m).some.symm⟩⟩
  obtain ⟨N', hN', ⟨l⟩⟩ := he N hN
  obtain ⟨m, h⟩ := hg N' hN'
  exact ⟨m, h.imp (fun ⟨h⟩ => ⟨l ≪≫ (pullbackFunctor _).mapIso h ≪≫ (i' m).some.symm⟩) fun ⟨h⟩ =>
    ⟨tensorIsoOfIso l (i' m).some ≪≫ (isoPullbackTensor e.functor N' (L.tensorPow m)).symm ≪≫
      (pullbackFunctor e.functor).mapIso h ≪≫ (i' 0).some.symm⟩⟩

end StatementNotions

end
