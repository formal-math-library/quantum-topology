import Canon.Other.Proofs.HigherCategory.TensorMorita.BundledComposite
import Canon.Other.Proofs.Lemmas.Category.RightExactLinear
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.PostcompBimoduleBalanced

/-!
# Composites of bimodule categories up to equivalence

A relative tensor product followed by an equivalence is one, so whatever is equivalent to a
composite of two bimodule categories is a composite of them.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Definition 2.2.16.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace Canon

universe w v v' v₄ u u' u₄ v₁ v₂ v₃ u₁ u₂ u₃

variable {k : Type w} [CommRing k]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]

/-- Composition with a balanced functor followed by an equivalence is an equivalence onto the
balanced functors into a category wherever composition with the balanced functor is one. -/
theorem BalancedFunctor.postcompObj_postcomp_isEquivalence
    {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
    {Q : Type u'} [Category.{v'} Q] [Preadditive Q] [Linear k Q]
    (B : BalancedFunctor k C M N P) (G : RightExactLinearFunctor k P Q) [G.obj.IsEquivalence]
    (L : Type u₄) [Category.{v₄} L] [Preadditive L] [Linear k L]
    (h : (B.postcomp L).IsEquivalence) : ((B.postcompObj G).postcomp L).IsEquivalence := by
  obtain ⟨_, _, _⟩ := G.property
  let e := G.obj.asEquivalence
  have : e.functor.Additive := ‹G.obj.Additive›
  have : e.functor.Linear k := ‹G.obj.Linear k›
  have hinv : IsRightExactLinear k e.inverse :=
    ⟨inferInstance, inferInstance, inferInstance⟩
  let pre : RightExactLinearFunctor k Q L ⥤ RightExactLinearFunctor k P L :=
    ObjectProperty.lift _
      ((rightExactLinearFunctors k).ι ⋙ (Functor.whiskeringLeft P Q L).obj e.functor)
      fun H ↦ G.property.comp H.property
  let pre' : RightExactLinearFunctor k P L ⥤ RightExactLinearFunctor k Q L :=
    ObjectProperty.lift _
      ((rightExactLinearFunctors k).ι ⋙ (Functor.whiskeringLeft Q P L).obj e.inverse)
      fun H ↦ hinv.comp H.property
  have : pre.IsEquivalence :=
    (CategoryTheory.Equivalence.mk pre pre'
      (NatIso.ofComponents
        (fun H ↦ ObjectProperty.isoMk _ ((Functor.leftUnitor _).symm ≪≫
          Functor.isoWhiskerRight e.counitIso.symm H.obj ≪≫ Functor.associator _ _ _))
        fun f ↦ by
          ext x
          simp [pre, pre']
          exact (f.hom.naturality _).symm)
      (NatIso.ofComponents
        (fun H ↦ ObjectProperty.isoMk _ ((Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight e.unitIso.symm H.obj ≪≫ Functor.leftUnitor _))
        fun f ↦ by
          ext x
          simp [pre, pre']
          exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans
              (Category.id_comp _).symm)).isEquivalence_functor
  exact Functor.isEquivalence_of_iso (F := pre ⋙ B.postcomp L)
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦
      (Category.comp_id _).trans (Category.id_comp _).symm)

variable {P Q : Type u} [Category.{v} P] [Abelian P] [Linear k P]
  [Category.{v} Q] [Abelian Q] [Linear k Q]

/-- A relative tensor product followed by an equivalence of categories is one. -/
theorem BalancedFunctor.IsRelativeTensor.postcompObj_isEquivalence
    {B : BalancedFunctor k C M N P} (hB : B.IsRelativeTensor)
    (G : RightExactLinearFunctor k P Q) [G.obj.IsEquivalence] :
    (B.postcompObj G).IsRelativeTensor := fun L _ _ _ ↦
  B.postcompObj_postcomp_isEquivalence G L (hB L)

variable {K : Type w} [Field K] {A D E : FiniteTensorCat.{w, v, u} K}

/-- A bimodule category equivalent to a composite of two others is a composite of them. -/
theorem FiniteBimoduleCat.IsComposite.of_equivalence
    {X : FiniteBimoduleCat.{w, v, u} K A.carrier D.carrier}
    {Y : FiniteBimoduleCat.{w, v, u} K D.carrier E.carrier}
    {Z Z' : FiniteBimoduleCat.{w, v, u} K A.carrier E.carrier} (h : X.IsComposite Y Z)
    (S : BimoduleFunctor K A.carrier E.carrier Z.carrier Z'.carrier)
    [S.toFunctor.IsEquivalence] : X.IsComposite Y Z' := by
  obtain ⟨B, hB⟩ := h
  exact ⟨B.postcomp S,
    hB.postcompObj_isEquivalence ⟨S.toFunctor, S.rightExactLinear⟩⟩

end Canon
