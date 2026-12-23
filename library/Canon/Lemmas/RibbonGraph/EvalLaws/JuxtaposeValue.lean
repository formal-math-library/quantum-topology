/-
The value of a juxtaposition of diagrams.
-/
import Canon.Lemmas.RibbonGraph.Eval.Monoidal
import Canon.Lemmas.RibbonGraph.EvalLaws.PresentedEvaluation

/-!
# The value of a juxtaposition

The value of a juxtaposition of diagrams between centred boundaries is the tensor product of the
values, whatever the two diagrams are.

## Main results

* `RibbonGraphB.Diagram.IsTensor.presentedVal_eq`.
-/

open CategoryTheory MonoidalCategory RibbonGraphB
open Functor.LaxMonoidal

noncomputable section

universe w' v' u' u

namespace RibbonGraphB.Diagram

variable {V : Type u'} [Category.{v'} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V] {θ : 𝟭 V ≅ 𝟭 V}

attribute [local instance] RibbonCat.monoidalCategory RibbonCat.braidedCategory
  IsCentredEvaluation.functorMonoidal

/-- **The value of a juxtaposition** of two diagrams is the tensor product of their values. -/
theorem IsTensor.presentedVal_eq (k : Type w') [CommRing k] [Linear k V] [MonoidalLinear k V]
    (hθ : TensorCat.IsRibbon θ) {A B A' B' : Boundary V} {F : Diagram A B} {G : Diagram A' B'}
    {H : Diagram (A.tensor A') (B.tensor B')} (hT : F.IsTensor G H) (hA : A.IsCentred)
    (hB : B.IsCentred) (hA' : A'.IsCentred) (hB' : B'.IsCentred) :
    H.presentedVal hθ (hA.tensor hA') (hB.tensor hB') =
      (Boundary.evalObjTensor A A').inv ≫
        (F.presentedVal hθ hA hB ⊗ₘ G.presentedVal hθ hA' hB') ≫
          (Boundary.evalObjTensor B B').hom := by
  have hev := isCentredEvaluation_presentedVal hθ (V := V)
  let a : (RibbonCat.centred k V).FullSubcategory := ⟨A, hA⟩
  let b : (RibbonCat.centred k V).FullSubcategory := ⟨B, hB⟩
  let a' : (RibbonCat.centred k V).FullSubcategory := ⟨A', hA'⟩
  let b' : (RibbonCat.centred k V).FullSubcategory := ⟨B', hB'⟩
  let f : a ⟶ b := ObjectProperty.homMk (F.toHom k)
  let g : a' ⟶ b' := ObjectProperty.homMk (G.toHom k)
  have h := μ_natural (hev.functor k) f g
  have hf : (hev.functor k).map f = F.presentedVal hθ hA hB := hev.evalHom_toHom k _ _ F
  have hg : (hev.functor k).map g = G.presentedVal hθ hA' hB' := hev.evalHom_toHom k _ _ G
  have hfg : (hev.functor k).map (f ⊗ₘ g) =
      H.presentedVal hθ (hA.tensor hA') (hB.tensor hB') :=
    (congrArg (hev.evalHom k _ _) (RibbonCat.tensorHom_toHom k hT)).trans
      (hev.evalHom_toHom k _ _ H)
  rw [hf, hg, hfg] at h
  exact (Iso.eq_inv_comp _).2 h.symm

end RibbonGraphB.Diagram
