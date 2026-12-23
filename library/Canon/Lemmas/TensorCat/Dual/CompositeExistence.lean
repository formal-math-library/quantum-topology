/-
Existence of composites of finite bimodule categories.
-/
import Canon.Lemmas.TensorCat.Dual.CompositeBimodule
import Canon.Lemmas.TensorCat.Dual.CompositeLeftAction
import Canon.Lemmas.TensorCat.Dual.CompositeRightAction
import Canon.Lemmas.TensorCat.Dual.RelativeProductExistence
import Canon.TensorCat.TC.Composite

/-!
# Composites of finite bimodule categories exist

Two composable finite bimodule categories `M : A → B` and `N : B → C` between finite tensor
categories have a composite: a finite `A`–`C`-bimodule category `P` with a presentation
`TensorCat.FinBimodCat.Composite M N P` as the relative Deligne tensor product of `M` and
`N` over `B` (`TensorCat.FinBimodCat.exists_composite'`, and `TensorCat.FinBimodCat.exists_composite` for
objects one universe above the morphisms). No semisimplicity is assumed.

The underlying category and the universal balanced functor are those of
`TensorCat.FinBimodCat.exists_isRelativeDeligneProduct` (modules in `M` over the algebra of
internal endomorphisms of a projective generator of `N`). The left action of `A`, the right
action of `C` and the middle associator are transported to it by the universal property
(`IsRelativeDeligneProduct.exists_leftAction`, `IsRelativeDeligneProduct.exists_rightAction`,
`IsRelativeDeligneProduct.exists_bimoduleCategory`).
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

variable {k : Type w} [Field k]

/-- Composable finite bimodule categories between finite tensor categories have a composite:
the relative Deligne tensor product over the middle category exists as a finite bimodule
category. The objects lie in any universe containing the morphisms. -/
theorem FinBimodCat.exists_composite' {A B C : FinTensorCat.{w, v, max u v} k}
    (M : FinBimodCat k A B) (N : FinBimodCat k B C) :
    ∃ P : FinBimodCat k A C, Nonempty (FinBimodCat.Composite M N P) := by
  obtain ⟨P, iC, iP, iL, T, hfin, hT, hgen⟩ := TensorCat.exists_isRelativeDeligneProduct
    B.rigid M.rightAction_bilinear N.leftAction_bilinear
  obtain ⟨aA, haA⟩ := IsLocallyFinite.abelian (k := k) (C := A.carrier)
  obtain ⟨aC, haC⟩ := IsLocallyFinite.abelian (k := k) (C := C.carrier)
  obtain ⟨iLA, lL, hLbil, h₁, h₄⟩ := hT.exists_leftAction (A := A.carrier) hgen ⟨aA, haA⟩
    M.leftAction_bilinear
  obtain ⟨iRA, rL, hRbil, h₂, h₅⟩ := hT.exists_rightAction (C := C.carrier) hgen ⟨aC, haC⟩
    N.rightAction_bilinear
  obtain ⟨iBi, hbal⟩ := hT.exists_bimoduleCategory (A := A.carrier) (C := C.carrier)
    hLbil.1 hRbil.1 h₁ h₂ h₄ h₅
  exact ⟨{ carrier := P
           isFiniteAbelian := hfin
           leftAction_bilinear := hLbil
           rightAction_bilinear := hRbil },
    ⟨{ functor := T
       isRelativeDeligneProduct := hT
       leftLinear := lL
       rightLinear := rL
       isBimoduleBalanced := hbal }⟩⟩

/-- Composable finite bimodule categories between finite tensor categories have a composite,
with objects one universe above the morphisms. -/
theorem FinBimodCat.exists_composite {A B C : FinTensorCat.{w, w, w + 1} k}
    (M : FinBimodCat k A B) (N : FinBimodCat k B C) :
    ∃ P : FinBimodCat k A C, Nonempty (FinBimodCat.Composite M N P) :=
  FinBimodCat.exists_composite'.{w, w, w + 1} M N

end TensorCat
