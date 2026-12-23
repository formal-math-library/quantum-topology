import Canon.Other.Proofs.HigherCategory.BraidedMorita.InducedFunctor
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BalancedProduct.Compact
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Horizontal.FiniteSemisimple
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Induced.Horizontal

/-!
# Functors between finite semisimple horizontal composites preserve compact objects

Over a field of characteristic zero, the functor between horizontal composites of finite
semisimple centred bimodules over a braided fusion category induced by two compact-preserving
functors preserves compact objects, and such a functor exists.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe w

attribute [local instance] CenteredBimodule.outerRightAction CenteredBimodule.outerLeftAction

variable {k : Type w} [Field k] [CharZero k] {A₁ A₂ A₃ : BraidedTensorCat.{w, w, w + 1} k}
  {C₁ D₁ : CentralAlgebra A₁ A₂} {C₂ D₂ : CentralAlgebra A₂ A₃} {X Y : CentralAlgebra A₁ A₃}
  {γ : CentralAlgebraComposition C₁ C₂ X} {γ' : CentralAlgebraComposition D₁ D₂ Y}
  {M M' : CenteredBimodule C₁ D₁} {N N' : CenteredBimodule C₂ D₂}
  {Z Z' : CenteredBimodule X Y} {h : HorizontalComposition γ γ' M N Z}
  {h' : HorizontalComposition γ γ' M' N' Z'}
  {F : CenteredBimodule.Hom M M'} {G : CenteredBimodule.Hom N N'}

/-- In characteristic zero a functor induced between horizontal composites of finite semisimple
centred bimodules by compact-preserving functors preserves compact objects. -/
theorem IsHorizontallyInduced.isCompactPreserving {H : CenteredBimodule.Hom Z Z'}
    (hH : IsHorizontallyInduced h h' F G H) (hA : A₂.IsBraidedFusion)
    (hM : M.IsFiniteSemisimple) (hN : N.IsFiniteSemisimple) (hM' : M'.IsFiniteSemisimple)
    (hN' : N'.IsFiniteSemisimple) (hF : IsCompactPreserving F.functor.toFunctor)
    (hG : IsCompactPreserving G.functor.toFunctor) :
    IsCompactPreserving H.functor.toFunctor := by
  obtain ⟨iZ, hZ⟩ := CenteredBimodule.IsFiniteSemisimple.of_horizontalComposition h hA hM hN
  obtain ⟨iA, hA⟩ := hA
  obtain ⟨iM, hM⟩ := hM
  obtain ⟨iN, hN⟩ := hN
  obtain ⟨iM', hM'⟩ := hM'
  obtain ⟨iN', hN'⟩ := hN'
  let _ := iA.abelian
  let _ := iM.abelian
  let _ := iN.abelian
  let _ := iM'.abelian
  let _ := iN'.abelian
  let _ := iZ.abelian
  obtain ⟨φ⟩ := hH
  have := H.preservesColimits
  refine h.universal.isCompactPreserving N.isCocontinuousLinear_outerLeft'
    N.isCocontinuousLinear_outerLeft M.isCocontinuousLinear_outerRight
    M.isCocontinuousLinear_outerRight' _ fun m n hm hn ↦ ?_
  have : Fact (Cardinal.aleph0.{w}).IsRegular := Cardinal.fact_isRegular_aleph0
  have : IsFinitelyPresentable.{w} ((h'.toFunctor.obj (F.functor.toFunctor.obj m)).obj
      (G.functor.toFunctor.obj n)) :=
    (h'.universal.exists_compact_generator N'.isCocontinuousLinear_outerLeft'
      N'.isCocontinuousLinear_outerLeft M'.isCocontinuousLinear_outerRight
      M'.isCocontinuousLinear_outerRight').1 _ _ (hF m hm) (hG n hn)
  exact isCardinalPresentable_of_iso (φ.iso m n).symm _

/-- In characteristic zero compact-preserving functors of finite semisimple centred bimodules
induce a compact-preserving functor between horizontal composites. -/
theorem exists_isHorizontallyInduced_isCompactPreserving (hA : A₂.IsBraidedFusion)
    (hM : M.IsFiniteSemisimple) (hN : N.IsFiniteSemisimple) (hM' : M'.IsFiniteSemisimple)
    (hN' : N'.IsFiniteSemisimple) (hF : IsCompactPreserving F.functor.toFunctor)
    (hG : IsCompactPreserving G.functor.toFunctor) :
    ∃ H, IsHorizontallyInduced h h' F G H ∧ IsCompactPreserving H.functor.toFunctor :=
  (exists_isHorizontallyInduced h h' F G).imp
    fun _ hH ↦ ⟨hH, hH.isCompactPreserving hA hM hN hM' hN' hF hG⟩

end Canon
