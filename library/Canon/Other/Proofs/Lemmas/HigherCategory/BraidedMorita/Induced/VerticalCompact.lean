import Canon.Other.Proofs.HigherCategory.BraidedMorita.HomCategory
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BalancedProduct.Compact
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BimoduleComposite.Existence
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Induced.Vertical

/-!
# Functors between finite semisimple composites preserve compact objects

Over a field of characteristic zero, the functor between vertical composites of finite semisimple
centred bimodules induced by two compact-preserving functors preserves compact objects. Composites
of compact-preserving functors along centred bimodules preserve them too.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe w

variable {k : Type w} [Field k] {A B : BraidedTensorCat.{w, w, w + 1} k}
  {C D E : CentralAlgebra A B}

/-- The composite of two compact-preserving functors of centred bimodules is a compact-preserving
functor of centred bimodules. -/
theorem CenteredBimodule.Hom.exists_comp_isCompactPreserving {M N L : CenteredBimodule C D}
    (F : CenteredBimodule.Hom M N) (G : CenteredBimodule.Hom N L)
    (hF : IsCompactPreserving F.functor.toFunctor) (hG : IsCompactPreserving G.functor.toFunctor) :
    ∃ H : CenteredBimodule.Hom M L, H.functor = F.functor.comp G.functor ∧
      IsCompactPreserving H.functor.toFunctor := by
  have := F.preservesColimits
  have := G.preservesColimits
  exact ⟨⟨F.functor.comp G.functor,
    inferInstanceAs (PreservesColimitsOfSize.{w, w} (F.functor.toFunctor ⋙ G.functor.toFunctor)),
    F.centered_left.comp G.centered_left, F.centered_right.comp G.centered_right⟩, rfl,
    fun X hX ↦ hG _ (hF X hX)⟩

variable {M M' : CenteredBimodule C D} {N N' : CenteredBimodule D E}
  {P P' : CenteredBimodule C E}
  {T : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M.carrier N.carrier P.carrier}
  {T' : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M'.carrier N'.carrier P'.carrier}
  {F : CenteredBimodule.Hom M M'} {G : CenteredBimodule.Hom N N'}

/-- In characteristic zero a functor induced between composites of finite semisimple centred
bimodules by compact-preserving functors preserves compact objects. -/
theorem IsVerticallyInduced.isCompactPreserving [CharZero k] {H : CenteredBimodule.Hom P P'}
    (h : IsVerticallyInduced T T' F G H) (hD : D.IsMultifusion)
    (hT : T.toBalancedFunctor.IsBalancedDeligneKellyProduct)
    (hTl : T.CarriesCentering M.centeredLeft N.centeredLeft P.centeredLeft)
    (hTr : T.CarriesCentering M.centeredRight N.centeredRight P.centeredRight)
    (hT' : T'.toBalancedFunctor.IsBalancedDeligneKellyProduct)
    (hM : M.IsFiniteSemisimple) (hN : N.IsFiniteSemisimple) (hM' : M'.IsFiniteSemisimple)
    (hN' : N'.IsFiniteSemisimple) (hF : IsCompactPreserving F.functor.toFunctor)
    (hG : IsCompactPreserving G.functor.toFunctor) :
    IsCompactPreserving H.functor.toFunctor := by
  obtain ⟨iP, hP⟩ := CenteredBimodule.IsFiniteSemisimple.of_isComposite hD hM hN
    (P := P) ⟨T, hT, hTl, hTr⟩
  obtain ⟨iD, hD⟩ := hD
  obtain ⟨iM, hM⟩ := hM
  obtain ⟨iN, hN⟩ := hN
  obtain ⟨iM', hM'⟩ := hM'
  obtain ⟨iN', hN'⟩ := hN'
  let _ := iD.abelian
  let _ := iM.abelian
  let _ := iN.abelian
  let _ := iM'.abelian
  let _ := iN'.abelian
  let _ := iP.abelian
  obtain ⟨φ⟩ := h
  have := H.preservesColimits
  refine hT.isCompactPreserving N.isCocontinuousLinear_left' N.isCocontinuousLinear_left
    M.isCocontinuousLinear_right M.isCocontinuousLinear_right' _ fun m n hm hn ↦ ?_
  have : Fact (Cardinal.aleph0.{w}).IsRegular := Cardinal.fact_isRegular_aleph0
  have : IsFinitelyPresentable.{w} ((T'.toFunctor.obj (F.functor.toFunctor.obj m)).obj
      (G.functor.toFunctor.obj n)) :=
    (hT'.exists_compact_generator N'.isCocontinuousLinear_left' N'.isCocontinuousLinear_left
      M'.isCocontinuousLinear_right M'.isCocontinuousLinear_right').1 _ _ (hF m hm) (hG n hn)
  exact isCardinalPresentable_of_iso (φ.iso m n).symm _

/-- In characteristic zero compact-preserving functors of finite semisimple centred bimodules
induce a compact-preserving functor between vertical composites. -/
theorem exists_isVerticallyInduced_isCompactPreserving [CharZero k] (hD : D.IsMultifusion)
    (hT : T.toBalancedFunctor.IsBalancedDeligneKellyProduct)
    (hTl : T.CarriesCentering M.centeredLeft N.centeredLeft P.centeredLeft)
    (hTr : T.CarriesCentering M.centeredRight N.centeredRight P.centeredRight)
    (hT' : T'.toBalancedFunctor.IsBalancedDeligneKellyProduct)
    (hTl' : T'.CarriesCentering M'.centeredLeft N'.centeredLeft P'.centeredLeft)
    (hTr' : T'.CarriesCentering M'.centeredRight N'.centeredRight P'.centeredRight)
    (hM : M.IsFiniteSemisimple) (hN : N.IsFiniteSemisimple) (hM' : M'.IsFiniteSemisimple)
    (hN' : N'.IsFiniteSemisimple) (hF : IsCompactPreserving F.functor.toFunctor)
    (hG : IsCompactPreserving G.functor.toFunctor) :
    ∃ H, IsVerticallyInduced T T' F G H ∧ IsCompactPreserving H.functor.toFunctor :=
  (exists_isVerticallyInduced T T' hT hTl hTr hT'.isCocontinuousBilinear hTl' hTr' F G).imp
    fun _ h ↦ ⟨h, h.isCompactPreserving hD hT hTl hTr hT' hM hN hM' hN' hF hG⟩

end Canon
