import Canon.Lemmas.SatakeTheory.Existence.OneLabel.ChainChanges
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Composition.StrictSquares
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.FramedRestriction
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.GraphFamilies

/-!
# The middle bundle of framed chains

Framed chains of three bundles are the chains whose outer bundles are framed chains of two.

## Main results

* `SatakeTheory.OneLabel.framedToLoops_bundlePair`: the square.
* `SatakeTheory.OneLabel.isPullback_framedToLoops`: it is a strict fibre product.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry

namespace SatakeTheory.OneLabel

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- The outer bundles of a framed chain. -/
theorem cons_comp_outer {R : CommAlgCat.{u} k} (l : Fin 2 → LoopGroup k H R) :
    (Fin.cons 1 l : Fin 3 → LoopGroup k H R) ∘ ![0, 2] = Fin.cons 1 (l ∘ ![1]) := by
  funext i
  fin_cases i <;> rfl

/-- The outer bundles of framed chains. -/
theorem framedToLoops_bundlePair : (framedToLoops k H 2).comp (bundlePair k H (0 : Fin 3) 2) =
    (framedRestrict k H ![1]).comp (framedToLoops k H 1) :=
  based_ext <| CategoryTheory.Functor.hext
    (fun P : FramedChain k H 2 => congrArg (LoopChain.mk P.base) (cons_comp_outer P.loop))
    fun (P Q : FramedChain k H 2) _ =>
      LoopChain.hom_heq (cons_comp_outer P.loop) (cons_comp_outer Q.loop) rfl rfl

/-- **Framed chains of three bundles are a fibre product.** -/
theorem isPullback_framedToLoops : IsPullback (nerveMap (framedToLoops k H 2).toFunctor)
    (nerveMap (framedRestrict k H ![1]).toFunctor)
    (nerveMap (bundlePair k H (0 : Fin 3) 2).toFunctor)
    (nerveMap (framedToLoops k H 1).toFunctor) := by
  refine isPullback_nerveMap_of_existsUnique (congrArg BasedFunctor.toFunctor
    (framedToLoops_bundlePair (k := k) (H := H))) (fun (e : LoopChain k H (Fin 3))
      (a : FramedChain k H 1) h => ?_) fun {x y : FramedChain k H 2} f f' h => ?_
  · obtain ⟨R, l⟩ := e
    obtain ⟨R', m⟩ := a
    obtain ⟨rfl, h⟩ := LoopChain.mk.inj h
    replace h := eq_of_heq h
    refine ⟨(⟨R, l ∘ Fin.succ⟩ : FramedChain k H 2), ⟨?_, ?_⟩, fun (d : FramedChain k H 2) hd => ?_⟩
    · refine congrArg (LoopChain.mk R) (funext fun i => ?_)
      cases i using Fin.cases with
      | zero => exact (congrFun h 0).symm
      | succ i => rfl
    · refine congrArg (FramedChain.mk R) (funext fun i => ?_)
      obtain rfl := Subsingleton.elim i 0
      exact congrFun h 1
    · obtain ⟨R', l'⟩ := d
      obtain ⟨rfl, h'⟩ := LoopChain.mk.inj hd.1
      exact congrArg (FramedChain.mk R') (funext fun i => congrFun (eq_of_heq h') i.succ)
  · obtain ⟨h₁, h₂⟩ := LoopChain.change_eq _ _ h
    let base : ((framedRestrict k H ![1]).obj x ⟶ (framedRestrict k H ![1]).obj y) →
      (x.base ⟶ y.base) := FramedChain.Hom.base
    have h₁ : LoopChain.Hom.change f = DiscChange.ofUnit (base f') 1 := h₁
    have h₂ : LoopChain.Hom.shift f = 1 := h₂
    refine ⟨(⟨base f', fun i => ?_⟩ : FramedChain.Hom x y),
      ⟨LoopChain.Hom.ext h₁.symm h₂.symm, rfl⟩,
      fun t ht => FramedChain.Hom.ext (congrArg base ht.2)⟩
    have h₃ := LoopChain.Hom.isArc f i.succ
    rw [h₁, h₂, mul_one] at h₃
    exact h₃

end SatakeTheory.OneLabel

end
