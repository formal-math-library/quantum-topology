import Canon.Lemmas.StableHomotopy.LevelwiseEquivalence

/-!
# Weak equivalences with an inverse one level up

A map of spectra `f : X → Y` is a weak equivalence when maps `I × Y_q → X_{q+1}` restrict along
`f` to the structure maps of `X` and, followed by `f`, are homotopic to those of `Y` relative to
the part that the suspension collapses.

## Main statements

* `SequentialSpectrum.weakEquivalences_of_levelBack`
-/

open CategoryTheory
open scoped unitInterval Topology

noncomputable section

namespace SequentialSpectrum

open GenLoop

variable {X Y : SequentialSpectrum.{0}} {f : X ⟶ Y}

/-- A map with maps back from the cylinders that restrict to the structure maps of the source and
compose with the map to those of the target, up to homotopy, is a weak equivalence. -/
theorem weakEquivalences_of_levelBack (g : ∀ q, C(I × Y.space q, X.space (q + 1)))
    (hg : ∀ q, ∀ p ∈ collar (Y.base q), g q p = X.base (q + 1))
    (hgf : ∀ q t x, g q (t, Hom.app f q x) = X.structMap q (t, x))
    (hfg : ∀ q, (Y.structMap q).HomotopicRel ((Hom.app f (q + 1)).comp (g q))
      (collar (Y.base q))) :
    weakEquivalences f := by
  have of_eq : ∀ {Z : Type} [TopologicalSpace Z] {z : Z} {d : ℕ} {a b : GenLoop (Fin d) Z z},
      a = b → GenLoop.Homotopic a b := fun h => h ▸ GenLoop.Homotopic.refl _
  refine weakEquivalences_of_levelwise (fun k m _ x hx => ?_) fun k m _ y => ?_
  · induction x using Quotient.inductionOn with
    | _ γ =>
      refine Quotient.sound (?_ : GenLoop.Homotopic (X.suspendLoop k m γ) GenLoop.const)
      have h : GenLoop.Homotopic (f.mapLoop k γ) GenLoop.const := Quotient.exact hx
      refine (of_eq (GenLoop.ext _ _ fun y => (hgf k _ _).symm)).trans
        ((graphLoop_homotopic (g k) (hg k) h).trans (of_eq (graphLoop_const _ _)))
  · induction y using Quotient.inductionOn with
    | _ δ =>
      refine ⟨⟦graphLoop (g k) (hg k) δ⟧, Quotient.sound ?_⟩
      refine (of_eq ?_).trans (graphLoop_homotopicRel (Y.structMap_collar k)
        (fun p hp => (congrArg (Hom.app f (k + 1)) (hg k p hp)).trans (f.app_base (k + 1)))
          (hfg k) δ).symm
      exact GenLoop.ext _ _ fun _ => rfl

end SequentialSpectrum
