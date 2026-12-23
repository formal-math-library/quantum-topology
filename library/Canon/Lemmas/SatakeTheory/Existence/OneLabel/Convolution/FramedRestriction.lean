import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.FramedChains

/-!
# Some of the bundles of framed chains

## Main definitions

* `SatakeTheory.OneLabel.framedRestrict`: some of the bundles after the framed one.
* `SatakeTheory.OneLabel.firstPair`, `SatakeTheory.OneLabel.lastPair`: two neighbours of three bundles.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry

namespace SatakeTheory.OneLabel

variable (k H : Type u) [CommRing k] [CommRing H] [HopfAlgebra k H] {m n : ℕ}

/-- Some of the bundles of framed chains. -/
def framedRestrict (φ : Fin m → Fin n) :
    (framedChains k H n).toBasedCategory ⥤ᵇ (framedChains k H m).toBasedCategory where
  toFunctor :=
    { obj := fun P : FramedChain k H n => (⟨P.base, P.loop ∘ φ⟩ : FramedChain k H m)
      map := fun {P Q} (f : FramedChain.Hom P Q) => (⟨f.base, fun i => f.isArc (φ i)⟩ :
        FramedChain.Hom ⟨P.base, P.loop ∘ φ⟩ ⟨Q.base, Q.loop ∘ φ⟩) }
  w := rfl

/-- The first two bundles of a chain of three, the first one framed. -/
@[reducible] def firstPair : (framedChains k H 2).toBasedCategory ⥤ᵇ
    (loopPrestack k H (Fin 2)).toBasedCategory :=
  (framedToLoops k H 2).comp (LoopChain.restrict ![0, 1])

/-- The last two bundles of a chain of three, the first one framed. -/
@[reducible] def lastPair : (framedChains k H 2).toBasedCategory ⥤ᵇ
    (loopPrestack k H (Fin 2)).toBasedCategory :=
  (framedToLoops k H 2).comp (LoopChain.restrict ![1, 2])

end SatakeTheory.OneLabel

end
