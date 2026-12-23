/-
The three-leg Hodge amplitude is the framed amplitude of the vertex.
-/
import Canon.Lemmas.TopologicalVertex.HodgeSide.Transfer
import Canon.Lemmas.TopologicalVertex.OneLeg.ChernVanishing
import Canon.Lemmas.TopologicalVertex.OneLeg.FirstLeg

/-!
# Three legs

For generic weights in any field the Hodge amplitude of markings on three legs is the amplitude of
the framed vertex.

## Main results

* `TopologicalVertex.HodgeSide.hodgeAmplitude_eq_markingAmplitude`: the equality.
-/

noncomputable section

open GromovWitten TopologicalVertex.Continuation

namespace TopologicalVertex.HodgeSide

variable {K : Type*} [Field K] [Algebra ℚ K] {w : Fin 3 → K}

/-- **Three legs**: the Hodge amplitude is the framed amplitude of the vertex. -/
theorem hodgeAmplitude_eq_markingAmplitude (hw : ∀ i, w i ≠ 0) (hs : w 0 + w 1 + w 2 = 0)
    (hirr : ∀ i (r : ℚ), w (i + 2) / w i ≠ r) {L : Multiset (Fin 3 × ℕ)} (hL : ∀ p ∈ L, 0 < p.2) :
    hodgeAmplitude w L = markingAmplitude (fun i => w (i + 1) / w i) L :=
  hodgeAmplitude_eq_markingAmplitude_of_complex (T := {0, -1}ᶜ)
    (Set.Finite.infinite_compl (Set.toFinite _))
    (fun f hf L hL' =>
      have hf' : f ≠ 0 ∧ f ≠ -1 := by simpa using hf
      OneLeg.hodgeAmplitude_eq_markingAmplitude_firstLeg
        (fun _ _ d hi => hodgeNumber_X_eq_zero hi d) hf'.1 hf'.2 hL')
    hw hs hirr hL

end TopologicalVertex.HodgeSide
