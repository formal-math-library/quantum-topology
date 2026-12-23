/-
The labelled code of signed Gauss data read off closed curves.
-/
import Canon.Lemmas.Reidemeister.LabelledCode
import Canon.Lemmas.Reidemeister.Polygon
import Canon.Lemmas.Reidemeister.ReadOffMoves

/-!
# Labelled codes read off closed curves

The passages of signed Gauss data read off a family of closed curves are labelled by their curves.

## Main definitions

* `Reidemeister.GaussReadOff.labelledCode`: the labelled code of read-off data.
* `Reidemeister.EdgesIn`: every edge of a configuration lies in the set given for it.
-/

namespace Reidemeister

/-- Every edge of the configuration `v` lies in the set that `Ω` gives for it. -/
def EdgesIn {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (next : ι → ι) (Ω : ι → Set E)
    (v : ι → E) : Prop :=
  ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) 1, edgePoint next v a s ∈ Ω a

namespace GaussReadOff

variable {κ : Type*} {T : κ → ℝ} {γ : κ → ℝ → EuclideanSpace ℝ (Fin 3)} {n : ℕ}
  {pt : Fin n → Bool → κ × ℝ} {sgn : Fin n → Bool} {nxt : Fin n × Bool → Fin n × Bool}
  {loops : ℕ}

/-- The code of Gauss data read off closed curves, each passage labelled by its curve. -/
noncomputable def labelledCode (h : GaussReadOff T γ pt sgn nxt loops) [h.toGaussCode.Planar] :
    LabelledCode κ where
  n := n
  code := h.toGaussCode
  planar := inferInstance
  label q := (pt q.1 q.2).1
  label_nxt q := (h.next q).1

end GaussReadOff

end Reidemeister
