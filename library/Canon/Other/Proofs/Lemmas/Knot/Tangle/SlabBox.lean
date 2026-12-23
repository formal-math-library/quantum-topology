import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabBand
import Canon.Other.Proofs.Skein.SkeinModule

/-!
# Local models in boxes of the slab

A slab band has a model in a chart of the slab when its points with their fields are a fixed set
outside the chart and the model with the image of the vertical field inside. In a straight box the
chart scales space and turns the vertical of the model into the line of sight, so that the model is
seen from above in the front projection.

## Main definitions

* `Canon.slabFramedPoints`, `Canon.IsSlabModel`, `Canon.slabBoxPoint`, `Canon.IsClearBox`
-/

noncomputable section

open scoped ContDiff
open Set

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n m a l : ℕ}

/-- The points of a slab band with their fields. -/
def slabFramedPoints (γ W : Fin a ⊕ Fin l → ℝ → E) : Set (E × E) :=
  ⋃ c, (fun t => (γ c t, W c t)) '' slabTimes c

/-- The band consists of the framed points `K` outside the chart `φ` and of the model `S`, framed
by the vertical, inside. -/
structure IsSlabModel (φ : E → E) (S : Set E) (K : Set (E × E))
    (γ W : Fin a ⊕ Fin l → ℝ → E) : Prop where
  framedPoints_eq : slabFramedPoints γ W =
    K ∪ (fun q => (φ q, fderiv ℝ φ q Skein.vertical)) '' (S ∩ Skein.modelBox)
  disjoint : Disjoint (Prod.fst '' K) (φ '' Skein.modelBox)

/-- A chart of the open slab that keeps the orientation. -/
structure IsSlabChart (φ : E → E) : Prop where
  isOpenEmbedding : Topology.IsOpenEmbedding φ
  contDiff : ContDiff ℝ ∞ φ
  det_pos : ∀ q, 0 < (fderiv ℝ φ q).det
  mem_slab : ∀ q, φ q 2 ∈ Ioo (0 : ℝ) 1

/-- The straight box at `p` of scale `ε`: the third axis of the model towards the eye, the first
two along the front plane. -/
def slabBoxPoint (p : E) (ε : ℝ) (q : E) : E := p + ε • !₂[q 0, -q 2, q 1]

@[simp] lemma slabBoxPoint_zero (p : E) (ε : ℝ) (q : E) :
    slabBoxPoint p ε q 0 = p 0 + ε * q 0 := by simp [slabBoxPoint]

@[simp] lemma slabBoxPoint_one (p : E) (ε : ℝ) (q : E) :
    slabBoxPoint p ε q 1 = p 1 - ε * q 2 := by simp [slabBoxPoint, sub_eq_add_neg]

@[simp] lemma slabBoxPoint_two (p : E) (ε : ℝ) (q : E) :
    slabBoxPoint p ε q 2 = p 2 + ε * q 1 := by simp [slabBoxPoint]

/-- No point of `K` is seen over the square of the straight box. -/
def IsClearBox (p : E) (ε : ℝ) (K : Set (E × E)) : Prop :=
  ∀ x ∈ K, ε ≤ |x.1 0 - p 0| ∨ ε ≤ |x.1 2 - p 2|

/-- A clear box contains none of the points outside. -/
lemma IsClearBox.disjoint {p : E} {ε : ℝ} {K : Set (E × E)} (h : IsClearBox p ε K) (hε : 0 < ε) :
    Disjoint (Prod.fst '' K) (slabBoxPoint p ε '' Skein.modelBox) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨x, hx, rfl⟩ ⟨q, hq, he⟩
  rcases h x hx with h' | h' <;>
    rw [← he] at h' <;>
    simp [abs_mul, abs_of_pos hε] at h'
  · nlinarith [hq 0]
  · nlinarith [hq 1]

end Canon
