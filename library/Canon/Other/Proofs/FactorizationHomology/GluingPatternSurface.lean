import Canon.Other.Proofs.FactorizationHomology.DiscEmbedding
import Canon.Other.Proofs.FactorizationHomology.GluingPattern
import Mathlib.Analysis.Complex.ReImTopology

/-!
# The surface of a gluing pattern

The open surface `Σ(P)` of a gluing pattern of `n` handles, built from pieces of the plane glued by
translations and half turns. The disc is the upper half plane with `2 n` legs below the segments
`[2 k, 2 k + 1]` of the real axis, one for each place, and the handle `i` is a band whose two ends
are glued onto the legs of its places. The real axis right of the legs is the marked interval, and a
disc sits next to it.
-/

open Set Topology Complex

noncomputable section

namespace Canon

/-- The disc of a gluing pattern: the upper half plane and, for each place `k`, a leg over the
segment `(2 k, 2 k + 1)` reaching down to height `-1`. -/
def gluingDisc (n : ℕ) : Set ℂ :=
  {z | 0 < z.im} ∪ ⋃ k : Fin (2 * n), Ioo (2 * (k : ℝ)) (2 * k + 1) ×ℂ Ioo (-1) 1

/-- The band of a handle: a rectangle of width one, whose ends are at the heights `-2` and `2`. -/
def handleBand : Set ℂ :=
  Ioo 0 1 ×ℂ Ioo (-2) 2

namespace GluingPattern

variable {n : ℕ} (P : GluingPattern n)

/-- The translation of the upper end of the band of the handle `i` onto the leg of `i'`. -/
def upperEnd (i : Fin n) (w : ℂ) : ℂ :=
  1 * w + ((2 * (P.snd i : ℕ) : ℝ) - 2 * I)

/-- The half turn of the lower end of the band of the handle `i` onto the leg of `i`. -/
def lowerEnd (i : Fin n) (w : ℂ) : ℂ :=
  -1 * w + ((2 * (P.fst i : ℕ) + 1 : ℝ) - 2 * I)

/-- The gluing: a point of the band of the handle `i` at height less than `-1` is the point of the
leg of `i` which the half turn gives, and at height more than `1` the point of the leg of `i'` which
the translation gives. -/
def Glues (x y : gluingDisc n ⊕ Fin n × handleBand) : Prop :=
  ∃ i w z, x = Sum.inr (i, w) ∧ y = Sum.inl z ∧
    ((w : ℂ).im < -1 ∧ (z : ℂ) = P.lowerEnd i w ∨ 1 < (w : ℂ).im ∧ (z : ℂ) = P.upperEnd i w)

/-- The space underlying the punctured surface `Σ(P)` of a gluing pattern: the disc and the
handles glued along the legs.


-/
abbrev Surface : Type :=
  Quot P.Glues

/-- The surface carries the quotient topology. -/
instance : TopologicalSpace P.Surface :=
  instTopologicalSpaceQuot

/-- The map of the disc to the surface. -/
def discMap : C(gluingDisc n, P.Surface) :=
  ⟨fun z => Quot.mk _ (Sum.inl z), continuous_quot_mk.comp continuous_inl⟩

/-- The map of the bands to the surface. -/
def bandMap : C(Fin n × handleBand, P.Surface) :=
  ⟨fun p => Quot.mk _ (Sum.inr p), continuous_quot_mk.comp continuous_inr⟩

theorem markedPoint_mem (z : PlaneDisc) :
    (4 * n + 3 + I : ℂ) + 1 / 2 * z ∈ gluingDisc n := by
  have := abs_le.1 (Complex.abs_im_le_norm (z : ℂ))
  have := mem_ball_zero_iff.1 z.2
  exact Or.inl (by simp; linarith)

/-- The disc next to the marked interval, to the right of all the legs: the round disc of centre
`4 n + 3 + i` and radius `1/2`, read by the affine parameter. -/
def markedDisc : C(PlaneDisc, P.Surface) :=
  P.discMap.comp ⟨fun z => ⟨(4 * n + 3 + I : ℂ) + 1 / 2 * z, markedPoint_mem z⟩, by fun_prop⟩

end GluingPattern

end Canon

end
