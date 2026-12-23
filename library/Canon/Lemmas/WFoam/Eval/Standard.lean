import Canon.Lemmas.WFoam.Eval.Value
import Canon.Lemmas.WFoam.Eval.CableSeries
import Canon.Lemmas.RingTheory.GradedCompletionLogExp
import Canon.RingTheory.GradedCompletionExp

/-!
# The boxes of a homomorphic expansion

A homomorphic expansion of w-tangled foams puts `e^a` at a positive and `e^{-a}` at a negative
crossing, for the arrow `a` from the over strand to the under strand, a series `V` at a positive
vertex with edges merging into its stem, the wenjugate of `V` at a negative one, the orientation
switches of these where an edge runs the other way, and a series `C` at a cap. The equations
R4, (U) and (C) of Bar-Natan–Dancso II, Section 4.5, are stated as identities between series on
strands.

## Main definitions

* `WFoamB.ArrowAlgebra.crossingSeries`: `e^{±a}`.
* `WFoamB.ArrowAlgebra.capKilled`: the combinations killed by caps on all strands.
* `WFoamB.ArrowAlgebra.IsVertexSeries`, `WFoamB.ArrowAlgebra.IsCapSeries`: the equations.
* `WFoamB.ArrowSpace.BoxValues.standard`: the boxes from `V`, which may depend on the vertex,
  and `C`.
-/

namespace WFoamB

namespace ArrowAlgebra

variable (K : Type*) [Field K] [CharZero K]

/-- The arrow from strand `0` to strand `1`, as a series. -/
noncomputable def arrowSeries : Series K 2 :=
  GradedCompletion.ofHomogeneous (degreePart K 2) 1 (homogeneous K 1 (StrandDiagram.arrow 0 1))

/-- The series `e^a` of a positive and `e^{-a}` of a negative crossing, strand `0` passing
over. -/
noncomputable def crossingSeries (s : Bool) : Series K 2 :=
  GradedCompletion.exp (if s then arrowSeries K else -arrowSeries K)

/-- The combinations of diagrams with a head at the top of a strand: they vanish when every
strand ends in a cap, by CP. The trees are of this kind. -/
noncomputable def capKilled (n : ℕ) : Submodule K (ArrowAlgebra K n) :=
  Submodule.span K {x | ∃ (D : StrandDiagram n) (j : Fin n) (u : List (ℕ ⊕ ℕ)) (a : ℕ),
    D.1 j = u ++ [Sum.inr a] ∧ x = of K D}

variable {K}

/-- The R4 equation and unitarity for the series `V` of the positive vertex with merging
edges, strand `0` being the outer edge. -/
structure IsVertexSeries (V : Series K 2) : Prop where
  /-- The term without arrows is the empty diagram. -/
  component_zero : GradedCompletion.component (degreePart K 2) 0 V = 1
  /-- Moving a strand under the vertex from the stem to the two edges. -/
  r4 : placeSeries K ![0, 1] (by decide) V * cableSeries K ![0, 0, 1] (crossingSeries K true) =
    placeSeries K ![1, 2] (by decide) (crossingSeries K true) *
      placeSeries K ![0, 2] (by decide) (crossingSeries K true) *
        placeSeries K (![0, 1] : Fin 2 → Fin 3) (by decide) V
  /-- Unitarity. -/
  unitary : V * switchSeries K (fun _ => true) (tailSignSeries K (fun _ => true) V) = 1

/-- The cap equation between the series `V` of a vertex and `C` of the cap, and cap pull-out
for `C`. -/
structure IsCapSeries (V : Series K 2) (C : Series K 1) : Prop where
  /-- The term without arrows is the empty diagram. -/
  component_zero : GradedCompletion.component (degreePart K 1) 0 C = 1
  /-- A strand passing over the capped strand commutes with the value of the cap. -/
  commute : Commute (crossingSeries K true) (placeSeries K ![1] (by decide) C)
  /-- The cap equation, up to what two caps kill. -/
  equation : ∀ d, GradedCompletion.component (degreePart K 2) d
    (V * cableSeries K (fun _ : Fin 2 => (0 : Fin 1)) C -
      placeSeries K ![0] (by decide) C * placeSeries K ![1] (by decide) C) ∈ capKilled K 2

variable (K) in
/-- The series at a vertex of type `t` whose inner and outer edge point away from it exactly
when `b` and `c` hold, if `V` is the one at a positive vertex with merging edges. -/
noncomputable def vertexSeries (V : Series K 2) (t b c : Bool) : Series K 2 :=
  switchSeries K ![c, b] (if t then V else tailSignSeries K (fun _ => true) V)

end ArrowAlgebra

namespace ArrowSpace

open ArrowAlgebra

variable {K : Type*} [Field K] [CharZero K]

/-- The boxes of an expansion with the series `W v` at the vertex number `v` and `C` at the
caps. -/
noncomputable def BoxValues.standard (W : ℕ → Series K 2) (C : Series K 1) : BoxValues K where
  crossing := crossingSeries K
  vertex v := vertexSeries K (W v)
  cap u := switchSeries K (fun _ => !u) C

@[simp] theorem BoxValues.shift_standard (W : ℕ → Series K 2) (C : Series K 1) (n : ℕ) :
    (BoxValues.standard W C).shift n = BoxValues.standard (fun v => W (v + n)) C :=
  rfl

end ArrowSpace

end WFoamB
