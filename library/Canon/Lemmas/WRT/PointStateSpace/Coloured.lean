/-
The space of a surface with coloured points as a quotient of combinations of coloured graphs.
-/
import Canon.Bordism.Cylinder
import Canon.TemperleyLieb.JonesWenzl
import Canon.WRT.BandedPoints

/-!
# Coloured graphs that end in banded points

A strand of colour `c` stands for `c` parallel strands with the Jones–Wenzl idempotent `f_c` put in,
a combination of planar diagrams.  So a 3-manifold with a graph that ends in the coloured points of
its boundary is a combination of 3-manifolds with tangles: a cylinder over the boundary is glued on,
and flat pictures of the diagrams are drawn over the points.  Blanchet, Habegger, Masbaum and Vogel
divide these combinations by the left radical of the form `⟨M ∪ -M'⟩`.

## Main definitions

* `WRT.IsFlatDiagram D B`: the set `B` is a flat picture of the diagram `D`.
* `WRT.PointFilling.IsInsertion F D G`: the 3-manifold with a tangle `G` is `F` with the diagrams
  `D` put in at the points.
* `WRT.PointFilling.IsExpansion A F x`: the combination `x` is `F` with the idempotents put in.
* `WRT.ColouredStateSpace p A P`: the combinations of such expansions modulo the left radical.
-/

open scoped Manifold ContDiff
open BordismB Set
open TemperleyLiebB (Diagram TL jonesWenzl)

set_option maxSynthPendingDepth 3

noncomputable section

namespace WRT

/-- The framed points in which a picture of a diagram with `n + n` boundary points ends: the strands
of a cable of `n` strands on the two edges of the strip `ℝ × [0, 1]`, directed as its boundary. -/
def stripEnd (n : ℕ) (a : Fin n ⊕ Fin n) (t : ℝ) : ℝ × ℝ :=
  a.elim (fun k => (Skein.cableStrand n k t, 1)) fun k => (Skein.cableStrand n k (-t), 0)

/-- The set `B` is a **flat picture of the diagram `D`**: disjoint bands in the square
`[-1, 1] × [0, 1]`, straight near the edges, which join the strands of the cables on the edges as
`D` pairs its boundary points. -/
structure IsFlatDiagram {n : ℕ} (D : Diagram n n) (B : Set (ℝ × ℝ)) : Prop where
  /-- The bands are a framed tangle of the strip which ends in the strands. -/
  isDirectedRelLink : Skein.IsDirectedRelLink 𝓘(ℝ, ℝ × ℝ) (univ ×ˢ Icc 0 1)
    (fun j => stripEnd n (finSumFinEquiv.symm j)) B
  /-- The bands lie in the square. -/
  subset : B ⊆ Ioo (-1) 1 ×ˢ univ
  /-- Near the edges the bands are straight. -/
  straight : ∃ ε > 0, ∀ q : ℝ × ℝ, q.2 ∈ Icc 0 ε ∪ Icc (1 - ε) 1 →
    (q ∈ B ↔ ∃ k, ∃ t ∈ Icc (-1 : ℝ) 1, q.1 = Skein.cableStrand n k t)
  /-- A band joins two strands which the diagram pairs. -/
  paired : ∀ x ∈ B, ∃ a, ∀ b, stripEnd n b 0 ∈ connectedComponentIn B x ↔ b = a ∨ b = D.1 a

namespace PointFilling

variable {S : ExtendedSurface} {P : BandedPoints S}

/-- The 3-manifold with a tangle `G` is `F` **with the diagrams `D` put in at the points**: a
cylinder over the surface is glued to `F`, and the tangle of `F` is continued by a flat picture of
the diagram `D i` over the interval of each banded point `i`. -/
def IsInsertion (F : PointFilling P) (D : ∀ i, Diagram (P.colour i) (P.colour i))
    (G : PointFilling P) : Prop :=
  ∃ (X : ExtendedBordismB F.1.1 S) (j₁ : F.2.1.toBordismB.carrier → X.toBordismB.carrier)
    (j₂ : (cylinder S.surface).carrier → X.toBordismB.carrier) (B : Fin P.count → Set (ℝ × ℝ))
    (L : {L : Set X.toBordismB.carrier // P.IsTangle X.toBordismB.outCollar L}),
    F.2.1.IsGluing (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian) X j₁ j₂ ∧
    (∀ i, IsFlatDiagram (D i) (B i)) ∧
    L.1 = j₁ '' F.2.2.1 ∪ ⋃ i, (fun q : ℝ × ℝ => j₂ ((cylinderDiffeomorph S.surface).symm
      (projIcc 0 1 zero_le_one q.2, P.interval i q.1))) '' B i ∧
    G = ⟨F.1, X, L⟩

/-- The combination `x` of 3-manifolds with tangles is `F` **with the Jones–Wenzl idempotents put in
at the points**, each expanded as a combination of diagrams.

See more: gilmer-masbaum-integral-lattices-tqft p.5 -/
def IsExpansion (A : ℂˣ) (F : PointFilling P) (x : PointFilling P →₀ ℂ) : Prop :=
  ∃ G : (∀ i, Diagram (P.colour i) (P.colour i)) → PointFilling P, (∀ D, F.IsInsertion D (G D)) ∧
    x = ∑ D, Finsupp.single (G D) (∏ i, (TL.basis ℂ (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)
      (P.colour i)).repr (jonesWenzl ℂ _ (P.colour i)) (D i))

end PointFilling

variable (p : ℕ) (A : ℂˣ) {S : ExtendedSurface} (P : BandedPoints S)

/-- The combinations of 3-manifolds with graphs that end in the coloured points, expanded as
combinations of 3-manifolds with tangles. -/
def colouredSpan : Submodule ℂ (PointFilling P →₀ ℂ) :=
  Submodule.span ℂ {x | ∃ F : PointFilling P, F.IsExpansion A x}

/-- The left radical of the form `⟨M, M'⟩ = θ_p (M ∪ -M')` on these combinations. -/
def colouredRadical : Submodule ℂ (colouredSpan A P) where
  carrier := {x | ∀ v : PointFilling P → PointFilling P → ℂ,
    (∀ F G : PointFilling P, F.IsGluedValue p A G.2.1.reverse G.2.2.1 (v F G)) →
      ∀ y ∈ colouredSpan A P,
        (x.1.sum fun F c => y.sum fun G d => c * (starRingEnd ℂ d * v F G)) = 0}
  zero_mem' := fun v _ y _ => Finsupp.sum_zero_index
  add_mem' := fun {x x'} hx hx' v hv y hy => by
    rw [Submodule.coe_add, Finsupp.sum_add_index' (fun F => by simp) fun F c c' => by
      simp only [add_mul, Finsupp.sum_add], hx v hv y hy, hx' v hv y hy, add_zero]
  smul_mem' := fun r x hx v hv y hy => by
    rw [Submodule.coe_smul, Finsupp.sum_smul_index' fun F => by simp]
    simp only [smul_eq_mul, mul_assoc, ← Finsupp.mul_sum]
    have h := hx v hv y hy
    simp only [← Finsupp.mul_sum] at h
    rw [h, mul_zero]

/-- The complex vector space `V_p` of a surface with coloured points **as a quotient of coloured
graphs**: the combinations of 3-manifolds with graphs that end in the points, modulo the left
radical of the form `⟨M, M'⟩ = θ_p (M ∪ -M')`.  For odd `p ≥ 3`, a primitive `2p`-th root of unity
`A` and colours at most `p - 2` it is `WRT.PointStateSpace`, by
`Checks.ColouredGraphs.exists_linearEquiv_colouredStateSpace`.

See more: gilmer-masbaum-integral-lattices-tqft p.6 -/
def ColouredStateSpace : Type 1 :=
  colouredSpan A P ⧸ colouredRadical p A P
deriving AddCommGroup, Module ℂ

end WRT
