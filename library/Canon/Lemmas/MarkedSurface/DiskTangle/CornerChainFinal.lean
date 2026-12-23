/-
The chain of star moves at a marked corner of a sweep: the statement without a chart.
-/
import Canon.Lemmas.MarkedSurface.DiskTangle.CornerChain
import Canon.Lemmas.MarkedSurface.DiskTangle.CornerChartExists
import Canon.Lemmas.MarkedSurface.DiskTangle.StarChart

/-!
# The chain at a marked corner

`MarkedSurface.IsSweep.exists_corner_chain`: at a marked corner of a sweep the first arc is
turned past the rays of the rest of the diagram that start into the lens at the corner, one ray
at a time.  The chart at the corner comes from `MarkedSurface.IsSweep.exists_star_chart`, the
chain in the chart from `MarkedSurface.IsSweep.exists_corner_chain_of_isCornerChart`.
-/

open Set Topology

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [T2Space S] {M : Set S}

/-- **The chain at a marked corner.**  At a marked corner `a` of a sweep the arc `α` is turned
past the rays of `K₀` that start into the lens at `a`, one ray at a time, until it leaves `a`
next to `β`.  Each step replaces an initial piece `τ` of the current arc `α'`, from `a` to `c`,
by an arc `τ'` from `a` to `c`; the two bound a small lens `T` that meets the rest of the
diagram exactly in the initial piece `ρ` of one ray of `K₀`, which leaves `T` through `τ'`.  The
statement is an induction principle: a property `P` of arcs that holds for `α` and is kept by
every such step holds for an arc `α₁` that bounds with `β` a lens `B₁` in `B` which nothing of
`K₀` enters at `a`. -/
theorem IsSweep.exists_corner_chain {B K₀ α β : Set S} {a b : S}
    (h : IsSweep M B K₀ α β a b) (ha : a ∈ M) (P : Set S → Prop) (h0 : P α)
    (hstep : ∀ (α' T τ τ' ρ : Set S) (c y : S), P α' → τ ⊆ α' → c ∈ α' →
      IsSweep M T (K₀ ∪ (α' \ τ) ∪ {c}) τ τ' a c → Jordan.IsArc ρ a y → ρ ⊆ K₀ → ρ ⊆ T →
      ρ ∩ (τ ∪ τ') = {a, y} → y ∈ τ' → y ≠ c → (K₀ ∪ (α' \ τ) ∪ {c}) ∩ T ⊆ ρ ∪ {c} →
      P (τ' ∪ (α' \ τ) ∪ {c})) :
    ∃ α₁ B₁ : Set S, P α₁ ∧ IsSweep M B₁ K₀ α₁ β a b ∧ B₁ ⊆ B ∧
      ∃ U ∈ 𝓝 a, K₀ ∩ B₁ ∩ U ⊆ {a} :=
  h.exists_corner_chain_of_star_chart h0 (h.exists_star_chart ha) fun _ _ _ _ _ hC =>
    h.exists_corner_chain_of_isCornerChart ha hC P h0 hstep

end MarkedSurface
