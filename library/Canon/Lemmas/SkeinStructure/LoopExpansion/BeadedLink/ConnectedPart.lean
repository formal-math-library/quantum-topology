/-
Connected parts of the spans of marked diagrams.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.BeadedLink.ExpandProduct
import Canon.Lemmas.SkeinStructure.LoopExpansion.BeadedLink.Unsymmetrise

/-!
# The connected part of a combination of marked diagrams

On plain colours the projection on the connected diagrams sends the span of the series of marked
diagrams of one degree to the span of those of the connected ones among them.  There are none of
degree `0`, and a connected diagram of degree `δ` has at least `δ - 1` trivalent vertices.

## Main definitions

* `SkeinStructure.LoopExpansion.Beads.connectedMarkedSpan k κ M δ`: the span of the series of the
  connected diagrams of degree `δ` with marks in `M`.

## Main results

* `SkeinStructure.LoopExpansion.Beads.keepConnected_mem_connectedMarkedSpan`: the projection.
* `SkeinStructure.LoopExpansion.Beads.connectedMarkedSpan_zero`: nothing in degree `0`.
* `SkeinStructure.LoopExpansion.Beads.eq_zero_of_mem_connectedMarkedSpan`: nothing below `δ`.
-/

noncomputable section

open Jacobi Jacobi.Diagram Jacobi.TangleDiagram

namespace SkeinStructure.LoopExpansion.Beads

variable {S : Type} (k : Type*) [CommRing k] (κ : S → SiteKind)

/-- The span of the series of the connected diagrams of degree `δ` with marks in `M`. -/
def connectedMarkedSpan (M : Set (PowerSeries k)) (δ : ℕ) :
    Submodule k (ℕ → TangleSpace k (withColour κ)) :=
  Submodule.span k {F | ∃ (D : TangleDiagram S) (f : HalfEdge D.V D.L → PowerSeries k),
    D.graph.Connected ∧ D.degree = δ ∧ (∀ h, f h ∈ M) ∧ F = expand k κ D f}

variable {k κ} {M : Set (PowerSeries k)} {δ : ℕ}

/-- A connected marked diagram lies in the span. -/
theorem expand_mem_connectedMarkedSpan {D : TangleDiagram S}
    {f : HalfEdge D.V D.L → PowerSeries k} (hD : D.graph.Connected) (hf : ∀ h, f h ∈ M) :
    expand k κ D f ∈ connectedMarkedSpan k κ M D.degree :=
  Submodule.subset_span ⟨D, f, hD, rfl, hf, rfl⟩

/-- **The connected part of a combination of marked diagrams** is a combination of the connected
ones, on plain colours. -/
theorem keepConnected_mem_connectedMarkedSpan
    (hp : ∀ t, withColour κ t = SiteKind.asterisk) {y : ℕ → TangleSpace k (withColour κ)}
    (hy : y ∈ markedSpan k κ M δ) :
    (fun d => TangleSpace.keepConnected k (withColour κ) (y d)) ∈
      connectedMarkedSpan k κ M δ := by
  classical
  refine Submodule.span_le (p := (connectedMarkedSpan k κ M δ).comap
    ((TangleSpace.keepConnected k (withColour κ)).compLeft ℕ)) |>.2 ?_ hy
  rintro _ ⟨D, f, hd, hf, rfl⟩
  subst hd
  have e : (TangleSpace.keepConnected k (withColour κ)).compLeft ℕ (expand k κ D f) =
      if D.graph.Connected then expand k κ D f else 0 := funext fun d => by
    rw [LinearMap.compLeft_apply, Function.comp_apply, keepConnected_expand k κ hp]
    split_ifs <;> rfl
  rw [SetLike.mem_coe, Submodule.mem_comap, e]
  split_ifs with hc
  · exact expand_mem_connectedMarkedSpan hc hf
  · exact Submodule.zero_mem _

/-- **No connected diagram has degree `0`.** -/
theorem connectedMarkedSpan_zero : connectedMarkedSpan k κ M 0 = ⊥ := by
  refine eq_bot_iff.2 (Submodule.span_le.2 ?_)
  rintro _ ⟨D, f, hc, hd, -, -⟩
  exfalso
  obtain ⟨a⟩ := hc.1
  have h2 := D.two_dvd_card
  have h3 : 0 < Fintype.card D.V + Fintype.card D.L := by
    rw [← Fintype.card_sum]
    exact Fintype.card_pos_iff.2 ⟨a⟩
  rw [TangleDiagram.degree] at hd
  omega

/-- A combination of connected diagrams of degree `δ` has nothing below that degree. -/
theorem eq_zero_of_mem_connectedMarkedSpan {y : ℕ → TangleSpace k (withColour κ)}
    (hy : y ∈ connectedMarkedSpan k κ M δ) {d : ℕ} (hd : d < δ) : y d = 0 := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, f, -, rfl, -, rfl⟩ := hx
    exact expand_eq_zero_of_lt k κ D f hd
  | zero => rfl
  | add x z _ _ hx hz => rw [Pi.add_apply, hx, hz, add_zero]
  | smul c x _ hx => rw [Pi.smul_apply, hx, smul_zero]

end SkeinStructure.LoopExpansion.Beads

end
