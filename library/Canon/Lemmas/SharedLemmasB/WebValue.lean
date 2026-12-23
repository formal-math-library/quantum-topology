/-
The value of the class of a graph and the trace of a web.
-/
import Canon.Lemmas.Skein.SLnWeb.WebTrace

/-!
# The value of a graph and the trace of a web

The value of the class of a graph at a representation uses paths from the base point to all points
of the space. It is the trace of the web that represents the class, with any paths to the vertices
and the circles of the web.

* `SharedLemmasB.graphValue_mk_eq_webTrace`: the two agree.
* `SharedLemmasB.eq_graphValue`: the value is the only function of classes that gives the traces.
-/

universe u v

open Skein Skein.SLnWeb
open scoped MatrixGroups

namespace SharedLemmasB

variable {K : Type v} [CommRing K] {n : ℕ} {X : Type u} [TopologicalSpace X] {x₀ : X}
  (c : ∀ x : X, Path.Homotopic.Quotient x₀ x)

/-- The value of the class of a graph is the trace of the web. -/
theorem graphValue_mk_eq_webTrace (D : GraphRep X n) (α : D.BasePaths x₀)
    (ρ : FundamentalGroup.Concat X x₀ →* SL(n, K)) :
    graphValue c (Quot.mk _ D) ρ = D.webTrace α ρ :=
  (webTrace_eq_evalMap c D α ρ).symm

/-- The value is the only function of the classes of graphs that gives the traces of the webs. -/
theorem eq_graphValue (ρ : FundamentalGroup.Concat X x₀ →* SL(n, K)) {F : GraphIn X n → K}
    (h : ∀ (D : GraphRep X n) (α : D.BasePaths x₀), F (Quot.mk _ D) = D.webTrace α ρ) :
    F = fun a => graphValue c a ρ := by
  funext a
  induction a using Quot.ind with
  | mk D =>
    let α : D.BasePaths x₀ := ⟨fun _ => (c _).out, fun _ => (c _).out⟩
    exact (h D α).trans (graphValue_mk_eq_webTrace c D α ρ).symm

end SharedLemmasB
