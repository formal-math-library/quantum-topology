/-
Exact fields that differ from the field of a plug in the handles only.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Current
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Growing
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineLength

/-!
# Variants of the field of a plug

The solutions for a large perturbation are known if the lines of its field are. We need this for the
fields of a plug and for fields with other handles.

## Main definitions

* `SeibergWitten.HeegaardPlug.PlugField.outside`: the lines outside the plug.
* `SeibergWitten.HeegaardPlug.PlugField.middle`: a set without handles.
* `SeibergWitten.HeegaardPlug.PlugField.IsVariant`: fields whose lines through the plug are known.
-/

open Filter Manifold MeasureTheory Set Topology
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug.PlugField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  (F : PlugField o ι a b c thin T L)

/-- The lines outside the plug. -/
def outside : Set M := F.back '' (univ ×ˢ Ioo (5 / 2) (T + 1 / 2))

/-- The pages in the middle of the plug, the lines outside the plug, and a tube about the short
orbit. -/
def middle : Set M :=
  F.page '' (F.page.source ∩ {q | q.2 ∈ Ioo (5 / 4) (7 / 4)}) ∪ F.outside ∪
    F.short '' {p | ‖p.2‖ ≤ F.short.radius / 2}

/-- The exact field `G` is equal to the field `F` of the plug off a closed set `A` that contains the
handles, and it has the same zeros. A trajectory of `G` that never leaves the plug, and is not the
short orbit, runs from a zero of a curve `a` to one of a curve `b`, and passes the middle of the
plug in a common point of the curves. The integral of the one-form is that of `F` up to `μ`, and
along each line outside the plug it is more than `E`. -/
structure IsVariant (A : Set M) (G : ExactField o) (E μ : ℝ) : Prop where
  isClosed : IsClosed A
  handles_subset : F.handles ⊆ A
  disjoint : Disjoint A F.middle
  isProductAt_page (q : S × ℝ) (hq : q ∈ F.page.source) (ht : q.2 ∈ Ioo (5 / 4) (7 / 4)) :
    F.toExactField.IsProductAt F.height F.page q
  frame_eq (x : M) (hx : x ∉ A) (k : Fin 3) : G.frame k x = F.frame k x
  form_eq (x : M) (hx : x ∉ A) : G.form x = F.form x
  hasMildZeros : G.HasMildZeros
  isSimpleZero_lower (i : Fin g) : G.IsSimpleZero (-1) (F.lower i 0)
  isSimpleZero_upper (i : Fin g) : G.IsSimpleZero 1 (F.upper i 0)
  eq_of_field_eq_zero (x : M) (hx : G.field x = 0) : ∃ i, x = F.lower i 0 ∨ x = F.upper i 0
  injective_zero : Function.Injective (Sum.elim (fun i => F.lower i 0) fun i => F.upper i 0)
  lt_integral (w : ℂ) : E < ∫ t in (5 / 2)..(T + 1 / 2), F.density (F.back (w, t))
  integral_short : ∫ t in (0 : ℝ)..1, F.density (F.short (t, 0)) = 1
  exists_mem_range (γ : ℝ → M) (hγ : G.IsTrajectory γ) (h0 : G.field (γ 0) ≠ 0)
    (h : ∀ t, γ t ∉ F.outside) (hs : ∀ t, F.winding (γ t) ≠ 0) :
    ∃ i j, ∃ p ∈ range (a i) ∩ range (b j), F.page (p, 3 / 2) ∈ range γ ∧
      (∀ q ∈ F.page.source, q.2 ∈ Ioo (5 / 4) (7 / 4) → F.page q ∈ range γ → q.1 = p) ∧
      Tendsto γ atBot (𝓝 (F.lower i 0)) ∧ Tendsto γ atTop (𝓝 (F.upper j 0)) ∧
      |(∫ t, G.density (γ t)) - F.lineLength p| ≤ μ

end SeibergWitten.HeegaardPlug.PlugField
