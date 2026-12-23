/-
The logarithm of the series of rings with free legs.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.BeadedLink.ConnectedPart
import Canon.Lemmas.SkeinStructure.LoopExpansion.BeadedLink.GroupLike

/-!
# The series of rings as an exponential of connected marked diagrams

When the splittings send a series on the pieces of the rings to its square, the marked closure
with free legs at the rings is the exponential of a series whose part from each degree on the
pieces is a combination, with coefficients that are the same in all degrees, of series of connected
marked diagrams of that degree.

## Main definitions

* `SkeinStructure.LoopExpansion.connectedTerm k hc P y`: the connected parts.

## Main results

* `SkeinStructure.LoopExpansion.connectedTerm_mem`: they are connected marked diagrams.
* `SkeinStructure.LoopExpansion.component_log_freeSeries`: their sum is the logarithm.
-/

noncomputable section

open Jacobi Finset

namespace SkeinStructure.LoopExpansion

open Beads ColouredPrimitive

variable (k : Type*) [Field k] [CharZero k] {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {c : Fin m → List ι} (hc : IsCutting c) (P : ι → k)
  {y : ℕ → TangleSpace k fun _ : ι => SiteKind.interval}
  (hy : ∀ j, y j ∈ TangleSpace.degreePart k _ j)

variable (y) in
/-- The connected part of the series with free legs from the degree `j` on the pieces, for
`j > 0`. -/
def connectedTerm (j : ℕ) : ℕ → TangleSpace k (withColour fun _ : Fin m => SiteKind.asterisk) :=
  if j = 0 then 0 else fun d => TangleSpace.keepConnected k _ (freeTerm k hc P y j d)

/-- There is none from degree `0`. -/
@[simp]
theorem connectedTerm_zero : connectedTerm k hc P y 0 = 0 :=
  if_pos rfl

include hy in
/-- **The connected parts are combinations of connected marked diagrams.** -/
theorem connectedTerm_mem {M : Set (PowerSeries k)} (h1 : 1 ∈ M)
    (hM : ∀ t, PowerSeries.rescale (P t) (PowerSeries.exp k) ∈ M) (j : ℕ) :
    connectedTerm k hc P y j ∈
      connectedMarkedSpan k (fun _ : Fin m => SiteKind.asterisk) M j := by
  rw [connectedTerm]
  split_ifs
  · exact Submodule.zero_mem _
  · exact keepConnected_mem_connectedMarkedSpan withColour_asterisk_eq
      (freeTerm_mem_markedSpan k hc P hy h1 hM j)

/-- **The logarithm is the sum of the connected parts.** -/
theorem component_log_freeSeries (h0 : y 0 = TangleSpace.of k _ (TangleDiagram.empty ι))
    (hys : IsSplitSquare k y) (d : ℕ) :
    GradedCompletion.component _ d (GradedCompletion.log (freeSeries k hc P hy)) =
      ∑ j ∈ range (d + 1), connectedTerm k hc P y j d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [GradedCompletion.component_zero_log, Finset.sum_range_one, connectedTerm_zero]
    rfl
  rw [component_log_eq_keepConnected withColour_asterisk_eq
    (component_zero_freeSeries k hc P hy h0) (splitDouble_component_freeSeries k hc P hy hys) hd,
    component_freeSeries, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [connectedTerm_zero, freeTerm_zero k hc P h0 hd, map_zero]
    rfl
  · rw [connectedTerm, if_neg hj.ne']

end SkeinStructure.LoopExpansion

end
