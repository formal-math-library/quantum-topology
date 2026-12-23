/-
Families of data whose monopoles lie in clusters.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Line
import Canon.Lemmas.MonopoleFloer.Lines.GradedLabels

/-!
# Families of data with clusters

For the one-forms of a family of data the stationary pairs may lie in clusters, with the same labels
for all members of the family.  Then maps between the complexes of near perturbations keep the
labels, if the errors of the levels are small against the gaps between the actions.  In torsion
classes only pairs of small values are allowed, and reducible pairs must have larger ones.

## Main definition

* `FurtherProofs.MonopoleKnot.DataPath.HasClusters`

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.HasClusters.comp`: the data at other parameters.
-/

open Manifold MonopoleFloer Set
open scoped ContDiff Manifold

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {Λ : Type*} {A : Λ → ℝ}

/-- For the one-forms over the points of `C` the stationary pairs form clusters with the labels
`lab`.  The levels have the factor `κ` and the constants `b p`.  They differ by at most `η` from the
actions, and these have gaps of size `γ`.  In torsion classes the pairs with labels have values at
most `i / 2`, and reducible pairs have values at least `4 * i`. -/
structure HasClusters (P : DataPath Y V) (C : Set V)
    (lab : GradedLabel A → Set (MonopoleFloer.Field Y)) (a κ : ℝ) (b : V → ℝ) (γ η E i : ℝ) :
    Prop where
  continuousOn : ContinuousOn b C
  isClusterLabelling {p : V} (hp : p ∈ C) :
    (P.datum p).IsClusterLabelling lab (fun _ => P.form p) κ (fun _ => b p) a η E
  transfer_mem_iff {p q : V} (hp : p ∈ C) (hq : q ∈ C) {x : MonopoleFloer.Field Y}
    (hx : IsSmoothField x) (m : GradedLabel A) : P.transfer p q x ∈ lab m ↔ x ∈ lab m
  value {p : V} (hp : p ∈ C) (hf : HasFlatConnection (P.datum p).isLocalFrameOn (P.datum p).field)
    (x : MonopoleFloer.Field Y)
    (hx : IsStationary (P.datum p).isLocalFrameOn (P.datum p).field (fun _ => (P.form p, 0)) x) :
    ((∃ m, x ∈ lab m ∧ A m.label ≤ a) → ((P.datum p).perturb (P.isTame p)).value x 0 ≤ i / 2) ∧
      (x.2 = 0 → 4 * i ≤ ((P.datum p).perturb (P.isTame p)).value x 0)
  pos : 0 < i
  exists_lt : ∃ l, a < A l
  factor_pos : 0 < κ
  gap_pos : 0 < γ
  gap (l : Λ) (hl : A l ≤ a) : A l + γ ≤ a ∧ ∀ l', A l' < A l + γ → A l' ≤ A l
  error_le : 10 * η ≤ γ
  error_le_one : 2 * η ≤ 1
  factor_le : κ * (200 + 20 * Real.pi ^ 2) ≤ γ
  le_energy : 256 * ((|a| + 4) / κ) + 256 ≤ E

namespace HasClusters

variable {P : DataPath Y V} {C : Set V} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)}
  {a κ γ η E i : ℝ} {b : V → ℝ} (h : P.HasClusters C lab a κ b γ η E i)
include h

/-- **Other parameters**: the data at the points `σ t`. -/
theorem comp {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {σ : W → V}
    (hσ : ContDiff ℝ ∞ σ) {C' : Set W} (hC : MapsTo σ C' C) :
    (P.comp hσ).HasClusters C' lab a κ (b ∘ σ) γ η E i where
  __ := h
  continuousOn := h.continuousOn.comp hσ.continuous.continuousOn hC
  isClusterLabelling hp := h.isClusterLabelling (hC hp)
  transfer_mem_iff hp hq _ hx m := h.transfer_mem_iff (hC hp) (hC hq) hx m
  value hp := h.value (hC hp)

/-- Fewer points. -/
theorem mono {C' : Set V} (hC : C' ⊆ C) : P.HasClusters C' lab a κ b γ η E i where
  __ := h
  continuousOn := h.continuousOn.mono hC
  isClusterLabelling hp := h.isClusterLabelling (hC hp)
  transfer_mem_iff hp hq := h.transfer_mem_iff (hC hp) (hC hq)
  value hp := h.value (hC hp)

end HasClusters

end FurtherProofs.MonopoleKnot.DataPath
