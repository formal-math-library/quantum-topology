import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.InnerRuns
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.MoveWindows
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.MoveColumn

/-!
# The column of a step of a local isotopy

A little larger than a disc outside which a local isotopy rests there is a column that is an
isotopy window, over which no crossing is added, every component leaves and no further edge stays,
and through which both slices run between the same points.

## Main results

* `LinkCobordism.IsLocalIsotopyPiece.exists_stepColumn`.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon.LinkCobordism

variable {L₀ L₁ L L' : Link} {T : LinkCobordism L₀ L₁} {a b : ℝ} {D D' : LinkDiagram}
  {c : ℝ × ℝ} {r₀ : ℝ}

/-- The closed disc of a larger radius holds the smaller open one. -/
private theorem openRoundDisc_subset {r : ℝ} (hr : |r₀| < r) :
    openRoundDisc c r₀ ⊆ openRoundDisc c r := fun x (hx : _ < r₀ ^ 2) => by
  show _ < r ^ 2
  nlinarith [sq_abs r₀, abs_nonneg r₀]

/-- A column a little larger than the disc of a local isotopy, with what the two drawings and the
two slices have over it. -/
theorem IsLocalIsotopyPiece.exists_stepColumn (hr₀ : r₀ ≠ 0)
    (h : T.IsLocalIsotopyPiece a b L L' (openRoundDisc c r₀)) (hb : T.IsSliceAt b L')
    (V : D.Drawing L) (V' : D'.Drawing L')
    (hwin : ∀ ρ, |r₀| < ρ → ∃ r ∈ Ioo |r₀| ρ, T.IsColumn c r a b ∧ T.IsIsotopyWindow c r a b ∧
      (∀ x, V.crossingPoint x ∈ roundDisc c r → V.crossingPoint x ∈ openRoundDisc c r₀) ∧
      ∀ x, V'.crossingPoint x ∈ roundDisc c r → V'.crossingPoint x ∈ openRoundDisc c r₀) :
    ∃ (r : ℝ) (γ : T.Sweep a b L L'),
      openRoundDisc c r₀ ⊆ openRoundDisc c r ∧ T.IsColumn c r a b ∧
        T.IsIsotopyWindow c r a b ∧
      (∀ t ∈ Icc a b, ∀ z, (z 0, z 1) ∉ openRoundDisc c r →
        ((z, t) ∈ T.carrier ↔ z ∈ L.image)) ∧
      ((∀ x, V.crossingPoint x ∈ openRoundDisc c r → V.crossingPoint x ∈ openRoundDisc c r₀) ∧
        ∀ x, V'.crossingPoint x ∈ openRoundDisc c r → V'.crossingPoint x ∈ openRoundDisc c r₀) ∧
      ((∀ i, ∃ u, L.shadow i u ∉ roundDisc c r) ∧ ∀ i, ∃ u, L'.shadow i u ∉ roundDisc c r) ∧
      ((∀ x, V.EdgeInside x (openRoundDisc c r) →
          V.EdgeInside x (closure (openRoundDisc c r₀))) ∧
        ∀ x, V'.EdgeInside x (openRoundDisc c r) →
          V'.EdgeInside x (closure (openRoundDisc c r₀))) ∧
      (∀ x y, x ≠ y → (L'.RunsThrough (openRoundDisc c r) x y ↔
        L.RunsThrough (openRoundDisc c r) x y)) ∧
      ∀ i z, (z 0, z 1) ∉ openRoundDisc c r₀ →
        (z ∈ range (L'.curve (γ.final i)) ↔ z ∈ range (L.curve i)) := by
  obtain ⟨ρ, hρ, hev⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    ((eventually_leaves hr₀ V h.1).and
      (eventually_leaves hr₀ V' (h.exists_shadow_notMem subset_closure h.1)))
  obtain ⟨r, hr, hcol, hwindow, hB, hB'⟩ := hwin ρ hρ
  obtain ⟨hV, hV'⟩ := hev hr
  obtain ⟨-, γ, hγ⟩ := h
  have hsub := openRoundDisc_subset (c := c) hr.1
  have hout : ∀ {z : ℝ × ℝ}, z ∉ openRoundDisc c r → z ∉ openRoundDisc c r₀ :=
    fun hz hz' => hz (hsub hz')
  have hclosed : openRoundDisc c r ⊆ roundDisc c r := fun x hx => le_of_lt (α := ℝ) hx
  exact ⟨r, γ, hsub, hcol, hwindow,
    fun t ht z hz => (γ.mem_iff_of_sdiff_eq hγ ht (hout hz)).1,
    ⟨fun x hx => hB x (hclosed hx), fun x hx => hB' x (hclosed hx)⟩, ⟨hV.1, hV'.1⟩,
    ⟨fun x hx => hV.2 x fun p hp => hclosed (hx p hp),
      fun x hx => hV'.2 x fun p hp => hclosed (hx p hp)⟩,
    fun x y hxy => γ.runsThrough_iff (fun τ hτ z hz => (γ.mem_iff_of_sdiff_eq hγ hτ (hout hz)).2)
      (fun τ hτ => hcol.radialSpeed_ne_zero hτ (γ.isSliceAt τ hτ)) hxy,
    fun i z hz => γ.mem_range_final_of_sdiff_eq hγ hb hz i⟩

end Canon.LinkCobordism

end
