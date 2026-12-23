/-
A kink pattern of the plane pictures of two marked shadows is a first move.
-/
import Canon.Lemmas.Skein.MarkedReidemeister.EventChange

/-!
# A kink of the pictures is a first move of the marked shadows

In the situation of `Skein.Fibred.IsEventChange` (two marked shadows which differ only over a
round disc of a chart, shown there by two systems of plane curves), suppose that the disc meets
the pictures in one arc, on which one picture is injective and the other has exactly one double
point (`Diagram.IsKinkPair`).  Then the two marked diagrams differ by a first move.

* `Skein.Fibred.IsEventChange.addsKink`: the second diagram is the first with a kink added.
* `Skein.Fibred.IsEventChange.isMove1`: the first move, in either direction.
-/

open scoped ContDiff Topology Manifold
open Set Filter

namespace Skein.Fibred

open Diagram PlaneDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] {n : ℕ}
  {o : Manifold.Orientation I M} {p : M → F}
  {e e₁ : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {ψ ψ₁ : EuclideanSpace ℝ (Fin 3) → M} {γ₁ γ₂ : Fin n → ℝ → M}
  {D₁ D₂ : MarkedDiagram J F n} {P₁ P₂ : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)}
  {x₀ : EuclideanSpace ℝ (Fin 2)} {R : ℝ}

/-- **A kink pattern of the pictures adds a kink to the marked shadow.**  If the round disc
meets the two pictures in the arc `[a, b]` of the `i`-th circle, on which the first picture is
injective and the second has exactly one double point, at the parameters `z.1 < z.2`, then the
second marked diagram is the first with a kink added inside the disc of the chart `e₁`. -/
theorem IsEventChange.addsKink {i : Fin n} {a b : ℝ} {z : ℝ × ℝ}
    (h : IsEventChange o p e ψ e₁ ψ₁ γ₁ γ₂ D₁ D₂ P₁ P₂ x₀ R (OnArc i a b) (InArc i a b))
    (hk : IsKinkPair P₁ P₂ i a b z) : D₁.AddsKink D₂ e₁ i a b z.1 z.2 := by
  have hC : ∀ u ∈ Icc a b, OnArc i a b i u := fun u hu => onArc_of_mem hu
  have hz₁ : z.1 ∈ Icc a b := Ioo_subset_Icc_self hk.mem₁
  have hz₂ : z.2 ∈ Icc a b := Ioo_subset_Icc_self hk.mem₂
  have hz : P₂ i z.1 = P₂ i z.2 := (hk.eq_iff z.1 hz₁ z.2 hz₂ hk.lt).2 ⟨rfl, rfl⟩
  refine ⟨h.isDiscChart, fun l u hu => h.off hu, h.mem_disc_left, h.mem_disc_right, ?_, ?_⟩
  · rw [h.arcSelfMeet_left hC]
    refine Set.eq_empty_iff_forall_notMem.2 fun q hq => ?_
    obtain ⟨h1, h2, h3, h4⟩ := hq
    exact h3 (hk.injOn h1 h2 h4)
  · rw [h.arcSelfMeet_right hC]
    ext q
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      rcases lt_or_gt_of_ne h3 with hlt | hlt
      · obtain ⟨e1, e2⟩ := (hk.eq_iff q.1 h1 q.2 h2 hlt).1 h4
        exact Or.inl (Prod.ext e1 e2)
      · obtain ⟨e1, e2⟩ := (hk.eq_iff q.2 h2 q.1 h1 hlt).1 h4.symm
        exact Or.inr (Prod.ext e2 e1)
    · rintro (rfl | rfl)
      · exact ⟨hz₁, hz₂, hk.lt.ne, hz⟩
      · exact ⟨hz₂, hz₁, hk.lt.ne', hz.symm⟩

/-- A kink pattern of the pictures is a first move of the marked shadows, in either
direction. -/
theorem IsEventChange.isMove1 {i : Fin n} {a b : ℝ} {z : ℝ × ℝ}
    (h : IsEventChange o p e ψ e₁ ψ₁ γ₁ γ₂ D₁ D₂ P₁ P₂ x₀ R (OnArc i a b) (InArc i a b))
    (hk : IsKinkPair P₁ P₂ i a b z ∨ IsKinkPair P₂ P₁ i a b z) : D₁.IsMove1 D₂ := by
  rcases hk with hk | hk
  · exact Or.inl ⟨e₁, i, a, b, z.1, z.2, h.addsKink hk⟩
  · exact Or.inr ⟨e₁, i, a, b, z.1, z.2, h.symm.addsKink hk⟩

end Skein.Fibred
