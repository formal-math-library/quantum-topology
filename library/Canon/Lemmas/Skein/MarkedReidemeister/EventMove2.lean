/-
A bigon pattern of the plane pictures of two marked shadows is a signed second move.
-/
import Canon.Lemmas.Skein.MarkedReidemeister.Basic
import Canon.Lemmas.Skein.MarkedReidemeister.EventChange

/-!
# A bigon of the pictures is a signed second move of the marked shadows

In the situation of `Skein.Fibred.IsEventChange` (two marked shadows which differ only over a
round disc of a chart, shown there by two systems of plane curves), suppose that the disc meets
the pictures in two arcs which are disjoint in one picture and meet in exactly two points, of
opposite senses, in the other (`Diagram.IsBigonPair`), and that one of the two arcs is higher
than the other in the fibre chart.  Then the two marked diagrams differ by a second move whose
two vertices have opposite signs.

* `Skein.Fibred.IsEventChange.addsBigon`: if the first arc is the higher one in the second
  system, the second diagram is the first with the first arc pushed over the second.
* `Skein.Fibred.IsEventChange.isSignedMove2`: the signed second move, in either direction and
  with either arc the higher one.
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

/-- **A bigon pattern of the pictures pushes one arc of the marked shadow over the other.**  If
the round disc meets the two pictures in the arcs `[a, b]` of the `i`-th circle and `[a', b']`
of the `j`-th circle, which are disjoint in the first picture and meet in the second exactly at
the pairs of parameters `z₁` and `z₂`, with opposite senses, and if in the second system the
first arc is higher than the second in the fibre chart, then the second marked diagram is the
first with the first arc pushed over the second inside the disc of the chart `e₁`, and its two
new vertices have opposite signs. -/
theorem IsEventChange.addsBigon {i j : Fin n} {a b a' b' : ℝ} {z₁ z₂ : ℝ × ℝ}
    (h : IsEventChange o p e ψ e₁ ψ₁ γ₁ γ₂ D₁ D₂ P₁ P₂ x₀ R
      (fun l u => OnArc i a b l u ∨ OnArc j a' b' l u)
      (fun l u => InArc i a b l u ∨ InArc j a' b' l u))
    (hb : IsBigonPair P₁ P₂ i j a b a' b' z₁ z₂)
    (hh : ∀ u ∈ Icc a b, ∀ v ∈ Icc a' b',
      chartHeight ψ (γ₂ j v) < chartHeight ψ (γ₂ i u)) :
    D₁.AddsBigon D₂ e₁ i j a b a' b' z₁ z₂ ∧ D₂.OppositeSigns i j z₁ z₂ := by
  have hC₁ : ∀ u ∈ Icc a b, OnArc i a b i u ∨ OnArc j a' b' i u := fun u hu =>
    Or.inl (onArc_of_mem hu)
  have hC₂ : ∀ u ∈ Icc a' b', OnArc i a b j u ∨ OnArc j a' b' j u := fun u hu =>
    Or.inr (onArc_of_mem hu)
  have hO₁ : ∀ u ∈ Ioo a b, InArc i a b i u ∨ InArc j a' b' i u := fun u hu =>
    Or.inl (inArc_of_mem hu)
  have hO₂ : ∀ u ∈ Ioo a' b', InArc i a b j u ∨ InArc j a' b' j u := fun u hu =>
    Or.inr (inArc_of_mem hu)
  -- the two common points of the arcs of the second picture
  have hm₁ : z₁.1 ∈ Icc a b ∧ z₁.2 ∈ Icc a' b' :=
    ⟨Ioo_subset_Icc_self hb.mem₁.1, Ioo_subset_Icc_self hb.mem₁.2⟩
  have hm₂ : z₂.1 ∈ Icc a b ∧ z₂.2 ∈ Icc a' b' :=
    ⟨Ioo_subset_Icc_self hb.mem₂.1, Ioo_subset_Icc_self hb.mem₂.2⟩
  have hz₁ : P₂ i z₁.1 = P₂ j z₁.2 := (hb.eq_iff z₁.1 hm₁.1 z₁.2 hm₁.2).2 (Or.inl rfl)
  have hz₂ : P₂ i z₂.1 = P₂ j z₂.2 := (hb.eq_iff z₂.1 hm₂.1 z₂.2 hm₂.2).2 (Or.inr rfl)
  have hlt₁ := hh z₁.1 hm₁.1 z₁.2 hm₁.2
  have hlt₂ := hh z₂.1 hm₂.1 z₂.2 hm₂.2
  refine ⟨⟨h.isDiscChart, fun l u h1 h2 => h.off fun hO => hO.elim h1 h2, h.mem_disc_left,
    h.mem_disc_right, ?_, ?_, ?_, ?_, ?_, ?_, hb.ne_pair,
    h.overIn_right (hC₁ _ hm₁.1) (hC₂ _ hm₁.2) hz₁ hlt₁,
    h.overIn_right (hC₁ _ hm₂.1) (hC₂ _ hm₂.2) hz₂ hlt₂⟩, ?_⟩
  · rw [h.arcSelfMeet_left hC₁]
    refine Set.eq_empty_iff_forall_notMem.2 fun q hq => ?_
    obtain ⟨h1, h2, h3, h4⟩ := hq
    exact h3 (hb.injOn_left₁ h1 h2 h4)
  · rw [h.arcSelfMeet_left hC₂]
    refine Set.eq_empty_iff_forall_notMem.2 fun q hq => ?_
    obtain ⟨h1, h2, h3, h4⟩ := hq
    exact h3 (hb.injOn_left₂ h1 h2 h4)
  · rw [h.arcMeet_left hC₁ hC₂]
    refine Set.eq_empty_iff_forall_notMem.2 fun q hq => ?_
    obtain ⟨h1, h2, h4⟩ := hq
    exact hb.ne _ h1 _ h2 h4
  · rw [h.arcSelfMeet_right hC₁]
    refine Set.eq_empty_iff_forall_notMem.2 fun q hq => ?_
    obtain ⟨h1, h2, h3, h4⟩ := hq
    exact h3 (hb.injOn_right₁ h1 h2 h4)
  · rw [h.arcSelfMeet_right hC₂]
    refine Set.eq_empty_iff_forall_notMem.2 fun q hq => ?_
    obtain ⟨h1, h2, h3, h4⟩ := hq
    exact h3 (hb.injOn_right₂ h1 h2 h4)
  · rw [h.arcMeet_right hC₁ hC₂]
    ext q
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2, h4⟩
      exact (hb.eq_iff q.1 h1 q.2 h2).1 h4
    · rintro (rfl | rfl)
      · exact ⟨hm₁.1, hm₁.2, hz₁⟩
      · exact ⟨hm₂.1, hm₂.2, hz₂⟩
  · -- the signs of the two vertices are the signs of the two determinants
    have s₁ := h.isAhead_iff_right (hO₁ _ hb.mem₁.1) (hO₂ _ hb.mem₁.2) hz₁ hlt₁
    have s₂ := h.isAhead_iff_right (hO₁ _ hb.mem₂.1) (hO₂ _ hb.mem₂.2) hz₂ hlt₂
    have hneg := hb.planeDet_mul_neg
    unfold MarkedDiagram.OppositeSigns
    rw [s₁, s₂]
    constructor
    · intro h1 h2
      exact absurd (mul_pos h1 h2) (not_lt.2 hneg.le)
    · intro h2
      by_contra h1
      exact absurd (mul_nonneg_of_nonpos_of_nonpos (not_lt.1 h1) (not_lt.1 h2)) (not_le.2 hneg)

/-- A bigon pattern of the pictures, one of the two arcs higher than the other in the fibre
chart, is a second move of the marked shadows whose two vertices have opposite signs, in either
direction. -/
theorem IsEventChange.isSignedMove2 {i j : Fin n} {a b a' b' : ℝ} {z₁ z₂ : ℝ × ℝ}
    (h : IsEventChange o p e ψ e₁ ψ₁ γ₁ γ₂ D₁ D₂ P₁ P₂ x₀ R
      (fun l u => OnArc i a b l u ∨ OnArc j a' b' l u)
      (fun l u => InArc i a b l u ∨ InArc j a' b' l u))
    (hb : IsBigonPair P₁ P₂ i j a b a' b' z₁ z₂ ∨ IsBigonPair P₂ P₁ i j a b a' b' z₁ z₂)
    (hh : (∀ u ∈ Icc a b, ∀ v ∈ Icc a' b',
        chartHeight ψ (γ₁ j v) < chartHeight ψ (γ₁ i u) ∧
          chartHeight ψ (γ₂ j v) < chartHeight ψ (γ₂ i u)) ∨
      ∀ u ∈ Icc a b, ∀ v ∈ Icc a' b',
        chartHeight ψ (γ₁ i u) < chartHeight ψ (γ₁ j v) ∧
          chartHeight ψ (γ₂ i u) < chartHeight ψ (γ₂ j v)) :
    D₁.IsSignedMove2 D₂ := by
  -- the same situation with the two arcs exchanged
  have h' : IsEventChange o p e ψ e₁ ψ₁ γ₁ γ₂ D₁ D₂ P₁ P₂ x₀ R
      (fun l u => OnArc j a' b' l u ∨ OnArc i a b l u)
      (fun l u => InArc j a' b' l u ∨ InArc i a b l u) :=
    h.congr (fun _ _ => Or.comm) (fun _ _ => Or.comm)
  rcases hb with hb | hb <;> rcases hh with hh | hh
  · exact Or.inl ⟨e₁, i, j, a, b, a', b', z₁, z₂,
      h.addsBigon hb fun u hu v hv => (hh u hu v hv).2⟩
  · exact Or.inl ⟨e₁, j, i, a', b', a, b, z₁.swap, z₂.swap,
      h'.addsBigon hb.swap fun u hu v hv => (hh v hv u hu).2⟩
  · exact Or.inr ⟨e₁, i, j, a, b, a', b', z₁, z₂,
      h.symm.addsBigon hb fun u hu v hv => (hh u hu v hv).1⟩
  · exact Or.inr ⟨e₁, j, i, a', b', a, b, z₁.swap, z₂.swap,
      h'.symm.addsBigon hb.swap fun u hu v hv => (hh v hv u hu).1⟩

end Skein.Fibred
