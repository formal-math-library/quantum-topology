/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.WallGap

/-!
# Thin transversals of a family of germs of tangles

The transversals `τ ↦ C u i (s, τ)`, `τ ↦ A u j (s, τ)` of a family of germs of tangles depend
continuously on the time `u`, the parameter `s` of the core and `τ`.  By the tube lemma, an open
condition which holds on the cores for a compact set of times and parameters holds on the
transversals up to a width `ε > 0`, the same for all these times and parameters.

## Main results

* `Skein.KRel.exists_pos_forall_apply_mem_of_isCompact`: the tube lemma in the form used here.
* `Skein.KRel.IsTangleGermFamily.exists_pos_forall_mem_of_isCompact`: an open condition on the
  points of the transversals, uniformly on a compact set of times and parameters.
* `Skein.KRel.IsTangleGermFamily.exists_pos_forall_core_mem_of_mem_wall`: thin transversals
  meet a closed set `W` only at parameters whose core point lies over a given neighbourhood of
  `W`.
* `Skein.KRel.IsTangleGermFamily.exists_pos_forall_abs_height_sub_lt`: along thin transversals
  the height differs from the height of the core point by less than a given bound.
* `Skein.KRel.IsTangleGermFamily.exists_pos_forall_notMem_wall`: thin transversals at compact
  sets of parameters whose core points are off a closed set `W` stay off `W`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Skein.KRel

/-- **Tube lemma.**  Let `F` be continuous on the points `(u, s, τ)` with `s` in `D`, let `O` be
open and let `Q` be a compact set of pairs `(u, s)` with `s` in `D` and `F (u, s, 0)` in `O`.
Then there is `ε > 0` with `F (u, s, τ)` in `O` for all `(u, s)` in `Q` and `|τ| ≤ ε`. -/
theorem exists_pos_forall_apply_mem_of_isCompact {Y : Type*} [TopologicalSpace Y] {D : Set ℝ}
    {F : ℝ × ℝ × ℝ → Y} (hF : ContinuousOn F (univ ×ˢ (D ×ˢ univ))) {O : Set Y} (hO : IsOpen O)
    {Q : Set (ℝ × ℝ)} (hQ : IsCompact Q) (hQD : ∀ q ∈ Q, q.2 ∈ D)
    (h0 : ∀ q ∈ Q, F (q.1, q.2, 0) ∈ O) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q ∈ Q, ∀ τ : ℝ, |τ| ≤ ε → F (q.1, q.2, τ) ∈ O := by
  obtain ⟨Ω, hΩ, hΩeq⟩ := continuousOn_iff'.1 hF O hO
  have hj : Continuous fun p : (ℝ × ℝ) × ℝ => ((p.1.1, p.1.2, p.2) : ℝ × ℝ × ℝ) := by fun_prop
  have hsub : Q ×ˢ ({0} : Set ℝ) ⊆
      (fun p : (ℝ × ℝ) × ℝ => ((p.1.1, p.1.2, p.2) : ℝ × ℝ × ℝ)) ⁻¹' Ω := by
    rintro ⟨q, τ⟩ ⟨hq, hτ⟩
    have hτ0 : τ = 0 := hτ
    subst hτ0
    have h1 : ((q.1, q.2, (0 : ℝ)) : ℝ × ℝ × ℝ) ∈ F ⁻¹' O ∩ univ ×ˢ (D ×ˢ univ) :=
      ⟨h0 q hq, mem_univ _, hQD q hq, mem_univ _⟩
    rw [hΩeq] at h1
    exact h1.1
  obtain ⟨U, V, -, hV, hQU, h0V, hUV⟩ :=
    generalized_tube_lemma hQ isCompact_singleton (hΩ.preimage hj) hsub
  obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.1 hV 0 (h0V rfl)
  refine ⟨δ / 2, half_pos hδ, fun q hq τ hτ => ?_⟩
  have hτV : τ ∈ V := hδV (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    linarith)
  have h1 : ((q.1, q.2, τ) : ℝ × ℝ × ℝ) ∈ Ω ∩ univ ×ˢ (D ×ˢ univ) :=
    ⟨hUV (mk_mem_prod (hQU hq) hτV), mem_univ _, hQD q hq, mem_univ _⟩
  rw [← hΩeq] at h1
  exact h1.1

/-- Finitely many positive numbers have a positive lower bound. -/
theorem exists_pos_forall_le_of_finite {ι : Type*} [Finite ι] {f : ι → ℝ} (hf : ∀ i, 0 < f i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε ≤ f i := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min f
    exact ⟨f i₀, hf i₀, hi₀⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {W X : Set S} {n m : ℕ} {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}

/-- The points of the transversals of a family of germs of tangles depend continuously on the
time, the parameter of the core and the parameter of the transversal. -/
theorem IsTangleGermFamily.continuousOn_sumElim (hG : IsTangleGermFamily I X C A)
    (k : Fin n ⊕ Fin m) :
    ContinuousOn (fun q : ℝ × ℝ × ℝ => Sum.elim (C q.1) (A q.1) k q.2)
      (univ ×ˢ (coreDom (n := n) (m := m) k ×ˢ univ)) := by
  rcases k with i | j
  · exact (hG.1 i).continuous.continuousOn
  · exact (hG.2.1 j).continuousOn

/-- A transversal of a component of a family of germs of tangles is the transversal at a
parameter of `[0, 1]`. -/
theorem IsTangleGermFamily.exists_mem_Icc_sumElim_eq (hG : IsTangleGermFamily I X C A) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (k : Fin n ⊕ Fin m) {s : ℝ}
    (hs : s ∈ coreDom (n := n) (m := m) k) :
    ∃ s₀ ∈ Icc (0 : ℝ) 1, ∀ τ : ℝ,
      Sum.elim (C u) (A u) k (s, τ) = Sum.elim (C u) (A u) k (s₀, τ) := by
  rcases k with i | j
  · refine ⟨Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, fun τ => ?_⟩
    have h1 := apply_add_int_of_periodic ((hG.isTangleGerm hu).closed.2.1 i) ⌊s⌋ (Int.fract s) τ
    rw [Int.fract_add_floor] at h1
    exact h1
  · exact ⟨s, hs, fun τ => rfl⟩

/-- **An open condition on thin transversals.**  Let `F` be a continuous map on the thickened
surface, `O` an open set and `Q` a compact set of times and parameters of the component `k` of a
family of germs of tangles whose core points are carried into `O` by `F`.  Then the points of
the transversals at these times and parameters are carried into `O`, up to a width `ε > 0`. -/
theorem IsTangleGermFamily.exists_pos_forall_mem_of_isCompact (hG : IsTangleGermFamily I X C A)
    (k : Fin n ⊕ Fin m) {Y : Type*} [TopologicalSpace Y] {F : S × ℝ → Y} (hF : Continuous F)
    {O : Set Y} (hO : IsOpen O) {Q : Set (ℝ × ℝ)} (hQ : IsCompact Q)
    (hQD : ∀ q ∈ Q, q.2 ∈ coreDom (n := n) (m := m) k)
    (h0 : ∀ q ∈ Q, F (core (C q.1) (A q.1) k q.2) ∈ O) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q ∈ Q, ∀ τ : ℝ, |τ| ≤ ε → F (Sum.elim (C q.1) (A q.1) k (q.2, τ)) ∈ O := by
  refine exists_pos_forall_apply_mem_of_isCompact
    (F := fun q : ℝ × ℝ × ℝ => F (Sum.elim (C q.1) (A q.1) k q.2))
    (hF.comp_continuousOn (hG.continuousOn_sumElim k)) hO hQ hQD fun q hq => ?_
  have h1 : Sum.elim (C q.1) (A q.1) k (q.2, 0) = core (C q.1) (A q.1) k q.2 := by
    cases k <;> rfl
  show F (Sum.elim (C q.1) (A q.1) k (q.2, 0)) ∈ O
  rw [h1]
  exact h0 q hq

/-- **Thin transversals miss the wall away from the wall points.**  Let `N` be an open
neighbourhood of the closed set `W`.  Up to a width `ε > 0`, the same for all times, a
transversal of a family of germs of tangles has a point over `W` only if the point of its core
lies over `N`. -/
theorem IsTangleGermFamily.exists_pos_forall_core_mem_of_mem_wall
    (hG : IsTangleGermFamily I X C A) (hW : IsClosed W) {N : Set S} (hN : IsOpen N)
    (hWN : W ⊆ N) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      ∀ τ : ℝ, |τ| ≤ ε → (Sum.elim (C u) (A u) k (s, τ)).1 ∈ W →
      (core (C u) (A u) k s).1 ∈ N := by
  have hcore : ∀ (u : ℝ) (k : Fin n ⊕ Fin m) (s : ℝ),
      Sum.elim (C u) (A u) k (s, 0) = core (C u) (A u) k s := fun u k s => by cases k <;> rfl
  have hk : ∀ k : Fin n ⊕ Fin m, ∃ ε : ℝ, 0 < ε ∧
      ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∩
        (fun q : ℝ × ℝ => (core (C q.1) (A q.1) k q.2).1) ⁻¹' Nᶜ,
      ∀ τ : ℝ, |τ| ≤ ε → (Sum.elim (C q.1) (A q.1) k (q.2, τ)).1 ∈ Wᶜ := by
    intro k
    have hc : ContinuousOn (fun q : ℝ × ℝ => (core (C q.1) (A q.1) k q.2).1)
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      continuous_fst.comp_continuousOn ((hG.continuousOn_core k).mono fun q hq =>
        ⟨mem_univ _, Icc_subset_coreDom k hq.2⟩)
    have hQ : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∩
        (fun q : ℝ × ℝ => (core (C q.1) (A q.1) k q.2).1) ⁻¹' Nᶜ) :=
      (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
        (hc.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) hN.isClosed_compl)
        inter_subset_left
    exact hG.exists_pos_forall_mem_of_isCompact k continuous_fst hW.isOpen_compl hQ
      (fun q hq => Icc_subset_coreDom k hq.1.2) fun q hq hqW => hq.2 (hWN hqW)
  choose δ hδ hδk using hk
  obtain ⟨ε, hε, hεδ⟩ := exists_pos_forall_le_of_finite hδ
  refine ⟨ε, hε, fun u hu k s hs τ hτ hτW => ?_⟩
  by_contra hcN
  obtain ⟨s₀, hs₀, heq⟩ := hG.exists_mem_Icc_sumElim_eq hu k hs
  have hcs : core (C u) (A u) k s₀ = core (C u) (A u) k s := by
    rw [← hcore, ← hcore, heq 0]
  refine hδk k (u, s₀) ⟨⟨hu, hs₀⟩, ?_⟩ τ (hτ.trans (hεδ k)) ?_
  · show (core (C u) (A u) k s₀).1 ∈ Nᶜ
    rw [hcs]
    exact hcN
  · show (Sum.elim (C u) (A u) k (s₀, τ)).1 ∈ W
    rw [← heq τ]
    exact hτW

/-- **Heights along thin transversals.**  Up to a width `ε > 0`, the same for all times, the
heights of the points of a transversal of a family of germs of tangles differ from the height of
the point of the core by less than a given positive bound. -/
theorem IsTangleGermFamily.exists_pos_forall_abs_height_sub_lt (hG : IsTangleGermFamily I X C A)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      ∀ τ : ℝ, |τ| ≤ ε →
      |(Sum.elim (C u) (A u) k (s, τ)).2 - (core (C u) (A u) k s).2| < γ := by
  have hcore : ∀ (u : ℝ) (k : Fin n ⊕ Fin m) (s : ℝ),
      Sum.elim (C u) (A u) k (s, 0) = core (C u) (A u) k s := fun u k s => by cases k <;> rfl
  have hk : ∀ k : Fin n ⊕ Fin m, ∃ ε : ℝ, 0 < ε ∧ ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ∀ τ : ℝ, |τ| ≤ ε →
      (Sum.elim (C q.1) (A q.1) k (q.2, τ)).2 - (Sum.elim (C q.1) (A q.1) k (q.2, 0)).2 ∈
        Metric.ball (0 : ℝ) γ := by
    intro k
    have h1 := hG.continuousOn_sumElim k
    have h2 : ContinuousOn (fun q : ℝ × ℝ × ℝ => Sum.elim (C q.1) (A q.1) k (q.2.1, 0))
        (univ ×ˢ (coreDom (n := n) (m := m) k ×ˢ univ)) :=
      h1.comp (f := fun q : ℝ × ℝ × ℝ => ((q.1, q.2.1, (0 : ℝ)) : ℝ × ℝ × ℝ))
        (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ =>
          ((q.1, q.2.1, (0 : ℝ)) : ℝ × ℝ × ℝ)).continuousOn
        fun q hq => ⟨mem_univ _, hq.2.1, mem_univ _⟩
    have h3 : ContinuousOn (fun q : ℝ × ℝ × ℝ => (Sum.elim (C q.1) (A q.1) k q.2).2 -
        (Sum.elim (C q.1) (A q.1) k (q.2.1, 0)).2)
        (univ ×ˢ (coreDom (n := n) (m := m) k ×ˢ univ)) :=
      (continuous_snd.comp_continuousOn h1).sub (continuous_snd.comp_continuousOn h2)
    exact exists_pos_forall_apply_mem_of_isCompact h3 Metric.isOpen_ball
      (isCompact_Icc.prod isCompact_Icc) (fun q hq => Icc_subset_coreDom k hq.2) fun q _ => by
        rw [sub_self]
        exact Metric.mem_ball_self hγ
  choose δ hδ hδk using hk
  obtain ⟨ε, hε, hεδ⟩ := exists_pos_forall_le_of_finite hδ
  refine ⟨ε, hε, fun u hu k s hs τ hτ => ?_⟩
  obtain ⟨s₀, hs₀, heq⟩ := hG.exists_mem_Icc_sumElim_eq hu k hs
  have h1 := hδk k (u, s₀) ⟨hu, hs₀⟩ τ (hτ.trans (hεδ k))
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at h1
  rw [← hcore, heq τ, heq 0]
  exact h1

/-- **Thin transversals stay off the wall.**  Let `K k` be compact sets of parameters of the
components of a family of germs of tangles whose core points do not lie over the closed set `W`
at any time.  Up to a width `ε > 0`, the same for all times, the transversals at these
parameters have no point over `W`. -/
theorem IsTangleGermFamily.exists_pos_forall_notMem_wall (hW : IsClosed W)
    (hG : IsTangleGermFamily I X C A) {K : Fin n ⊕ Fin m → Set ℝ} (hK : ∀ k, IsCompact (K k))
    (hKdom : ∀ k, K k ⊆ coreDom (n := n) (m := m) k)
    (hKW : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k, ∀ s ∈ K k, (core (C u) (A u) k s).1 ∉ W) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ k, ∀ s ∈ K k, ∀ t : ℝ, |t| ≤ ε →
      (Sum.elim (C u) (A u) k (s, t)).1 ∉ W := by
  have hk : ∀ k : Fin n ⊕ Fin m, ∃ ε : ℝ, 0 < ε ∧ ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ K k,
      ∀ τ : ℝ, |τ| ≤ ε → (Sum.elim (C q.1) (A q.1) k (q.2, τ)).1 ∈ Wᶜ := fun k =>
    hG.exists_pos_forall_mem_of_isCompact k continuous_fst hW.isOpen_compl
      (isCompact_Icc.prod (hK k)) (fun q hq => hKdom k hq.2) fun q hq => hKW q.1 hq.1 k q.2 hq.2
  choose δ hδ hδk using hk
  obtain ⟨ε, hε, hεδ⟩ := exists_pos_forall_le_of_finite hδ
  exact ⟨ε, hε, fun u hu k s hs t ht => hδk k (u, s) ⟨hu, hs⟩ t (ht.trans (hεδ k))⟩

end Skein.KRel
