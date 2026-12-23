/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.WallGap

/-!
# Upward transversals at the wall points, with a uniform width

Let `(C u, A u)` be a smooth family of germs of tangles and `W` a closed wall.  If at every time
of `[0, 1]` the transversals of the bands at the wall points of the cores are run through
upwards at the core, then the height is strictly increasing on the parts `|τ| ≤ ε` of these
transversals, for one `ε > 0` and all times.  The wall parameters in the unit square form a
compact set, because the wall is closed, and the derivative of the height along the transversals
is continuous in the time, the parameter of the core and the transversal variable.

## Main results

* `Skein.KRel.IsTangleGermFamily.exists_pos_forall_strictMonoOn_height_of_mem_wall`: the
  uniform width.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

/-- Let `g` be a function of a time, a parameter in `T` and a transversal variable, of class
`C¹` on the product, and `K` a compact set of pairs of a time and a parameter of `T` at which
the derivative of `g` along the transversal variable is positive at `0`.  Then `g` is strictly
increasing along the parts `|τ| ≤ ε` of the transversals at the pairs of `K`, for one
`ε > 0`. -/
private theorem exists_pos_forall_strictMonoOn_of_deriv_pos {T : Set ℝ} (hT : UniqueDiffOn ℝ T)
    {g : ℝ × ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (univ ×ˢ (T ×ˢ univ))) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hKT : ∀ p ∈ K, p.2 ∈ T)
    (hpos : ∀ p ∈ K, 0 < deriv (fun τ => g (p.1, p.2, τ)) 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ K, StrictMonoOn (fun τ => g (p.1, p.2, τ)) (Icc (-ε) ε) := by
  set Q : Set (ℝ × ℝ × ℝ) := univ ×ˢ (T ×ˢ univ) with hQdef
  have hQ : UniqueDiffOn ℝ Q := uniqueDiffOn_univ.prod (hT.prod uniqueDiffOn_univ)
  set D : ℝ × ℝ × ℝ → ℝ := fun q => fderivWithin ℝ g Q q ((0 : ℝ), (0 : ℝ), (1 : ℝ)) with hDdef
  have hD : ContinuousOn D Q :=
    (hg.continuousOn_fderivWithin hQ le_rfl).clm_apply continuousOn_const
  have hderiv : ∀ u t τ : ℝ, t ∈ T → HasDerivAt (fun τ' => g (u, t, τ')) (D (u, t, τ)) τ := by
    intro u t τ ht
    have hmem : ((u, t, τ) : ℝ × ℝ × ℝ) ∈ Q := ⟨mem_univ _, ht, mem_univ _⟩
    have h1 : HasFDerivWithinAt g (fderivWithin ℝ g Q (u, t, τ)) Q (u, t, τ) :=
      (hg.differentiableOn one_ne_zero (u, t, τ) hmem).hasFDerivWithinAt
    have h2 : HasDerivWithinAt (fun τ' : ℝ => ((u, t, τ') : ℝ × ℝ × ℝ))
        ((0 : ℝ), (0 : ℝ), (1 : ℝ)) univ τ :=
      ((hasDerivAt_const τ u).prodMk
        ((hasDerivAt_const τ t).prodMk (hasDerivAt_id τ))).hasDerivWithinAt
    have h3 : MapsTo (fun τ' : ℝ => ((u, t, τ') : ℝ × ℝ × ℝ)) univ Q := fun τ' _ =>
      ⟨mem_univ _, ht, mem_univ _⟩
    exact hasDerivWithinAt_univ.1 (h1.comp_hasDerivWithinAt τ h2 h3)
  obtain ⟨O, hO, hOeq⟩ := continuousOn_iff'.1 hD (Ioi 0) isOpen_Ioi
  have hK' : IsCompact ((fun p : ℝ × ℝ => ((p.1, p.2, 0) : ℝ × ℝ × ℝ)) '' K) :=
    hK.image (by fun_prop)
  have hsub : (fun p : ℝ × ℝ => ((p.1, p.2, 0) : ℝ × ℝ × ℝ)) '' K ⊆ O := by
    rintro _ ⟨p, hp, rfl⟩
    have hmem : ((p.1, p.2, 0) : ℝ × ℝ × ℝ) ∈ D ⁻¹' Ioi 0 ∩ Q := by
      refine ⟨?_, mem_univ _, hKT p hp, mem_univ _⟩
      show 0 < D (p.1, p.2, 0)
      rw [← (hderiv p.1 p.2 0 (hKT p hp)).deriv]
      exact hpos p hp
    rw [hOeq] at hmem
    exact hmem.1
  obtain ⟨δ, hδ, hδsub⟩ := hK'.exists_thickening_subset_open hO hsub
  refine ⟨δ / 2, by positivity, fun p hp => ?_⟩
  have hc : Continuous fun τ : ℝ => g (p.1, p.2, τ) :=
    continuous_iff_continuousAt.2 fun τ => (hderiv p.1 p.2 τ (hKT p hp)).continuousAt
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn fun x hx => ?_
  rw [interior_Icc] at hx
  rw [(hderiv p.1 p.2 x (hKT p hp)).deriv]
  have hxO : ((p.1, p.2, x) : ℝ × ℝ × ℝ) ∈ O := by
    refine hδsub (Metric.mem_thickening_iff.2 ⟨(p.1, p.2, 0), ⟨p, hp, rfl⟩, ?_⟩)
    have hd : dist ((p.1, p.2, x) : ℝ × ℝ × ℝ) (p.1, p.2, 0) = |x| := by simp [Prod.dist_eq]
    rw [hd, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  have hmem : ((p.1, p.2, x) : ℝ × ℝ × ℝ) ∈ O ∩ Q := ⟨hxO, mem_univ _, hKT p hp, mem_univ _⟩
  rw [← hOeq] at hmem
  exact hmem.1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {W X : Set S} {n m : ℕ} {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}

/-- **Upward transversals at the wall points, with a uniform width.**  Let the transversals of
the bands of a family of germs of tangles be run through upwards at the core, at the wall points
of the cores at all times of `[0, 1]`.  Then the height is strictly increasing on the parts
`|τ| ≤ ε` of these transversals, for one `ε > 0` and all times. -/
theorem IsTangleGermFamily.exists_pos_forall_strictMonoOn_height_of_mem_wall
    (hG : IsTangleGermFamily I X C A) (hW : IsClosed W)
    (hup : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      (core (C u) (A u) k s).1 ∈ W → 0 < deriv (fun τ => (Sum.elim (C u) (A u) k (s, τ)).2) 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      (core (C u) (A u) k s).1 ∈ W →
      StrictMonoOn (fun τ => (Sum.elim (C u) (A u) k (s, τ)).2) (Icc (-ε) ε) := by
  have key : ∀ k : Fin n ⊕ Fin m, ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Icc (0 : ℝ) 1,
      ∀ s ∈ coreDom (n := n) (m := m) k, (core (C u) (A u) k s).1 ∈ W →
      StrictMonoOn (fun τ => (Sum.elim (C u) (A u) k (s, τ)).2) (Icc (-ε) ε) := by
    intro k
    set K : Set (ℝ × ℝ) := (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩
      (fun q : ℝ × ℝ => (core (C q.1) (A q.1) k q.2).1) ⁻¹' W with hKdef
    have hIcc : Icc (0 : ℝ) 1 ⊆ coreDom (n := n) (m := m) k := by
      rcases k with i | j
      · rw [coreDom_inl]
        exact subset_univ _
      · rw [coreDom_inr]
    have hcont : ContinuousOn (fun q : ℝ × ℝ => (core (C q.1) (A q.1) k q.2).1)
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      continuous_fst.comp_continuousOn
        ((hG.continuousOn_core k).mono (prod_mono (subset_univ _) hIcc))
    have hK : IsCompact K :=
      (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
        (hcont.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) hW)
        inter_subset_left
    rcases k with i | j
    · set g : ℝ × ℝ × ℝ → ℝ := fun q => (C q.1 i q.2).2 with hgdef
      have hg : ContDiff ℝ ∞ g := (contMDiff_snd.comp (hG.contMDiff i)).contDiff
      obtain ⟨ε, hε, hmono⟩ := exists_pos_forall_strictMonoOn_of_deriv_pos uniqueDiffOn_univ
        (hg.of_le (by simp)).contDiffOn hK (fun p _ => mem_univ p.2)
        fun p hp => hup p.1 hp.1.1 (Sum.inl i) p.2 (mem_univ _) hp.2
      refine ⟨ε, hε, fun u hu s _ hw => ?_⟩
      have hper : ∀ τ : ℝ, C u i (s, τ) = C u i (Int.fract s, τ) := by
        intro τ
        have hp : Function.Periodic (fun s' : ℝ => C u i (s', τ)) 1 := fun s' =>
          (hG.isTangleGerm hu).closed.2.1 i s' τ
        have h1 := (hp.int_mul ⌊s⌋) (Int.fract s)
        rw [mul_one, Int.fract_add_floor] at h1
        exact h1
      have hmem : ((u, Int.fract s) : ℝ × ℝ) ∈ K := by
        refine ⟨⟨hu, Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ?_⟩
        show (C u i (Int.fract s, 0)).1 ∈ W
        rw [← hper 0]
        exact hw
      have heq : (fun τ => (Sum.elim (C u) (A u) (Sum.inl i) (s, τ)).2) =
          fun τ => g (u, Int.fract s, τ) := by
        funext τ
        show (C u i (s, τ)).2 = (C u i (Int.fract s, τ)).2
        rw [hper τ]
      rw [heq]
      exact hmono _ hmem
    · set g : ℝ × ℝ × ℝ → ℝ := fun q => (A q.1 j q.2).2 with hgdef
      have hg : ContDiffOn ℝ ∞ g (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) :=
        contMDiffOn_iff_contDiffOn.1 (contMDiff_snd.comp_contMDiffOn (hG.contMDiffOn j))
      obtain ⟨ε, hε, hmono⟩ := exists_pos_forall_strictMonoOn_of_deriv_pos
        (uniqueDiffOn_Icc zero_lt_one) (hg.of_le (by simp)) hK (fun p hp => hp.1.2)
        fun p hp => hup p.1 hp.1.1 (Sum.inr j) p.2 hp.1.2 hp.2
      exact ⟨ε, hε, fun u hu s hs hw => hmono (u, s) ⟨⟨hu, hs⟩, hw⟩⟩
  choose ε hε hmono using key
  obtain ⟨δ, hδ, hδi⟩ := NormalBand.exists_pos_forall_le ε hε
  exact ⟨δ, hδ, fun u hu k s hs hw =>
    (hmono k u hu s hs hw).mono (Icc_subset_Icc (neg_le_neg (hδi k)) (hδi k))⟩

end Skein.KRel
