/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.ExactVertical

/-!
# Germs of tangles made exactly vertical near the ends

The transversals of the arcs of a germ of a tangle (`Skein.KRel.IsTangleGerm`) are vertical at
the two ends of every arc, so the end parameters are verticalizable
(`Skein.KRel.IsVerticalizable`).  Verticalizable parameters form an open set, and no other point
of a core lies over an end point: the end points are boundary points of the surface.  Hence
there is a smooth function on the surface, equal to `1` near the end points, with which the
germ can be straightened (`Skein.KRel.verticalizeBy`): the new germ is a framing of the same
cores in the same class whose transversals near the ends are vertical lines.

## Main results

* `Skein.KRel.fst_mfderivWithin_eq_zero_of_forall_fst_eq`: the transverse derivative of a band
  at a transversal which lies over one point is vertical.
* `Skein.KRel.IsTangleGerm.isVerticalizable_end`: the end parameters are verticalizable.
* `Skein.KRel.IsTangleGermFamily.exists_verticalizing_of_forall`: the straightening function of
  a family, for a closed set over which the parameters of the cores are verticalizable.
* `Skein.KRel.IsTangleGerm.exists_verticalizing_ends`: the straightening function of a germ,
  equal to `1` near the end points.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- If the transversal `s ↦ b (t₀, s)` of a band lies over one point of the surface, the
transverse derivative of the band at `(t₀, 0)` is vertical: its shadow vanishes. -/
theorem fst_mfderivWithin_eq_zero_of_forall_fst_eq {T : Set ℝ} {b : ℝ × ℝ → S × ℝ} {t₀ : ℝ}
    (ht₀ : t₀ ∈ T)
    (hb : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) b (T ×ˢ univ) (t₀, 0))
    (hconst : ∀ s, (b (t₀, s)).1 = (b (t₀, 0)).1) :
    ContinuousLinearMap.fst ℝ E ℝ
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) b (T ×ˢ univ) (t₀, 0) (0, 1)) = 0 := by
  have hDf := hb.hasMFDerivWithinAt
  -- the vertical line through `(t₀, 0)`
  set γ : ℝ → ℝ × ℝ := fun s => (t₀, s) with hγ
  have hγd : HasFDerivAt γ (ContinuousLinearMap.inr ℝ ℝ ℝ) 0 :=
    (hasFDerivAt_const t₀ (0 : ℝ)).prodMk (hasFDerivAt_id (0 : ℝ))
  have hγm : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) γ univ 0
      (ContinuousLinearMap.inr ℝ ℝ ℝ) :=
    hγd.hasMFDerivAt.hasMFDerivWithinAt
  have hmaps : (univ : Set ℝ) ⊆ γ ⁻¹' (T ×ˢ univ) := fun s _ => ⟨ht₀, mem_univ _⟩
  have hcomp := HasMFDerivWithinAt.comp (0 : ℝ) hDf hγm hmaps
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (univ : Set ℝ) (0 : ℝ) := uniqueMDiffWithinAt_univ _
  have hfst := (hasMFDerivAt_fst (I := I) (I' := 𝓘(ℝ, ℝ)) (b (γ 0))).comp_hasMFDerivWithinAt
    (0 : ℝ) hcomp
  have hfstc : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (Prod.fst ∘ b ∘ γ) univ 0 0 :=
    (hasMFDerivWithinAt_const (b (t₀, 0)).1 univ (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => hconst s) rfl
  exact DFunLike.congr_fun (hu.eq hfst hfstc) (1 : ℝ)

variable {X : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- The end parameters of the arcs of a germ of a tangle are verticalizable. -/
theorem IsTangleGerm.isVerticalizable_end (hg : IsTangleGerm I X c a) (j : Fin m) {t : ℝ}
    (ht : t ∈ ({0, 1} : Set ℝ)) : IsVerticalizable I (Icc (0 : ℝ) 1) (a j) t := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := by
    rcases ht with rfl | rfl
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hbd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j)
      (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0) :=
    (hg.contMDiffOn j _ ⟨ht', mem_univ _⟩).mdifferentiableWithinAt (by simp)
  exact isVerticalizable_of_vertical uniqueDiffOn_strip ht' hbd
    (hg.injective_mfderivWithin j t ht')
    (fst_mfderivWithin_eq_zero_of_forall_fst_eq ht' hbd fun s => (hg.end_vertical j t ht s).1)

section Cutoff

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S] {W : Set S}
  {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}

/-- **The straightening function of a closed set.**  Let `W` be a closed set of the surface
such that, at all times of a family of germs of tangles, every parameter of a core whose point
lies over `W` is verticalizable.  Then there are a smooth function `θ` on the surface with
values in `[0, 1]`, equal to `1` on an open set `N` which contains `W`, such that at all times
every parameter of a core at whose point `θ` does not vanish is verticalizable. -/
theorem IsTangleGermFamily.exists_verticalizing_of_forall [T2Space S]
    (hG : IsTangleGermFamily I X C A) (hW : IsClosed W)
    (hvert : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      (core (C u) (A u) k s).1 ∈ W →
      IsVerticalizable I (coreDom (n := n) (m := m) k) (Sum.elim (C u) (A u) k) s) :
    ∃ (θ : S → ℝ) (N : Set S), ContMDiff I 𝓘(ℝ) ∞ θ ∧ (∀ x, θ x ∈ Icc (0 : ℝ) 1) ∧ IsOpen N ∧
      W ⊆ N ∧ (∀ x ∈ N, θ x = 1) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
        θ (core (C u) (A u) k s).1 ≠ 0 →
        IsVerticalizable I (coreDom (n := n) (m := m) k) (Sum.elim (C u) (A u) k) s := by
  -- the parameters in the unit square which are not verticalizable
  set B : Fin n ⊕ Fin m → Set (ℝ × ℝ) := fun k => {q | q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧
    ¬IsVerticalizable I (coreDom (n := n) (m := m) k) (Sum.elim (C q.1) (A q.1) k) q.2} with hB
  have hBclosed : ∀ k, IsClosed (B k) := by
    intro k
    refine isClosed_iff_frequently.2 fun x hx => ?_
    have hx1 : x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
      isClosed_iff_frequently.1 (isClosed_Icc.prod isClosed_Icc) x (hx.mono fun y hy => hy.1)
    refine ⟨hx1, fun hstr => ?_⟩
    have hT : UniqueDiffOn ℝ (coreDom (n := n) (m := m) k ×ˢ (univ : Set ℝ)) := by
      rcases k with i | j
      · exact uniqueDiffOn_univ.prod uniqueDiffOn_univ
      · exact uniqueDiffOn_strip
    have ev := eventually_isVerticalizable hT (hG.contMDiffOn_sumElim k)
      (u₀ := x.1) (s₀ := x.2) (Icc_subset_coreDom k hx1.2) hstr
    obtain ⟨y, hy, hy'⟩ := (hx.and_eventually ev).exists
    exact hy.2 (hy' (Icc_subset_coreDom k hy.1.2))
  have hBcompact : ∀ k, IsCompact (B k) := fun k =>
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (hBclosed k) fun q hq => hq.1
  -- their points on the surface
  set K : Set S := ⋃ k, (fun q : ℝ × ℝ => (core (C q.1) (A q.1) k q.2).1) '' B k with hK
  have hKcompact : IsCompact K :=
    isCompact_iUnion fun k => (hBcompact k).image_of_continuousOn
      ((continuous_fst.comp_continuousOn (hG.continuousOn_core k)).mono fun q hq =>
        ⟨mem_univ _, Icc_subset_coreDom k hq.1.2⟩)
  have hKW : K ⊆ Wᶜ := by
    intro x hx hxW
    obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    obtain ⟨q, hq, rfl⟩ := hk
    exact hq.2 (hvert q.1 hq.1.1 k q.2 (Icc_subset_coreDom k hq.1.2) hxW)
  obtain ⟨χ, hχ, hχ0, hχ1, hχK, hχW⟩ :=
    exists_contMDiff_cutoff_of_isCompact (I := I) hKcompact hW.isOpen_compl hKW
  refine ⟨fun x => 1 - Real.smoothTransition (3 * χ x - 1), {x | χ x < 1 / 3},
    contMDiff_const.sub (Real.smoothTransition.contDiff.comp_contMDiff
      ((contMDiff_const.mul hχ).sub contMDiff_const)), fun x => ⟨?_, ?_⟩,
    isOpen_lt hχ.continuous continuous_const, fun x hx => ?_, fun x hx => ?_,
    fun u hu k s hs hθ => ?_⟩
  · have := Real.smoothTransition.le_one (3 * χ x - 1)
    linarith
  · have := Real.smoothTransition.nonneg (3 * χ x - 1)
    linarith
  · have h0 : χ x = 0 := hχW x fun h => h hx
    show χ x < 1 / 3
    rw [h0]
    norm_num
  · have hx' : χ x < 1 / 3 := hx
    show 1 - Real.smoothTransition (3 * χ x - 1) = 1
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
  · by_contra hns
    obtain ⟨s₀, hs₀, hsame⟩ := exists_mem_Icc_sameParam k hs
    have hg := hG.2.2 u hu
    have hmem : (core (C u) (A u) k s).1 ∈ K := by
      refine mem_iUnion.2 ⟨k, (u, s₀), ⟨⟨hu, hs₀⟩, fun h => hns ?_⟩, ?_⟩
      · exact IsVerticalizable.of_sameParam hg h hsame.symm
      · show (core (C u) (A u) k s₀).1 = (core (C u) (A u) k s).1
        rw [hsame.core_eq hg]
    apply hθ
    show 1 - Real.smoothTransition (3 * χ (core (C u) (A u) k s).1 - 1) = 0
    rw [hχK _ hmem, Real.smoothTransition.one_of_one_le (by norm_num), sub_self]

/-- **The straightening function of the ends.**  For a germ of a tangle whose ends lie over the
boundary of the surface there are a smooth function `θ` on the surface with values in `[0, 1]`,
equal to `1` on an open set `N` which contains the end points of the arcs, such that every
parameter of a core at whose point `θ` does not vanish is verticalizable. -/
theorem IsTangleGerm.exists_verticalizing_ends [T2Space S]
    (hg : IsTangleGerm I (I.boundary S) c a) :
    ∃ (θ : S → ℝ) (N : Set S), ContMDiff I 𝓘(ℝ) ∞ θ ∧ (∀ x, θ x ∈ Icc (0 : ℝ) 1) ∧ IsOpen N ∧
      (∀ j, ∀ t ∈ ({0, 1} : Set ℝ), (a j (t, 0)).1 ∈ N) ∧ (∀ x ∈ N, θ x = 1) ∧
      ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, θ (core c a k s).1 ≠ 0 →
        IsVerticalizable I (coreDom (n := n) (m := m) k) (Sum.elim c a k) s := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  set W : Set S := Set.range fun q : Fin m × Bool => (a q.1 (cond q.2 1 0, 0)).1 with hW
  have hWc : IsClosed W := (Set.finite_range _).isClosed
  have hWb : ∀ x ∈ W, x ∈ I.boundary S := by
    rintro _ ⟨⟨j, e⟩, rfl⟩
    have ht : (cond e 1 0 : ℝ) ∈ ({0, 1} : Set ℝ) := by cases e <;> simp
    exact (hg.end_vertical j _ ht 0).2
  obtain ⟨θ, N, hθ, hθ01, hN, hWN, hθN, hstr⟩ :=
    hg.isTangleGermFamily_const.exists_verticalizing_of_forall hWc (by
      intro u _ k s hs hsW
      have hb := hWb _ hsW
      rcases k with i | j
      · -- the closed cores lie in the interior
        have hint : (I.prod 𝓘(ℝ, ℝ)).IsInteriorPoint (c i (s, 0)) := hg.closed.2.2.2.2 i s
        have hb' : c i (s, 0) ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) :=
          TangleStack.mem_boundary_prod_real_iff.2 hb
        exact absurd hb' ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hint)
      · have hs' : s ∈ Icc (0 : ℝ) 1 := hs
        have hb' : a j (s, 0) ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) :=
          TangleStack.mem_boundary_prod_real_iff.2 hb
        exact hg.isVerticalizable_end j ((hg.mem_boundary_iff j s hs' 0).1 hb'))
  refine ⟨θ, N, hθ, hθ01, hN, fun j t ht => hWN ?_, hθN, fun k s hs h => hstr 0 h01 k s hs h⟩
  rcases ht with rfl | rfl
  · exact ⟨(j, false), rfl⟩
  · exact ⟨(j, true), rfl⟩

end Cutoff

end Skein.KRel
