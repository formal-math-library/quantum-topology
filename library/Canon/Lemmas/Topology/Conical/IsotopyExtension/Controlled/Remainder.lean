/-
The isotopy left over by a controlled flow.
-/
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Controlled.Basic

/-!
# Remainders of controlled flows

A controlled flow over a compact set leaves an isotopy which is short, stands still near the set,
and has a margin around the old fixed set; this margin does not depend on the compact set.  A
controlled solution for the remainder then gives one for the isotopy.

## Main definitions

* `Topology.PartialFamily.remainder G Φ`.

## Main results

* `Topology.exists_margin_remainder`: flows with short remainders.
* `Topology.PartialFamily.Solves.exists_union_controlled`: gluing with the displacement bounded.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace Topology

open PartialFamily

variable {Y : ConicallySmoothStratifiedSpace}

/-- The isotopy left over by a flow `Φ` of the isotopy `G`: first `G`, then `Φ` backwards, both at
the same time, which is bent into the unit interval. -/
abbrev PartialFamily.remainder {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G Φ : PartialFamily (ℝ × E) Y) : PartialFamily (ℝ × E) Y :=
  (G.trans Φ.symm).clamp

/-- **Controlled flows leave short remainders with margins.** -/
theorem exists_margin_remainder {O₁ O₀ : Set Y.carrier} (hO₁c : IsCompact (closure O₁))
    (hO₀ : IsOpen O₀) (hO₁₀ : closure O₁ ⊆ O₀) {Vρ : Set (Y.carrier × Y.carrier)}
    (hρ : Vρ ∈ 𝓝ˢ (diagonal Y.carrier)) :
    ∃ Vρ' ∈ 𝓝ˢ (diagonal Y.carrier), ∀ P' : Set Y.carrier, IsCompact P' →
      ControlledOn Y P' O₁ → ∀ W ∈ 𝓝ˢ (diagonal Y.carrier),
        ∃ Vδ ∈ 𝓝ˢ (diagonal Y.carrier), ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
          [FiniteDimensional ℝ E] (H : PartialFamily (ℝ × E) Y) (U : Set E)
          (C A : Set (E × Y.carrier)), H.StartsAtId → IsOpen U → H.ShortOn U O₀ Vδ →
            IsCompact C → C ⊆ U ×ˢ univ → IsClosed A → H.FixedNear A → H.HasMargin U O₀ Vρ A →
              ∃ U' Φ, IsOpen U' ∧ C ⊆ U' ×ˢ univ ∧
                H.clamp.Flows Φ (C ∩ univ ×ˢ P') (univ ×ˢ O₁) A ∧ (∀ w, (w.2, Φ.fn w) ∈ W) ∧
                (H.clamp.remainder Φ).StartsAtId ∧ (H.clamp.remainder Φ).ShortOn U' O₁ W ∧
                (H.clamp.remainder Φ).FixedNear (A ∪ U' ×ˢ P') ∧
                (H.clamp.remainder Φ).HasMargin U' O₁ Vρ' A := by
  have := Y.weaklyLocallyCompactSpace
  have h₁₀ : O₁ ⊆ O₀ := subset_closure.trans hO₁₀
  obtain ⟨L, hL, hO₁L⟩ := exists_compact_superset hO₁c
  obtain ⟨Wρ, hWρ, hWρρ⟩ := exists_nhdsSet_diagonal_comp hL hρ
  obtain ⟨F, hFc, hDF, hFsub⟩ := exists_compact_between
    ((hO₁c.image (continuous_id.prodMk continuous_id)))
    ((isOpen_interior (s := Wρ)).inter ((isOpen_interior (s := L)).prod isOpen_univ))
    (by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨subset_interior_iff_mem_nhdsSet.2 hWρ rfl, hO₁L hy, trivial⟩)
  set Vρ' : Set (Y.carrier × Y.carrier) := F ∪ univ ×ˢ (closure O₁)ᶜ
  have hρ' : Vρ' ∈ 𝓝ˢ (diagonal Y.carrier) := by
    refine mem_nhdsSet_iff_forall.2 ?_
    rintro ⟨y, y'⟩ (rfl : y = y')
    by_cases hy : y ∈ closure O₁
    · exact mem_of_superset (mem_interior_iff_mem_nhds.1 (hDF ⟨y, hy, rfl⟩)) subset_union_left
    · exact mem_of_superset ((isOpen_univ.prod isClosed_closure.isOpen_compl).mem_nhds
        (show (y, y) ∈ univ ×ˢ (closure O₁)ᶜ from ⟨trivial, hy⟩)) subset_union_right
  refine ⟨Vρ', hρ', fun P' hP'c hP' W hW => ?_⟩
  obtain ⟨W', hW', hW'W⟩ := exists_nhdsSet_diagonal_comp hO₁c hW
  have hswap : Prod.swap ⁻¹' W' ∈ 𝓝ˢ (diagonal Y.carrier) :=
    continuous_swap.tendsto_nhdsSet (by rintro ⟨y, y'⟩ (rfl : y = y'); rfl) hW'
  obtain ⟨V₁, hV₁, hflow⟩ := hP'.exists_flows (inter_mem hWρ hρ) (inter_mem hW hswap)
  refine ⟨V₁ ∩ W', inter_mem hV₁ hW', fun E _ _ _ H U C A hH hU hsh hC hCU hA hHA hm => ?_⟩
  obtain ⟨K, hK, hCK, hKU⟩ := exists_compact_between (hC.image continuous_fst) hU
    (by rintro _ ⟨z, hz, rfl⟩; exact (hCU hz).1)
  -- the old fixed set with the part of its margin over `closure O₁`
  set M : Set (E × Y.carrier) := (fun q : E × (Y.carrier × Y.carrier) => (q.1, q.2.2)) ''
    ((K ×ˢ (F ∩ univ ×ˢ closure O₁)) ∩ (fun q => (q.1, q.2.1)) ⁻¹' A)
  have hM : IsClosed M :=
    (((hK.prod (hFc.inter_right (isClosed_univ.prod isClosed_closure))).inter_right
      (hA.preimage (by fun_prop))).image (by fun_prop)).isClosed
  -- near the margin the isotopy stands still
  have hmargin : ∀ e ∈ K, ∀ a y y', (e, a) ∈ A → (a, y) ∈ F → (y, y') ∈ Wρ → y' ∈ O₀ →
      ∀ᶠ w in 𝓝 (e, y'), ∀ τ ∈ Icc (0 : ℝ) 1, H.fn ((τ, w.1), w.2) = w.2 :=
    fun e he a y y' haA haF hyy hy' => hm (e, a) haA (hKU he) y' hy'
      (hWρρ a (interior_subset (hFsub haF).2.1) y y' (interior_subset (hFsub haF).1) hyy)
  have hHcM : H.clamp.FixedNear (A ∪ M) := by
    rintro z (hz | ⟨⟨e, a, y⟩, ⟨⟨he, haF, -, hy⟩, haA⟩, rfl⟩)
    · exact hHA.clamp z hz
    · filter_upwards [hmargin e he a y y haA haF (subset_of_mem_nhdsSet hWρ rfl) (hO₁₀ hy),
        (hU.prod hO₀).mem_nhds (show (e, y) ∈ U ×ˢ O₀ from ⟨hKU he, hO₁₀ hy⟩)] with w hw hw' τ
      have hI : Real.smoothTransition τ ∈ Icc (0 : ℝ) 1 :=
        ⟨Real.smoothTransition.nonneg τ, Real.smoothTransition.le_one τ⟩
      exact ⟨(hsh _ hw'.1 _ hw'.2 _ hI).1, hw _ hI⟩
  have hmM : H.HasMargin U O₁ (Wρ ∩ Vρ) (A ∪ M) := by
    rintro z (hz | ⟨⟨e, a, y⟩, ⟨⟨he, haF, -, -⟩, haA⟩, rfl⟩) hzU y' hy' hzy
    · exact hm z hz hzU y' (h₁₀ hy') hzy.2
    · exact hmargin e he a y y' haA haF hzy.1 (h₁₀ hy')
  -- a flow over `K ×ˢ P'` which fixes the margin
  obtain ⟨Φ, hΦ, hΦε⟩ := hflow E H U (K ×ˢ P') (A ∪ M) hH hU
    (hsh.mono subset_rfl h₁₀ inter_subset_left) (hK.prod hP'c) (prod_mono_left hKU)
    (hA.union hM) hHcM hmM
  have hR : (H.clamp.remainder Φ).FixedNear ((A ∪ M) ∪ K ×ˢ P') := hΦ.fixedNear_remainder hHcM
  refine ⟨interior K, Φ, isOpen_interior, fun z hz => ⟨hCK ⟨z, hz, rfl⟩, trivial⟩,
    { hΦ with
      exact_near := fun z hz =>
        hΦ.exact_near z ⟨interior_subset (hCK ⟨z, hz.1, rfl⟩), hz.2.2⟩
      fixed := fun σ z hz => hΦ.fixed σ z (Or.inl hz) },
    fun w => (hΦε w).1, (hH.clamp.trans_symm hΦ.startsAtId hΦ.isMove).clamp, ?_,
    hR.mono (union_subset_union subset_union_left (prod_mono_left interior_subset)), ?_⟩
  · intro e he y hy τ _
    obtain ⟨hs, hsy⟩ := hsh e (hKU (interior_subset he)) y (h₁₀ hy)
      (Real.smoothTransition (Real.smoothTransition τ))
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    set σ := Real.smoothTransition τ
    have hs' : ((σ, e), y) ∈ H.clamp.source := (mem_clamp_source _).2 hs
    refine ⟨(mem_clamp_source _).2 (mem_trans_source.2 ⟨hs', hΦ.isMove.mem_target _⟩), ?_⟩
    rw [clamp_fn, fn_trans hs', clamp_fn]
    refine hW'W y (subset_closure hy) _ _ hsy.2 ?_
    set v := H.fn ((Real.smoothTransition σ, e), y)
    have h := (hΦε ((σ, e), Φ.symm.fn ((σ, e), v))).2
    simp only [mem_preimage, Prod.swap_prod_mk, hΦ.isMove.fn_symm_fn ((σ, e), v)] at h
    exact h
  · intro z hz hzK y hy hzy
    have hmem : (z.1, y) ∈ M := by
      rcases hzy with h | h
      · exact ⟨(z.1, (z.2, y)), ⟨⟨interior_subset hzK, h, trivial, subset_closure hy⟩, hz⟩, rfl⟩
      · exact (h.2 (subset_closure hy)).elim
    exact (hR _ (Or.inl (Or.inr hmem))).mono fun w hw τ _ => (hw τ).2

/-- A solution for the remainder of a flow gives one for the isotopy, and the displacements
compose. -/
theorem PartialFamily.Solves.exists_union_controlled {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H Φ : PartialFamily (ℝ × E) Y} {Ψ : PartialFamily E Y}
    {C₁ C₂ A : Set (E × Y.carrier)} {O₁ O₀ : Set Y.carrier}
    {W Vε : Set (Y.carrier × Y.carrier)} (hO : O₁ ⊆ O₀) (hε : Vε ∈ 𝓝ˢ (diagonal Y.carrier))
    (hWε : ∀ x ∈ closure O₁, ∀ y z, (x, y) ∈ W → (y, z) ∈ W → (x, z) ∈ Vε)
    (hΦ : H.clamp.Flows Φ C₁ (univ ×ˢ O₁) A) (hΦW : ∀ w, (w.2, Φ.fn w) ∈ W)
    (hΨ : (H.clamp.remainder Φ).Solves Ψ C₂ (univ ×ˢ O₁) (A ∪ C₁))
    (hΨW : ∀ z, (z.2, Ψ.fn z) ∈ W) :
    ∃ Ψ', H.Solves Ψ' (C₁ ∪ C₂) (univ ×ˢ O₀) A ∧ ∀ z, (z.2, Ψ'.fn z) ∈ Vε := by
  refine ⟨_, ((Solves.union hΦ (Solves.of_clamp hΨ)).of_clamp).mono subset_rfl
    (prod_mono_right hO) subset_rfl, fun z => ?_⟩
  rw [fn_trans (hΨ.isMove.mem_source z), pullback_fn]
  by_cases hz : z.2 ∈ closure O₁
  · exact hWε z.2 hz _ _ (hΨW z) (hΦW ((1, z.1), Ψ.fn z))
  · rw [hΨ.eq_self z fun h => hz (subset_closure h.2)]
    show (z.2, Φ.fn ((1, z.1), z.2)) ∈ Vε
    rw [hΦ.eq_self 1 z fun h => hz (subset_closure h.2)]
    exact subset_of_mem_nhdsSet hε rfl

end Topology
