import Canon.Other.Proofs.Lemmas.Analysis.Fragmentation
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.StableLayers

/-!
# Chains of shifts changing inside one stable window at a time

A surface with small windows is covered by finitely many windows that stay windows of their kind
under small shifts. Any two small shifts are joined by finitely many, each of which differs from
the one before only over a compact part of one of these windows.

## Main definitions

* `LinkCobordism.IsStableWindow`.

## Main statements

* `LinkCobordism.HasSmallWindows.exists_localChain`.
-/

noncomputable section

open Set Filter Function Metric
open scoped Topology ContDiff

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} (T : LinkCobordism L₀ L₁)

/-- A window of one kind that is one of the same kind for every surface moved by a shift of size
`ε`, also with times `ε` near its own, those on the ends staying there. -/
def IsStableWindow (ε : ℝ) (centre : ℝ × ℝ) (radius a b : ℝ) : Prop :=
  a < b ∧ Icc a b ⊆ Icc 0 1 ∧ ((∀ w, IsSmallShift ε w → ∀ S : LinkCobordism L₀ L₁,
      S.carrier = (fun q => q + w q) '' T.carrier → ∀ a' b', Icc a' b' ⊆ Icc 0 1 →
        |a' - a| ≤ ε → |b' - b| ≤ ε → (a = 0 → a' = 0) → (b = 1 → b' = 1) →
          S.IsIsotopyWindow centre radius a' b') ∨
    (∀ w, IsSmallShift ε w → ∀ S : LinkCobordism L₀ L₁,
      S.carrier = (fun q => q + w q) '' T.carrier → ∀ a' b', Icc a' b' ⊆ Icc 0 1 →
        |a' - a| ≤ ε → |b' - b| ≤ ε → (a = 0 → a' = 0) → (b = 1 → b' = 1) →
          S.IsLayeredWindow centre radius a' b') ∨
    ∀ w, IsSmallShift ε w → ∀ S : LinkCobordism L₀ L₁,
      S.carrier = (fun q => q + w q) '' T.carrier → ∀ a' b', Icc a' b' ⊆ Icc 0 1 →
        |a' - a| ≤ ε → |b' - b| ≤ ε → (a = 0 → a' = 0) → (b = 1 → b' = 1) →
          S.IsFlatWindow centre radius a' b')

variable {T}

/-- Every small window is stable. -/
private lemma exists_isStableWindow {centre : ℝ × ℝ} {radius a b : ℝ}
    (h : T.IsIsotopyWindow centre radius a b ∨ T.IsLayeredWindow centre radius a b ∨
      T.IsFlatWindow centre radius a b) :
    ∃ ε > 0, T.IsStableWindow ε centre radius a b := by
  rcases h with h | h | h
  · obtain ⟨ε, hε, h'⟩ := h.exists_stable
    exact ⟨ε, hε, h.lt, h.subset, Or.inl h'⟩
  · obtain ⟨ε, hε, h'⟩ := h.exists_stable
    exact ⟨ε, hε, h.lt, h.subset, Or.inr (Or.inl h')⟩
  · obtain ⟨ε, hε, h'⟩ := h.exists_stable
    exact ⟨ε, hε, h.lt, h.subset, Or.inr (Or.inr fun w hw S hS a' b' _ ha hb _ _ =>
      h' w hw S hS a' b' ha hb)⟩

/-- Stability for a size holds for every smaller one. -/
theorem IsStableWindow.mono {ε ε' : ℝ} {centre : ℝ × ℝ} {radius a b : ℝ}
    (h : T.IsStableWindow ε centre radius a b) (hle : ε' ≤ ε) :
    T.IsStableWindow ε' centre radius a b :=
  ⟨h.1, h.2.1, h.2.2.imp (fun H w hw S hS a' b' hs ha hb => H w (hw.mono hle) S hS a' b' hs
      (ha.trans hle) (hb.trans hle))
    (Or.imp (fun H w hw S hS a' b' hs ha hb => H w (hw.mono hle) S hS a' b' hs (ha.trans hle)
      (hb.trans hle))
      fun H w hw S hS a' b' hs ha hb => H w (hw.mono hle) S hS a' b' hs (ha.trans hle)
        (hb.trans hle))⟩

/-- Finitely many stable windows, and between any two shifts a chain of shifts of comparable size,
the `i`-th step changing only over a compact part, well inside, of the `i`-th window. -/
theorem HasSmallWindows.exists_localChain (h : T.HasSmallWindows) :
    ∃ (n : ℕ) (centre : Fin n → ℝ × ℝ) (radius a b : Fin n → ℝ) (A : Fin n → Set SpaceTime)
      (C ε : ℝ), 0 < C ∧ 0 < ε ∧
      (∀ i, T.IsStableWindow ε (centre i) (radius i) (a i) (b i)) ∧
      (∀ i, IsCompact (A i) ∧ ∀ p ∈ cthickening ε (A i),
        shadowPoint p ∈ openRoundDisc (centre i) (radius i) ∧
          (a i < p.2 ∨ a i = 0) ∧ (p.2 < b i ∨ b i = 1)) ∧
      ∀ η u v, IsSmallShift η u → IsSmallShift η v →
        ∃ w : ℕ → SpaceTime → SpaceTime, w 0 = u ∧ EqOn (w n) v T.carrier ∧
          (∀ k, IsSmallShift (C * η) (w k)) ∧
          ∀ i : Fin n, EqOn (w ((i : ℕ) + 1)) (w i) (A i)ᶜ := by
  choose r₀ a₀ b₀ _ _ _ ha₀ hb₀ _ hkind using fun p : T.carrier =>
    h (shadowPoint p.1) p.1.2 (T.mem_slab p.1 p.2) 1 one_pos
  set W : T.carrier → Set SpaceTime := fun p =>
    {q | shadowPoint q ∈ openRoundDisc (shadowPoint p.1) (r₀ p) ∧
      (a₀ p < q.2 ∨ a₀ p = 0) ∧ (q.2 < b₀ p ∨ b₀ p = 1)}
  have hW : ∀ p, IsOpen (W p) := fun p => by
    refine (isOpen_lt (by fun_prop [shadowPoint]) continuous_const).inter (IsOpen.inter ?_ ?_)
    · exact (isOpen_lt continuous_const continuous_snd).union isOpen_const
    · exact (isOpen_lt continuous_snd continuous_const).union isOpen_const
  have hmem : ∀ p : T.carrier, p.1 ∈ W p := fun p => by
    refine ⟨?_, ha₀ p, hb₀ p⟩
    have hr : 0 < r₀ p := by
      rcases hkind p with h' | h' | h' <;> exact h'.radius_pos
    simp [openRoundDisc, pow_pos hr 2]
  obtain ⟨t, ht⟩ := T.isCompact.elim_finite_subcover W hW
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hmem _⟩
  set c := fun i : Fin t.card => (t.equivFin.symm i : T.carrier)
  have hcover : T.carrier ⊆ ⋃ i, W (c i) := fun x hx => by
    obtain ⟨p, hp, hpx⟩ := mem_iUnion₂.1 (ht hx)
    exact mem_iUnion.2 ⟨t.equivFin ⟨p, hp⟩, by simpa [c] using hpx⟩
  obtain ⟨C, A, hC, hA, hfrag⟩ :=
    exists_fragmentation (F := SpaceTime) 2 T.isCompact (fun i => hW (c i)) hcover
  choose εs hεs hstable using fun i => exists_isStableWindow (hkind (c i))
  choose δ hδ hthick using fun i => (hA i).1.exists_cthickening_subset_open (hW (c i)) (hA i).2
  obtain ⟨ε, hε, hle⟩ : ∃ ε > 0, ∀ i, ε ≤ εs i ∧ ε ≤ δ i := by
    obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ∀ i, ε ≤ min (εs i) (δ i) ∧ 0 < ε := by
      rcases isEmpty_or_nonempty (Fin t.card) with he | he
      · exact ⟨1, fun i => isEmptyElim i⟩
      · refine ⟨Finset.univ.inf' Finset.univ_nonempty fun i => min (εs i) (δ i), fun i =>
          ⟨Finset.inf'_le _ (Finset.mem_univ i), (Finset.lt_inf'_iff _).2 fun j _ =>
            lt_min (hεs j) (hδ j)⟩⟩
    rcases isEmpty_or_nonempty (Fin t.card) with he | ⟨⟨j⟩⟩
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    · exact ⟨ε, (hε j).2, fun i => le_min_iff.1 (hε i).1⟩
  refine ⟨t.card, fun i => shadowPoint (c i).1, fun i => r₀ (c i), fun i => a₀ (c i),
    fun i => b₀ (c i), A, C, ε, hC, hε, fun i => (hstable i).mono (hle i).1,
    fun i => ⟨(hA i).1, fun p hp => hthick i (cthickening_mono (hle i).2 _ hp)⟩,
    fun η u v hu hv => ?_⟩
  have hjet : ∀ {f}, IsSmallShift η f → ∀ j ≤ 2, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ η :=
    fun {f} hf j hj x => by
    interval_cases j
    · rw [norm_iteratedFDeriv_zero]; exact hf.norm_le x
    · rw [norm_iteratedFDeriv_one]; exact hf.norm_fderiv_le x
    · rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
      exact hf.norm_fderiv_fderiv_le x
  obtain ⟨w, hw0, hwn, hwk, hwz, hwA⟩ :=
    hfrag η u v hu.contDiff hv.contDiff (hjet hu) (hjet hv)
  refine ⟨w, hw0, hwn, fun k => ⟨(hwk k).1,
    fun x => hwz k _ (hu.apply_zero x) (hv.apply_zero x),
    fun x => hwz k _ (hu.apply_one x) (hv.apply_one x), fun p => ?_, fun p => ?_, fun p => ?_⟩,
    hwA⟩
  · simpa using (hwk k).2 0 (by norm_num) p
  · simpa [norm_iteratedFDeriv_one] using (hwk k).2 1 (by norm_num) p
  · simpa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] using (hwk k).2 2 le_rfl p

end Canon.LinkCobordism
