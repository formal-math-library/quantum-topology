/-
Polygons with trivial stabiliser are finite.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.Visible
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card

/-!
# Polygons with trivial stabiliser are finite

On a compact surface the number of disjoint arcs that are not parallel to each other is bounded. A
polygon which no deck transformation but the identity preserves has as many such diagonals at one of
its vertices as it has other vertices, up to two, so it is finite.

## Main results

* `StatementNotions.OpenModuli.finite_of_rigid`.
-/

open FareySet

namespace StatementNotions.OpenModuli

variable {G C : Type*} [Group G] [CircularOrder C] [MulAction G C] {b : Set (Sym2 C)}

omit [Group G] [MulAction G C] in
/-- The ends of two crossing pairs that see each other see each other. -/
theorem Sees.of_crosses {u v u' v' : C} (h : Sees b u v) (h' : Sees b u' v')
    (hc : Crosses s(u, v) s(u', v')) : Sees b u u' := by
  intro s hs hc'
  have h1 := h s hs
  have h2 := h' s hs
  induction s using Sym2.ind with
  | _ e f =>
    obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw u
    simp only [crosses_iff, hL] at *
    grind

/-- **A polygon with trivial stabiliser is finite** if the number of disjoint arcs that are not
parallel is bounded. -/
theorem finite_of_rigid [IsFareyAction G C]
    (hb : ∀ (g : G) (x y : C), s(x, y) ∈ b → s(g • x, g • y) ∈ b) {M : ℕ}
    (hM : ∀ F : Finset (Sym2 C), (∀ s ∈ F, ¬ s.IsDiag) →
      (∀ s ∈ F, ∀ t ∈ F, ∀ g : G, ¬ Crosses s (Sym2.map (fun c => g • c) t)) →
      (∀ s ∈ F, ∀ t ∈ F, ∀ g : G, Sym2.map (fun c => g • c) s = t → s = t) → F.card ≤ M)
    {Q : Set C} (hQ : ∀ u ∈ Q, ∀ v ∈ Q, Sees b u v)
    (hmem : ∀ w, ∀ p ∈ Q, ∀ q ∈ Q, ∀ r ∈ Q, p ≠ q → q ≠ r → r ≠ p → Sees b p w → Sees b q w →
      Sees b r w → w ∈ Q)
    (hstab : ∀ g : G, ∀ p ∈ Q, ∀ q ∈ Q, ∀ r ∈ Q, p ≠ q → q ≠ r → r ≠ p → g • p ∈ Q → g • q ∈ Q →
      g • r ∈ Q → g = 1) : Q.Finite := by
  classical
  by_contra hinf
  obtain ⟨o, ho⟩ := (Set.not_finite.1 hinf).nonempty
  -- points that see the ends of a diagonal are in the polygon
  have hdiag : ∀ u ∈ Q, ∀ v ∈ Q, ∀ m ∈ Q, ∀ m' ∈ Q, Crosses s(u, v) s(m, m') → ∀ w, Sees b u w →
      Sees b v w → w ∈ Q := by
    intro u hu v hv m hm m' hm' hc w hw hw'
    by_cases hwu : w = u
    · rwa [hwu]
    by_cases hwv : w = v
    · rwa [hwv]
    have huv : u ≠ v := fun e => hc.not_isDiag_left (by simpa using e)
    have hpick : ∀ p ∈ Q, ∀ q ∈ Q, ∀ n ∈ Q, sbtw p n q → sbtw p w q → Sees b p w → Sees b q w →
        w ∈ Q := by
      intro p hp q hq n hn hpn hpw h1 h2
      have h3 := Sees.of_side hpn hpw (hQ p hp n hn) (hQ q hq n hn) h1 h2
      refine hmem w p hp q hq n hn ?_ ?_ ?_ h1 h2 h3
      · rintro rfl
        exact sbtw_irrefl_left_right hpn
      · rintro rfl
        exact sbtw_irrefl_right hpn
      · rintro rfl
        exact sbtw_irrefl_left hpn
    rw [crosses_iff] at hc
    rcases sbtw_or_sbtw (Ne.symm hwu) huv hwv with h | h
    · rcases hc with ⟨h1, -⟩ | ⟨h1, -⟩
      exacts [hpick u hu v hv m hm h1 h hw hw', hpick u hu v hv m' hm' h1 h hw hw']
    · have h := sbtw_cyclic_left h
      rcases hc with ⟨-, h1⟩ | ⟨-, h1⟩
      exacts [hpick v hv u hu m' hm' h1 h hw' hw, hpick v hv u hu m hm h1 h hw' hw]
  -- the diagonals at one vertex
  obtain ⟨L, hL0, hL⟩ := exists_linearOrder_sbtw o
  obtain ⟨F₀, hF₀, hcard⟩ :=
    ((Set.not_finite.1 hinf).sdiff (Set.finite_singleton o)).exists_subset_card_eq (M + 3)
  have hne : F₀.Nonempty := Finset.card_pos.1 (by omega)
  set m := F₀.min' hne
  set m' := F₀.max' hne
  have hm := hF₀ (F₀.min'_mem hne)
  have hm' := hF₀ (F₀.max'_mem hne)
  set F₁ := (F₀.erase m).erase m'
  have hF₁ : ∀ q ∈ F₁, q ∈ Q ∧ q ≠ o ∧ Crosses s(o, q) s(m, m') ∧ q ≠ m := by
    intro q hq
    obtain ⟨h1, h2, h3⟩ : q ≠ m' ∧ q ≠ m ∧ q ∈ F₀ := by simpa [F₁] using hq
    have h4 := hF₀ h3
    have h5 : m < q := lt_of_le_of_ne (F₀.min'_le q h3) (Ne.symm h2)
    have h6 : q < m' := lt_of_le_of_ne (F₀.le_max' q h3) h1
    have h7 : o < m := lt_of_le_of_ne (hL0 m) fun e => hm.2 e.symm
    refine ⟨h4.1, h4.2, ?_, h2⟩
    rw [crosses_iff, hL, hL]
    exact Or.inl ⟨Or.inl ⟨h7, h5⟩, Or.inr (Or.inr ⟨h7.trans h5, h6⟩)⟩
  have hcard₁ : M + 1 ≤ F₁.card := by
    have h1 := Finset.pred_card_le_card_erase (s := F₀) (a := m)
    have h2 := Finset.pred_card_le_card_erase (s := F₀.erase m) (a := m')
    change _ ≤ F₁.card at h2
    omega
  have hinj : Set.InjOn (fun q => s(o, q)) F₁ := fun q _ q' _ e => Sym2.congr_right.1 e
  have hle := hM (F₁.image fun q => s(o, q)) ?_ ?_ ?_
  · rw [Finset.card_image_of_injOn hinj] at hle
    omega
  · simp only [Finset.mem_image]
    rintro _ ⟨q, hq, rfl⟩
    simpa using (hF₁ q hq).2.1.symm
  · simp only [Finset.mem_image]
    rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ g hc
    obtain ⟨hqQ, -, hq1, -⟩ := hF₁ q hq
    obtain ⟨hqQ', hq0', hq1', -⟩ := hF₁ q' hq'
    rw [Sym2.map_mk] at hc
    have h1 := hQ o ho q hqQ
    have h2 := (hQ o ho q' hqQ').smul hb g
    have hc' : Crosses s(o, q) s(g • q', g • o) := by rwa [Sym2.eq_swap (a := g • q')]
    have h3 := h1.of_crosses h2 hc
    have h4 := h1.of_crosses h2.symm hc'
    have h5 := h1.symm.of_crosses h2 (by rwa [Sym2.eq_swap (a := q)])
    have h6 := h1.symm.of_crosses h2.symm (by rwa [Sym2.eq_swap (a := q)])
    have h7 := hdiag o ho q hqQ m hm.1 m' hm'.1 hq1 _ h3 h5
    have h8 := hdiag o ho q hqQ m hm.1 m' hm'.1 hq1 _ h4 h6
    have h9 : g⁻¹ • o ∈ Q := hdiag o ho q' hqQ' m hm.1 m' hm'.1 hq1' _
      (by simpa using (h3.smul hb g⁻¹).symm) (by simpa using (h4.smul hb g⁻¹).symm)
    have hmem' : ∀ w, (w = g • o ∨ w = g • q') → o ≠ w := by
      rintro w hw rfl
      refine not_crosses_of_mem (Sym2.mem_mk_left o q) ?_ hc
      rw [Sym2.mem_iff]
      exact hw
    have hg := hstab g o ho q' hqQ' _ h9 hq0'.symm
      (fun e => hmem' _ (Or.inr rfl) (by rw [e, smul_inv_smul]))
      (fun e => hmem' _ (Or.inl rfl) (by rw [← inv_smul_eq_iff, e])) h7 h8 (by simpa using ho)
    rw [hg, one_smul] at hmem'
    exact hmem' o (Or.inl rfl) rfl
  · simp only [Finset.mem_image]
    rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ g he
    obtain ⟨hqQ, hq0, hq1, hqm⟩ := hF₁ q hq
    obtain ⟨hqQ', hq0', hq1', -⟩ := hF₁ q' hq'
    rw [Sym2.map_mk] at he
    have h1 := (hQ o ho m hm.1).smul hb g
    have h2 := (hQ q hqQ m hm.1).smul hb g
    have h3 : g • o ∈ Q ∧ g • q ∈ Q ∧ g • m ∈ Q := by
      rcases Sym2.eq_iff.1 he with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e'] <;> rw [e] at h1 <;>
        rw [e'] at h2
      · exact ⟨ho, hqQ', hdiag o ho q' hqQ' m hm.1 m' hm'.1 hq1' _ h1 h2⟩
      · exact ⟨hqQ', ho, hdiag o ho q' hqQ' m hm.1 m' hm'.1 hq1' _ h2 h1⟩
    have hg := hstab g o ho q hqQ m hm.1 hq0.symm hqm (fun e => hm.2 e) h3.1 h3.2.1 h3.2.2
    rwa [hg, one_smul, one_smul] at he

end StatementNotions.OpenModuli
