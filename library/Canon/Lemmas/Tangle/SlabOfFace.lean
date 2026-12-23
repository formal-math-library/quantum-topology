/-
The part of a framed tangle between two levels, one of which may be a face of the box.
-/
import Canon.Lemmas.Tangle.SlabOf

/-!
# The parts of a framed tangle from a face of its box

A framed tangle need not be vertical near the faces of its box: an end may even be tangent to a
face.  The part of a framed tangle `T` between two heights `z₀ < z₁` is still a framed tangle
when each of the two heights is a face of the box (`z₀ = 0`, `z₁ = T.height`) or a height near
which `T` is vertical and carries the framing `(0, -1, 0)`
(`FramedTangleB.exists_isSlabOf_of_face`; with the pieces of `T` between the levels as the arcs
of the part: `FramedTangleB.exists_isSlabOf_pieces_of_face`).  For two heights near which `T` is
vertical and flat this is `FramedTangleB.exists_isSlabOf`.

A point of a component on a face of the box is an end point of an arc
(`TangleB.isLeft_and_eq_of_comp_height_eq_face`).  So the facts on the pieces of a tangle between
two levels (`TangleB.IsPiece`) which follow, at a level where the tangle is vertical, from the
nonzero vertical velocity, hold at a face as well: the pieces are finite in number
(`TangleB.finite_setOf_isPiece_of_face`), two of them have no common point
(`TangleB.IsPiece.eq_of_comp_eq_of_face`), and every point at a height between the levels lies on
a piece or on a closed curve which stays strictly between the levels
(`TangleB.exists_isPiece_of_mem_Icc_of_face`).
-/

open Set Filter
open scoped Topology ContDiff

namespace TangleB

variable {a c : ℕ}

/-! ### Spans -/

/-- Two spans with a common time are equal, unless one of them begins where the other ends. -/
theorem IsSpan.eq_of_mem_Icc_of_ne {h : ℝ → ℝ} {z₀ z₁ s t s' t' τ : ℝ} (H : IsSpan h z₀ z₁ s t)
    (H' : IsSpan h z₀ z₁ s' t') (hne : s' ≠ t) (hne' : s ≠ t') (hτ : τ ∈ Icc s t)
    (hτ' : τ ∈ Icc s' t') : s = s' ∧ t = t' := by
  rcases lt_or_ge (max s s') (min t t') with hlt | hge
  · obtain ⟨m, hm1, hm2⟩ := exists_between hlt
    exact H.eq_of_mem_Ioo H' ⟨(le_max_left _ _).trans_lt hm1, hm2.trans_le (min_le_left _ _)⟩
      ⟨(le_max_right _ _).trans_lt hm1, hm2.trans_le (min_le_right _ _)⟩
  · exfalso
    rcases le_total s s' with hss | hss <;> rcases le_total t t' with htt | htt
    · rw [max_eq_right hss, min_eq_left htt] at hge
      exact hne (le_antisymm (hτ'.1.trans hτ.2) hge)
    · rw [max_eq_right hss, min_eq_right htt] at hge
      exact absurd H'.1 (not_lt.2 hge)
    · rw [max_eq_left hss, min_eq_left htt] at hge
      exact absurd H.1 (not_lt.2 hge)
    · rw [max_eq_left hss, min_eq_right htt] at hge
      exact hne' (le_antisymm (hτ.1.trans hτ'.2) hge)

/-! ### Points of a tangle at a face or at a level where it is vertical -/

/-- A point of a component on the bottom or on the top face of the box is an end point of an
arc. -/
theorem isLeft_and_eq_of_comp_height_eq_face (T : TangleB a c) {L : ℝ}
    (hL : L = 0 ∨ L = T.height) {κ : Fin a ⊕ Fin c} {t : ℝ} (ht : t ∈ familyDomain κ)
    (hz : (T.comp κ t).2.2 = L) : κ.isLeft = true ∧ (t = 0 ∨ t = 1) := by
  have hbox : ∀ p : ℝ × ℝ × ℝ, p ∈ openBox T.width T.height → p.2.2 ≠ L := by
    rintro p hp e
    rcases hL with rfl | rfl
    · exact hp.2.2.2.2.1.ne' e
    · exact hp.2.2.2.2.2.ne e
  rcases κ with i | j
  · refine ⟨rfl, ?_⟩
    rcases eq_zero_or_eq_one_or_mem_Ioo ht with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd hz (hbox _ (T.arc_mem_openBox i t h))
  · exact absurd hz (hbox _ (T.circle_mem_openBox j t))

/-- A point of a component on a face of the box, or at a height near which the tangle is
vertical, lies in the plane `y = 0`. -/
theorem comp_snd_fst_eq_zero_of_face {T : TangleB a c} {L : ℝ}
    (hL : L = 0 ∨ L = T.height ∨ T.IsVerticalAt L) {κ : Fin a ⊕ Fin c} {t : ℝ}
    (ht : t ∈ familyDomain κ) (hz : (T.comp κ t).2.2 = L) : (T.comp κ t).2.1 = 0 := by
  have hface : L = 0 ∨ L = T.height → (T.comp κ t).2.1 = 0 := fun hL' => by
    obtain ⟨hκ, ht'⟩ := T.isLeft_and_eq_of_comp_height_eq_face hL' ht hz
    rcases κ with i | j
    · rcases ht' with rfl | rfl
      · exact (T.arc_zero_mem i).2.2.1
      · exact (T.arc_one_mem i).2.2.1
    · exact absurd hκ (by simp)
  rcases hL with h | h | h
  · exact hface (Or.inl h)
  · exact hface (Or.inr h)
  · exact (h.of_comp ht hz).1

/-- At a point of a component on a face of the box, or at a height near which the tangle is
vertical, the height has a nonzero derivative, unless the point is an end point of an arc. -/
theorem deriv_comp_height_ne_zero_or_of_face {T : TangleB a c} {L : ℝ}
    (hL : L = 0 ∨ L = T.height ∨ T.IsVerticalAt L) {κ : Fin a ⊕ Fin c} {t : ℝ}
    (ht : t ∈ familyDomain κ) (hz : (T.comp κ t).2.2 = L) :
    (deriv (T.comp κ) t).2.2 ≠ 0 ∨ κ.isLeft = true ∧ (t = 0 ∨ t = 1) := by
  rcases hL with h | h | h
  · exact Or.inr (T.isLeft_and_eq_of_comp_height_eq_face (Or.inl h) ht hz)
  · exact Or.inr (T.isLeft_and_eq_of_comp_height_eq_face (Or.inr h) ht hz)
  · exact Or.inl (h.of_comp ht hz).2

/-- A span of the height of a component between two levels, each a face of the box or a height
near which the tangle is vertical, does not begin where another one ends, unless the common
parameter is an end of an arc. -/
theorem isLeft_and_eq_of_isSpan_adjacent {T : TangleB a c} {z₀ z₁ : ℝ}
    (h₀ : z₀ = 0 ∨ z₀ = T.height ∨ T.IsVerticalAt z₀)
    (h₁ : z₁ = 0 ∨ z₁ = T.height ∨ T.IsVerticalAt z₁) {κ : Fin a ⊕ Fin c} {s t t' : ℝ}
    (H : IsSpan (fun u => (T.comp κ u).2.2) z₀ z₁ s t)
    (H' : IsSpan (fun u => (T.comp κ u).2.2) z₀ z₁ t t') (ht : t ∈ familyDomain κ) :
    κ.isLeft = true ∧ (t = 0 ∨ t = 1) := by
  have hd : (deriv (T.comp κ) t).2.2 ≠ 0 ∨ κ.isLeft = true ∧ (t = 0 ∨ t = 1) := by
    rcases H.2.2.1 with e | e
    · exact deriv_comp_height_ne_zero_or_of_face h₀ ht e
    · exact deriv_comp_height_ne_zero_or_of_face h₁ ht e
  rcases hd with hd | hd
  · exact (H.false_of_adjacent H' (by rw [(T.hasDerivAt_comp_height κ t).deriv]; exact hd)).elim
  · exact hd

/-! ### The pieces of a tangle between two levels, faces allowed -/

/-- The pieces of a tangle between two levels, each a face of the box or a height near which the
tangle is vertical, are finite in number. -/
theorem finite_setOf_isPiece_of_face {T : TangleB a c} {z₀ z₁ : ℝ}
    (h₀ : z₀ = 0 ∨ z₀ = T.height ∨ T.IsVerticalAt z₀)
    (h₁ : z₁ = 0 ∨ z₁ = T.height ∨ T.IsVerticalAt z₁) : {p | T.IsPiece z₀ z₁ p}.Finite := by
  have hlev : ∀ (κ : Fin a ⊕ Fin c) (L : ℝ), (L = 0 ∨ L = T.height ∨ T.IsVerticalAt L) →
      {u | u ∈ Icc (0 : ℝ) 1 ∧ (T.comp κ u).2.2 = L}.Finite := by
    intro κ L hL
    have hdom : ∀ u ∈ Icc (0 : ℝ) 1, u ∈ familyDomain κ := fun u hu => by
      rcases κ with i | j
      · exact hu
      · exact mem_univ u
    have hface : L = 0 ∨ L = T.height →
        {u | u ∈ Icc (0 : ℝ) 1 ∧ (T.comp κ u).2.2 = L}.Finite := fun hL' =>
      ((finite_singleton (1 : ℝ)).insert 0).subset fun u hu =>
        (T.isLeft_and_eq_of_comp_height_eq_face hL' (hdom u hu.1) hu.2).2
    rcases hL with h | h | h
    · exact hface (Or.inl h)
    · exact hface (Or.inr h)
    · exact finite_setOf_eq_of_hasDerivAt (T.contDiff_comp_height κ).continuous fun u hu e =>
        ⟨_, (h.of_comp (hdom u hu) e).2, T.hasDerivAt_comp_height κ u⟩
  refine Set.Finite.of_finite_image (f := fun p : (Fin a ⊕ Fin c) × ℝ × ℝ => (p.1, p.2.1)) ?_ ?_
  · refine (Set.finite_iUnion fun κ : Fin a ⊕ Fin c =>
      ((hlev κ z₀ h₀).union (hlev κ z₁ h₁)).image fun u => (κ, u)).subset ?_
    rintro _ ⟨⟨κ, s, t⟩, hp, rfl⟩
    refine mem_iUnion.2 ⟨κ, s, ?_, rfl⟩
    have hs : s ∈ Icc (0 : ℝ) 1 := ⟨hp.2.1, hp.2.2.1.le⟩
    rcases hp.1.2.1 with e | e
    · exact Or.inl ⟨hs, e⟩
    · exact Or.inr ⟨hs, e⟩
  · rintro ⟨κ, s, t⟩ hp ⟨κ', s', t'⟩ hp' e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain ⟨m, hm1, hm2⟩ := exists_between (lt_min hp.1.1 hp'.1.1)
    obtain ⟨-, rfl⟩ := hp.1.eq_of_mem_Ioo hp'.1 ⟨hm1, hm2.trans_le (min_le_left _ _)⟩
      ⟨hm1, hm2.trans_le (min_le_right _ _)⟩
    rfl

/-- Two pieces with a common point are the same piece, and the point has the same parameter on
both; the levels may be faces of the box. -/
theorem IsPiece.eq_of_comp_eq_of_face {T : TangleB a c} {z₀ z₁ : ℝ}
    (h₀ : z₀ = 0 ∨ z₀ = T.height ∨ T.IsVerticalAt z₀)
    (h₁ : z₁ = 0 ∨ z₁ = T.height ∨ T.IsVerticalAt z₁) {p p' : (Fin a ⊕ Fin c) × ℝ × ℝ}
    (hp : T.IsPiece z₀ z₁ p) (hp' : T.IsPiece z₀ z₁ p') {τ τ' : ℝ} (hτ : τ ∈ Icc p.2.1 p.2.2)
    (hτ' : τ' ∈ Icc p'.2.1 p'.2.2) (e : T.comp p.1 τ = T.comp p'.1 τ') : p = p' ∧ τ = τ' := by
  have hdomτ := hp.mem_familyDomain hτ
  have hdomτ' := hp'.mem_familyDomain hτ'
  obtain ⟨κ, s, t⟩ := p
  obtain ⟨κ', s', t'⟩ := p'
  have hs0 : 0 ≤ s := hp.2.1
  have hs1 : s < 1 := hp.2.2.1
  have hs0' : 0 ≤ s' := hp'.2.1
  have hs1' : s' < 1 := hp'.2.2.1
  rcases κ with i | j <;> rcases κ' with i' | j'
  · obtain ⟨rfl, rfl⟩ := T.arc_injective i i' τ hdomτ τ' hdomτ' e
    have H : IsSpan (fun u => (T.comp (Sum.inl i) u).2.2) z₀ z₁ s t := hp.1
    have H' : IsSpan (fun u => (T.comp (Sum.inl i) u).2.2) z₀ z₁ s' t' := hp'.1
    have ht1 : t ≤ 1 := hp.2.2.2 rfl
    have ht1' : t' ≤ 1 := hp'.2.2.2 rfl
    have hne : s' ≠ t := by
      intro e'
      rw [e'] at H'
      rcases (isLeft_and_eq_of_isSpan_adjacent h₀ h₁ H H' ⟨by linarith [H.1], ht1⟩).2 with h | h
      · linarith [H.1]
      · linarith
    have hne' : s ≠ t' := by
      intro e'
      rw [e'] at H
      rcases (isLeft_and_eq_of_isSpan_adjacent h₀ h₁ H' H ⟨by linarith [H'.1], ht1'⟩).2
        with h | h
      · linarith [H'.1]
      · linarith
    obtain ⟨rfl, rfl⟩ := H.eq_of_mem_Icc_of_ne H' hne hne' hτ hτ'
    exact ⟨rfl, rfl⟩
  · exact absurd e (T.arc_ne_circle i j' τ hdomτ τ')
  · exact absurd e.symm (T.arc_ne_circle i' j τ' hdomτ' τ)
  · obtain ⟨rfl, n, hn⟩ := T.circle_eq_imp e
    have hper : Function.Periodic (fun t => (T.comp (Sum.inr j) t).2.2) 1 := fun t => by
      show (T.circle j (t + 1)).2.2 = (T.circle j t).2.2
      rw [T.circle_periodic j t]
    have H : IsSpan (fun u => (T.comp (Sum.inr j) u).2.2) z₀ z₁ s t := hp.1
    have hsh : IsSpan (fun u => (T.comp (Sum.inr j) u).2.2) z₀ z₁ (s' + n) (t' + n) :=
      hp'.1.add_int hper n
    have hτn : τ ∈ Icc (s' + n) (t' + n) := by
      have e1 : τ = τ' + n := by linarith
      rw [e1]
      exact ⟨by linarith [hτ'.1], by linarith [hτ'.2]⟩
    have hne : s' + n ≠ t := by
      intro e'
      rw [e'] at hsh
      exact absurd (isLeft_and_eq_of_isSpan_adjacent h₀ h₁ H hsh (mem_univ _)).1 (by simp)
    have hne' : s ≠ t' + n := by
      intro e'
      rw [e'] at H
      exact absurd (isLeft_and_eq_of_isSpan_adjacent h₀ h₁ hsh H (mem_univ _)).1 (by simp)
    obtain ⟨e1, e2⟩ := H.eq_of_mem_Icc_of_ne hsh hne hne' hτ hτn
    have h1 : (-1 : ℝ) < n := by linarith
    have h2 : (n : ℝ) < 1 := by linarith
    have h3 : -1 < n := by exact_mod_cast h1
    have h4 : n < 1 := by exact_mod_cast h2
    have h5 : n = 0 := by omega
    rw [h5, Int.cast_zero] at hn e1 e2
    simp only [add_zero] at e1 e2
    subst e1 e2
    exact ⟨rfl, by linarith⟩

/-- Near a point of a component at one of two levels, each a face of the box or a height near
which the tangle is vertical, the component lies strictly between the levels on one side of the
point, inside its domain. -/
theorem eventually_comp_mem_Ioo_of_level_of_face {T : TangleB a c} {z₀ z₁ : ℝ} (h0 : 0 ≤ z₀)
    (h01 : z₀ < z₁) (h1 : z₁ ≤ T.height) (h₀ : z₀ = 0 ∨ z₀ = T.height ∨ T.IsVerticalAt z₀)
    (h₁ : z₁ = 0 ∨ z₁ = T.height ∨ T.IsVerticalAt z₁) {κ : Fin a ⊕ Fin c} {τ : ℝ}
    (hτ : τ ∈ familyDomain κ)
    (hlev : (T.comp κ τ).2.2 = z₀ ∨ (T.comp κ τ).2.2 = z₁) :
    (∀ᶠ u in 𝓝[<] τ, u ∈ familyDomain κ ∧ (T.comp κ u).2.2 ∈ Ioo z₀ z₁) ∨
      ∀ᶠ u in 𝓝[>] τ, u ∈ familyDomain κ ∧ (T.comp κ u).2.2 ∈ Ioo z₀ z₁ := by
  have hd : (deriv (T.comp κ) τ).2.2 ≠ 0 ∨ κ.isLeft = true ∧ (τ = 0 ∨ τ = 1) := by
    rcases hlev with e | e
    · exact deriv_comp_height_ne_zero_or_of_face h₀ hτ e
    · exact deriv_comp_height_ne_zero_or_of_face h₁ hτ e
  rcases κ with i | j
  · rcases eq_zero_or_eq_one_or_mem_Ioo hτ with rfl | rfl | hint
    · exact Or.inr (T.eventually_arc_mem_Ioo_of_end h0 h01 h1 i (Or.inl rfl) hlev
        nhdsWithin_le_nhds (Ioo_mem_nhdsGT one_pos))
    · exact Or.inl (T.eventually_arc_mem_Ioo_of_end h0 h01 h1 i (Or.inr rfl) hlev
        nhdsWithin_le_nhds (Ioo_mem_nhdsLT one_pos))
    · have hd0 : (deriv (T.comp (Sum.inl i)) τ).2.2 ≠ 0 := by
        rcases hd with hd | ⟨-, h | h⟩
        · exact hd
        · exact absurd hint.1 (by rw [h]; exact lt_irrefl _)
        · exact absurd hint.2 (by rw [h]; exact lt_irrefl _)
      have hdom : ∀ᶠ u in 𝓝 τ, u ∈ familyDomain (a := a) (c := c) (Sum.inl i) :=
        Icc_mem_nhds hint.1 hint.2
      rcases eventually_mem_Ioo_of_hasDerivAt h01 (T.hasDerivAt_comp_height _ τ) hd0 hlev
        with hL | hR
      · exact Or.inl ((hdom.filter_mono nhdsWithin_le_nhds).and hL)
      · exact Or.inr ((hdom.filter_mono nhdsWithin_le_nhds).and hR)
  · have hd0 : (deriv (T.comp (Sum.inr j)) τ).2.2 ≠ 0 := by
      rcases hd with hd | ⟨h, -⟩
      · exact hd
      · exact absurd h (by simp)
    rcases eventually_mem_Ioo_of_hasDerivAt h01 (T.hasDerivAt_comp_height _ τ) hd0 hlev
      with hL | hR
    · exact Or.inl (hL.mono fun u hu => ⟨mem_univ u, hu⟩)
    · exact Or.inr (hR.mono fun u hu => ⟨mem_univ u, hu⟩)

/-- A point of a component at a height between two levels, each a face of the box or a height
near which the tangle is vertical, lies on a closed curve that stays strictly between the
levels, or on a piece; for a closed curve the parameter is moved by an integer. -/
theorem exists_isPiece_of_mem_Icc_of_face {T : TangleB a c} {z₀ z₁ : ℝ} (h0 : 0 ≤ z₀)
    (h01 : z₀ < z₁) (h1 : z₁ ≤ T.height) (h₀ : z₀ = 0 ∨ z₀ = T.height ∨ T.IsVerticalAt z₀)
    (h₁ : z₁ = 0 ∨ z₁ = T.height ∨ T.IsVerticalAt z₁) {κ : Fin a ⊕ Fin c} {τ : ℝ}
    (hτ : τ ∈ familyDomain κ) (hz : (T.comp κ τ).2.2 ∈ Icc z₀ z₁) :
    (∃ j, κ = Sum.inr j ∧ ∀ t, (T.circle j t).2.2 ∈ Ioo z₀ z₁) ∨
      ∃ (s t : ℝ) (n : ℤ), T.IsPiece z₀ z₁ (κ, s, t) ∧ (κ.isLeft = true → n = 0) ∧
        τ - n ∈ Icc s t := by
  by_cases hin : (T.comp κ τ).2.2 ∈ Ioo z₀ z₁
  · rcases exists_isPiece_of_mem_Ioo h0 h1 hτ hin with hc | ⟨s, t, n, hp, hn, hmem⟩
    · exact Or.inl hc
    · exact Or.inr ⟨s, t, n, hp, hn, Ioo_subset_Icc_self hmem⟩
  · have hlev : (T.comp κ τ).2.2 = z₀ ∨ (T.comp κ τ).2.2 = z₁ := by
      rcases eq_or_lt_of_le hz.1 with e | hlt
      · exact Or.inl e.symm
      · rcases eq_or_lt_of_le hz.2 with e | hlt'
        · exact Or.inr e
        · exact absurd ⟨hlt, hlt'⟩ hin
    have hshift : ∀ (x : ℝ) (n : ℤ), (κ.isLeft = true → n = 0) →
        (T.comp κ (x + n)).2.2 = (T.comp κ x).2.2 := by
      intro x n hn
      have h := (T.comp_sub_int κ (x + n) hn).1
      rw [add_sub_cancel_right] at h
      rw [h]
    rcases eventually_comp_mem_Ioo_of_level_of_face h0 h01 h1 h₀ h₁ hτ hlev with hL | hR
    · obtain ⟨b, hb, hsub⟩ := (nhdsLT_basis τ).eventually_iff.1 hL
      have hb' : b < τ := hb
      have hu : (b + τ) / 2 ∈ Ioo b τ := ⟨by linarith, by linarith⟩
      rcases exists_isPiece_of_mem_Ioo h0 h1 (hsub hu).1 (hsub hu).2 with
        hc | ⟨s, t, n, hp, hn, hmem⟩
      · exact Or.inl hc
      · refine Or.inr ⟨s, t, n, hp, hn, by linarith [hmem.1], ?_⟩
        by_contra hcon
        have hcon' := not_le.1 hcon
        have hx : t + n ∈ Ioo b τ := ⟨by linarith [hmem.2, hu.1], by linarith⟩
        have h2 := (hsub hx).2
        rw [hshift t n hn] at h2
        exact notMem_Ioo_of_eq_or_eq hp.1.2.2.1 h2
    · obtain ⟨b, hb, hsub⟩ := (nhdsGT_basis τ).eventually_iff.1 hR
      have hb' : τ < b := hb
      have hu : (τ + b) / 2 ∈ Ioo τ b := ⟨by linarith, by linarith⟩
      rcases exists_isPiece_of_mem_Ioo h0 h1 (hsub hu).1 (hsub hu).2 with
        hc | ⟨s, t, n, hp, hn, hmem⟩
      · exact Or.inl hc
      · refine Or.inr ⟨s, t, n, hp, hn, ?_, by linarith [hmem.2]⟩
        by_contra hcon
        have hcon' := not_le.1 hcon
        have hx : s + n ∈ Ioo τ b := ⟨by linarith, by linarith [hmem.1, hu.2]⟩
        have h2 := (hsub hx).2
        rw [hshift s n hn] at h2
        exact notMem_Ioo_of_eq_or_eq hp.1.2.1 h2

/-- The end points of the curve of a piece lie on the end lines of the box between the levels;
the levels may be faces of the box. -/
theorem IsPiece.pieceCurve_mem_endLines_of_face {T : TangleB a c} {z₀ z₁ : ℝ}
    (h₀ : z₀ = 0 ∨ z₀ = T.height ∨ T.IsVerticalAt z₀)
    (h₁ : z₁ = 0 ∨ z₁ = T.height ∨ T.IsVerticalAt z₁) {p : (Fin a ⊕ Fin c) × ℝ × ℝ}
    (hp : T.IsPiece z₀ z₁ p) {u : ℝ} (hu : u = 0 ∨ u = 1) :
    T.pieceCurve z₀ p u ∈ endLines T.width (z₁ - z₀) := by
  obtain ⟨τ, hτ, e, hlev⟩ : ∃ τ ∈ Icc p.2.1 p.2.2, (p.2.2 - p.2.1) * u + p.2.1 = τ ∧
      ((T.comp p.1 τ).2.2 = z₀ ∨ (T.comp p.1 τ).2.2 = z₁) := by
    rcases hu with rfl | rfl
    · exact ⟨p.2.1, ⟨le_rfl, hp.1.1.le⟩, by ring, hp.1.2.1⟩
    · exact ⟨p.2.2, ⟨hp.1.1.le, le_rfl⟩, by ring, hp.1.2.2.1⟩
  have hdom := hp.mem_familyDomain hτ
  have hx := T.comp_fst_mem_Ioo hdom
  have hy : (T.comp p.1 τ).2.1 = 0 := by
    rcases hlev with e' | e'
    · exact comp_snd_fst_eq_zero_of_face h₀ hdom e'
    · exact comp_snd_fst_eq_zero_of_face h₁ hdom e'
  rw [T.pieceCurve_apply, e]
  refine ⟨hx.1, hx.2, hy, ?_⟩
  rcases hlev with e' | e'
  · exact Or.inl (by rw [e', sub_self])
  · exact Or.inr (by rw [e'])

/-- Two curves of pieces meet only if the pieces are the same, and then at the same parameter;
the levels may be faces of the box. -/
theorem IsPiece.eq_of_pieceCurve_eq_of_face {T : TangleB a c} {z₀ z₁ : ℝ}
    (h₀ : z₀ = 0 ∨ z₀ = T.height ∨ T.IsVerticalAt z₀)
    (h₁ : z₁ = 0 ∨ z₁ = T.height ∨ T.IsVerticalAt z₁) {p p' : (Fin a ⊕ Fin c) × ℝ × ℝ}
    (hp : T.IsPiece z₀ z₁ p) (hp' : T.IsPiece z₀ z₁ p') {u u' : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hu' : u' ∈ Icc (0 : ℝ) 1) (e : T.pieceCurve z₀ p u = T.pieceCurve z₀ p' u') :
    p = p' ∧ u = u' := by
  obtain ⟨rfl, eτ⟩ := IsPiece.eq_of_comp_eq_of_face h₀ h₁ hp hp' (affine_mem_Icc hp.1.1 hu)
    (affine_mem_Icc hp'.1.1 hu') (add_right_cancel e)
  exact ⟨rfl, mul_left_cancel₀ (sub_pos.2 hp.1.1).ne' (add_right_cancel eτ)⟩

end TangleB

namespace FramedTangleB

variable {a c : ℕ}

/-- The framing at the end points of the curve of a piece between two levels, each a face of the
box or a height near which the framing is flat, is `(0, -1, 0)`. -/
theorem pieceFrame_end_of_face (T : FramedTangleB a c) {z₀ z₁ : ℝ}
    (hf₀ : z₀ = 0 ∨ z₀ = T.height ∨ T.IsFlatAt z₀)
    (hf₁ : z₁ = 0 ∨ z₁ = T.height ∨ T.IsFlatAt z₁) {p : (Fin a ⊕ Fin c) × ℝ × ℝ}
    (hp : T.toTangleB.IsPiece z₀ z₁ p) {u : ℝ} (hu : u = 0 ∨ u = 1) :
    T.pieceFrame p u = (0, -1, 0) := by
  obtain ⟨τ, hτ, e, hlev⟩ : ∃ τ ∈ Icc p.2.1 p.2.2, (p.2.2 - p.2.1) * u + p.2.1 = τ ∧
      ((T.toTangleB.comp p.1 τ).2.2 = z₀ ∨ (T.toTangleB.comp p.1 τ).2.2 = z₁) := by
    rcases hu with rfl | rfl
    · exact ⟨p.2.1, ⟨le_rfl, hp.1.1.le⟩, by ring, hp.1.2.1⟩
    · exact ⟨p.2.2, ⟨hp.1.1.le, le_rfl⟩, by ring, hp.1.2.2.1⟩
  have hdom := hp.mem_familyDomain hτ
  have key : ∀ L : ℝ, (L = 0 ∨ L = T.height ∨ T.IsFlatAt L) →
      (T.toTangleB.comp p.1 τ).2.2 = L → T.compFrame p.1 τ = (0, -1, 0) := by
    intro L hL hz
    have hface : L = 0 ∨ L = T.height → T.compFrame p.1 τ = (0, -1, 0) := fun hL' => by
      obtain ⟨hκ, ht'⟩ := T.toTangleB.isLeft_and_eq_of_comp_height_eq_face hL' hdom hz
      obtain ⟨κ, s, t⟩ := p
      rcases κ with i | j
      · rcases ht' with h | h
        · rw [h]
          exact T.arcFrame_zero i
        · rw [h]
          exact T.arcFrame_one i
      · exact absurd hκ (by simp)
    rcases hL with h | h | h
    · exact hface (Or.inl h)
    · exact hface (Or.inr h)
    · exact h.compFrame_eq hdom hz
  rw [pieceFrame, e]
  rcases hlev with e' | e'
  · exact key z₀ hf₀ e'
  · exact key z₁ hf₁ e'

/-! ### The part of a framed tangle between two levels, faces allowed -/

/-- The pieces of a framed tangle between two levels, each a face of the box or a height near
which the tangle is vertical and flat, and its closed curves strictly between the levels, are
the components of a framed tangle in the box between the levels. -/
theorem exists_slab_aux_of_face {T : FramedTangleB a c} {z₀ z₁ : ℝ} (h01 : z₀ < z₁)
    (hv₀ : z₀ = 0 ∨ z₀ = T.height ∨ T.toTangleB.IsVerticalAt z₀)
    (hv₁ : z₁ = 0 ∨ z₁ = T.height ∨ T.toTangleB.IsVerticalAt z₁)
    (hf₀ : z₀ = 0 ∨ z₀ = T.height ∨ T.IsFlatAt z₀)
    (hf₁ : z₁ = 0 ∨ z₁ = T.height ∨ T.IsFlatAt z₁) :
    ∃ (a' c' : ℕ) (S : FramedTangleB a' c') (e : Fin a' ≃ {p // T.toTangleB.IsPiece z₀ z₁ p})
      (f : Fin c' ≃ {j : Fin c // ∀ t, (T.circle j t).2.2 ∈ Ioo z₀ z₁}),
      S.width = T.width ∧ S.height = z₁ - z₀ ∧
      (∀ n, S.arc n = T.toTangleB.pieceCurve z₀ (e n)) ∧
      (∀ n, S.arcFrame n = T.pieceFrame (e n)) ∧
      (∀ m, S.circle m = fun u => T.circle (f m) u + (0, 0, -z₀)) ∧
      ∀ m, S.circleFrame m = T.circleFrame (f m) := by
  have : Finite {p // T.toTangleB.IsPiece z₀ z₁ p} :=
    (TangleB.finite_setOf_isPiece_of_face hv₀ hv₁).to_subtype
  obtain ⟨e, he⟩ : ∃ e : Fin (Nat.card {p // T.toTangleB.IsPiece z₀ z₁ p}) ≃
      {p // T.toTangleB.IsPiece z₀ z₁ p}, e = (Finite.equivFin _).symm := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : Fin (Nat.card {j : Fin c // ∀ t, (T.circle j t).2.2 ∈ Ioo z₀ z₁}) ≃
      {j : Fin c // ∀ t, (T.circle j t).2.2 ∈ Ioo z₀ z₁}, f = (Finite.equivFin _).symm :=
    ⟨_, rfl⟩
  refine ⟨_, _,
    { width := T.width
      height := z₁ - z₀
      width_pos := T.width_pos
      height_pos := sub_pos.2 h01
      arc := fun n => T.toTangleB.pieceCurve z₀ (e n)
      circle := fun m u => T.circle (f m) u + (0, 0, -z₀)
      arc_contDiff := fun n => T.toTangleB.pieceCurve_contDiff z₀ _
      circle_contDiff := fun m => (T.circle_contDiff (f m)).add contDiff_const
      circle_periodic := fun m u => by
        show T.circle (f m) (u + 1) + (0, 0, -z₀) = T.circle (f m) u + (0, 0, -z₀)
        rw [T.circle_periodic (f m) u]
      arc_deriv_ne_zero := fun n u hu => (e n).2.deriv_pieceCurve_ne_zero hu
      circle_deriv_ne_zero := fun m u => by
        rw [deriv_add_const]
        exact T.circle_deriv_ne_zero (f m) u
      arc_injective := fun n n' u hu u' hu' h => by
        obtain ⟨h1, h2⟩ :=
          TangleB.IsPiece.eq_of_pieceCurve_eq_of_face hv₀ hv₁ (e n).2 (e n').2 hu hu' h
        exact ⟨e.injective (Subtype.ext h1), h2⟩
      circle_injective := fun m m' u hu u' hu' h => by
        obtain ⟨h1, h2⟩ := T.circle_injective (f m) (f m') u hu u' hu' (add_right_cancel h)
        exact ⟨f.injective (Subtype.ext h1), h2⟩
      arc_ne_circle := fun n m u hu u' => (e n).2.pieceCurve_ne_circle hu (f m).2 u'
      arc_mem_openBox := fun n u hu => (e n).2.pieceCurve_mem_openBox hu
      circle_mem_openBox := fun m u => by
        have hb := T.circle_mem_openBox (f m) u
        have hj := (f m).2 u
        exact ⟨by simpa using hb.1, by simpa using hb.2.1, by simpa using hb.2.2.1,
          by simpa using hb.2.2.2.1, by simpa using hj.1,
          by simpa [sub_eq_add_neg] using hj.2⟩
      arc_zero_mem := fun n =>
        TangleB.IsPiece.pieceCurve_mem_endLines_of_face hv₀ hv₁ (e n).2 (Or.inl rfl)
      arc_one_mem := fun n =>
        TangleB.IsPiece.pieceCurve_mem_endLines_of_face hv₀ hv₁ (e n).2 (Or.inr rfl)
      arcFrame := fun n => T.pieceFrame (e n)
      circleFrame := fun m => T.circleFrame (f m)
      arcFrame_not_tangent := fun n u hu k => T.pieceFrame_not_tangent (e n).2 hu k
      arcFrame_zero := fun n => T.pieceFrame_end_of_face hf₀ hf₁ (e n).2 (Or.inl rfl)
      arcFrame_one := fun n => T.pieceFrame_end_of_face hf₀ hf₁ (e n).2 (Or.inr rfl)
      arcFrame_contDiff := fun n => T.pieceFrame_contDiff _
      circleFrame_not_tangent := fun m u k => by
        rw [deriv_add_const]
        exact T.circleFrame_not_tangent (f m) u k
      circleFrame_periodic := fun m => T.circleFrame_periodic (f m)
      circleFrame_contDiff := fun m => T.circleFrame_contDiff (f m) },
    e, f, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- **The part of a framed tangle between two levels, one of which may be a face of the box,
with its pieces.**  Let `z₀ < z₁` be two heights of the box of a framed tangle, each of them a
face of the box (`z₀ = 0`, `z₁ = T.height`) or a height near which the tangle is vertical and
flat.  The part of the tangle between these heights, moved down by `z₀`, is a framed tangle
whose arcs are the curves of the pieces of the tangle between the two levels, with the framings
along them. -/
theorem exists_isSlabOf_pieces_of_face {T : FramedTangleB a c} {z₀ z₁ : ℝ} (h0 : 0 ≤ z₀)
    (h01 : z₀ < z₁) (h1 : z₁ ≤ T.height)
    (hz₀ : z₀ = 0 ∨ T.toTangleB.IsVerticalAt z₀ ∧ T.IsFlatAt z₀)
    (hz₁ : z₁ = T.height ∨ T.toTangleB.IsVerticalAt z₁ ∧ T.IsFlatAt z₁) :
    ∃ (a' c' : ℕ) (X : FramedTangleB a' c') (e : Fin a' ≃ {p // T.toTangleB.IsPiece z₀ z₁ p}),
      X.IsSlabOf T z₀ z₁ ∧ (∀ n, X.arc n = T.toTangleB.pieceCurve z₀ (e n)) ∧
      ∀ n, X.arcFrame n = T.pieceFrame (e n) := by
  have hv₀ : z₀ = 0 ∨ z₀ = T.height ∨ T.toTangleB.IsVerticalAt z₀ :=
    hz₀.elim Or.inl fun h => Or.inr (Or.inr h.1)
  have hv₁ : z₁ = 0 ∨ z₁ = T.height ∨ T.toTangleB.IsVerticalAt z₁ :=
    hz₁.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inr (Or.inr h.1)
  have hf₀ : z₀ = 0 ∨ z₀ = T.height ∨ T.IsFlatAt z₀ :=
    hz₀.elim Or.inl fun h => Or.inr (Or.inr h.2)
  have hf₁ : z₁ = 0 ∨ z₁ = T.height ∨ T.IsFlatAt z₁ :=
    hz₁.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inr (Or.inr h.2)
  obtain ⟨a', c', S, e, f, hw, hh, harc, hframe, hcirc, hcframe⟩ :=
    exists_slab_aux_of_face h01 hv₀ hv₁ hf₀ hf₁
  have hup : ∀ x : ℝ × ℝ × ℝ, x + (0, 0, -z₀) + (0, 0, z₀) = x := fun x => by
    rw [add_assoc]
    simp
  have hdown : ∀ x : ℝ × ℝ × ℝ, x + (0, 0, z₀) + (0, 0, -z₀) = x := fun x => by
    rw [add_assoc]
    simp
  -- the arcs of the part
  have key_arc : ∀ (n : Fin a') (u : ℝ), u ∈ Icc (0 : ℝ) 1 →
      ∃ τ ∈ TangleB.familyDomain (e n).1.1, ∃ r : ℝ, 0 < r ∧
        S.arc n u + (0, 0, z₀) = T.toTangleB.comp (e n).1.1 τ ∧
        deriv (S.arc n) u = r • deriv (T.toTangleB.comp (e n).1.1) τ ∧
        S.arcFrame n u = T.compFrame (e n).1.1 τ ∧ (S.arc n u).2.2 ∈ Icc 0 (z₁ - z₀) := by
    intro n u hu
    have hp := (e n).2
    have hτ := TangleB.affine_mem_Icc hp.1.1 hu
    have hz := hp.1.mem_Icc h01.le hτ
    refine ⟨_, hp.mem_familyDomain hτ, _, sub_pos.2 hp.1.1, ?_, ?_, ?_, ?_⟩
    · rw [harc, TangleB.pieceCurve_add]
    · rw [harc, TangleB.deriv_pieceCurve]
    · rw [hframe]
      rfl
    · rw [harc, TangleB.pieceCurve_apply]
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  -- the closed curves of the part
  have key_circ : ∀ (m : Fin c') (u : ℝ), S.circle m u + (0, 0, z₀) = T.circle (f m) u ∧
      deriv (S.circle m) u = deriv (T.circle (f m)) u ∧
      (S.circle m u).2.2 ∈ Icc 0 (z₁ - z₀) := by
    intro m u
    have hj := (f m).2 u
    refine ⟨?_, ?_, ?_⟩
    · rw [hcirc, hup]
    · rw [hcirc, deriv_add_const]
    · rw [hcirc]
      show (T.circle (f m) u).2.2 + -z₀ ∈ Icc 0 (z₁ - z₀)
      exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
  -- every point of the tangle between the levels lies on the part
  have key_rev : ∀ (κ : Fin a ⊕ Fin c) (τ : ℝ), τ ∈ TangleB.familyDomain κ →
      (T.toTangleB.comp κ τ).2.2 ∈ Icc z₀ z₁ →
      (∃ n, ∃ u ∈ Icc (0 : ℝ) 1, ∃ r : ℝ, 0 < r ∧
        S.arc n u = T.toTangleB.comp κ τ + (0, 0, -z₀) ∧
        deriv (S.arc n) u = r • deriv (T.toTangleB.comp κ) τ ∧
        S.arcFrame n u = T.compFrame κ τ) ∨
      ∃ m u, S.circle m u = T.toTangleB.comp κ τ + (0, 0, -z₀) ∧
        deriv (S.circle m) u = deriv (T.toTangleB.comp κ) τ ∧
        S.circleFrame m u = T.compFrame κ τ := by
    intro κ τ hτ hz
    rcases TangleB.exists_isPiece_of_mem_Icc_of_face h0 h01 h1 hv₀ hv₁ hτ hz with
      ⟨j, rfl, hj⟩ | ⟨s, t, n, hp, hn, hmem⟩
    · refine Or.inr ⟨f.symm ⟨j, hj⟩, τ, ?_, ?_, ?_⟩
      · rw [hcirc, Equiv.apply_symm_apply]
        rfl
      · rw [hcirc, Equiv.apply_symm_apply, deriv_add_const]
        rfl
      · rw [hcframe, Equiv.apply_symm_apply]
        rfl
    · have hpos : 0 < t - s := sub_pos.2 hp.1.1
      have hpar : (t - s) * ((τ - n - s) / (t - s)) + s = τ - n := by
        field_simp
        ring
      refine Or.inl ⟨e.symm ⟨(κ, s, t), hp⟩, (τ - n - s) / (t - s),
        ⟨div_nonneg (by linarith [hmem.1]) hpos.le, (div_le_one hpos).2 (by linarith [hmem.2])⟩,
        t - s, hpos, ?_, ?_, ?_⟩
      · rw [harc, Equiv.apply_symm_apply]
        show T.toTangleB.comp κ ((t - s) * ((τ - n - s) / (t - s)) + s) + (0, 0, -z₀) = _
        rw [hpar, (T.toTangleB.comp_sub_int κ τ hn).1]
      · rw [harc, Equiv.apply_symm_apply, TangleB.deriv_pieceCurve]
        show (t - s) • deriv (T.toTangleB.comp κ) ((t - s) * ((τ - n - s) / (t - s)) + s) = _
        rw [hpar, (T.toTangleB.comp_sub_int κ τ hn).2]
      · rw [hframe, Equiv.apply_symm_apply]
        show T.compFrame κ ((t - s) * ((τ - n - s) / (t - s)) + s) = _
        rw [hpar, T.compFrame_sub_int κ τ hn]
  refine ⟨a', c', S, e, ⟨hw, hh, fun p v => ⟨?_, ?_⟩, fun p ν => ⟨?_, ?_⟩⟩, harc, hframe⟩
  · rintro (⟨n, u, hu, k, hk, hq⟩ | ⟨m, u, k, hk, hq⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
      obtain ⟨τ, hτ, r, hr, e1, e2, -, e4⟩ := key_arc n u hu
      refine ⟨?_, e4⟩
      rw [e1, e2, smul_smul]
      exact T.toTangleB.mem_orientedCarrier_iff_comp.2 ⟨_, τ, hτ, k * r, mul_pos hk hr, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
      obtain ⟨e1, e2, e3⟩ := key_circ m u
      refine ⟨?_, e3⟩
      rw [e1, e2]
      exact T.toTangleB.mem_orientedCarrier_circle _ u hk
  · rintro ⟨hq, hz⟩
    obtain ⟨κ, τ, hτ, k, hk, hq'⟩ := T.toTangleB.mem_orientedCarrier_iff_comp.1 hq
    obtain ⟨e1, e2⟩ := Prod.mk.inj hq'
    have hp_eq : p = T.toTangleB.comp κ τ + (0, 0, -z₀) := by rw [← e1, hdown]
    have hz' : (T.toTangleB.comp κ τ).2.2 ∈ Icc z₀ z₁ := by
      rw [← e1]
      show z₀ ≤ p.2.2 + z₀ ∧ p.2.2 + z₀ ≤ z₁
      constructor <;> linarith [hz.1, hz.2]
    rcases key_rev κ τ hτ hz' with ⟨n, u, hu, r, hr, e3, e4, -⟩ | ⟨m, u, e3, e4, -⟩
    · refine Or.inl ⟨n, u, hu, k / r, div_pos hk hr, ?_⟩
      rw [e3, e4, smul_smul, div_mul_cancel₀ k hr.ne', ← hp_eq, ← e2]
    · refine Or.inr ⟨m, u, k, hk, ?_⟩
      rw [e3, e4, ← hp_eq, ← e2]
  · rintro (⟨n, u, hu, hq⟩ | ⟨m, u, hq⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
      obtain ⟨τ, hτ, r, hr, e1, -, e3, e4⟩ := key_arc n u hu
      refine ⟨?_, e4⟩
      rw [e1, e3]
      exact T.mem_framing_iff_comp.2 ⟨_, τ, hτ, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
      obtain ⟨e1, -, e3⟩ := key_circ m u
      refine ⟨?_, e3⟩
      rw [e1, hcframe]
      exact Or.inr ⟨_, u, rfl⟩
  · rintro ⟨hq, hz⟩
    obtain ⟨κ, τ, hτ, hq'⟩ := T.mem_framing_iff_comp.1 hq
    obtain ⟨e1, e2⟩ := Prod.mk.inj hq'
    have hp_eq : p = T.toTangleB.comp κ τ + (0, 0, -z₀) := by rw [← e1, hdown]
    have hz' : (T.toTangleB.comp κ τ).2.2 ∈ Icc z₀ z₁ := by
      rw [← e1]
      show z₀ ≤ p.2.2 + z₀ ∧ p.2.2 + z₀ ≤ z₁
      constructor <;> linarith [hz.1, hz.2]
    rcases key_rev κ τ hτ hz' with ⟨n, u, hu, r, hr, e3, -, e5⟩ | ⟨m, u, e3, -, e5⟩
    · refine Or.inl ⟨n, u, hu, ?_⟩
      rw [e3, e5, ← hp_eq, ← e2]
    · refine Or.inr ⟨m, u, ?_⟩
      rw [e3, e5, ← hp_eq, ← e2]

/-- **The part of a framed tangle between two levels, one of which may be a face of the box.**
Let `z₀ < z₁` be two heights of the box of a framed tangle, each of them a face of the box
(`z₀ = 0`, `z₁ = T.height`) or a height near which the tangle is vertical and flat.  Then the
tangle has a part between these heights: no condition is asked at a face, where an end of the
tangle may even be tangent to the face. -/
theorem exists_isSlabOf_of_face {T : FramedTangleB a c} {z₀ z₁ : ℝ} (h0 : 0 ≤ z₀)
    (h01 : z₀ < z₁) (h1 : z₁ ≤ T.height)
    (hz₀ : z₀ = 0 ∨ T.toTangleB.IsVerticalAt z₀ ∧ T.IsFlatAt z₀)
    (hz₁ : z₁ = T.height ∨ T.toTangleB.IsVerticalAt z₁ ∧ T.IsFlatAt z₁) :
    ∃ (a' c' : ℕ) (X : FramedTangleB a' c'), X.IsSlabOf T z₀ z₁ := by
  obtain ⟨a', c', X, -, h, -, -⟩ := exists_isSlabOf_pieces_of_face h0 h01 h1 hz₀ hz₁
  exact ⟨a', c', X, h⟩

end FramedTangleB
