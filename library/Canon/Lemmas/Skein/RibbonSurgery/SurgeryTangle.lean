/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RibbonSurgery.Defs
import Canon.Lemmas.Skein.TangleStack

/-!
# The tangle of a surgery

The pieces of a surgery on the bands of a boundary tangle (`Skein.RibbonSurgery.IsSurgeryPieces`)
are glued to a system of bands, of which every piece is a lengthwise window.  This file shows
that such a system of bands is again a parametrisation of a boundary tangle, with the ends and
the states of the old one, and that outside the set `B` of the surgery the new and the old
parametrisation run along each other.

## Main results

* `Skein.RibbonSurgery.isTangleParam_of_pieces`: a system of bands which sweeps out pieces of
  the bands of a tangle, or of a set `B`, every piece being a lengthwise window of a band, is a
  parametrisation of a boundary tangle which runs along the old one outside `B`; nothing is
  asked of the ends of the old tangle, so that ends may disappear in the surgery.
* `Skein.RibbonSurgery.exists_isTangleParam_of_pieces`: the same with the system of bands under
  an existential quantifier, as the gluing of a system of pieces gives it.
* `Skein.RibbonSurgery.IsSurgeryPieces.exists_isTangleParam_of`: the tangle of a surgery, from
  a system of bands which sweeps out the pieces, with the ends and the states of the old one.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

namespace RibbonSurgery

open KRel

/-! ### Points of a system of bands -/

section Generic

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H' M] {n m : ℕ} {c : Fin n → ℝ × ℝ → M} {a : Fin m → ℝ × ℝ → M}

omit [TopologicalSpace M] in
/-- The points of the transversals of a system of bands are points of the bands. -/
theorem elim_mem_bandSystemSet {k : Fin n ⊕ Fin m} {s t : ℝ}
    (hs : s ∈ coreDom (n := n) (m := m) k) (ht : t ∈ Icc (-1 : ℝ) 1) :
    Sum.elim c a k (s, t) ∈ bandSystemSet c a := by
  rcases k with i | j
  · exact Or.inl ⟨i, s, t, abs_le.2 ht, rfl⟩
  · exact Or.inr (mem_iUnion.2 ⟨j, (s, t), ⟨hs, ht⟩, rfl⟩)

/-- Two points of the bands of a system coincide only if they have the same transversal variable
and their lengthwise parameters are the same point of the system. -/
theorem sameParam_of_elim_eq (h : IsBandSystem J c a) {k k' : Fin n ⊕ Fin m} {s s' t t' : ℝ}
    (hs : s ∈ coreDom (n := n) (m := m) k) (hs' : s' ∈ coreDom (n := n) (m := m) k')
    (ht : t ∈ Icc (-1 : ℝ) 1) (ht' : t' ∈ Icc (-1 : ℝ) 1)
    (he : Sum.elim c a k (s, t) = Sum.elim c a k' (s', t')) : SameParam k k' s s' ∧ t = t' := by
  rcases k with i | j <;> rcases k' with i' | j'
  · obtain ⟨rfl, rfl, z, hz⟩ := h.1.2.2.2.1 i i' s t s' t' (abs_le.2 ht) (abs_le.2 ht') he
    exact ⟨⟨rfl, Or.inr ⟨rfl, z, hz⟩⟩, rfl⟩
  · exact (disjoint_left.1 h.2.2.2.2.2 (⟨i, s, t, abs_le.2 ht, rfl⟩ : c i (s, t) ∈ bandSet c)
      (mem_iUnion.2 ⟨j', (s', t'), ⟨hs', ht'⟩, he.symm⟩)).elim
  · exact (disjoint_left.1 h.2.2.2.2.2 (⟨i', s', t', abs_le.2 ht', rfl⟩ : c i' (s', t') ∈ bandSet c)
      (mem_iUnion.2 ⟨j, (s, t), ⟨hs, ht⟩, he⟩)).elim
  · obtain ⟨rfl, hpp⟩ := h.2.2.2.1 j j' (s, t) ⟨hs, ht⟩ (s', t') ⟨hs', ht'⟩ he
    exact ⟨⟨rfl, Or.inl (congrArg Prod.fst hpp)⟩, congrArg Prod.snd hpp⟩

omit [TopologicalSpace M] [ChartedSpace H' M] in
/-- Parameters which are the same point of a system of bands have the same transversal. -/
theorem elim_eq_of_sameParam (hper : ∀ i s t, c i (s + 1, t) = c i (s, t))
    {k k' : Fin n ⊕ Fin m} {s s' : ℝ} (hs : SameParam k k' s s') (t : ℝ) :
    Sum.elim c a k (s, t) = Sum.elim c a k' (s', t) := by
  obtain ⟨rfl, rfl | ⟨hk, z, rfl⟩⟩ := hs
  · rfl
  · obtain ⟨i, rfl⟩ := Sum.isLeft_iff.1 hk
    exact (apply_add_int_of_periodic (hper i) z s t).symm

/-- A boundary point of the bands of a system is a point of an end of a rectangle. -/
theorem exists_end_of_mem_boundary (h : IsBandSystem J c a) {p : M}
    (hp : p ∈ bandSystemSet c a) (hb : p ∈ J.boundary M) :
    ∃ (j : Fin m) (η : Bool), ∃ t ∈ Icc (-1 : ℝ) 1, a j (if η then 1 else 0, t) = p := by
  rcases hp with ⟨i, s, t, ht, rfl⟩ | hp
  · exact absurd hb
      ((J.isInteriorPoint_iff_not_isBoundaryPoint _).1 (h.1.2.2.2.2 i s t ht))
  · obtain ⟨j, ⟨s, t⟩, hq, rfl⟩ := mem_iUnion.1 hp
    rcases (h.2.2.2.2.1 j (s, t) hq).1 hb with h0 | h1
    · exact ⟨j, false, t, hq.2, by rw [← show s = 0 from h0]; rfl⟩
    · exact ⟨j, true, t, hq.2, by rw [← show s = 1 from h1]; rfl⟩

/-- A parameter whose core point is not a boundary point is an interior parameter of its
band. -/
theorem mem_interior_coreDom (h : IsBandSystem J c a) {k : Fin n ⊕ Fin m} {s : ℝ}
    (hs : s ∈ coreDom (n := n) (m := m) k) (hb : Sum.elim c a k (s, 0) ∉ J.boundary M) :
    s ∈ interior (coreDom (n := n) (m := m) k) := by
  rcases k with i | j
  · simp
  · have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hne : ¬(s = 0 ∨ s = 1) := fun h01 => hb ((h.2.2.2.2.1 j (s, 0) ⟨hs, h0⟩).2 h01)
    push Not at hne
    rw [coreDom_inr, interior_Icc]
    exact ⟨lt_of_le_of_ne hs.1 (Ne.symm hne.1), lt_of_le_of_ne hs.2 hne.2⟩

end Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

omit [TopologicalSpace S] in
/-- The core point of a parameter is the middle point of its transversal. -/
theorem core_eq_elim (k : Fin n ⊕ Fin m) (s : ℝ) : core c a k s = Sum.elim c a k (s, 0) := by
  cases k <;> rfl

/-! ### The tangle of a surgery -/

/-- **A system of bands which sweeps out the pieces of a surgery is a tangle.**  Let the strips
`R p` form a system of pieces which sweeps out the set `T`, every piece being a lengthwise piece
of a band of the tangle `c`, `a` or lying in the set `B`, every point outside `B` of the cores of
the tangle lying on a piece, and every end without a mate of a piece being an end of an arc of
the tangle.  Let `c'`, `a'` be a system of bands which sweeps out the pieces, every piece being
a lengthwise window of a band, on its length and a little beyond its mated ends, and the ends of
the rectangles being ends without mates of the pieces.  Then `c'`, `a'` is a parametrisation of
a boundary tangle; every transversal of its bands is a transversal of a piece; and outside `B`
and off the boundary it and the old parametrisation run along each other.  The ends of the old
arcs need not all be ends of pieces. -/
theorem isTangleParam_of_pieces (hp : IsTangleParam I X c a)
    {B T : Set (S × ℝ)} {P : Type*} {R : P → ℝ × ℝ → S × ℝ} {ℓ : P → ℝ}
    {mate : P × Bool → Option (P × Bool)} {ρ : ℝ}
    (hsys : IsPieceSystem (I.prod 𝓘(ℝ, ℝ)) R ℓ mate ρ)
    (hT : ⋃ p, R p '' (Icc 0 (ℓ p) ×ˢ Icc (-1) 1) = T)
    (hold : ∀ p, (∃ (k : Fin n ⊕ Fin m) (τ ε : ℝ), |ε| = 1 ∧
        (∀ x ∈ Icc 0 (ℓ p), τ + ε * x ∈ coreDom (n := n) (m := m) k) ∧
        ∀ x t, R p (x, t) = Sum.elim c a k (τ + ε * x, t)) ∨
      ∀ x ∈ Icc 0 (ℓ p), ∀ t ∈ Icc (-1 : ℝ) 1, R p (x, t) ∈ B)
    (hcover : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, core c a k s ∉ B →
      ∃ p, ∃ x ∈ Icc 0 (ℓ p), IsLengthwisePieceAt (Sum.elim c a k) (R p) s x)
    (hfree : ∀ e, mate e = none → ∃ (j : Fin m) (η : Bool), ∀ t ∈ Icc (-1 : ℝ) 1,
      R e.1 (endPos ℓ e, t) = a j (if η then 1 else 0, t))
    {n' m' : ℕ} {c' : Fin n' → ℝ × ℝ → S × ℝ} {a' : Fin m' → ℝ × ℝ → S × ℝ}
    (hbs : IsBandSystem (I.prod 𝓘(ℝ, ℝ)) c' a')
    (hset : bandSystemSet c' a' = ⋃ p, R p '' (Icc 0 (ℓ p) ×ˢ Icc (-1) 1))
    (hwin : ∀ p, ∃ (k : Fin n' ⊕ Fin m') (s₀ w : ℝ), w ≠ 0 ∧
      ∀ x, (0 ≤ x ∨ (mate (p, false) ≠ none ∧ -ρ < x)) →
        (x ≤ ℓ p ∨ (mate (p, true) ≠ none ∧ x < ℓ p + ρ)) →
        s₀ + w * x ∈ coreDom (n := n') (m := m') k ∧
        ∀ t ∈ Icc (-1 : ℝ) 1, Sum.elim c' a' k (s₀ + w * x, t) = R p (x, t))
    (hend : ∀ (j : Fin m') (η : Bool), ∃ e, mate e = none ∧ ∀ t ∈ Icc (-1 : ℝ) 1,
      a' j (if η then 1 else 0, t) = R e.1 (endPos ℓ e, t)) :
    IsTangleParam I X c' a' ∧ bandSystemSet c' a' = T ∧
      (∀ x, ∀ s ∈ coreDom (n := n') (m := m') x, ∃ p, ∃ y ∈ Icc 0 (ℓ p),
        ∀ t ∈ Icc (-1 : ℝ) 1, Sum.elim c' a' x (s, t) = R p (y, t)) ∧
      (∀ x, ∀ s ∈ coreDom (n := n') (m := m') x, core c' a' x s ∉ B →
        (core c' a' x s).1 ∉ I.boundary S → RunsAlongAt c' a' c a x s) ∧
      ∀ x, ∀ s ∈ coreDom (n := n) (m := m) x, core c a x s ∉ B →
        (core c a x s).1 ∉ I.boundary S → RunsAlongAt c a c' a' x s := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hη : ∀ η : Bool, (if η then (1 : ℝ) else 0) ∈ ({0, 1} : Set ℝ) := by
    intro η
    cases η <;> simp
  have hη' : ∀ η : Bool, (if η then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := by
    intro η
    cases η <;> simp
  -- the ends of the new rectangles are the ends of the old ones
  have hE : ∀ (j : Fin m') (η : Bool), ∃ (j₀ : Fin m) (η₀ : Bool), ∀ t ∈ Icc (-1 : ℝ) 1,
      a' j (if η then 1 else 0, t) = a j₀ (if η₀ then 1 else 0, t) := by
    intro j η
    obtain ⟨e, he, h1⟩ := hend j η
    obtain ⟨j₀, η₀, h2⟩ := hfree e he
    exact ⟨j₀, η₀, fun t ht => (h1 t ht).trans (h2 t ht)⟩
  choose J₀ N₀ hJ using hE
  -- the ends of the old arcs are boundary points
  have hbdry : ∀ (j : Fin m) (η : Bool), (a j (if η then 1 else 0, 0)).1 ∈ I.boundary S := by
    intro j η
    refine TangleStack.mem_boundary_prod_real_iff.1
      ((hp.1.2.2.2.2.1 j (if η then 1 else 0, 0) ⟨hη' η, h0⟩).2 ?_)
    cases η <;> simp
  -- the windows of the pieces
  choose K S₀ W hW0 hWd using hwin
  have hstar : ∀ x, ∀ s ∈ coreDom (n := n') (m := m') x, ∃ p, ∃ x₁ ∈ Icc 0 (ℓ p),
      SameParam (K p) x (S₀ p + W p * x₁) s := by
    intro x s hs
    have hmem : Sum.elim c' a' x (s, 0) ∈ bandSystemSet c' a' := elim_mem_bandSystemSet hs h0
    rw [hset] at hmem
    obtain ⟨p, ⟨x₁, t₁⟩, ⟨hx₁, ht₁⟩, he⟩ := mem_iUnion.1 hmem
    have hwd := hWd p x₁ (Or.inl hx₁.1) (Or.inl hx₁.2)
    exact ⟨p, x₁, hx₁, (sameParam_of_elim_eq hbs hwd.1 hs ht₁ h0
      ((hwd.2 t₁ ht₁).trans he)).1⟩
  have hstar' : ∀ {x s p x₁}, x₁ ∈ Icc 0 (ℓ p) → SameParam (K p) x (S₀ p + W p * x₁) s →
      ∀ t ∈ Icc (-1 : ℝ) 1, Sum.elim c' a' x (s, t) = R p (x₁, t) := by
    intro x s p x₁ hx₁ hsp t ht
    rw [← (hWd p x₁ (Or.inl hx₁.1) (Or.inl hx₁.2)).2 t ht]
    exact (elim_eq_of_sameParam hbs.1.2.1 hsp t).symm
  -- a point of a piece which is not over the boundary is not on an end without a mate
  have hint : ∀ p, ∀ x₁ ∈ Icc 0 (ℓ p), (R p (x₁, 0)).1 ∉ I.boundary S →
      (0 < x₁ ∨ mate (p, false) ≠ none) ∧ (x₁ < ℓ p ∨ mate (p, true) ≠ none) := by
    intro p x₁ hx₁ hnb
    constructor
    · by_contra hcon
      push Not at hcon
      obtain ⟨j, η, hj⟩ := hfree (p, false) hcon.2
      apply hnb
      rw [show x₁ = 0 from le_antisymm hcon.1 hx₁.1]
      have h1 := hj 0 h0
      simp only [endPos, Bool.false_eq_true, if_false] at h1
      rw [h1]
      exact hbdry j η
    · by_contra hcon
      push Not at hcon
      obtain ⟨j, η, hj⟩ := hfree (p, true) hcon.2
      apply hnb
      rw [show x₁ = ℓ p from le_antisymm hx₁.2 hcon.1]
      have h1 := hj 0 h0
      simp only [endPos, if_true] at h1
      rw [h1]
      exact hbdry j η
  -- near such a point the piece is a window of its band
  have hwindow : ∀ p, ∀ x₁ ∈ Icc 0 (ℓ p), (0 < x₁ ∨ mate (p, false) ≠ none) →
      (x₁ < ℓ p ∨ mate (p, true) ≠ none) → ∀ᶠ x' in 𝓝 x₁, ∀ t ∈ Icc (-1 : ℝ) 1,
        Sum.elim c' a' (K p) (S₀ p + W p * x', t) = R p (x', t) := by
    intro p x₁ hx₁ hl hr
    have hρ := hsys.rho_pos
    have hev1 : ∀ᶠ x' in 𝓝 x₁, 0 ≤ x' ∨ (mate (p, false) ≠ none ∧ -ρ < x') := by
      rcases hl with h1 | h1
      · filter_upwards [lt_mem_nhds h1] with x' hx'
        exact Or.inl hx'.le
      · filter_upwards [lt_mem_nhds (show -ρ < x₁ by linarith [hx₁.1])] with x' hx'
        exact Or.inr ⟨h1, hx'⟩
    have hev2 : ∀ᶠ x' in 𝓝 x₁, x' ≤ ℓ p ∨ (mate (p, true) ≠ none ∧ x' < ℓ p + ρ) := by
      rcases hr with h1 | h1
      · filter_upwards [gt_mem_nhds h1] with x' hx'
        exact Or.inl hx'.le
      · filter_upwards [gt_mem_nhds (show x₁ < ℓ p + ρ by linarith [hx₁.2])] with x' hx'
        exact Or.inr ⟨h1, hx'⟩
    filter_upwards [hev1, hev2] with x' h1 h2
    exact (hWd p x' h1 h2).2
  have hnb : ∀ {y : S × ℝ}, y.1 ∉ I.boundary S → y ∉ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) :=
    fun hy hb => hy (TangleStack.mem_boundary_prod_real_iff.1 hb)
  refine ⟨⟨hbs, ?_, ?_, ?_⟩, hset.trans hT, ?_, ?_, ?_⟩
  · -- the ends are vertical segments over `X`
    intro j t ht s hs
    obtain ⟨η, rfl⟩ : ∃ η : Bool, t = if η then 1 else 0 := by
      rcases ht with rfl | rfl
      · exact ⟨false, by simp⟩
      · exact ⟨true, by simp⟩
    rw [hJ j η s hs, hJ j η 0 h0]
    exact hp.2.1 (J₀ j η) _ (hη _) s hs
  · -- they are run through upwards
    intro j t ht
    obtain ⟨η, rfl⟩ : ∃ η : Bool, t = if η then 1 else 0 := by
      rcases ht with rfl | rfl
      · exact ⟨false, by simp⟩
      · exact ⟨true, by simp⟩
    refine (hp.2.2.1 (J₀ j η) _ (hη (N₀ j η))).congr fun s hs => ?_
    show (a (J₀ j η) (if N₀ j η then 1 else 0, s)).2 = (a' j (if η then 1 else 0, s)).2
    rw [hJ j η s hs]
  · -- the heights
    have key : ∀ p ∈ bandSystemSet c' a', p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) →
        p ∈ bandSystemSet c a := by
      intro p hpT hpb
      obtain ⟨j, η, t, ht, rfl⟩ := exists_end_of_mem_boundary hbs hpT hpb
      rw [hJ j η t ht]
      exact Or.inr (mem_iUnion.2 ⟨J₀ j η, _, ⟨hη' _, ht⟩, rfl⟩)
    intro p hpT q hqT hpb hqb hcomp hheight
    exact hp.2.2.2 p (key p hpT hpb) q (key q hqT hqb) hpb hqb hcomp hheight
  · -- every transversal is a transversal of a piece
    intro x s hs
    obtain ⟨p, x₁, hx₁, hsp⟩ := hstar x s hs
    exact ⟨p, x₁, hx₁, hstar' hx₁ hsp⟩
  · -- the new parametrisation runs along the old one
    intro x s hs hnB hnbd
    obtain ⟨p, x₁, hx₁, hsp⟩ := hstar x s hs
    have e1 := hstar' hx₁ hsp
    rw [core_eq_elim, e1 0 h0] at hnB hnbd
    rcases hold p with ⟨k₀, τ, ε, hε, hdom, hR⟩ | hin
    swap
    · exact absurd (hin x₁ hx₁ 0 h0) hnB
    obtain ⟨hl, hr⟩ := hint p x₁ hx₁ hnbd
    have hε0 : ε ≠ 0 := by
      rintro rfl
      simp at hε
    obtain ⟨rfl, hz⟩ := hsp
    obtain ⟨z, hsz, hper⟩ : ∃ z : ℤ, s = S₀ p + W p * x₁ + z ∧
        ∀ s₁ t, Sum.elim c' a' (K p) (s₁ + z, t) = Sum.elim c' a' (K p) (s₁, t) := by
      rcases hz with hz | ⟨hk, z, hz⟩
      · exact ⟨0, by simp [hz], fun s₁ t => by simp⟩
      · obtain ⟨i, hi⟩ := Sum.isLeft_iff.1 hk
        refine ⟨z, hz, fun s₁ t => ?_⟩
        rw [hi]
        exact apply_add_int_of_periodic (hbs.1.2.1 i) z s₁ t
    refine ⟨k₀, τ + ε * x₁, mem_interior_coreDom hp.1 (hdom x₁ hx₁) ?_, ε / W p,
      div_ne_zero hε0 (hW0 p), ?_⟩
    · rw [← hR]
      exact hnb hnbd
    · have hc : ContinuousAt (fun s₁ : ℝ => x₁ + (s₁ - s) / W p) s := by fun_prop
      have hw : ∀ᶠ x' in 𝓝 (x₁ + (s - s) / W p), ∀ t ∈ Icc (-1 : ℝ) 1,
          Sum.elim c' a' (K p) (S₀ p + W p * x', t) = R p (x', t) := by
        simpa using hwindow p x₁ hx₁ hl hr
      filter_upwards [hc.eventually hw] with s₁ h1 t ht
      have e2 : s₁ = S₀ p + W p * (x₁ + (s₁ - s) / W p) + z := by
        have := hW0 p
        field_simp
        linarith
      have e3 : τ + ε * x₁ + ε / W p * (s₁ - s) = τ + ε * (x₁ + (s₁ - s) / W p) := by ring
      rw [e3, ← hR, ← h1 t ht, ← hper]
      exact congrArg (fun u : ℝ => Sum.elim c' a' (K p) (u, t)) e2.symm
  · -- the old parametrisation runs along the new one
    intro x s hs hnB hnbd
    obtain ⟨p, x₁, hx₁, w₁, hw₁, hev⟩ := hcover x s hs hnB
    have hR0 : R p (x₁, 0) = core c a x s := by
      have h1 := hev.self_of_nhds 0 h0
      rw [sub_self, mul_zero, add_zero] at h1
      rw [h1, core_eq_elim]
    obtain ⟨hl, hr⟩ := hint p x₁ hx₁ (by rw [hR0]; exact hnbd)
    have hwd := hWd p x₁ (Or.inl hx₁.1) (Or.inl hx₁.2)
    refine ⟨K p, S₀ p + W p * x₁, mem_interior_coreDom hbs hwd.1 ?_, W p * w₁,
      mul_ne_zero (hW0 p) hw₁, ?_⟩
    · rw [hwd.2 0 h0, hR0]
      exact hnb hnbd
    · have hc : ContinuousAt (fun s₁ : ℝ => x₁ + w₁ * (s₁ - s)) s := by fun_prop
      have hw : ∀ᶠ x' in 𝓝 (x₁ + w₁ * (s - s)), ∀ t ∈ Icc (-1 : ℝ) 1,
          Sum.elim c' a' (K p) (S₀ p + W p * x', t) = R p (x', t) := by
        simpa using hwindow p x₁ hx₁ hl hr
      filter_upwards [hev, hc.eventually hw] with s₁ h1 h2 t ht
      rw [← h1 t ht, ← h2 t ht]
      exact congrArg (fun u : ℝ => Sum.elim c' a' (K p) (u, t)) (by ring)

/-- **The tangle of a surgery, without the states.**  Let the strips `R p` form a system of
pieces which sweeps out the set `T`, every piece being a lengthwise piece of a band of the tangle
`c`, `a` or lying in the set `B`, every point outside `B` of the cores of the tangle lying on a
piece, and every end without a mate of a piece being an end of an arc of the tangle.  Then a
system of bands which sweeps out the pieces, every piece being a lengthwise window of a band, on
its length and a little beyond its mated ends, and the ends of the rectangles being the ends
without mates of the pieces, is a parametrisation of a boundary tangle; every transversal of the
new bands is a transversal of a piece; and outside `B` and off the boundary the new
parametrisation and the old one run along each other.  The ends of the old arcs need not all be
ends of pieces. -/
theorem exists_isTangleParam_of_pieces (hp : IsTangleParam I X c a)
    {B T : Set (S × ℝ)} {P : Type*} {R : P → ℝ × ℝ → S × ℝ} {ℓ : P → ℝ}
    {mate : P × Bool → Option (P × Bool)} {ρ : ℝ}
    (hsys : IsPieceSystem (I.prod 𝓘(ℝ, ℝ)) R ℓ mate ρ)
    (hT : ⋃ p, R p '' (Icc 0 (ℓ p) ×ˢ Icc (-1) 1) = T)
    (hold : ∀ p, (∃ (k : Fin n ⊕ Fin m) (τ ε : ℝ), |ε| = 1 ∧
        (∀ x ∈ Icc 0 (ℓ p), τ + ε * x ∈ coreDom (n := n) (m := m) k) ∧
        ∀ x t, R p (x, t) = Sum.elim c a k (τ + ε * x, t)) ∨
      ∀ x ∈ Icc 0 (ℓ p), ∀ t ∈ Icc (-1 : ℝ) 1, R p (x, t) ∈ B)
    (hcover : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, core c a k s ∉ B →
      ∃ p, ∃ x ∈ Icc 0 (ℓ p), IsLengthwisePieceAt (Sum.elim c a k) (R p) s x)
    (hfree : ∀ e, mate e = none → ∃ (j : Fin m) (η : Bool), ∀ t ∈ Icc (-1 : ℝ) 1,
      R e.1 (endPos ℓ e, t) = a j (if η then 1 else 0, t))
    (hglue : ∃ (n' m' : ℕ) (c' : Fin n' → ℝ × ℝ → S × ℝ) (a' : Fin m' → ℝ × ℝ → S × ℝ),
      IsBandSystem (I.prod 𝓘(ℝ, ℝ)) c' a' ∧
      bandSystemSet c' a' = ⋃ p, R p '' (Icc 0 (ℓ p) ×ˢ Icc (-1) 1) ∧
      (∀ p, ∃ (k : Fin n' ⊕ Fin m') (s₀ w : ℝ), w ≠ 0 ∧
        ∀ x, (0 ≤ x ∨ (mate (p, false) ≠ none ∧ -ρ < x)) →
          (x ≤ ℓ p ∨ (mate (p, true) ≠ none ∧ x < ℓ p + ρ)) →
          s₀ + w * x ∈ coreDom (n := n') (m := m') k ∧
          ∀ t ∈ Icc (-1 : ℝ) 1, Sum.elim c' a' k (s₀ + w * x, t) = R p (x, t)) ∧
      (∀ (j : Fin m') (η : Bool), ∃ e, mate e = none ∧ ∀ t ∈ Icc (-1 : ℝ) 1,
        a' j (if η then 1 else 0, t) = R e.1 (endPos ℓ e, t)) ∧
      ∀ e, mate e = none → ∃ (j : Fin m') (η : Bool), ∀ t ∈ Icc (-1 : ℝ) 1,
        a' j (if η then 1 else 0, t) = R e.1 (endPos ℓ e, t)) :
    ∃ (n' m' : ℕ) (c' : Fin n' → ℝ × ℝ → S × ℝ) (a' : Fin m' → ℝ × ℝ → S × ℝ),
      IsTangleParam I X c' a' ∧ bandSystemSet c' a' = T ∧
      (∀ (j : Fin m') (η : Bool), ∃ e, mate e = none ∧ ∀ t ∈ Icc (-1 : ℝ) 1,
        a' j (if η then 1 else 0, t) = R e.1 (endPos ℓ e, t)) ∧
      (∀ e, mate e = none → ∃ (j : Fin m') (η : Bool), ∀ t ∈ Icc (-1 : ℝ) 1,
        a' j (if η then 1 else 0, t) = R e.1 (endPos ℓ e, t)) ∧
      (∀ x, ∀ s ∈ coreDom (n := n') (m := m') x, ∃ p, ∃ y ∈ Icc 0 (ℓ p),
        ∀ t ∈ Icc (-1 : ℝ) 1, Sum.elim c' a' x (s, t) = R p (y, t)) ∧
      (∀ x, ∀ s ∈ coreDom (n := n') (m := m') x, core c' a' x s ∉ B →
        (core c' a' x s).1 ∉ I.boundary S → RunsAlongAt c' a' c a x s) ∧
      ∀ x, ∀ s ∈ coreDom (n := n) (m := m) x, core c a x s ∉ B →
        (core c a x s).1 ∉ I.boundary S → RunsAlongAt c a c' a' x s := by
  obtain ⟨n', m', c', a', hbs, hset, hwin, hend, hend'⟩ := hglue
  obtain ⟨hpar, hT', htr, hrun, hrun'⟩ :=
    isTangleParam_of_pieces hp hsys hT hold hcover hfree hbs hset hwin hend
  exact ⟨n', m', c', a', hpar, hT', hend, hend', htr, hrun, hrun'⟩

/-- **The tangle of a surgery**, from a system of bands which sweeps out the pieces of the
surgery, every piece being a lengthwise window of a band, on its length and a little beyond its
mated ends, and the ends of the rectangles being the ends without mates of the pieces.  Such a
system is a parametrisation of a boundary tangle with the same ends as the tangle `c`, `a`;
every transversal of the new bands is a transversal of a piece; and outside `B` and off the
boundary the new parametrisation and the old one run along each other. -/
theorem IsSurgeryPieces.exists_isTangleParam_of (hp : IsTangleParam I X c a)
    {B T : Set (S × ℝ)} {P : Type*} {R : P → ℝ × ℝ → S × ℝ} {ℓ : P → ℝ}
    {mate : P × Bool → Option (P × Bool)} {ρ : ℝ} (h : IsSurgeryPieces I c a B T R ℓ mate ρ)
    {Λ : Type*} (σ : Fin m → Bool → Λ)
    (hglue : ∃ (n' m' : ℕ) (c' : Fin n' → ℝ × ℝ → S × ℝ) (a' : Fin m' → ℝ × ℝ → S × ℝ),
      IsBandSystem (I.prod 𝓘(ℝ, ℝ)) c' a' ∧
      bandSystemSet c' a' = ⋃ p, R p '' (Icc 0 (ℓ p) ×ˢ Icc (-1) 1) ∧
      (∀ p, ∃ (k : Fin n' ⊕ Fin m') (s₀ w : ℝ), w ≠ 0 ∧
        ∀ x, (0 ≤ x ∨ (mate (p, false) ≠ none ∧ -ρ < x)) →
          (x ≤ ℓ p ∨ (mate (p, true) ≠ none ∧ x < ℓ p + ρ)) →
          s₀ + w * x ∈ coreDom (n := n') (m := m') k ∧
          ∀ t ∈ Icc (-1 : ℝ) 1, Sum.elim c' a' k (s₀ + w * x, t) = R p (x, t)) ∧
      (∀ (j : Fin m') (η : Bool), ∃ e, mate e = none ∧ ∀ t ∈ Icc (-1 : ℝ) 1,
        a' j (if η then 1 else 0, t) = R e.1 (endPos ℓ e, t)) ∧
      ∀ e, mate e = none → ∃ (j : Fin m') (η : Bool), ∀ t ∈ Icc (-1 : ℝ) 1,
        a' j (if η then 1 else 0, t) = R e.1 (endPos ℓ e, t)) :
    ∃ (n' m' : ℕ) (c' : Fin n' → ℝ × ℝ → S × ℝ) (a' : Fin m' → ℝ × ℝ → S × ℝ)
      (σ' : Fin m' → Bool → Λ), IsTangleParam I X c' a' ∧ bandSystemSet c' a' = T ∧
      bandEnds a' σ' = bandEnds a σ ∧
      (∀ x, ∀ s ∈ coreDom (n := n') (m := m') x, ∃ p, ∃ y ∈ Icc 0 (ℓ p),
        ∀ t ∈ Icc (-1 : ℝ) 1, Sum.elim c' a' x (s, t) = R p (y, t)) ∧
      (∀ x, ∀ s ∈ coreDom (n := n') (m := m') x, core c' a' x s ∉ B →
        (core c' a' x s).1 ∉ I.boundary S → RunsAlongAt c' a' c a x s) ∧
      ∀ x, ∀ s ∈ coreDom (n := n) (m := m) x, core c a x s ∉ B →
        (core c a x s).1 ∉ I.boundary S → RunsAlongAt c a c' a' x s := by
  obtain ⟨n', m', c', a', hpar, hset, hend, hend', htr, hrun, hrun'⟩ :=
    exists_isTangleParam_of_pieces hp h.isPieceSystem h.iUnion_image h.old_or_mem h.cover
      h.free_end hglue
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hη' : ∀ η : Bool, (if η then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := by
    intro η
    cases η <;> simp
  -- the ends of the new rectangles are the ends of the old ones, and conversely
  have hE : ∀ (j : Fin m') (η : Bool), ∃ (j₀ : Fin m) (η₀ : Bool), ∀ t ∈ Icc (-1 : ℝ) 1,
      a' j (if η then 1 else 0, t) = a j₀ (if η₀ then 1 else 0, t) := by
    intro j η
    obtain ⟨e, he, h1⟩ := hend j η
    obtain ⟨j₀, η₀, h2⟩ := h.free_end e he
    exact ⟨j₀, η₀, fun t ht => (h1 t ht).trans (h2 t ht)⟩
  have hE' : ∀ (j₀ : Fin m) (η₀ : Bool), ∃ (j : Fin m') (η : Bool), ∀ t ∈ Icc (-1 : ℝ) 1,
      a' j (if η then 1 else 0, t) = a j₀ (if η₀ then 1 else 0, t) := by
    intro j₀ η₀
    obtain ⟨e, he, h1⟩ := h.end_free j₀ η₀
    obtain ⟨j, η, h2⟩ := hend' e he
    exact ⟨j, η, fun t ht => (h2 t ht).trans (h1 t ht)⟩
  choose J₀ N₀ hJ using hE
  have huniq : ∀ (j₁ j₀ : Fin m) (η₁ η₀ : Bool),
      a j₁ (if η₁ then 1 else 0, 0) = a j₀ (if η₀ then 1 else 0, 0) → j₁ = j₀ ∧ η₁ = η₀ := by
    intro j₁ j₀ η₁ η₀ he
    obtain ⟨rfl, hpp⟩ := hp.1.2.2.2.1 j₁ j₀ _ ⟨hη' η₁, h0⟩ _ ⟨hη' η₀, h0⟩ he
    refine ⟨rfl, ?_⟩
    have h1 := congrArg Prod.fst hpp
    cases η₁ <;> cases η₀ <;> simp at h1 ⊢
  refine ⟨n', m', c', a', fun j η => σ (J₀ j η) (N₀ j η), hpar, hset, ?_, htr, hrun, hrun'⟩
  -- the states
  ext l y
  constructor
  · have hforth : ∀ (j : Fin m') (η : Bool), ∀ s ∈ Icc (-1 : ℝ) 1,
        σ (J₀ j η) (N₀ j η) = l → a' j (if η then 1 else 0, s) ∈ bandEnds a σ l := by
      intro j η s hs h1
      rw [hJ j η s hs]
      cases hN : N₀ j η
      · rw [hN] at h1
        exact ⟨J₀ j η, s, hs, Or.inl ⟨h1, by simp⟩⟩
      · rw [hN] at h1
        exact ⟨J₀ j η, s, hs, Or.inr ⟨h1, by simp⟩⟩
    rintro ⟨j, s, hs, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
    · simpa using hforth j false s hs h1
    · simpa using hforth j true s hs h1
  · have hback : ∀ (j₀ : Fin m) (η₀ : Bool), ∀ s ∈ Icc (-1 : ℝ) 1, σ j₀ η₀ = l →
        a j₀ (if η₀ then 1 else 0, s) ∈ bandEnds a' (fun j η => σ (J₀ j η) (N₀ j η)) l := by
      intro j₀ η₀ s hs h1
      obtain ⟨j, η, hj⟩ := hE' j₀ η₀
      obtain ⟨h2, h3⟩ := huniq (J₀ j η) j₀ (N₀ j η) η₀ (by rw [← hJ j η 0 h0, hj 0 h0])
      rw [← hj s hs]
      have h4 : σ (J₀ j η) (N₀ j η) = l := by rw [h2, h3]; exact h1
      cases η
      · exact ⟨j, s, hs, Or.inl ⟨h4, by simp⟩⟩
      · exact ⟨j, s, hs, Or.inr ⟨h4, by simp⟩⟩
    rintro ⟨j₀, s, hs, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
    · simpa using hback j₀ false s hs h1
    · simpa using hback j₀ true s hs h1

end RibbonSurgery

end Skein
