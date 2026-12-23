/-
Gluing a system of pieces to a system of bands, with the speeds and the sides of the pieces.
-/
import Canon.Lemmas.Skein.Relative.BandSigns
import Canon.Lemmas.Skein.RibbonSurgery.PieceSystem

/-!
# Gluing pieces, with speeds and sides

A finite system of pieces is swept out by a system of bands
(`Skein.RibbonSurgery.exists_isBandSystem_of_isPieceSystem`).  Here the gluing is made precise
for the rectangles: all pieces of one rectangle are run through at the same speed, and if the
pieces carry signs `η` which mated ends respect, the rectangles can be reflected in their middle
lines in such a way that, on every rectangle, the sign of a piece tells whether the piece is run
through forwards with its transversals or backwards with its transversals reversed.

## Main definitions

* `Skein.RibbonSurgery.IsPieceGluing`: the bands `c`, `a` are glued from the pieces `R`; the
  piece `p` is the window of the band `κ p` from the parameter `s₀ p` at the speed `w p`, with
  the transverse sign `g p`.

## Main results

* `Skein.RibbonSurgery.IsPieceSystem.exists_isPieceGluing`: a finite system of pieces with signs
  is glued to a system of bands.
* `Skein.RibbonSurgery.IsPieceGluing.exists_eventually_eq`: near every point of its middle line
  a band is a piece.
* `Skein.RibbonSurgery.IsPieceGluing.free_end`: an end without a mate of a piece is an end of a
  rectangle.
* `Skein.RibbonSurgery.IsPieceGluing.exists_end`: each end of a rectangle is an end without a
  mate of a piece, with the speed and the transverse sign of the piece there.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Skein

namespace RibbonSurgery

open KRel

universe u

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H' M] {P : Type u} {n m : ℕ} {c : Fin n → ℝ × ℝ → M} {a : Fin m → ℝ × ℝ → M}
  {R : P → ℝ × ℝ → M} {ℓ : P → ℝ} {mate : P × Bool → Option (P × Bool)} {ρ : ℝ} {η : P → ℝ}
  {κ : P → Fin n ⊕ Fin m} {s₀ w g : P → ℝ}

variable (J) in
/-- The bands `c`, `a` are *glued from the pieces* `R` with the signs `η`: they form a system of
bands which sweeps out the pieces, and the piece `p` is the lengthwise window of the band `κ p`
from the parameter `s₀ p` at the constant speed `w p`, with the transverse sign `g p`, on its
whole length and, at its mated ends, a little beyond.  On a rectangle all pieces are run through
at the same absolute speed, and `g p (w p) (η p)` is positive: a piece with `η p = 1` is run
through forwards with its transversals, or backwards with its transversals reversed, and a piece
with `η p = -1` the other way. -/
structure IsPieceGluing (c : Fin n → ℝ × ℝ → M) (a : Fin m → ℝ × ℝ → M) (R : P → ℝ × ℝ → M)
    (ℓ : P → ℝ) (mate : P × Bool → Option (P × Bool)) (ρ : ℝ) (η : P → ℝ)
    (κ : P → Fin n ⊕ Fin m) (s₀ w g : P → ℝ) : Prop where
  /-- The bands form a system of bands. -/
  isBandSystem : IsBandSystem J c a
  /-- The bands sweep out the pieces. -/
  bandSystemSet_eq : bandSystemSet c a = ⋃ p, R p '' (Icc 0 (ℓ p) ×ˢ Icc (-1) 1)
  /-- The speeds do not vanish. -/
  w_ne : ∀ p, w p ≠ 0
  /-- The transverse signs are signs. -/
  abs_g : ∀ p, |g p| = 1
  /-- A piece is a window of its band, also a little beyond its mated ends. -/
  window : ∀ p x, (0 ≤ x ∨ (mate (p, false) ≠ none ∧ -ρ < x)) →
    (x ≤ ℓ p ∨ (mate (p, true) ≠ none ∧ x < ℓ p + ρ)) →
    s₀ p + w p * x ∈ coreDom (n := n) (m := m) (κ p) ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, Sum.elim c a (κ p) (s₀ p + w p * x, t) = R p (x, g p * t)
  /-- On a rectangle the transverse sign of a piece is the sign of its speed and of its sign. -/
  pos : ∀ p, (κ p).isRight → 0 < g p * (w p * η p)
  /-- The pieces of a rectangle are run through at the same absolute speed. -/
  abs_w : ∀ p q, κ p = κ q → (κ p).isRight → |w p| = |w q|

/-- **Gluing a system of pieces with signs.**  Let the pieces of a finite system carry signs
`η` such that two pieces mated at their first ends, or at their second ends, have opposite
signs, and two pieces mated at a first and a second end have the same sign.  Then the pieces
are glued to a system of bands in which the rectangles are run through at constant speed, with
the transversals of the pieces up to one sign for each piece which is given by the sign of the
piece and the direction in which it is run through. -/
theorem IsPieceSystem.exists_isPieceGluing [Finite P] [IsManifold J ∞ M]
    (h : IsPieceSystem J R ℓ mate ρ) (hη1 : ∀ p, |η p| = 1)
    (hη : ∀ p β q γ, mate (p, β) = some (q, γ) → η q = if β = γ then -η p else η p) :
    ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → M) (a : Fin m → ℝ × ℝ → M) (κ : P → Fin n ⊕ Fin m)
      (s₀ w g : P → ℝ), IsPieceGluing J c a R ℓ mate ρ η κ s₀ w g := by
  obtain ⟨n, m, c, a, hsys, hset, hwin, -, -⟩ := exists_isBandSystem_of_isPieceSystem h
  choose κ s₀ w hw hwin using hwin
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hℓ := h.len_pos
  have hρ := h.rho_pos
  have hwin0 : ∀ p, ∀ x ∈ Icc 0 (ℓ p), s₀ p + w p * x ∈ coreDom (n := n) (m := m) (κ p) ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, Sum.elim c a (κ p) (s₀ p + w p * x, t) = R p (x, t) :=
    fun p x hx => hwin p x (Or.inl hx.1) (Or.inl hx.2)
  have hright : ∀ {k k' : Fin n ⊕ Fin m} {s s' : ℝ}, SameParam k k' s s' → k'.isRight →
      s = s' := by
    rintro k k' s s' ⟨rfl, hs | ⟨hl, -⟩⟩ hr
    · exact hs
    · rw [Sum.isRight_eq_false.2 hl] at hr
      exact absurd hr (by simp)
  -- mated pieces of a rectangle are run through at opposite speeds, read from their ends
  have hjoin : ∀ p β q γ, mate (p, β) = some (q, γ) → (κ p).isRight →
      w q * (if γ then -1 else 1) = -(w p * (if β then -1 else 1)) := by
    intro p β q γ hm hr
    have key : ∀ u ∈ Ico (0 : ℝ) ρ, s₀ q + w q * (if γ then ℓ q - u else u) =
        s₀ p + w p * (if β then ℓ p + u else -u) := by
      intro u hu
      have hj := h.join (p, β) (q, γ) hm u 0 (by rw [abs_of_nonneg hu.1]; exact hu.2) (by simp)
      have hq : (if γ then ℓ q - u else u) ∈ Icc 0 (ℓ q) := by
        have := h.rho_lt q
        split_ifs
        · exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
        · exact ⟨hu.1, by linarith [hu.2]⟩
      obtain ⟨hq1, hq2⟩ := hwin0 q _ hq
      have hmf : β = false → mate (p, false) ≠ none := by
        rintro rfl
        rw [hm]
        simp
      have hmt : β = true → mate (p, true) ≠ none := by
        rintro rfl
        rw [hm]
        simp
      have hc1 : 0 ≤ (if β then ℓ p + u else -u) ∨
          (mate (p, false) ≠ none ∧ -ρ < (if β then ℓ p + u else -u)) := by
        cases β with
        | false =>
          refine Or.inr ⟨hmf rfl, ?_⟩
          simp only [Bool.false_eq_true, if_false]
          linarith [hu.2]
        | true =>
          refine Or.inl ?_
          simp only [if_true]
          linarith [hℓ p, hu.1]
      have hc2 : (if β then ℓ p + u else -u) ≤ ℓ p ∨
          (mate (p, true) ≠ none ∧ (if β then ℓ p + u else -u) < ℓ p + ρ) := by
        cases β with
        | false =>
          refine Or.inl ?_
          simp only [Bool.false_eq_true, if_false]
          linarith [hℓ p, hu.1]
        | true =>
          refine Or.inr ⟨hmt rfl, ?_⟩
          simp only [if_true]
          linarith [hu.2]
      obtain ⟨hp1, hp2⟩ := hwin p (if β then ℓ p + u else -u) hc1 hc2
      have e1 : endChart R ℓ (q, γ) (u, 0) = R q (if γ then ℓ q - u else u, 0) := by
        cases γ <;> simp [endChart]
      have e2 : endChart R ℓ (p, β) (-u, 0) = R p (if β then ℓ p + u else -u, 0) := by
        cases β <;> simp [endChart]
      rw [e1, e2, ← hq2 0 h0, ← hp2 0 h0] at hj
      exact hright ((hsys.elim_eq_iff hq1 hp1 h0 h0).1 hj).1 hr
    have k0 := key 0 ⟨le_rfl, hρ⟩
    have k1 := key (ρ / 2) ⟨by linarith, by linarith⟩
    have h2 : (w q * (if γ then -1 else 1) + w p * (if β then -1 else 1)) * (ρ / 2) = 0 := by
      cases γ <;> cases β <;> simp only [Bool.false_eq_true, if_false, if_true] at k0 k1 ⊢ <;>
        linear_combination k1 - k0
    have h3 := (mul_eq_zero.1 h2).resolve_right (by linarith)
    linarith
  -- the pieces of a rectangle cover its parameters
  have hcov : ∀ (j : Fin m), ∀ σ ∈ Icc (0 : ℝ) 1, ∃ p, κ p = Sum.inr j ∧
      ∃ x ∈ Icc 0 (ℓ p), s₀ p + w p * x = σ := by
    intro j σ hσ
    have hmem : a j (σ, 0) ∈ bandSystemSet c a :=
      Or.inr (mem_iUnion.2 ⟨j, (σ, 0), ⟨hσ, h0⟩, rfl⟩)
    rw [hset] at hmem
    obtain ⟨p, ⟨x, t⟩, ⟨hx, ht⟩, hR⟩ := mem_iUnion.1 hmem
    obtain ⟨h1, h2⟩ := hwin0 p x hx
    have hσ' : σ ∈ coreDom (n := n) (m := m) (Sum.inr j) := hσ
    have h3 := ((hsys.elim_eq_iff h1 hσ' ht h0).1 ((h2 t ht).trans hR)).1
    exact ⟨p, h3.1, x, hx, hright h3 rfl⟩
  -- two pieces with a common parameter on a rectangle
  have hcommon : ∀ p q, κ p = κ q → (κ p).isRight → ∀ x ∈ Icc 0 (ℓ p), ∀ y ∈ Icc 0 (ℓ q),
      s₀ p + w p * x = s₀ q + w q * y → w p * η p = w q * η q := by
    intro p q hk hr x hx y hy hxy
    obtain ⟨-, h2⟩ := hwin0 p x hx
    obtain ⟨-, h4⟩ := hwin0 q y hy
    have hR : R p (x, 0) = R q (y, 0) := by rw [← h2 0 h0, ← h4 0 h0, hk, hxy]
    obtain ⟨-, ⟨rfl, -⟩ | ⟨β, γ, hm, -, -⟩⟩ := h.inj p q x y 0 0 hx hy h0 h0 hR
    · rfl
    · have hj := hjoin p β q γ hm hr
      have hη' := hη p β q γ hm
      cases β <;> cases γ <;>
        simp only [Bool.false_eq_true, Bool.true_eq_false, if_false, if_true] at hj hη' <;>
        rw [hη'] <;>
        first | linear_combination (η p) * hj | linear_combination (-η p) * hj
  -- the speeds, with the signs, are constant on a rectangle
  have hconst : ∀ p q, κ p = κ q → (κ p).isRight → w p * η p = w q * η q := by
    intro p q hk hr
    by_contra hne
    obtain ⟨j, hj⟩ := Sum.isRight_iff.1 hr
    let A : P → Set ℝ := fun p' => (fun x => s₀ p' + w p' * x) '' Icc 0 (ℓ p')
    have hA : ∀ p', IsClosed (A p') := fun p' =>
      (isCompact_Icc.image (by fun_prop)).isClosed
    have hS₁ : IsClosed (⋃ p' ∈ {p' | κ p' = Sum.inr j ∧ w p' * η p' = w p * η p}, A p') :=
      (Set.toFinite _).isClosed_biUnion fun p' _ => hA p'
    have hS₂ : IsClosed (⋃ p' ∈ {p' | κ p' = Sum.inr j ∧ w p' * η p' ≠ w p * η p}, A p') :=
      (Set.toFinite _).isClosed_biUnion fun p' _ => hA p'
    have hzero : ∀ p', κ p' = Sum.inr j → s₀ p' + w p' * 0 ∈ Icc (0 : ℝ) 1 := by
      intro p' hp'
      have := (hwin0 p' 0 ⟨le_rfl, (hℓ p').le⟩).1
      rwa [hp'] at this
    have hmemA : ∀ p', s₀ p' + w p' * 0 ∈ A p' := fun p' => ⟨0, ⟨le_rfl, (hℓ p').le⟩, rfl⟩
    obtain ⟨σ, -, hσ₁, hσ₂⟩ := isPreconnected_closed_iff.1 isPreconnected_Icc _ _ hS₁ hS₂
      (by
        intro σ hσ
        obtain ⟨p', hp', x, hx, rfl⟩ := hcov j σ hσ
        by_cases hv : w p' * η p' = w p * η p
        · exact Or.inl (mem_biUnion (show p' ∈ {p' | _} from ⟨hp', hv⟩) ⟨x, hx, rfl⟩)
        · exact Or.inr (mem_biUnion (show p' ∈ {p' | _} from ⟨hp', hv⟩) ⟨x, hx, rfl⟩))
      ⟨_, hzero p hj, mem_biUnion (show p ∈ {p' | _} from ⟨hj, rfl⟩) (hmemA p)⟩
      ⟨_, hzero q (hk ▸ hj), mem_biUnion (show q ∈ {p' | _} from
        ⟨hk ▸ hj, fun h' => hne h'.symm⟩) (hmemA q)⟩
    obtain ⟨p₁, ⟨hp₁, hv₁⟩, x, hx, hxσ⟩ := mem_iUnion₂.1 hσ₁
    obtain ⟨p₂, ⟨hp₂, hv₂⟩, y, hy, hyσ⟩ := mem_iUnion₂.1 hσ₂
    exact hv₂ ((hcommon p₂ p₁ (hp₂.trans hp₁.symm) (by rw [hp₂]; rfl) y hy x hx
      (hyσ.trans hxσ.symm)).trans hv₁)
  -- the reflections of the rectangles
  have hex : ∀ j : Fin m, ∃ p, κ p = Sum.inr j := fun j =>
    (hcov j 0 ⟨le_rfl, zero_le_one⟩).imp fun p hp => hp.1
  choose pj hpj using hex
  have hη0 : ∀ p, η p ≠ 0 := fun p h0 => by
    have := hη1 p
    rw [h0, abs_zero] at this
    exact zero_ne_one this
  have hV : ∀ p, w p * η p ≠ 0 := fun p => mul_ne_zero (hw p) (hη0 p)
  obtain ⟨G, hGdef⟩ : ∃ G : Fin m → ℝ, ∀ j, G j = w (pj j) * η (pj j) / |w (pj j) * η (pj j)| :=
    ⟨_, fun _ => rfl⟩
  have hG : ∀ j, |G j| = 1 := fun j => by
    rw [hGdef, abs_div, abs_abs, div_self (abs_ne_zero.2 (hV _))]
  have hsys' := hsys.comp_sign (f := fun _ => 1) (fun _ => abs_one) hG
  have hc : (fun i (q : ℝ × ℝ) => c i (q.1, 1 * q.2)) = c := by
    funext i q
    rw [one_mul]
  rw [hc] at hsys'
  have helim : ∀ (k : Fin n ⊕ Fin m) (s t : ℝ),
      Sum.elim c (fun j q => a j (q.1, G j * q.2)) k (s, t) =
        Sum.elim c a k (s, Sum.elim (fun _ => 1) G k * t) := by
    rintro (i | j) s t
    · simp
    · rfl
  have habs : ∀ k : Fin n ⊕ Fin m, |Sum.elim (fun _ => (1 : ℝ)) G k| = 1 := by
    rintro (i | j)
    · exact abs_one
    · exact hG j
  refine ⟨n, m, c, fun j q => a j (q.1, G j * q.2), κ, s₀, w,
    fun p => Sum.elim (fun _ => 1) G (κ p), hsys', ?_, hw, fun p => habs _,
    fun p x hx hx' => ?_, fun p hr => ?_, fun p q hk hr => ?_⟩
  · rw [← hset, bandSystemSet, bandSystemSet, arcBandSet, arcBandSet]
    congr 1
    refine iUnion_congr fun j => ?_
    have hmaps : ∀ q ∈ bandRect, ((q.1, G j * q.2) : ℝ × ℝ) ∈ bandRect := fun q hq => ⟨hq.1, by
      rw [mem_Icc, ← abs_le, abs_mul, hG j, one_mul]
      exact abs_le.2 hq.2⟩
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨_, hmaps q hq, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      refine ⟨_, hmaps q hq, ?_⟩
      change a j (q.1, G j * (G j * q.2)) = a j q
      rw [← mul_assoc, ← abs_mul_abs_self, hG j, one_mul, one_mul]
  · obtain ⟨h1, h2⟩ := hwin p x hx hx'
    refine ⟨h1, fun t ht => ?_⟩
    rw [helim]
    exact h2 _ (by
      rw [mem_Icc, ← abs_le, abs_mul, habs, one_mul]
      exact abs_le.2 ht)
  · obtain ⟨j, hj⟩ := Sum.isRight_iff.1 hr
    have h1 := hconst p (pj j) (hj.trans (hpj j).symm) hr
    change 0 < Sum.elim (fun _ => (1 : ℝ)) G (κ p) * (w p * η p)
    rw [hj, Sum.elim_inr, h1, hGdef, div_mul_eq_mul_div, ← abs_mul_abs_self,
      mul_div_assoc, div_self (abs_ne_zero.2 (hV _)), mul_one]
    exact abs_pos.2 (hV _)
  · have h1 := congrArg abs (hconst p q hk hr)
    rwa [abs_mul, abs_mul, hη1, hη1, mul_one, mul_one] at h1

namespace IsPieceGluing

/-- The transverse sign of a piece is an involution of the transversal variable. -/
theorem g_mul_g (hg : IsPieceGluing J c a R ℓ mate ρ η κ s₀ w g) (p : P) (t : ℝ) :
    g p * (g p * t) = t := by
  rw [← mul_assoc, ← abs_mul_abs_self, hg.abs_g, one_mul, one_mul]

/-- The transverse sign of a piece keeps the transversals. -/
theorem g_mul_mem (hg : IsPieceGluing J c a R ℓ mate ρ η κ s₀ w g) (p : P) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) : g p * t ∈ Icc (-1 : ℝ) 1 := by
  rw [mem_Icc, ← abs_le, abs_mul, hg.abs_g, one_mul]
  exact abs_le.2 ht

/-- A piece as a window of its band. -/
theorem apply_eq (hg : IsPieceGluing J c a R ℓ mate ρ η κ s₀ w g) {p : P} {x : ℝ}
    (h0 : 0 ≤ x ∨ (mate (p, false) ≠ none ∧ -ρ < x))
    (h1 : x ≤ ℓ p ∨ (mate (p, true) ≠ none ∧ x < ℓ p + ρ)) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    R p (x, t) = Sum.elim c a (κ p) (s₀ p + w p * x, g p * t) := by
  rw [(hg.window p x h0 h1).2 _ (hg.g_mul_mem p ht), hg.g_mul_g]

/-- Every parameter of a band is a parameter of a piece. -/
theorem exists_piece (hg : IsPieceGluing J c a R ℓ mate ρ η κ s₀ w g) (x' : Fin n ⊕ Fin m)
    {s : ℝ} (hs : s ∈ coreDom (n := n) (m := m) x') :
    ∃ p, ∃ x ∈ Icc 0 (ℓ p), SameParam (κ p) x' (s₀ p + w p * x) s := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmem : Sum.elim c a x' (s, 0) ∈ bandSystemSet c a := by
    rcases x' with i | j
    · exact Or.inl ⟨i, s, 0, by simp, rfl⟩
    · exact Or.inr (mem_iUnion.2 ⟨j, (s, 0), ⟨hs, h0⟩, rfl⟩)
  rw [hg.bandSystemSet_eq] at hmem
  obtain ⟨p, ⟨x, t⟩, ⟨hx, ht⟩, hR⟩ := mem_iUnion.1 hmem
  have h1 := hg.apply_eq (Or.inl hx.1) (Or.inl hx.2) ht
  exact ⟨p, x, hx, ((hg.isBandSystem.elim_eq_iff (hg.window p x (Or.inl hx.1) (Or.inl hx.2)).1 hs
    (hg.g_mul_mem p ht) h0).1 (h1.symm.trans hR)).1⟩

/-- The middle lines of the bands are the middle lines of the pieces. -/
theorem exists_core_eq_iff (hg : IsPieceGluing J c a R ℓ mate ρ η κ s₀ w g) (z : M) :
    (∃ x', ∃ s ∈ coreDom (n := n) (m := m) x', Sum.elim c a x' (s, 0) = z) ↔
      ∃ p, ∃ x ∈ Icc 0 (ℓ p), R p (x, 0) = z := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  constructor
  · rintro ⟨x', s, hs, rfl⟩
    obtain ⟨p, x, hx, hsame⟩ := hg.exists_piece x' hs
    refine ⟨p, x, hx, ?_⟩
    rw [hg.apply_eq (Or.inl hx.1) (Or.inl hx.2) h0, mul_zero]
    exact (hg.isBandSystem.elim_eq_iff (hg.window p x (Or.inl hx.1) (Or.inl hx.2)).1 hs
      h0 h0).2 ⟨hsame, rfl⟩
  · rintro ⟨p, x, hx, rfl⟩
    refine ⟨κ p, s₀ p + w p * x, (hg.window p x (Or.inl hx.1) (Or.inl hx.2)).1, ?_⟩
    rw [hg.apply_eq (Or.inl hx.1) (Or.inl hx.2) h0, mul_zero]

/-- **The ends without mates.**  A piece with an end without a mate lies on a rectangle, and
the end of the piece is an end of the rectangle: its first end if the piece is run through
inwards from the end, its second end otherwise. -/
theorem free_end (hg : IsPieceGluing J c a R ℓ mate ρ η κ s₀ w g)
    (hP : IsPieceSystem J R ℓ mate ρ) {p : P} {β : Bool} (hm : mate (p, β) = none) :
    ∃ j, κ p = Sum.inr j ∧
      ((s₀ p + w p * endPos ℓ (p, β) = 0 ∧ 0 < w p * (if β then -1 else 1)) ∨
        (s₀ p + w p * endPos ℓ (p, β) = 1 ∧ w p * (if β then -1 else 1) < 0)) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hℓ := hP.len_pos p
  have hw := hg.w_ne p
  have hend : endPos ℓ (p, β) ∈ Icc 0 (ℓ p) := by
    cases β
    · exact ⟨le_rfl, hℓ.le⟩
    · exact ⟨hℓ.le, le_rfl⟩
  have hb : R p (endPos ℓ (p, β), 0) ∈ J.boundary M :=
    (hP.mem_boundary_iff p _ hend 0 h0).2 ⟨β, hm, rfl⟩
  rw [hg.apply_eq (Or.inl hend.1) (Or.inl hend.2) h0] at hb
  obtain ⟨hd, -⟩ := hg.window p _ (Or.inl hend.1) (Or.inl hend.2)
  obtain ⟨j, hj, h01⟩ := (hg.isBandSystem.elim_mem_boundary_iff hd (hg.g_mul_mem p h0)).1 hb
  refine ⟨j, hj, ?_⟩
  have hd0 := (hg.window p 0 (Or.inl le_rfl) (Or.inl hℓ.le)).1
  have hd1 := (hg.window p (ℓ p) (Or.inl hℓ.le) (Or.inl le_rfl)).1
  rw [hj] at hd0 hd1
  have hd0' : s₀ p + w p * 0 ∈ Icc (0 : ℝ) 1 := hd0
  have hd1' : s₀ p + w p * ℓ p ∈ Icc (0 : ℝ) 1 := hd1
  rw [mul_zero, add_zero] at hd0'
  cases β with
  | false =>
    have he : endPos ℓ (p, false) = 0 := rfl
    rw [he, mul_zero, add_zero] at h01 ⊢
    simp only [Bool.false_eq_true, if_false, mul_one]
    rcases h01 with h01 | h01
    · refine Or.inl ⟨h01, lt_of_le_of_ne ?_ (Ne.symm hw)⟩
      by_contra hneg
      nlinarith [hd1'.1]
    · refine Or.inr ⟨h01, lt_of_le_of_ne ?_ hw⟩
      by_contra hpos
      nlinarith [hd1'.2]
  | true =>
    have he : endPos ℓ (p, true) = ℓ p := rfl
    rw [he] at h01 ⊢
    simp only [if_true, mul_neg, mul_one, neg_pos, neg_lt_zero]
    rcases h01 with h01 | h01
    · refine Or.inl ⟨h01, lt_of_le_of_ne ?_ hw⟩
      by_contra hpos
      nlinarith [hd0'.1]
    · refine Or.inr ⟨h01, lt_of_le_of_ne ?_ (Ne.symm hw)⟩
      by_contra hneg
      nlinarith [hd0'.2]

/-- Near a point of a piece, the parameters of the piece which are parameters of its band are
parameters of its window. -/
theorem eventually_window (hg : IsPieceGluing J c a R ℓ mate ρ η κ s₀ w g)
    (hP : IsPieceSystem J R ℓ mate ρ) {p : P} {x : ℝ} (hx : x ∈ Icc 0 (ℓ p)) :
    ∀ᶠ y in 𝓝 x, s₀ p + w p * y ∈ coreDom (n := n) (m := m) (κ p) →
      (0 ≤ y ∨ (mate (p, false) ≠ none ∧ -ρ < y)) ∧
        (y ≤ ℓ p ∨ (mate (p, true) ≠ none ∧ y < ℓ p + ρ)) := by
  have hρ := hP.rho_pos
  have hℓ := hP.len_pos p
  have e1 : ∀ᶠ y in 𝓝 x, s₀ p + w p * y ∈ coreDom (n := n) (m := m) (κ p) →
      (0 ≤ y ∨ (mate (p, false) ≠ none ∧ -ρ < y)) := by
    by_cases hx0 : x = 0
    · by_cases hm : mate (p, false) = none
      · obtain ⟨j, hκ, hcase⟩ := hg.free_end hP hm
        have he : endPos ℓ (p, false) = 0 := rfl
        rw [he, mul_zero, add_zero] at hcase
        simp only [Bool.false_eq_true, if_false, mul_one] at hcase
        refine Eventually.of_forall fun y hy => Or.inl ?_
        rw [hκ] at hy
        have hy' : s₀ p + w p * y ∈ Icc (0 : ℝ) 1 := hy
        rcases hcase with ⟨hs, hw⟩ | ⟨hs, hw⟩
        · by_contra hneg
          nlinarith [hy'.1]
        · by_contra hneg
          nlinarith [hy'.2]
      · filter_upwards [eventually_gt_nhds (show -ρ < x by linarith)] with y hy _
        exact Or.inr ⟨hm, hy⟩
    · filter_upwards [eventually_gt_nhds (lt_of_le_of_ne hx.1 (Ne.symm hx0))] with y hy _
      exact Or.inl hy.le
  have e2 : ∀ᶠ y in 𝓝 x, s₀ p + w p * y ∈ coreDom (n := n) (m := m) (κ p) →
      (y ≤ ℓ p ∨ (mate (p, true) ≠ none ∧ y < ℓ p + ρ)) := by
    by_cases hx1 : x = ℓ p
    · by_cases hm : mate (p, true) = none
      · obtain ⟨j, hκ, hcase⟩ := hg.free_end hP hm
        have he : endPos ℓ (p, true) = ℓ p := rfl
        rw [he] at hcase
        simp only [if_true, mul_neg, mul_one, neg_pos, neg_lt_zero] at hcase
        refine Eventually.of_forall fun y hy => Or.inl ?_
        rw [hκ] at hy
        have hy' : s₀ p + w p * y ∈ Icc (0 : ℝ) 1 := hy
        rcases hcase with ⟨hs, hw⟩ | ⟨hs, hw⟩
        · by_contra hneg
          nlinarith [hy'.1]
        · by_contra hneg
          nlinarith [hy'.2]
      · filter_upwards [eventually_lt_nhds (show x < ℓ p + ρ by linarith)] with y hy _
        exact Or.inr ⟨hm, hy⟩
    · filter_upwards [eventually_lt_nhds (lt_of_le_of_ne hx.2 hx1)] with y hy _
      exact Or.inl hy.le
  filter_upwards [e1, e2] with y h1 h2 hy
  exact ⟨h1 hy, h2 hy⟩

/-- **A band is locally a piece.**  Near every point of its middle line a band is one of the
pieces, run through at constant speed with a transverse sign; the parameters of the piece stay
in its window, also a little beyond its mated ends. -/
theorem exists_eventually_eq (hg : IsPieceGluing J c a R ℓ mate ρ η κ s₀ w g)
    (hP : IsPieceSystem J R ℓ mate ρ) (x' : Fin n ⊕ Fin m) {s : ℝ}
    (hs : s ∈ coreDom (n := n) (m := m) x') :
    ∃ p, ∃ x ∈ Icc 0 (ℓ p), R p (x, 0) = Sum.elim c a x' (s, 0) ∧
      ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), q.1 ∈ coreDom (n := n) (m := m) x' →
        ((0 ≤ x + (q.1 - s) / w p ∨ (mate (p, false) ≠ none ∧ -ρ < x + (q.1 - s) / w p)) ∧
          (x + (q.1 - s) / w p ≤ ℓ p ∨
            (mate (p, true) ≠ none ∧ x + (q.1 - s) / w p < ℓ p + ρ))) ∧
        Sum.elim c a x' q = R p (x + (q.1 - s) / w p, g p * q.2) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hw := hg.w_ne
  obtain ⟨p, x, hx, hsame⟩ := hg.exists_piece x' hs
  have hpt : R p (x, 0) = Sum.elim c a x' (s, 0) := by
    rw [hg.apply_eq (Or.inl hx.1) (Or.inl hx.2) h0, mul_zero]
    exact (hg.isBandSystem.elim_eq_iff (hg.window p x (Or.inl hx.1) (Or.inl hx.2)).1 hs
      h0 h0).2 ⟨hsame, rfl⟩
  -- the integer by which the parameters differ on a closed band
  obtain ⟨Z, hZ, hZper, hZdom⟩ : ∃ Z : ℝ, s = s₀ p + w p * x + Z ∧
      (∀ q : ℝ × ℝ, Sum.elim c a x' (q.1 - Z, q.2) = Sum.elim c a x' q) ∧
      ∀ σ ∈ coreDom (n := n) (m := m) x', σ - Z ∈ coreDom (n := n) (m := m) x' := by
    obtain ⟨hk, hcase | ⟨hl, z, hz⟩⟩ := hsame
    · exact ⟨0, by rw [add_zero, hcase], fun q => by rw [sub_zero], fun σ hσ => by
        rwa [sub_zero]⟩
    · rw [hk] at hl
      obtain ⟨i, rfl⟩ := Sum.isLeft_iff.1 hl
      refine ⟨z, hz, fun q => ?_, fun σ _ => by rw [coreDom_inl]; exact mem_univ _⟩
      have h1 := apply_add_int_of_periodic (hg.isBandSystem.1.2.1 i) z (q.1 - z) q.2
      rw [sub_add_cancel] at h1
      exact h1.symm
  refine ⟨p, x, hx, hpt, ?_⟩
  have hcont : Tendsto (fun q : ℝ × ℝ => x + (q.1 - s) / w p) (𝓝 ((s, 0) : ℝ × ℝ)) (𝓝 x) := by
    have h1 : ContinuousAt (fun q : ℝ × ℝ => x + (q.1 - s) / w p) ((s, 0) : ℝ × ℝ) := by
      fun_prop
    have h2 := h1.tendsto
    simp only [sub_self, zero_div, add_zero] at h2
    exact h2
  have ht : ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), q.2 ∈ Icc (-1 : ℝ) 1 :=
    continuous_snd.continuousAt.eventually
      (Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [hcont.eventually (hg.eventually_window hP hx), ht] with q hq hq2 hdom
  have hparam : s₀ p + w p * (x + (q.1 - s) / w p) = q.1 - Z := by
    rw [mul_add, mul_div_cancel₀ _ (hw p)]
    linarith
  have hc := hq (by rw [hparam, hsame.1]; exact hZdom q.1 hdom)
  refine ⟨hc, ?_⟩
  rw [hg.apply_eq hc.1 hc.2 (hg.g_mul_mem p hq2), hg.g_mul_g, hparam, hsame.1]
  exact (hZper q).symm

/-- **The ends of the rectangles.**  Each end of a rectangle is an end without a mate of a
piece; from this end the piece is run through at the speed of the rectangle, and its transverse
sign is the sign of the piece at a first end which is a first end or a second end which is a
second end, and the opposite sign otherwise. -/
theorem exists_end (hg : IsPieceGluing J c a R ℓ mate ρ η κ s₀ w g)
    (hP : IsPieceSystem J R ℓ mate ρ) (hη1 : ∀ p, |η p| = 1) (j : Fin m) (ζ : Bool) :
    ∃ p β, mate (p, β) = none ∧ κ p = Sum.inr j ∧ g p * η p = (if β = ζ then 1 else -1) ∧
      ∀ y ∈ Icc 0 (ℓ p), ∀ t ∈ Icc (-1 : ℝ) 1,
        a j (if ζ then 1 - |w p| * y else |w p| * y, t) = endChart R ℓ (p, β) (y, g p * t) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hσ : (if ζ then (1 : ℝ) else 0) ∈ coreDom (n := n) (m := m) (Sum.inr j) := by
    rw [coreDom_inr]
    cases ζ
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  obtain ⟨p, x, hx, hk, hcase⟩ := hg.exists_piece (Sum.inr j) hσ
  have hsx : s₀ p + w p * x = if ζ then 1 else 0 := by
    rcases hcase with h1 | ⟨hl, -⟩
    · exact h1
    · rw [hk] at hl
      exact absurd hl (by simp)
  -- the parameter is an end without a mate
  have hb : R p (x, 0) ∈ J.boundary M := by
    rw [hg.apply_eq (Or.inl hx.1) (Or.inl hx.2) h0, hsx, hk]
    exact (hg.isBandSystem.elim_mem_boundary_iff hσ (hg.g_mul_mem p h0)).2
      ⟨j, rfl, by cases ζ <;> simp⟩
  obtain ⟨β, hm, rfl⟩ := (hP.mem_boundary_iff p x hx 0 h0).1 hb
  obtain ⟨j', -, hfree⟩ := hg.free_end hP hm
  have hℓ := hP.len_pos p
  have hgη : |g p * η p| = 1 := by rw [abs_mul, hg.abs_g, hη1, one_mul]
  have hpos := hg.pos p (by rw [hk]; rfl)
  have hyy : ∀ y ∈ Icc 0 (ℓ p), endPos ℓ (p, β) + (if β then -1 else 1) * y ∈ Icc 0 (ℓ p) := by
    intro y hy
    cases β
    · change (0 : ℝ) + (if false = true then -1 else 1) * y ∈ Icc 0 (ℓ p)
      simp only [Bool.false_eq_true, if_false, one_mul, zero_add]
      exact hy
    · change ℓ p + (if true = true then -1 else 1) * y ∈ Icc 0 (ℓ p)
      simp only [if_true]
      exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hchart : ∀ y t, endChart R ℓ (p, β) (y, t) =
      R p (endPos ℓ (p, β) + (if β then -1 else 1) * y, t) := by
    intro y t
    cases β
    · change R p (y, t) = R p ((0 : ℝ) + (if false = true then -1 else 1) * y, t)
      simp
    · change R p (ℓ p - y, t) = R p (ℓ p + (if true = true then -1 else 1) * y, t)
      simp [sub_eq_add_neg]
  have hcases : (ζ = false ∧ 0 < w p * (if β then -1 else 1)) ∨
      (ζ = true ∧ w p * (if β then -1 else 1) < 0) := by
    rcases hfree with ⟨hs, hw⟩ | ⟨hs, hw⟩
    · refine Or.inl ⟨?_, hw⟩
      cases ζ
      · rfl
      · rw [hsx] at hs
        simp at hs
    · refine Or.inr ⟨?_, hw⟩
      cases ζ
      · rw [hsx] at hs
        simp at hs
      · rfl
  have habsw : |w p| = |w p * (if β then -1 else 1)| := by
    cases β <;> simp
  refine ⟨p, β, hm, hk, ?_, fun y hy t ht => ?_⟩
  · -- the transverse sign
    have hsign : 0 < g p * η p ↔ β = ζ := by
      rcases hcases with ⟨rfl, hw⟩ | ⟨rfl, hw⟩ <;> cases β <;>
        simp only [Bool.false_eq_true, Bool.true_eq_false, if_false, if_true, mul_one, mul_neg,
          neg_pos, neg_lt_zero, iff_true, iff_false, not_lt] at hw ⊢ <;>
        nlinarith
    rcases (abs_eq zero_le_one).1 hgη with h1 | h1
    · rw [h1, if_pos (hsign.1 (by rw [h1]; exact one_pos))]
    · rw [h1, if_neg fun hβ => by
        have := hsign.2 hβ
        rw [h1] at this
        linarith]
  · rw [hchart, hg.apply_eq (Or.inl (hyy y hy).1) (Or.inl (hyy y hy).2) (hg.g_mul_mem p ht),
      hg.g_mul_g, hk]
    have e : s₀ p + w p * (endPos ℓ (p, β) + (if β then -1 else 1) * y) =
        s₀ p + w p * endPos ℓ (p, β) + w p * (if β then -1 else 1) * y := by ring
    rw [e, hsx, habsw]
    change a j _ = a j _
    congr 2
    rcases hcases with ⟨rfl, hw⟩ | ⟨rfl, hw⟩
    · rw [abs_of_pos hw]
      simp
    · rw [abs_of_neg hw]
      simp only [if_true]
      ring

end IsPieceGluing

end RibbonSurgery

end Skein
