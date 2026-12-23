/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallArc.Box
import Canon.Lemmas.Skein.BigonWallArc.Chart
import Canon.Lemmas.Skein.BigonWallArc.Collar
import Canon.Lemmas.Skein.BigonWallArc.Legs
import Canon.Lemmas.Skein.BigonWallArc.Line
import Canon.Lemmas.Skein.BigonWallArc.Turn
import Canon.Lemmas.Skein.BigonWallArc.Union
import Canon.Lemmas.Skein.BigonWallArc.Words
import Canon.Lemmas.Skein.BigonWallOrderArc
import Canon.Lemmas.Skein.BigonRules.Value
import Canon.Lemmas.Skein.BigonPictureStraight

/-!
# The normal form of a trivial arc at a wall of the strip

The value of a bracket of the stated tangles of the strip on a tangle `T` and on its union `T'`
with a trivial arc at a wall are the values of two framed tangles `B`, `B'` of the unit box
which are, near the face of the box of this wall, legs over the points of the wall of the ends
of `T` and, for `B'`, one turn between two more legs: a cup at the top of the box for the right
wall, a cap at the bottom for the left wall.

The union is isotopic to one with the ends on the wall in order and the half-ball of the arc in
a gap of the ends.  The band of the arc is moved, by families of germs beside the germ of the
rest, to a small arc in a box at the wall which the rest does not meet, and there to an
explicit finger; the rest is then moved to its collar, which is straight near the walls, while
the finger is kept.  The box models of the collars of one width of the two germs are the
pictures.

## Main results

* `Skein.Bigon.IsBracket.exists_isBoxModel_finger`: the two box models.
* `Skein.Bigon.isPictureAbove_of_isBoxModel`, `Skein.Bigon.isPictureBelow_of_isBoxModel`: their
  pictures at the top and at the bottom of the box.
* `Skein.Bigon.IsBracket.exists_wallPicture_of_isTrivialArcUnion`: the normal form.
-/

open scoped Manifold ContDiff
open Set Skein Skein.KRel

noncomputable section

namespace Skein.Bigon

variable {R : Type*} [CommRing R] {n m : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ} {f : ℝ → ℝ}

/-- Two points in order between the points of an ordered list, at the place where it splits
into the points below and before the first and the points above and after the second. -/
theorem isOrdered_insert {E₀ E₁ : List (ℝ × ℝ)} {e₀ e₁ : ℝ × ℝ} (h : IsOrdered (E₀ ++ E₁))
    (h₀ : ∀ x ∈ E₀, x.1 < e₀.1 ∧ x.2 < e₀.2) (h01 : e₀.1 < e₁.1 ∧ e₀.2 < e₁.2)
    (h₁ : ∀ x ∈ E₁, e₁.1 < x.1 ∧ e₁.2 < x.2) : IsOrdered (E₀ ++ e₀ :: e₁ :: E₁) := by
  unfold IsOrdered at h ⊢
  rw [List.pairwise_append] at h ⊢
  obtain ⟨hE₀, hE₁, hE⟩ := h
  refine ⟨hE₀, ?_, ?_⟩
  · rw [List.pairwise_cons, List.pairwise_cons]
    refine ⟨?_, fun x hx => h₁ x hx, hE₁⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h01
    · exact ⟨h01.1.trans (h₁ x hx).1, h01.2.trans (h₁ x hx).2⟩
  · intro x hx y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact h₀ x hx
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨(h₀ x hx).1.trans h01.1, (h₀ x hx).2.trans h01.2⟩
      · exact hE x hx y hy

/-- The framed set in the box of a germ with one more arc. -/
theorem germFraming_snoc (C : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
    (A : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (φ : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    germFraming C (Fin.snoc (α := fun _ => ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) A φ) = germFraming C A ∪
      {q | ∃ t ∈ Icc (0 : ℝ) 1, q = (boxMap (φ (t, 0)), boxFrame φ t)} := by
  ext q
  simp only [germFraming, mem_union, mem_ofPred_eq]
  constructor
  · rintro (⟨j, t, ht, rfl⟩ | ⟨i, t, rfl⟩)
    · induction j using Fin.lastCases with
      | last => exact Or.inr ⟨t, ht, by simp only [Fin.snoc_last]⟩
      | cast j => exact Or.inl (Or.inl ⟨j, t, ht, by simp only [Fin.snoc_castSucc]⟩)
    · exact Or.inl (Or.inr ⟨i, t, rfl⟩)
  · rintro ((⟨j, t, ht, rfl⟩ | ⟨i, t, rfl⟩) | ⟨t, ht, rfl⟩)
    · exact Or.inl ⟨j.castSucc, t, ht, by simp only [Fin.snoc_castSucc]⟩
    · exact Or.inr ⟨i, t, rfl⟩
    · exact Or.inl ⟨Fin.last m, t, ht, by simp only [Fin.snoc_last]⟩

/-- The finger `wallFinger e₀ e₁ xt d` lies in a box at the wall which contains its turning
point and, over a convex set, its two points of the wall. -/
theorem wallFinger_mem_wallBox {e r y₀ y₁ h₀ h₁ : ℝ} {e₀ e₁ : ℝ × ℝ}
    (he₀ : e₀ ∈ Icc y₀ y₁ ×ˢ Icc h₀ h₁) (he₁ : e₁ ∈ Icc y₀ y₁ ×ˢ Icc h₀ h₁) {xt d : ℝ}
    (hxt : xt ∈ Icc (0 : ℝ) 1) (he : e ∈ Icc (0 : ℝ) 1) (hx : |xt - e| ≤ r)
    (hd : xt + d * 4 = e) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    wallFinger e₀ e₁ xt d (t, 0) ∈ wallBox e r (Icc y₀ y₁ ×ˢ Icc h₀ h₁) := by
  have hs0 := Real.smoothTransition.nonneg ((3 - 4 * t) / 2)
  have hs1 := Real.smoothTransition.le_one ((3 - 4 * t) / 2)
  set u := Real.smoothTransition ((3 - 4 * t) / 2) with hu
  have hq : (2 - 4 * t) ^ 2 ∈ Icc (0 : ℝ) 4 := by
    constructor
    · positivity
    · nlinarith [ht.1, ht.2]
  -- the first coordinate lies between `xt` and `e`
  have hxe : xt + d * (2 - 4 * t) ^ 2 =
      (1 - (2 - 4 * t) ^ 2 / 4) * xt + (2 - 4 * t) ^ 2 / 4 * e := by
    rw [← hd]
    ring
  have hw0 : 0 ≤ (2 - 4 * t) ^ 2 / 4 := div_nonneg hq.1 (by norm_num)
  have hw1 : (2 - 4 * t) ^ 2 / 4 ≤ 1 := by linarith [hq.2]
  have hmem : xt + d * (2 - 4 * t) ^ 2 ∈ Icc (0 : ℝ) 1 := by
    rw [hxe]
    constructor
    · have := mul_nonneg (sub_nonneg.2 hw1) hxt.1
      have := mul_nonneg hw0 he.1
      linarith
    · have := mul_le_mul_of_nonneg_left hxt.2 (sub_nonneg.2 hw1)
      have := mul_le_mul_of_nonneg_left he.2 hw0
      linarith
  refine ⟨?_, ?_⟩
  · show |((projIcc 0 1 zero_le_one (xt + d * (2 - 4 * t) ^ 2) : Icc (0 : ℝ) 1) : ℝ) - e| ≤ r
    rw [projIcc_of_mem zero_le_one hmem]
    show |xt + d * (2 - 4 * t) ^ 2 - e| ≤ r
    have e1 : xt + d * (2 - 4 * t) ^ 2 - e = (1 - (2 - 4 * t) ^ 2 / 4) * (xt - e) := by
      rw [hxe]
      ring
    rw [e1, abs_mul, abs_of_nonneg (sub_nonneg.2 hw1)]
    have := mul_le_mul_of_nonneg_right (sub_le_self 1 hw0) (abs_nonneg (xt - e))
    linarith
  · show ((e₀ + u • (e₁ - e₀)).1, (e₀ + u • (e₁ - e₀)).2 + 0) ∈ Icc y₀ y₁ ×ˢ Icc h₀ h₁
    obtain ⟨⟨a0, a1⟩, b0, b1⟩ := he₀
    obtain ⟨⟨c0, c1⟩, d0, d1⟩ := he₁
    simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, Prod.snd_add, Prod.smul_snd,
      Prod.snd_sub, smul_eq_mul, add_zero]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

/-- **The two box models.**  The values of a bracket on a tangle and on its union with a
trivial arc off it are the values of box models `B`, `B'` of the collars, of one width, of a
germ `(C, A)` which is straight near the walls and of this germ with a finger in a box at the
wall. -/
theorem IsBracket.exists_isBoxModel_finger {w : Rˣ}
    {kb : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ) → R}
    (h : IsBracket w false kb) (hc : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a) (σ : Fin m → Bool → ℤˣ)
    (hψ : IsOrientedHalfDisc orientation ψ) (hf : IsHeightChange f)
    (hdisj : Disjoint (Prod.map ψ f '' standardHalfBall) (bandSystemSet c a))
    (hgap : IsWallGap a ψ f)
    (hc' : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c (Fin.snoc a (returnBand ψ f)))
    (τ : Bool → ℤˣ)
    {r y₀ y₁ h₀ h₁ : ℝ} (hr : 0 < r) (hr' : r < 1 / 6) (hy₀ : y₀ < (ψ 0).2)
    (hy₁ : (ψ 0).2 < y₁) (hh₀ : h₀ < f (1 / 2)) (hh₁ : f (1 / 2) < h₁)
    (hrect : IsGapRect a ((ψ 0).1 : ℝ) y₀ y₁ h₀ h₁)
    (hfc : ∀ i s, c i (s, 0) ∉ wallBox ((ψ 0).1 : ℝ) r (Icc y₀ y₁ ×ˢ Icc h₀ h₁))
    (hfa : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      a j (t, 0) ∉ wallBox ((ψ 0).1 : ℝ) r (Icc y₀ y₁ ×ˢ Icc h₀ h₁))
    {e₀ e₁ : ℝ × ℝ} (he₀ : e₀ ∈ Icc y₀ y₁ ×ˢ Icc h₀ h₁) (he₁ : e₁ ∈ Icc y₀ y₁ ×ˢ Icc h₀ h₁)
    (hy : 0 < (2 * ((ψ 0).1 : ℝ) - 1) * (e₁.1 - e₀.1)) (hh : e₀.2 < e₁.2) {xt d : ℝ}
    (hxt : xt ∈ Icc (0 : ℝ) 1) (hx : |xt - ((ψ 0).1 : ℝ)| ≤ r) (hxe : xt ≠ ((ψ 0).1 : ℝ))
    (hd : xt + d * 4 = ((ψ 0).1 : ℝ)) :
    ∃ (C : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
      (A : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (δ : ℝ)
      (B : FramedTangleB m n) (B' : FramedTangleB (m + 1) n),
      IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) C A ∧ IsStraightEnded C A ∧
      (∀ j b, A j (endParam b, 0) = a j (endParam b, 0)) ∧ 0 < δ ∧ δ ≤ 1 / 8 ∧
      IsBoxModel (fun i => collarClosed 1 (C i)) (fun j => collarArc δ 1 (A j)) B ∧
      IsBoxModel (fun i => collarClosed 1 (C i))
        (fun j => collarArc δ 1
          (Fin.snoc (α := fun _ => ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) A (wallFinger e₀ e₁ xt d)
            j)) B' ∧
      kb (StatedTangle.ofParam hc σ) = boxValue w false B (leftWord a σ) (rightWord a σ) ∧
      kb (StatedTangle.ofParam hc' (Fin.snoc σ τ)) = boxValue w false B'
        (leftWord (Fin.snoc a (returnBand ψ f)) (Fin.snoc σ τ))
        (rightWord (Fin.snoc a (returnBand ψ f)) (Fin.snoc σ τ)) := by
  have hψ0 : ψ 0 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) := (hψ.2.2.2 0).2 rfl
  have he : ((ψ 0).1 : ℝ) = 0 ∨ ((ψ 0).1 : ℝ) = 1 := (mem_boundary_strip_iff _).1 hψ0
  have he01 : ((ψ 0).1 : ℝ) ∈ Icc (0 : ℝ) 1 := (ψ 0).1.2
  have hg : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c (clampArc a) :=
    hc.isTangleGerm_clampArc
  have hv := h.isGermValue_ofParam hc σ
  have hv' := h.isGermValue_ofParam hc' (Fin.snoc σ τ)
  -- the family of the chart
  obtain ⟨Φ, hΦ, hΦ0, hΦ1⟩ :=
    exists_isTangleGermFamily_returnBand hc hψ hf hdisj hgap hr hy₀ hy₁ hh₀ hh₁
  have hclamp : clampArc (Fin.snoc a (returnBand ψ f)) = Fin.snoc (clampArc a) (Φ 0) := by
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · funext p
      rw [hΦ0]
      simp only [clampArc, Fin.snoc_last]
    · funext p
      simp only [clampArc, Fin.snoc_castSucc]
  rw [hclamp] at hv'
  have hv'1 := IsGermValue.of_isTangleGermFamily hΦ hv'
  -- the straight line to the finger
  have hfree : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      core c (clampArc a) k s ∉ wallBox ((ψ 0).1 : ℝ) r (Icc y₀ y₁ ×ˢ Icc h₀ h₁) := by
    rintro (i | j) s hs
    · exact hfc i s
    · rw [core_inr, clampArc_zero]
      exact hfa j s hs
  have hrect' : IsGapRect (clampArc a) ((ψ 0).1 : ℝ) y₀ y₁ h₀ h₁ := by
    intro j b hb
    simp only [clampArc_zero] at hb ⊢
    exact hrect j b hb
  obtain ⟨Ψ, hΨ, hΨ0, hΨ1⟩ := exists_isTangleGermFamily_wallFinger hg he (by linarith) hfree
    hrect' hΦ1 he₀ he₁ hy hh hxt hx hxe hd
  rw [← hΨ0] at hv'1
  have hv'2 := IsGermValue.of_isTangleGermFamily hΨ hv'1
  rw [hΨ1] at hv'2
  have hgW : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c
      (Fin.snoc (clampArc a) (wallFinger e₀ e₁ xt d)) := by
    have := hΨ.isTangleGerm (u := 1) ⟨zero_le_one, le_rfl⟩
    rwa [hΨ1] at this
  -- the collars
  obtain ⟨δC, hδC, hδC1, hfamC⟩ := exists_isTangleGermFamily_collar_snoc hgW he hr (by linarith)
    (isClosed_Icc.prod isClosed_Icc) hfree
    (fun t ht => wallFinger_mem_wallBox he₀ he₁ hxt he01 hx hd ht)
  obtain ⟨δP, hδP, hδP1, hfamP⟩ := exists_collarWidth hg.isTangleGermFamily_const
  have hδ : 0 < min δC δP := lt_min hδC hδP
  have h01 : ∀ v : ℝ, Real.smoothTransition v ∈ Icc (0 : ℝ) 1 := fun v =>
    ⟨Real.smoothTransition.nonneg v, Real.smoothTransition.le_one v⟩
  have hP := hfamP (fun _ => min δC δP) Real.smoothTransition (fun _ => 0) contDiff_const
    Real.smoothTransition.contDiff contDiff_const (fun _ => ⟨hδ, min_le_right _ _⟩) h01
    (fun _ => ⟨le_rfl, zero_le_one⟩)
  have hQ := hfamC (min δC δP) ⟨hδ, min_le_left _ _⟩
  have hvCA := IsGermValue.of_isTangleGermFamily hP (by
    simpa only [Real.smoothTransition.zero, collarClosed_zero, collarArc_zero] using hv)
  have hvCA' := IsGermValue.of_isTangleGermFamily hQ (by
    simpa only [Real.smoothTransition.zero, collarClosed_zero, collarArc_zero] using hv'2)
  simp only [Real.smoothTransition.one] at hvCA hvCA'
  have hgCA := hP.isTangleGerm (u := 1) ⟨zero_le_one, le_rfl⟩
  have hgCA' := hQ.isTangleGerm (u := 1) ⟨zero_le_one, le_rfl⟩
  simp only [Real.smoothTransition.one] at hgCA hgCA'
  -- one collar width for the two germs
  obtain ⟨δ₁, hδ₁⟩ := exists_isCollarWidth hgCA
  obtain ⟨δ₂, hδ₂⟩ := exists_isCollarWidth hgCA'
  have hδ' : 0 < min (min δ₁ δ₂) (1 / 8) := lt_min (lt_min hδ₁.1 hδ₂.1) (by norm_num)
  have hw₁ := hδ₁.mono hδ' ((min_le_left _ _).trans (min_le_left _ _))
  have hw₂ := hδ₂.mono hδ' ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨B, hB⟩ := hw₁.exists_isBoxModel hgCA
  obtain ⟨B', hB'⟩ := hw₂.exists_isBoxModel hgCA'
  refine ⟨fun i => collarClosed 1 (c i), fun j => collarArc (min δC δP) 1 (clampArc a j),
    min (min δ₁ δ₂) (1 / 8), B, B', hgCA,
    isStraightEnded_collar hg ⟨hδ, (min_le_right _ _).trans hδP1⟩, fun j b => ?_, hδ',
    min_le_right _ _, hB, ?_, hvCA.eq_boxValue hgCA hw₁ hB, hvCA'.eq_boxValue hgCA' hw₂ hB'⟩
  · show collarArc (min δC δP) 1 (clampArc a j) (endParam b, 0) = a j (endParam b, 0)
    rw [collarArc_endParam, clampArc_zero]
  · exact hB'

/-- The framed set of a box model of the collar of a germ with a finger: the framed set of the
collar of the germ and the framed set of the collar of the finger. -/
theorem IsBoxModel.framing_eq_snoc {C : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {A : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {φ : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {δ : ℝ}
    {B' : FramedTangleB (m + 1) n}
    (hB' : IsBoxModel (fun i => collarClosed 1 (C i))
      (fun j => collarArc δ 1
        (Fin.snoc (α := fun _ => ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) A φ j)) B') :
    B'.framing = germFraming (fun i => collarClosed 1 (C i)) (fun j => collarArc δ 1 (A j)) ∪
      {q | ∃ t ∈ Icc (0 : ℝ) 1,
        q = (boxMap (collarArc δ 1 φ (t, 0)), boxFrame (collarArc δ 1 φ) t)} := by
  have e : (fun j => collarArc δ 1
      (Fin.snoc (α := fun _ => ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) A φ j)) =
      Fin.snoc (α := fun _ => ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (fun j => collarArc δ 1 (A j))
        (collarArc δ 1 φ) := by
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [Fin.snoc_last]
    · simp only [Fin.snoc_castSucc]
  rw [hB'.framing_eq, e, germFraming_snoc]

/-- **The pictures at the top of the box.**  The box models of the collars, of one width, of a
germ which is straight near the walls and of this germ with a finger at the right wall: above
the level `11/18` the first is the legs over the right ends, the second is the legs and the
turn of the finger, and off the turn they are the same framed set. -/
theorem isPictureAbove_of_isBoxModel {C : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {A : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} (hg : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) C A) (hs : IsStraightEnded C A)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8) {B : FramedTangleB m n} {B' : FramedTangleB (m + 1) n}
    (e₀ e₁ : ℝ × ℝ) {xt d : ℝ} (hxt : xt ∈ Icc (0 : ℝ) 1) (hd : xt + d * 4 = 1) (hd' : 0 < d)
    (hB : IsBoxModel (fun i => collarClosed 1 (C i)) (fun j => collarArc δ 1 (A j)) B)
    (hB' : IsBoxModel (fun i => collarClosed 1 (C i))
      (fun j => collarArc δ 1
        (Fin.snoc (α := fun _ => ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) A (wallFinger e₀ e₁ xt d)
          j)) B') :
    IsPictureAbove (11 / 18) (legs ((rightEnds A).map (endPt A))) B ∧
      IsPictureAbove (11 / 18)
        (legs ((rightEnds A).map (endPt A)) ∪ turn e₀ e₁ ((xt + 1) / 3) (d / 3)) B' ∧
      EqOff B B' (turn e₀ e₁ ((xt + 1) / 3) (d / 3)) := by
  obtain ⟨hla, hlb⟩ := germFraming_collar_above hg hs hδ hδ'
  obtain ⟨hta, htb⟩ := germFraming_collar_wallFinger e₀ e₁ (e := 1) (Or.inr rfl) hxt hd
    (by linarith) hδ hδ'
  have hfr := hB.framing_eq
  have hfr' := hB'.framing_eq_snoc
  have hlegs : ∀ p : ℝ × ℝ × ℝ, 11 / 18 ≤ p.2.2 → p.2.2 ≤ 1 →
      ((∃ ν, (p, ν) ∈ germFraming (fun i => collarClosed 1 (C i))
        (fun j => collarArc δ 1 (A j))) ↔ p ∈ legs ((rightEnds A).map (endPt A))) := by
    intro p hp hp1
    constructor
    · rintro ⟨ν, hq⟩
      obtain ⟨⟨e, he, hpe⟩, -⟩ := hla (p, ν) hq hp
      exact ⟨endPt A e, List.mem_map_of_mem he, hpe⟩
    · rintro ⟨x, hx, hpx⟩
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      obtain ⟨q, hq, hq1⟩ := hlb e he p.2.2 ⟨hp, hp1⟩
      refine ⟨q.2, ?_⟩
      rw [hpx, ← hq1]
      exact hq
  refine ⟨⟨hB.1, hB.2.1, fun p hp hp1 => ?_, fun x hx hxz => ?_⟩,
    ⟨hB'.1, hB'.2.1, fun p hp hp1 => ?_, fun x hx hxz => ?_⟩,
    hB.1.trans hB'.1.symm, hB.2.1.trans hB'.2.1.symm, fun x hx => ?_⟩
  · rw [B.mem_carrier_iff_exists_mem_framing, hfr]
    exact hlegs p hp hp1
  · rw [hfr] at hx
    exact (hla x hx hxz).2
  · rw [B'.mem_carrier_iff_exists_mem_framing, hfr']
    constructor
    · rintro ⟨ν, hq | ⟨t, ht, hq⟩⟩
      · exact Or.inl ((hlegs p hp hp1).1 ⟨ν, hq⟩)
      · rw [(Prod.mk.inj hq).1]
        exact Or.inr (hta t ht).1
    · rintro (hq | hq)
      · obtain ⟨ν, hν⟩ := (hlegs p hp hp1).2 hq
        exact ⟨ν, Or.inl hν⟩
      · obtain ⟨t, ht, hpt⟩ := htb p hq (by linarith) hp1
        exact ⟨_, Or.inr ⟨t, ht, by rw [hpt]⟩⟩
  · rw [hfr'] at hx
    rcases hx with hx | ⟨t, ht, rfl⟩
    · exact (hla x hx hxz).2
    · exact (hta t ht).2
  · rw [hfr, hfr']
    constructor
    · exact fun hq => Or.inl hq
    · rintro (hq | ⟨t, ht, rfl⟩)
      · exact hq
      · exact absurd (hta t ht).1 hx

/-- **The pictures at the bottom of the box.**  The same for a finger at the left wall, below
the level `7/18`. -/
theorem isPictureBelow_of_isBoxModel {C : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {A : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} (hg : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) C A) (hs : IsStraightEnded C A)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8) {B : FramedTangleB m n} {B' : FramedTangleB (m + 1) n}
    (e₀ e₁ : ℝ × ℝ) {xt d : ℝ} (hxt : xt ∈ Icc (0 : ℝ) 1) (hd : xt + d * 4 = 0) (hd' : d < 0)
    (hB : IsBoxModel (fun i => collarClosed 1 (C i)) (fun j => collarArc δ 1 (A j)) B)
    (hB' : IsBoxModel (fun i => collarClosed 1 (C i))
      (fun j => collarArc δ 1
        (Fin.snoc (α := fun _ => ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) A (wallFinger e₀ e₁ xt d)
          j)) B') :
    IsPictureBelow (7 / 18) (legs ((leftEnds A).map (endPt A))) B ∧
      IsPictureBelow (7 / 18)
        (legs ((leftEnds A).map (endPt A)) ∪ turn e₀ e₁ ((xt + 1) / 3) (d / 3)) B' ∧
      EqOff B B' (turn e₀ e₁ ((xt + 1) / 3) (d / 3)) := by
  obtain ⟨hla, hlb⟩ := germFraming_collar_below hg hs hδ hδ'
  obtain ⟨hta, htb⟩ := germFraming_collar_wallFinger e₀ e₁ (e := 0) (Or.inl rfl) hxt hd
    (by linarith) hδ hδ'
  have hfr := hB.framing_eq
  have hfr' := hB'.framing_eq_snoc
  have hlegs : ∀ p : ℝ × ℝ × ℝ, 0 ≤ p.2.2 → p.2.2 ≤ 7 / 18 →
      ((∃ ν, (p, ν) ∈ germFraming (fun i => collarClosed 1 (C i))
        (fun j => collarArc δ 1 (A j))) ↔ p ∈ legs ((leftEnds A).map (endPt A))) := by
    intro p hp hp1
    constructor
    · rintro ⟨ν, hq⟩
      obtain ⟨⟨e, he, hpe⟩, -⟩ := hla (p, ν) hq hp1
      exact ⟨endPt A e, List.mem_map_of_mem he, hpe⟩
    · rintro ⟨x, hx, hpx⟩
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      obtain ⟨q, hq, hq1⟩ := hlb e he p.2.2 ⟨hp, hp1⟩
      refine ⟨q.2, ?_⟩
      rw [hpx, ← hq1]
      exact hq
  refine ⟨⟨hB.1, hB.2.1, fun p hp hp1 => ?_, fun x hx hxz => ?_⟩,
    ⟨hB'.1, hB'.2.1, fun p hp hp1 => ?_, fun x hx hxz => ?_⟩,
    hB.1.trans hB'.1.symm, hB.2.1.trans hB'.2.1.symm, fun x hx => ?_⟩
  · rw [B.mem_carrier_iff_exists_mem_framing, hfr]
    exact hlegs p hp hp1
  · rw [hfr] at hx
    exact (hla x hx hxz).2
  · rw [B'.mem_carrier_iff_exists_mem_framing, hfr']
    constructor
    · rintro ⟨ν, hq | ⟨t, ht, hq⟩⟩
      · exact Or.inl ((hlegs p hp hp1).1 ⟨ν, hq⟩)
      · rw [(Prod.mk.inj hq).1]
        exact Or.inr (hta t ht).1
    · rintro (hq | hq)
      · obtain ⟨ν, hν⟩ := (hlegs p hp hp1).2 hq
        exact ⟨ν, Or.inl hν⟩
      · obtain ⟨t, ht, hpt⟩ := htb p hq hp (by linarith)
        exact ⟨_, Or.inr ⟨t, ht, by rw [hpt]⟩⟩
  · rw [hfr'] at hx
    rcases hx with hx | ⟨t, ht, rfl⟩
    · exact (hla x hx hxz).2
    · exact (hta t ht).2
  · rw [hfr, hfr']
    constructor
    · exact fun hq => Or.inl hq
    · rintro (hq | ⟨t, ht, rfl⟩)
      · exact hq
      · exact absurd (hta t ht).1 hx

/-- **The normal form of a trivial arc.**  A tangle `T` and its union `T'` with a trivial arc
have values of a bracket which are the values of framed tangles `B`, `B'` of the unit box of
the following kind.  If the arc is at the right wall: above a level `ζ` the tangle `B` is legs
in order, `B'` is the same legs and a cup, with its two legs up to the top, between the places
of the states `p` and `q`; off the cup they are the same framed set.  If the arc is at the left
wall: the same below a level `ζ` with a cap whose lower end `e₀` has the larger second
coordinate. -/
theorem IsBracket.exists_wallPicture_of_isTrivialArcUnion {w : Rˣ}
    {kb : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ) → R}
    (h : IsBracket w false kb)
    {μ ν : ℤˣ} {T T' : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)}
    (hT : StatedTangle.IsTrivialArcUnion orientation μ ν T T') :
    (∃ (s p q : List ℤˣ) (n m n' m' : ℕ) (B : FramedTangleB n m) (B' : FramedTangleB n' m')
      (E₀ E₁ : List (ℝ × ℝ)) (e₀ e₁ : ℝ × ℝ) (ζ z₀ d : ℝ),
      kb T = boxValue w false B s (p ++ q) ∧ kb T' = boxValue w false B' s (p ++ ν :: μ :: q) ∧
      E₀.length = p.length ∧ E₁.length = q.length ∧ IsOrdered (E₀ ++ e₀ :: e₁ :: E₁) ∧
      1 / 9 ≤ ζ ∧ ζ < z₀ ∧ 0 < d ∧ z₀ + d ≤ 8 / 9 ∧
      IsPictureAbove ζ (legs (E₀ ++ E₁)) B ∧
      IsPictureAbove ζ (legs (E₀ ++ E₁) ∪ turn e₀ e₁ z₀ d) B' ∧
      EqOff B B' (turn e₀ e₁ z₀ d)) ∨
    ∃ (t p q : List ℤˣ) (n m n' m' : ℕ) (B : FramedTangleB n m) (B' : FramedTangleB n' m')
      (E₀ E₁ : List (ℝ × ℝ)) (e₀ e₁ : ℝ × ℝ) (ζ z₀ d : ℝ),
      kb T = boxValue w false B (p ++ q) t ∧ kb T' = boxValue w false B' (p ++ ν :: μ :: q) t ∧
      E₀.length = p.length ∧ E₁.length = q.length ∧
      IsOrdered (E₀ ++ (e₁.1, e₀.2) :: (e₀.1, e₁.2) :: E₁) ∧ e₁.1 < e₀.1 ∧
      ζ ≤ 8 / 9 ∧ z₀ < ζ ∧ d < 0 ∧ 1 / 9 ≤ z₀ + d ∧
      IsPictureBelow ζ (legs (E₀ ++ E₁)) B ∧
      IsPictureBelow ζ (legs (E₀ ++ E₁) ∪ turn e₀ e₁ z₀ d) B' ∧
      EqOff B B' (turn e₀ e₁ z₀ d) := by
  obtain ⟨T₁, T₁', ψ, f, n, m, c, a, σ, hc, hTT, hTT', rfl, hψ, hf, hdisj, hB, he, hord, hgap⟩ :=
    exists_wallOrdered_of_isTrivialArcUnion hT
  rw [StatedTangle.ofParam_val] at hdisj hB he
  obtain ⟨hc', rfl⟩ := exists_isTangleParam_snoc_returnBand hc σ hψ hf hdisj hB he
  obtain ⟨r, y₀, y₁, h₀, h₁, hr, hr', hy₀, hy₁, hh₀, hh₁, hrect, hfc, hfa⟩ :=
    exists_wallBox hc hf hdisj hgap
  have hψ0 : ψ 0 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) := (hψ.2.2.2 0).2 rfl
  have hfm : StrictMono f := strictMono_of_deriv_pos hf.2
  have hkT : kb T = kb (StatedTangle.ofParam hc σ) := h.1 _ _ hTT
  have hkT' : kb T' = kb (StatedTangle.ofParam hc' (Fin.snoc σ fun b => cond b ν μ)) :=
    h.1 _ _ hTT'
  have hyy : y₀ < y₁ := hy₀.trans hy₁
  have hhh : h₀ < h₁ := hh₀.trans hh₁
  have hheight : (returnBand ψ f (1, 0)).2 < (returnBand ψ f (0, 0)).2 := by
    rw [returnBand_one_zero, returnBand_zero_zero]
    exact hfm zero_lt_one
  have hgap' : ∀ (j : Fin m) (b : Bool),
      ((a j (endParam b, 0)).1.1 : ℝ) = ((ψ 0).1 : ℝ) →
      (a j (endParam b, 0)).2 < (returnBand ψ f (1, 0)).2 ∨
        (returnBand ψ f (0, 0)).2 < (a j (endParam b, 0)).2 := by
    intro j b hb
    rw [returnBand_one_zero, returnBand_zero_zero]
    rcases hgap j b hb with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Or.inl (h1.trans (hfm (by norm_num)))
    · exact Or.inr ((hfm (by norm_num)).trans h1)
  rcases (mem_boundary_strip_iff _).1 hψ0 with he0 | he1
  · -- the left wall: the bottom of the box
    right
    have hφ0 : ((returnBand ψ f (0, 0)).1.1 : ℝ) = 0 := by
      rw [returnBand_zero_zero]
      exact (fst_halfPlanePt_eq hψ (-1)).trans he0
    have hφ1 : ((returnBand ψ f (1, 0)).1.1 : ℝ) = 0 := by
      rw [returnBand_one_zero]
      exact (fst_halfPlanePt_eq hψ 1).trans he0
    rw [he0] at hord
    obtain ⟨p, q, E₀, E₁, hw, hw', hrw, hE, hp, hq, hordE, hE₀, hE₁⟩ :=
      exists_leftWord_snoc hc hc' hord hφ0 hφ1 hheight
        (fun j b hb => hgap' j b (hb.trans he0.symm)) σ (fun b => cond b ν μ)
    obtain ⟨C, A, δ, B, B', hg, hs, hend, hδ, hδ', hB, hB', hv, hv'⟩ :=
      h.exists_isBoxModel_finger hc σ hψ hf hdisj hgap hc' (fun b => cond b ν μ) hr hr' hy₀ hy₁
        hh₀ hh₁ hrect hfc hfa (e₀ := ((y₀ + 2 * y₁) / 3, (2 * h₀ + h₁) / 3))
        (e₁ := ((2 * y₀ + y₁) / 3, (h₀ + 2 * h₁) / 3)) (xt := r / 2) (d := -(r / 8))
        ⟨⟨by show y₀ ≤ (y₀ + 2 * y₁) / 3; linarith, by show (y₀ + 2 * y₁) / 3 ≤ y₁; linarith⟩,
          by show h₀ ≤ (2 * h₀ + h₁) / 3; linarith, by show (2 * h₀ + h₁) / 3 ≤ h₁; linarith⟩
        ⟨⟨by show y₀ ≤ (2 * y₀ + y₁) / 3; linarith, by show (2 * y₀ + y₁) / 3 ≤ y₁; linarith⟩,
          by show h₀ ≤ (h₀ + 2 * h₁) / 3; linarith, by show (h₀ + 2 * h₁) / 3 ≤ h₁; linarith⟩
        (by
          rw [he0]
          show 0 < (2 * 0 - 1) * ((2 * y₀ + y₁) / 3 - (y₀ + 2 * y₁) / 3)
          linarith)
        (by show (2 * h₀ + h₁) / 3 < (h₀ + 2 * h₁) / 3; linarith)
        ⟨by linarith, by linarith⟩
        (by rw [he0, abs_le]; constructor <;> linarith) (by rw [he0]; linarith)
        (by rw [he0]; ring)
    obtain ⟨hP, hP', hEq⟩ := isPictureBelow_of_isBoxModel hg hs hδ hδ'
      ((y₀ + 2 * y₁) / 3, (2 * h₀ + h₁) / 3) ((2 * y₀ + y₁) / 3, (h₀ + 2 * h₁) / 3)
      (xt := r / 2) (d := -(r / 8)) ⟨by linarith, by linarith⟩ (by ring) (by linarith) hB hB'
    have hlist : (leftEnds A).map (endPt A) = E₀ ++ E₁ := by
      rw [leftEnds_congr hend, ← hE]
      refine List.map_congr_left fun e _ => ?_
      unfold endPt
      rw [hend e.1 e.2]
    rw [hlist] at hP hP'
    have hmem : ∀ x ∈ E₀ ++ E₁, ∃ (j : Fin m) (b : Bool),
        ((a j (endParam b, 0)).1.1 : ℝ) = 0 ∧
        x = ((a j (endParam b, 0)).1.2, (a j (endParam b, 0)).2) := by
      intro x hx
      rw [← hE] at hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      exact ⟨e.1, e.2, mem_leftEnds.1 he, rfl⟩
    have hE₀' : ∀ x ∈ E₀, x.1 < y₀ ∧ x.2 < h₀ := by
      intro x hx
      obtain ⟨j, b, hb, rfl⟩ := hmem x (List.mem_append_left _ hx)
      rcases hrect j b (hb.trans he0.symm) with h1 | h1
      · exact h1
      · exfalso
        have h2 := hE₀ _ hx
        rw [returnBand_one_zero] at h2
        have h3 : f 0 < f (1 / 2) := hfm (by norm_num)
        linarith [h1.2]
    have hE₁' : ∀ x ∈ E₁, y₁ < x.1 ∧ h₁ < x.2 := by
      intro x hx
      obtain ⟨j, b, hb, rfl⟩ := hmem x (List.mem_append_right _ hx)
      rcases hrect j b (hb.trans he0.symm) with h1 | h1
      · exfalso
        have h2 := hE₁ _ hx
        rw [returnBand_zero_zero] at h2
        have h3 : f (1 / 2) < f 1 := hfm (by norm_num)
        linarith [h1.2]
      · exact h1
    refine ⟨rightWord a σ, p, q, m, n, m + 1, n, B, B', E₀, E₁,
      ((y₀ + 2 * y₁) / 3, (2 * h₀ + h₁) / 3), ((2 * y₀ + y₁) / 3, (h₀ + 2 * h₁) / 3), 7 / 18,
      (r / 2 + 1) / 3, -(r / 8) / 3, ?_, ?_, hp, hq, ?_, ?_, by norm_num, by linarith,
      by linarith, by linarith, hP, hP', hEq⟩
    · rw [hkT, hv, hw]
    · rw [hkT', hv', hrw, hw']
      rfl
    · refine isOrdered_insert hordE (fun x hx => ?_) ?_ (fun x hx => ?_)
      · obtain ⟨h1, h2⟩ := hE₀' x hx
        exact ⟨by show x.1 < (2 * y₀ + y₁) / 3; linarith,
          by show x.2 < (2 * h₀ + h₁) / 3; linarith⟩
      · exact ⟨by show (2 * y₀ + y₁) / 3 < (y₀ + 2 * y₁) / 3; linarith,
          by show (2 * h₀ + h₁) / 3 < (h₀ + 2 * h₁) / 3; linarith⟩
      · obtain ⟨h1, h2⟩ := hE₁' x hx
        exact ⟨by show (y₀ + 2 * y₁) / 3 < x.1; linarith,
          by show (h₀ + 2 * h₁) / 3 < x.2; linarith⟩
    · show (2 * y₀ + y₁) / 3 < (y₀ + 2 * y₁) / 3
      linarith
  · -- the right wall: the top of the box
    left
    have hφ0 : ((returnBand ψ f (0, 0)).1.1 : ℝ) = 1 := by
      rw [returnBand_zero_zero]
      exact (fst_halfPlanePt_eq hψ (-1)).trans he1
    have hφ1 : ((returnBand ψ f (1, 0)).1.1 : ℝ) = 1 := by
      rw [returnBand_one_zero]
      exact (fst_halfPlanePt_eq hψ 1).trans he1
    rw [he1] at hord
    obtain ⟨p, q, E₀, E₁, hw, hw', hlw, hE, hp, hq, hordE, hE₀, hE₁⟩ :=
      exists_rightWord_snoc hc hc' hord hφ0 hφ1 hheight
        (fun j b hb => hgap' j b (hb.trans he1.symm)) σ (fun b => cond b ν μ)
    obtain ⟨C, A, δ, B, B', hg, hs, hend, hδ, hδ', hB, hB', hv, hv'⟩ :=
      h.exists_isBoxModel_finger hc σ hψ hf hdisj hgap hc' (fun b => cond b ν μ) hr hr' hy₀ hy₁
        hh₀ hh₁ hrect hfc hfa (e₀ := ((2 * y₀ + y₁) / 3, (2 * h₀ + h₁) / 3))
        (e₁ := ((y₀ + 2 * y₁) / 3, (h₀ + 2 * h₁) / 3)) (xt := 1 - r / 2) (d := r / 8)
        ⟨⟨by show y₀ ≤ (2 * y₀ + y₁) / 3; linarith, by show (2 * y₀ + y₁) / 3 ≤ y₁; linarith⟩,
          by show h₀ ≤ (2 * h₀ + h₁) / 3; linarith, by show (2 * h₀ + h₁) / 3 ≤ h₁; linarith⟩
        ⟨⟨by show y₀ ≤ (y₀ + 2 * y₁) / 3; linarith, by show (y₀ + 2 * y₁) / 3 ≤ y₁; linarith⟩,
          by show h₀ ≤ (h₀ + 2 * h₁) / 3; linarith, by show (h₀ + 2 * h₁) / 3 ≤ h₁; linarith⟩
        (by
          rw [he1]
          show 0 < (2 * 1 - 1) * ((y₀ + 2 * y₁) / 3 - (2 * y₀ + y₁) / 3)
          linarith)
        (by show (2 * h₀ + h₁) / 3 < (h₀ + 2 * h₁) / 3; linarith)
        ⟨by linarith, by linarith⟩
        (by rw [he1, abs_le]; constructor <;> linarith) (by rw [he1]; linarith)
        (by rw [he1]; ring)
    obtain ⟨hP, hP', hEq⟩ := isPictureAbove_of_isBoxModel hg hs hδ hδ'
      ((2 * y₀ + y₁) / 3, (2 * h₀ + h₁) / 3) ((y₀ + 2 * y₁) / 3, (h₀ + 2 * h₁) / 3)
      (xt := 1 - r / 2) (d := r / 8) ⟨by linarith, by linarith⟩ (by ring) (by positivity) hB hB'
    have hlist : (rightEnds A).map (endPt A) = E₀ ++ E₁ := by
      rw [rightEnds_congr hend, ← hE]
      refine List.map_congr_left fun e _ => ?_
      unfold endPt
      rw [hend e.1 e.2]
    rw [hlist] at hP hP'
    have hmem : ∀ x ∈ E₀ ++ E₁, ∃ (j : Fin m) (b : Bool),
        ((a j (endParam b, 0)).1.1 : ℝ) = 1 ∧
        x = ((a j (endParam b, 0)).1.2, (a j (endParam b, 0)).2) := by
      intro x hx
      rw [← hE] at hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      exact ⟨e.1, e.2, mem_rightEnds.1 he, rfl⟩
    have hE₀' : ∀ x ∈ E₀, x.1 < y₀ ∧ x.2 < h₀ := by
      intro x hx
      obtain ⟨j, b, hb, rfl⟩ := hmem x (List.mem_append_left _ hx)
      rcases hrect j b (hb.trans he1.symm) with h1 | h1
      · exact h1
      · exfalso
        have h2 := hE₀ _ hx
        rw [returnBand_one_zero] at h2
        have h3 : f 0 < f (1 / 2) := hfm (by norm_num)
        linarith [h1.2]
    have hE₁' : ∀ x ∈ E₁, y₁ < x.1 ∧ h₁ < x.2 := by
      intro x hx
      obtain ⟨j, b, hb, rfl⟩ := hmem x (List.mem_append_right _ hx)
      rcases hrect j b (hb.trans he1.symm) with h1 | h1
      · exfalso
        have h2 := hE₁ _ hx
        rw [returnBand_zero_zero] at h2
        have h3 : f (1 / 2) < f 1 := hfm (by norm_num)
        linarith [h1.2]
      · exact h1
    refine ⟨leftWord a σ, p, q, m, n, m + 1, n, B, B', E₀, E₁,
      ((2 * y₀ + y₁) / 3, (2 * h₀ + h₁) / 3), ((y₀ + 2 * y₁) / 3, (h₀ + 2 * h₁) / 3), 11 / 18,
      (1 - r / 2 + 1) / 3, r / 8 / 3, ?_, ?_, hp, hq, ?_, by norm_num, by linarith,
      by positivity, by linarith, hP, hP', hEq⟩
    · rw [hkT, hv, hw]
    · rw [hkT', hv', hlw, hw']
      rfl
    · refine isOrdered_insert hordE (fun x hx => ?_) ?_ (fun x hx => ?_)
      · obtain ⟨h1, h2⟩ := hE₀' x hx
        exact ⟨by show x.1 < (2 * y₀ + y₁) / 3; linarith,
          by show x.2 < (2 * h₀ + h₁) / 3; linarith⟩
      · exact ⟨by show (2 * y₀ + y₁) / 3 < (y₀ + 2 * y₁) / 3; linarith,
          by show (2 * h₀ + h₁) / 3 < (h₀ + 2 * h₁) / 3; linarith⟩
      · obtain ⟨h1, h2⟩ := hE₁' x hx
        exact ⟨by show (y₀ + 2 * y₁) / 3 < x.1; linarith,
          by show (h₀ + 2 * h₁) / 3 < x.2; linarith⟩

end Skein.Bigon
