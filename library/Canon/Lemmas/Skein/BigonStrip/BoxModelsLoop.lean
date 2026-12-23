/-
Box models of a tangle of the strip and of its union with a standing loop.
-/
import Canon.Lemmas.Skein.BigonRules.StandingLoop
import Canon.Lemmas.Skein.BigonRules.PictureIn
import Canon.Lemmas.Skein.BigonRules.CollarAgree
import Canon.Lemmas.Skein.BigonRules.BoxChart
import Canon.Lemmas.Skein.BigonRules.Value

/-!
# Box models of a tangle and of its union with a standing loop

A parametrised tangle of the thickened strip which misses the ball of an oriented chart `φ`,
and the same tangle together with the standing cylinder `φ ∘ tiltedBand (π / 2)` over the circle
of radius `3/2` in that ball, have box models of the collars of their germs at one width.  These
have the values of a bracket for one pair of words; the first does not meet the image of the
cube under the chart `boxChart φ` of the box, the second is there exactly the circle with the
vectors `(1/2) • d(boxChart φ) e₃`; off the image of the cube they are the same framed set; and
every framed point in the middle zone comes from a point of a core of the tangle or of the
core of the cylinder.

## Main statement

* `Skein.Bigon.exists_boxModels_loop`

## Auxiliary statements

* `Skein.Bigon.SameEndGerms.refl`: the arcs of a system have the same end germs as themselves.
* `Skein.Bigon.IsTransversal.zero_mem`: the middle point of a transversal is a point of the
  bands.
* `Skein.Bigon.isTransversal_append_iff`: the transversals of a system with more closed bands.
-/

open scoped Manifold ContDiff
open Set Skein.KRel

noncomputable section

namespace Skein

namespace Bigon

variable {n m : ℕ} {R : Type*} [CommRing R]

/-- The arcs of a system have the same end germs as themselves. -/
theorem SameEndGerms.refl (a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (ε : ℝ) :
    SameEndGerms a a ε :=
  fun j e => ⟨j, e, fun _ _ _ => rfl⟩

/-- The point of a core of a system of bands is a point of the bands. -/
theorem core_mem_bandSystemSet (c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
    (a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (k : Fin n ⊕ Fin m) {s : ℝ}
    (hs : s ∈ coreDom (n := n) (m := m) k) : Sum.elim c a k (s, 0) ∈ bandSystemSet c a := by
  rcases k with i | j
  · exact Or.inl ⟨i, s, 0, by norm_num, rfl⟩
  · exact Or.inr (mem_iUnion.2 ⟨j, (s, 0), ⟨hs, by norm_num, by norm_num⟩, rfl⟩)

/-- The middle point of a transversal of a system of bands is a point of the bands. -/
theorem IsTransversal.zero_mem {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {f : ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (h : IsTransversal c a f) : f 0 ∈ bandSystemSet c a := by
  obtain ⟨k, s, hs, hk⟩ := h
  rw [← hk 0 ⟨by norm_num, by norm_num⟩]
  exact core_mem_bandSystemSet c a k hs

/-- The transversals of a system of bands with more closed bands put beside it are the
transversals of the system and the segments across the new bands. -/
theorem isTransversal_append_iff {k : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {ℓ : Fin k → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {f : ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} :
    IsTransversal (Fin.append c ℓ) a f ↔ IsTransversal c a f ∨
      ∃ (i : Fin k) (s : ℝ), ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2), ℓ i (s, t) = f t := by
  constructor
  · rintro ⟨x, s, hs, hx⟩
    rcases x with i | j
    · induction i using Fin.addCases with
      | left i =>
        refine Or.inl ⟨Sum.inl i, s, mem_univ _, fun t ht => ?_⟩
        rw [← hx t ht, Sum.elim_inl, Sum.elim_inl, Fin.append_left]
      | right i =>
        refine Or.inr ⟨i, s, fun t ht => ?_⟩
        rw [← hx t ht, Sum.elim_inl, Fin.append_right]
    · exact Or.inl ⟨Sum.inr j, s, hs, hx⟩
  · rintro (⟨x, s, hs, hx⟩ | ⟨i, s, hx⟩)
    · rcases x with i | j
      · refine ⟨Sum.inl (Fin.castAdd k i), s, mem_univ _, fun t ht => ?_⟩
        rw [← hx t ht, Sum.elim_inl, Sum.elim_inl, Fin.append_left]
      · exact ⟨Sum.inr j, s, hs, hx⟩
    · refine ⟨Sum.inl (Fin.natAdd n i), s, mem_univ _, fun t ht => ?_⟩
      rw [← hx t ht, Sum.elim_inl, Fin.append_right]

/-- The standing segment of half length `1/2` over a point, in the form of
`Skein.Bigon.mem_framing_iff_of_isBoxModel`. -/
theorem pt3_add_smul_standing (x : ℝ × ℝ × ℝ) (t : ℝ) :
    pt3 (x + (1 / 2 * 1 * t) • ((0, 0, 1) : ℝ × ℝ × ℝ)) = !₂[x.1, x.2.1, x.2.2 + t / 2] := by
  simp only [pt3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    mul_zero, add_zero, mul_one]
  congr 2
  ring_nf

/-- The points of the core of the standing cylinder lie in the cube of half side `2`. -/
private theorem abs_tiltedBand_le (s : ℝ) (i : Fin 3) :
    |tiltedBand (Real.pi / 2) (s, 0) i| ≤ 2 := by
  have hc := Real.abs_cos_le_one (2 * Real.pi * s)
  have hs := Real.abs_sin_le_one (2 * Real.pi * s)
  have h32 : |(3 / 2 : ℝ)| = 3 / 2 := abs_of_pos (by norm_num)
  fin_cases i
  · show |(3 / 2 + (0 : ℝ) / 2 * Real.cos (Real.pi / 2)) * Real.cos (2 * Real.pi * s)| ≤ 2
    rw [zero_div, zero_mul, add_zero, abs_mul, h32]
    linarith
  · show |(3 / 2 + (0 : ℝ) / 2 * Real.cos (Real.pi / 2)) * Real.sin (2 * Real.pi * s)| ≤ 2
    rw [zero_div, zero_mul, add_zero, abs_mul, h32]
    linarith
  · show |(0 : ℝ) / 2 * Real.sin (Real.pi / 2)| ≤ 2
    rw [zero_div, zero_mul, abs_zero]
    norm_num

/-- **Box models of a tangle and of its union with a standing loop.**  Let a parametrisation
`(c, a)` of a tangle of the thickened strip miss the ball of an oriented chart `φ`, and let
`(c, a)` together with the standing cylinder `φ ∘ tiltedBand (π / 2)` be a parametrisation too.
Then the two tangles have box models `B`, `B'` of the collars of their germs, in the box of
width and height `1`, such that for one pair of words the values of a bracket on the two stated
tangles are the values of `B` and `B'`; `B` does not meet the image of the cube under the chart
`boxChart φ`; inside that image the framed set of `B'` is exactly the circle of radius `3/2`
with the vectors `(1/2) • d(boxChart φ) (0, 0, 1)`; outside it `B` and `B'` are the same framed
set; and a framed point of `B` (of `B'`) whose third coordinate lies in the middle zone
`[1/3 + ξ/3, 2/3 - ξ/3]`, where the ball keeps the distance `ξ` from the walls, is the image of
the squeeze of a point of a core of the tangle (of a core of the tangle, or of a point of the
cube of half side `2` of the ball: the core of the cylinder). -/
theorem exists_boxModels_loop {w : Rˣ} {b : Bool}
    {kb : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ) → R}
    (hkb : IsBracket w b kb) {φ : EuclideanSpace ℝ (Fin 3) → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hφ : IsOrientedBall (thickenedOrientation orientation) φ)
    {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {σ : Fin m → Bool → ℤˣ}
    (hc : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    (hc' : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
      (Fin.append c fun _ : Fin 1 => φ ∘ tiltedBand (Real.pi / 2)) a)
    (hdisj : Disjoint (φ '' standardBall) (bandSystemSet c a)) :
    ∃ (s t : List ℤˣ) (ξ : ℝ) (B : FramedTangleB m n) (B' : FramedTangleB m (n + 1)), 0 < ξ ∧
      (∀ p ∈ φ '' standardBall, ξ ≤ (p.1.1 : ℝ) ∧ (p.1.1 : ℝ) ≤ 1 - ξ) ∧
      B.width = 1 ∧ B.height = 1 ∧ B'.width = 1 ∧ B'.height = 1 ∧
      kb (StatedTangle.ofParam hc σ) = boxValue w b B s t ∧
      kb (StatedTangle.ofParam hc' σ) = boxValue w b B' s t ∧
      (∀ q ∈ B.framing, q.1 ∉ boxChart φ '' FramedTangleB.pictureCube) ∧
      (∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), q.1 ∈ boxChart φ '' FramedTangleB.pictureCube →
        (q ∈ B'.framing ↔ ∃ x ∈ FramedTangleB.loopCore ∩ FramedTangleB.pictureCube,
          q = (boxChart φ x, (1 / 2 : ℝ) • fderiv ℝ (boxChart φ) x (0, 0, 1)))) ∧
      (∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), q.1 ∉ boxChart φ '' FramedTangleB.pictureCube →
        (q ∈ B.framing ↔ q ∈ B'.framing)) ∧
      (∀ q ∈ B.framing, 1 / 3 + ξ / 3 ≤ q.1.2.2 → q.1.2.2 ≤ 2 / 3 - ξ / 3 →
        ∃ x, ∃ s ∈ coreDom (n := n) (m := m) x, q.1 = boxMap (collarPt (core c a x s))) ∧
      ∀ q ∈ B'.framing, 1 / 3 + ξ / 3 ≤ q.1.2.2 → q.1.2.2 ≤ 2 / 3 - ξ / 3 →
        (∃ x, ∃ s ∈ coreDom (n := n) (m := m) x, q.1 = boxMap (collarPt (core c a x s))) ∨
          ∃ x : EuclideanSpace ℝ (Fin 3), (∀ i, |x i| ≤ 2) ∧ q.1 = boxMap (collarPt (φ x)) := by
  obtain ⟨ξ, hξ, -, hball⟩ := exists_ball_margin hφ
  have hg := hc.isTangleGerm_clampArc
  have hg' := hc'.isTangleGerm_clampArc
  obtain ⟨d, hd⟩ := exists_isCollarWidth hg
  obtain ⟨d', hd'⟩ := exists_isCollarWidth hg'
  obtain ⟨η, hη, hend⟩ := exists_end_margin hg hξ
  -- one width for the two collars
  obtain ⟨δ, hδ, hδd, hδd', hδη, hδ1⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ d ∧ δ ≤ d' ∧ δ ≤ η ∧ δ ≤ 1 :=
    ⟨min (min d d') (min η 1), lt_min (lt_min hd.1 hd'.1) (lt_min hη one_pos),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hw := hd.mono hδ hδd
  have hw' := hd'.mono hδ hδd'
  obtain ⟨B, hB⟩ := hw.exists_isBoxModel hg
  obtain ⟨B', hB'⟩ := hw'.exists_isBoxModel hg'
  obtain ⟨hcoreL, hstandL⟩ := standing_loop (φ := φ) hdisj
  have hendm : ∀ (j : Fin m) (e' : Bool), ∀ τ ∈ Icc (0 : ℝ) δ,
      |((clampArc a j (endAt e' τ, 0)).1.1 : ℝ) - ((clampArc a j (endAt e' 0, 0)).1.1 : ℝ)| < ξ :=
    fun j e' τ hτ => hend j e' τ ⟨hτ.1, hτ.2.trans hδη⟩
  -- the box model of the tangle does not meet the image of the cube
  have picE := mem_framing_iff_of_isBoxModel hφ hg (P := ∅)
    (ν := fun _ => ((0, 0, 1) : ℝ × ℝ × ℝ)) (e := 1) (l := 1 / 2) ⟨hδ, hδ1⟩ hball hendm
    (fun x hx => absurd hx.1 (notMem_empty x))
    (fun f hf hf0 => absurd (isTransversal_clampArc_iff.1 hf).zero_mem
      (disjoint_left.1 hdisj hf0)) hB
  -- the box model of the union is the circle there
  have pic := mem_framing_iff_of_isBoxModel hφ hg' (P := FramedTangleB.loopCore)
    (ν := fun _ => ((0, 0, 1) : ℝ × ℝ × ℝ)) (e := 1) (l := 1 / 2) ⟨hδ, hδ1⟩ hball hendm
    (fun x hx => isTransversal_clampArc_iff.2
      ((hcoreL x hx).congr fun t _ => by rw [pt3_add_smul_standing]))
    (fun f hf hf0 => by
      obtain ⟨x, hx, hfx⟩ := hstandL f (isTransversal_clampArc_iff.1 hf) hf0
      exact ⟨x, hx, fun t ht => by rw [hfx t ht, pt3_add_smul_standing]⟩) hB'
  refine ⟨leftWord a σ, rightWord a σ, ξ, B, B', hξ, hball, hB.1, hB.2.1, hB'.1, hB'.2.1,
    hkb.eq_boxValue hc σ hw hB, hkb.eq_boxValue hc' σ hw' hB', fun q hq hq' => ?_,
    fun q hq => ?_, fun q hq => ?_, fun q hq hz hz' => ?_, fun q hq hz hz' => ?_⟩
  · obtain ⟨x, hx, -⟩ := (picE q hq').1 hq
    exact hx.1
  · rw [pic q hq, mul_one]
  · rw [hB.framing_eq, hB'.framing_eq]
    refine germFraming_collar_iff hg hg' (K := φ '' standardBall) (ε := 1) ⟨hδ, hδ1⟩ hδ1
      (SameEndGerms.refl _ _) (SameEndGerms.refl _ _) (fun f hf _ _ => ?_)
      (fun f hf hf0 _ => ?_) q (by rwa [← image_boxChart_pictureCube])
    · exact isTransversal_clampArc_iff.2
        (isTransversal_append_iff.2 (Or.inl (isTransversal_clampArc_iff.1 hf)))
    · rcases isTransversal_append_iff.1 (isTransversal_clampArc_iff.1 hf) with hf' | ⟨i, s, hs⟩
      · exact isTransversal_clampArc_iff.2 hf'
      · refine absurd ?_ hf0
        rw [← hs 0 ⟨by norm_num, by norm_num⟩]
        exact mem_image_of_mem _ (tiltedBand_mem_standardBall _ (by norm_num))
  · obtain ⟨k, s, hs, hk⟩ := exists_core_of_mem_framing hg ⟨hδ, hδ1⟩ hendm hB hq hz hz'
    refine ⟨k, s, hs, ?_⟩
    rw [hk]
    rcases k with i | j
    · rfl
    · exact congrArg (fun p => boxMap (collarPt p)) (clampArc_zero a j s)
  · obtain ⟨k, s, hs, hk⟩ := exists_core_of_mem_framing hg' ⟨hδ, hδ1⟩ hendm hB' hq hz hz'
    rcases k with i | j
    · induction i using Fin.addCases with
      | left i =>
        refine Or.inl ⟨Sum.inl i, s, mem_univ _, ?_⟩
        rw [hk]
        show boxMap (collarPt (Fin.append c (fun _ : Fin 1 => φ ∘ tiltedBand (Real.pi / 2))
          (Fin.castAdd 1 i) (s, 0))) = _
        rw [Fin.append_left]
        rfl
      | right i =>
        refine Or.inr ⟨tiltedBand (Real.pi / 2) (s, 0), abs_tiltedBand_le s, ?_⟩
        rw [hk]
        show boxMap (collarPt (Fin.append c (fun _ : Fin 1 => φ ∘ tiltedBand (Real.pi / 2))
          (Fin.natAdd n i) (s, 0))) = _
        rw [Fin.append_right]
        rfl
    · refine Or.inl ⟨Sum.inr j, s, hs, ?_⟩
      rw [hk]
      exact congrArg (fun p => boxMap (collarPt p)) (clampArc_zero a j s)

end Bigon

end Skein
