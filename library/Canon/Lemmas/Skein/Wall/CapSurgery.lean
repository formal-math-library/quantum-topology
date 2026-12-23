/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RibbonSurgery.PieceSystem
import Canon.Lemmas.Skein.RibbonSurgery.SurgeryTangle
import Canon.Lemmas.Skein.TangleStates
import Canon.Lemmas.Skein.Wall.CapParam
import Canon.Lemmas.Skein.Wall.CapPieceSystem
import Canon.Lemmas.Skein.Wall.CapPieceUnion

/-!
# The surgery at the cap

In the picture of an exchange of states the third tangle is the first one with the two standard
strands replaced by the standard cap.  From a parametrisation `(c, a)` with standard strands of
the first tangle (`Skein.KRel.IsStrandParam`), the pieces of the surgery at the cap
(`Skein.KRel.capPieceMap`) are the bands of `(c, a)`, with the two strands cut off where they
pass `x₀ = 19/8`, and the cap.  This file glues them to a parametrisation of the third tangle
which runs along `(c, a)` away from the part `x₀ ≤ 5/2` of the half-ball of the picture
(`Skein.KRel.HasCapParam`).

## Main results

* `Skein.KRel.IsStrandParam.capPieceMap_none_mem`: the cap lies in the part `x₀ ≤ 5/2` of the
  half-ball.
* `Skein.KRel.IsStrandParam.mem_Icc_capPieceLen`: so do the parts of the rectangles which are
  cut off.
* `Skein.KRel.IsStrandParam.isTangleParam_of_windows`: a system of bands which sweeps out the
  pieces of the surgery, every piece being a lengthwise window of a band, is a parametrisation
  of a boundary tangle, with its ends, its transversals and its relation to `(c, a)`.
* `Skein.KRel.IsStrandParam.exists_isTangleParam_of_isPieceSystem`: the parametrisation of the
  set which the pieces of the surgery sweep out, with its ends.
* `Skein.KRel.IsStrandParam.hasCapParam_of_isPieceSystem`: the parametrisation of the third
  tangle, from the pieces of the surgery.
* `Skein.KRel.IsStrandParam.hasCapParam`: the third tangle of the picture has a parametrisation
  which fits the parametrisation with standard strands of the first.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

open RibbonSurgery

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ} {n m : ℕ}
  {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} {ju jl : Fin m} {eu el : Bool}
  {μu μl : ℝ} {q : ℝ → ℝ}

omit [TopologicalSpace S] in
/-- The points of the upper strand over `x₀ ≤ 5/2` lie in the zone `x₀ ≤ 5/2` of the
half-ball. -/
theorem upperStrand_mem_image_halfBall_le {x s : ℝ} (hx : x ∈ Icc (0 : ℝ) (5 / 2))
    (hs : s ∈ Icc (-1 : ℝ) 1) :
    upperStrand ψ f (x, s) ∈ Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 5 / 2}) := by
  rw [image_halfBall_le_eq]
  exact ⟨upperStrandCurve (x, s),
    ⟨upperStrandCurve_mem_halfBox ⟨⟨hx.1, hx.2.trans (by norm_num)⟩, hs⟩, hx.2⟩, rfl⟩

omit [TopologicalSpace S] in
/-- The points of the lower strand over `x₀ ≤ 5/2` lie in the zone `x₀ ≤ 5/2` of the
half-ball. -/
theorem lowerStrand_mem_image_halfBall_le {x s : ℝ} (hx : x ∈ Icc (0 : ℝ) (5 / 2))
    (hs : s ∈ Icc (-1 : ℝ) 1) :
    lowerStrand ψ f (x, s) ∈ Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 5 / 2}) := by
  rw [image_halfBall_le_eq]
  exact ⟨lowerStrandCurve (x, s),
    ⟨lowerStrandCurve_mem_halfBox ⟨⟨hx.1, hx.2.trans (by norm_num)⟩, hs⟩, hx.2⟩, rfl⟩

/-- **The cap lies in the zone `x₀ ≤ 5/2` of the half-ball**, with its transversals. -/
theorem IsStrandParam.capPieceMap_none_mem (h : IsStrandParam o ψ f c a ju jl eu el μu μl)
    (hq' : ∀ w, 0 < deriv q w)
    (hq0 : ∀ w ≤ 0, q w = -√(3 / 4 - μu / (μu + μl) * w))
    (hq1 : ∀ w, 1 / 2 ≤ w → q w = √(3 / 4 + μl / (μu + μl) * (w - 1 / 2))) {x : ℝ}
    (hx : x ∈ Icc 0 (capPieceLen (n := n) ju jl eu el μu μl none)) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    capPieceMap ju jl eu el μu μl ψ f q c a none (x, t) ∈
      Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 5 / 2}) := by
  have hμu := h.speed_upper_pos
  have hμl := h.speed_lower_pos
  have hμ : 0 < μu + μl := add_pos hμu hμl
  obtain ⟨hx0, hx1⟩ := hx
  have hx1' : x ≤ 1 / (2 * (μu + μl)) + 1 / (8 * μu) + 1 / (8 * μl) := hx1
  rw [capPieceMap_none]
  set w : ℝ := (μu + μl) * (x - 1 / (8 * μu)) with hw
  rcases le_or_gt w 0 with hw0 | hw0
  · -- the upper strand, from `x₀ = 19/8` to `x₀ = 9/4`
    rw [capPiece_eq_upperStrand (div_pos hμu hμ).le hq0 hw0]
    have e : μu / (μu + μl) * w = μu * x - 1 / 8 := by
      rw [hw]
      field_simp
    refine upperStrand_mem_image_halfBall_le ⟨?_, ?_⟩ ht
    · have := mul_nonpos_of_nonneg_of_nonpos (div_pos hμu hμ).le hw0
      linarith
    · rw [e]
      have := mul_nonneg hμu.le hx0
      linarith
  rcases le_or_gt (1 / 2) w with hw1 | hw1
  · -- the lower strand, from `x₀ = 9/4` to `x₀ = 19/8`
    rw [capPiece_eq_lowerStrand (div_pos hμl hμ).le hq1 hw1]
    have e : μl / (μu + μl) * (w - 1 / 2) =
        μl * (x - 1 / (2 * (μu + μl)) - 1 / (8 * μu)) := by
      rw [hw]
      field_simp
      ring
    have e' : μl * (x - 1 / (2 * (μu + μl)) - 1 / (8 * μu)) ≤ μl * (1 / (8 * μl)) :=
      mul_le_mul_of_nonneg_left (by linarith) hμl.le
    have e'' : μl * (1 / (8 * μl)) = 1 / 8 := by
      field_simp
    refine lowerStrand_mem_image_halfBall_le ⟨?_, ?_⟩ ht
    · have := mul_nonneg (div_pos hμl hμ).le (sub_nonneg.2 hw1)
      linarith
    · rw [e]
      linarith
  · -- the part `x₀ < 9/4` of the cap
    have h94 := (capCurve_capParam_lt_iff hq' hq0 hq1 w t).2 ⟨hw0, hw1⟩
    have h94' : 3 / 2 + q w ^ 2 < 9 / 4 := h94
    rw [image_halfBall_le_eq]
    refine ⟨capCurve (q w, t), ⟨capCurve_mem_halfBox_of_sq_le ?_ ht, ?_⟩, rfl⟩
    · show q w ^ 2 ≤ 3 / 2
      linarith
    · show (capCurve (q w, t)).1.1 ≤ 5 / 2
      linarith

/-- The parts of the rectangles which the surgery at the cap cuts off lie in the zone
`x₀ ≤ 5/2` of the half-ball, with their transversals. -/
theorem IsStrandParam.fromEnd_mem_of_lt_capTrim (h : IsStrandParam o ψ f c a ju jl eu el μu μl)
    {j : Fin m} {e : Bool} {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ < capTrim ju jl eu el μu μl j e) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    a j (fromEnd e τ, t) ∈ Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 5 / 2}) := by
  have hμu := h.speed_upper_pos
  have hμl := h.speed_lower_pos
  unfold capTrim at hτ
  split_ifs at hτ with h1 h2
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    have h3 : μu * τ < 19 / 8 := by
      rw [lt_div_iff₀ hμu] at hτ
      linarith
    have h4 : τ ≤ 5 / 2 / μu := by
      rw [le_div_iff₀ hμu]
      linarith
    rw [h.upper τ ⟨hτ0, h4⟩ t ht]
    exact upperStrand_mem_image_halfBall_le ⟨mul_nonneg hμu.le hτ0, by linarith⟩ ht
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    have h3 : μl * τ < 19 / 8 := by
      rw [lt_div_iff₀ hμl] at hτ
      linarith
    have h4 : τ ≤ 5 / 2 / μl := by
      rw [le_div_iff₀ hμl]
      linarith
    rw [h.lower τ ⟨hτ0, h4⟩ t ht]
    exact lowerStrand_mem_image_halfBall_le ⟨mul_nonneg hμl.le hτ0, by linarith⟩ ht
  · exact absurd hτ (not_lt.2 hτ0)

/-- **The parts of the rectangles which are cut off lie in the zone `x₀ ≤ 5/2` of the
half-ball**: a parameter of a band whose core point is not in the zone is a parameter of the
piece of the band. -/
theorem IsStrandParam.mem_Icc_capPieceLen (h : IsStrandParam o ψ f c a ju jl eu el μu μl)
    (k : Fin n ⊕ Fin m) {s : ℝ} (hs : s ∈ coreDom (n := n) (m := m) k)
    (hB : core c a k s ∉ Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 5 / 2})) :
    (k.isRight → s - capPieceStart ju jl eu el μu μl k ∈
      Icc 0 (capPieceLen ju jl eu el μu μl (some k))) := by
  rcases k with i | j
  · intro hk
    simp at hk
  · intro _
    have hs' : s ∈ Icc (0 : ℝ) 1 := hs
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have h1 : capTrim ju jl eu el μu μl j false ≤ s := by
      by_contra hcon
      exact hB (h.fromEnd_mem_of_lt_capTrim (e := false) hs'.1 (not_le.1 hcon) h0)
    have h2 : 1 - s ≥ capTrim ju jl eu el μu μl j true := by
      by_contra hcon
      have h3 := h.fromEnd_mem_of_lt_capTrim (e := true) (τ := 1 - s) (by linarith [hs'.2])
        (not_le.1 hcon) h0
      rw [fromEnd_true, sub_sub_cancel] at h3
      exact hB h3
    refine ⟨sub_nonneg.2 h1, ?_⟩
    show s - capTrim ju jl eu el μu μl j false ≤
      1 - capTrim ju jl eu el μu μl j false - capTrim ju jl eu el μu μl j true
    linarith

/-- **A system of bands which sweeps out the pieces of the surgery at the cap is a tangle.**
Let the pieces of the surgery at the cap form a system of pieces which sweeps out the set `B₃`,
and let `c₃`, `a₃` be a system of bands which sweeps out the pieces, every piece being a
lengthwise window of a band, on its length and a little beyond its mated ends, and the ends of
the rectangles being the ends without mates of the pieces (the gluing of the pieces,
`Skein.RibbonSurgery.exists_isBandSystem_of_isPieceSystem`, gives such a system).  Then
`c₃`, `a₃` is a parametrisation of a boundary tangle whose ends are the ends of the rectangles
of `(c, a)` other than the two ends of the strands; every transversal of its bands is a
transversal of a piece; the transversals through the points of the part `x₀ ≤ 5/2` of the
half-ball lie in this part; and it runs along `(c, a)`, and conversely, at the parameters whose
core point is not in this part and not over the boundary. -/
theorem IsStrandParam.isTangleParam_of_windows
    (h : IsStrandParam o ψ f c a ju jl eu el μu μl) (hq' : ∀ w, 0 < deriv q w)
    (hq0 : ∀ w ≤ 0, q w = -√(3 / 4 - μu / (μu + μl) * w))
    (hq1 : ∀ w, 1 / 2 ≤ w → q w = √(3 / 4 + μl / (μu + μl) * (w - 1 / 2)))
    (hsys : IsPieceSystem (I.prod 𝓘(ℝ, ℝ)) (capPieceMap ju jl eu el μu μl ψ f q c a)
      (capPieceLen ju jl eu el μu μl) (capPieceMate ju jl eu el) (1 / (8 * (μu + μl))))
    {B₃ : Set (S × ℝ)}
    (hT : ⋃ p, capPieceMap ju jl eu el μu μl ψ f q c a p ''
      (Icc 0 (capPieceLen ju jl eu el μu μl p) ×ˢ Icc (-1) 1) = B₃)
    {n₃ m₃ : ℕ} {c₃ : Fin n₃ → ℝ × ℝ → S × ℝ} {a₃ : Fin m₃ → ℝ × ℝ → S × ℝ}
    (hbs : IsBandSystem (I.prod 𝓘(ℝ, ℝ)) c₃ a₃)
    (hset : bandSystemSet c₃ a₃ = ⋃ p, capPieceMap ju jl eu el μu μl ψ f q c a p ''
      (Icc 0 (capPieceLen ju jl eu el μu μl p) ×ˢ Icc (-1) 1))
    (hwin : ∀ p, ∃ (k : Fin n₃ ⊕ Fin m₃) (s₀ w : ℝ), w ≠ 0 ∧
      ∀ x, (0 ≤ x ∨ (capPieceMate (n := n) ju jl eu el (p, false) ≠ none ∧
          -(1 / (8 * (μu + μl))) < x)) →
        (x ≤ capPieceLen ju jl eu el μu μl p ∨ (capPieceMate (n := n) ju jl eu el (p, true) ≠ none ∧
          x < capPieceLen ju jl eu el μu μl p + 1 / (8 * (μu + μl)))) →
        s₀ + w * x ∈ coreDom (n := n₃) (m := m₃) k ∧
        ∀ t ∈ Icc (-1 : ℝ) 1, Sum.elim c₃ a₃ k (s₀ + w * x, t) =
          capPieceMap ju jl eu el μu μl ψ f q c a p (x, t))
    (hend : ∀ (j : Fin m₃) (η : Bool), ∃ e, capPieceMate (n := n) ju jl eu el e = none ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, a₃ j (if η then 1 else 0, t) =
        capPieceMap ju jl eu el μu μl ψ f q c a e.1
          (endPos (capPieceLen ju jl eu el μu μl) e, t))
    (hend' : ∀ e, capPieceMate (n := n) ju jl eu el e = none → ∃ (j : Fin m₃) (η : Bool),
      ∀ t ∈ Icc (-1 : ℝ) 1, a₃ j (if η then 1 else 0, t) =
        capPieceMap ju jl eu el μu μl ψ f q c a e.1
          (endPos (capPieceLen ju jl eu el μu μl) e, t)) :
    IsTangleParam I (I.boundary S) c₃ a₃ ∧ bandSystemSet c₃ a₃ = B₃ ∧
      (∀ (j : Fin m₃) (η : Bool), ∃ (j₀ : Fin m) (η₀ : Bool), (j₀, η₀) ≠ (ju, eu) ∧
        (j₀, η₀) ≠ (jl, el) ∧ ∀ t ∈ Icc (-1 : ℝ) 1,
          a₃ j (if η then 1 else 0, t) = a j₀ (if η₀ then 1 else 0, t)) ∧
      (∀ (j₀ : Fin m) (η₀ : Bool), (j₀, η₀) ≠ (ju, eu) → (j₀, η₀) ≠ (jl, el) →
        ∃ (j : Fin m₃) (η : Bool), ∀ t ∈ Icc (-1 : ℝ) 1,
          a₃ j (if η then 1 else 0, t) = a j₀ (if η₀ then 1 else 0, t)) ∧
      (∀ x, ∀ s ∈ coreDom (n := n₃) (m := m₃) x,
        ∃ p, ∃ y ∈ Icc 0 (capPieceLen ju jl eu el μu μl p), ∀ t ∈ Icc (-1 : ℝ) 1,
          Sum.elim c₃ a₃ x (s, t) = capPieceMap ju jl eu el μu μl ψ f q c a p (y, t)) ∧
      (∀ x, ∀ s ∈ coreDom (n := n₃) (m := m₃) x, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ t' ∈ Icc (-1 : ℝ) 1,
        Sum.elim c₃ a₃ x (s, t) ∈
          Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 5 / 2}) →
        Sum.elim c₃ a₃ x (s, t') ∈
          Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 5 / 2})) ∧
      (∀ x, ∀ s ∈ coreDom (n := n) (m := m) x,
        core c a x s ∉ Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 5 / 2}) →
        (core c a x s).1 ∉ I.boundary S → RunsAlongAt c a c₃ a₃ x s) ∧
      ∀ x, ∀ s ∈ coreDom (n := n₃) (m := m₃) x,
        core c₃ a₃ x s ∉ Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 5 / 2}) →
        (core c₃ a₃ x s).1 ∉ I.boundary S → RunsAlongAt c₃ a₃ c a x s := by
  -- a piece is a lengthwise piece of a band or lies in the zone
  have hold : ∀ p, (∃ (k : Fin n ⊕ Fin m) (τ ε : ℝ), |ε| = 1 ∧
      (∀ x ∈ Icc 0 (capPieceLen ju jl eu el μu μl p),
        τ + ε * x ∈ coreDom (n := n) (m := m) k) ∧
      ∀ x t, capPieceMap ju jl eu el μu μl ψ f q c a p (x, t) =
        Sum.elim c a k (τ + ε * x, t)) ∨
      ∀ x ∈ Icc 0 (capPieceLen ju jl eu el μu μl p), ∀ t ∈ Icc (-1 : ℝ) 1,
        capPieceMap ju jl eu el μu μl ψ f q c a p (x, t) ∈
          Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 5 / 2}) := by
    rintro (_ | k)
    · exact Or.inr fun x hx t ht => h.capPieceMap_none_mem hq' hq0 hq1 hx ht
    · refine Or.inl ⟨k, capPieceStart ju jl eu el μu μl k, 1, abs_one, fun x hx => ?_,
        fun x t => ?_⟩
      · rw [one_mul]
        exact h.capPieceStart_add_mem k hx
      · rw [one_mul, capPieceMap_some]
  -- the core points outside the zone lie on the pieces of their bands
  have hcover : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      core c a k s ∉ Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 5 / 2}) →
      ∃ p, ∃ x ∈ Icc 0 (capPieceLen ju jl eu el μu μl p),
        IsLengthwisePieceAt (Sum.elim c a k) (capPieceMap ju jl eu el μu μl ψ f q c a p) s x := by
    rintro (i | j) s hs hB
    · refine ⟨some (Sum.inl i), Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, 1,
        one_ne_zero, Filter.Eventually.of_forall fun s₁ t _ => ?_⟩
      have e : (0 : ℝ) + (Int.fract s + 1 * (s₁ - s)) = s₁ + (-⌊s⌋ : ℤ) := by
        rw [Int.fract]
        push_cast
        ring
      show c i ((0 : ℝ) + (Int.fract s + 1 * (s₁ - s)), t) = c i (s₁, t)
      rw [e]
      exact apply_add_int_of_periodic (h.param.1.1.2.1 i) _ s₁ t
    · refine ⟨some (Sum.inr j), s - capPieceStart ju jl eu el μu μl (Sum.inr j),
        h.mem_Icc_capPieceLen (Sum.inr j) hs hB rfl, 1, one_ne_zero,
        Filter.Eventually.of_forall fun s₁ t _ => ?_⟩
      rw [capPieceMap_some]
      show a j _ = a j _
      congr 2
      ring
  -- the ends of the rectangles other than the two ends of the strands are ends of pieces
  have hendmap : ∀ (j : Fin m) (η : Bool), (j, η) ≠ (ju, eu) → (j, η) ≠ (jl, el) →
      ∀ t : ℝ, capPieceMap ju jl eu el μu μl ψ f q c a (some (Sum.inr j))
        (endPos (capPieceLen (n := n) ju jl eu el μu μl) (some (Sum.inr j), η), t) =
          a j (if η then 1 else 0, t) := by
    intro j η h1 h2 t
    have htrim : capTrim ju jl eu el μu μl j η = 0 := capTrim_of_ne h1 h2
    rw [capPieceMap_some]
    show a j _ = a j _
    congr 2
    cases η
    · show capTrim ju jl eu el μu μl j false + 0 = 0
      rw [htrim, add_zero]
    · show capTrim ju jl eu el μu μl j false +
        (1 - capTrim ju jl eu el μu μl j false - capTrim ju jl eu el μu μl j true) = 1
      rw [htrim]
      ring
  -- the ends without mates are these ends
  have hfree : ∀ e, capPieceMate (n := n) ju jl eu el e = none → ∃ (j : Fin m) (η : Bool),
      (j, η) ≠ (ju, eu) ∧ (j, η) ≠ (jl, el) ∧ ∀ t ∈ Icc (-1 : ℝ) 1,
        capPieceMap ju jl eu el μu μl ψ f q c a e.1
          (endPos (capPieceLen ju jl eu el μu μl) e, t) = a j (if η then 1 else 0, t) := by
    rintro ⟨_ | i | j, η⟩ he
    · cases η <;> simp [capPieceMate] at he
    · simp [capPieceMate] at he
    · have hne : (j, η) ≠ (ju, eu) ∧ (j, η) ≠ (jl, el) := by
        have he' : (if (j, η) = (ju, eu) then some (none, false)
          else if (j, η) = (jl, el) then some (none, true)
          else (none : Option (Option (Fin n ⊕ Fin m) × Bool))) = none := he
        split_ifs at he' with h1 h2
        exact ⟨h1, h2⟩
      exact ⟨j, η, hne.1, hne.2, fun t _ => hendmap j η hne.1 hne.2 t⟩
  obtain ⟨hp₃, hset', htr, hrun₃, hrun⟩ :=
    isTangleParam_of_pieces h.param hsys hT hold hcover
      (fun e he => (hfree e he).imp fun j hj => hj.imp fun η hη => hη.2.2) hbs hset hwin hend
  refine ⟨hp₃, hset', fun j η => ?_, fun j₀ η₀ h1 h2 => ?_, htr,
    fun x s hs t ht t' ht' hmem => ?_, hrun, hrun₃⟩
  · obtain ⟨e, he, h1⟩ := hend j η
    obtain ⟨j₀, η₀, h2, h3, h4⟩ := hfree e he
    exact ⟨j₀, η₀, h2, h3, fun t ht => (h1 t ht).trans (h4 t ht)⟩
  · have hmate : capPieceMate (n := n) ju jl eu el (some (Sum.inr j₀), η₀) = none := by
      show (if (j₀, η₀) = (ju, eu) then some (none, false)
        else if (j₀, η₀) = (jl, el) then some (none, true)
        else (none : Option (Option (Fin n ⊕ Fin m) × Bool))) = none
      rw [if_neg h1, if_neg h2]
    obtain ⟨j, η, h3⟩ := hend' _ hmate
    exact ⟨j, η, fun t ht => (h3 t ht).trans (hendmap j₀ η₀ h1 h2 t)⟩
  · obtain ⟨p, y, hy, hR⟩ := htr x s hs
    rw [hR t ht] at hmem
    rw [hR t' ht']
    rcases p with _ | k
    · exact h.capPieceMap_none_mem hq' hq0 hq1 hy ht'
    · exact h.transversal_mem k (h.capPieceStart_add_mem k hy) ht ht' hmem

/-- **The parametrisation of the surgery at the cap, from its pieces.**  If the pieces of the
surgery at the cap form a system of pieces, the set `B₃` which they sweep out has a
parametrisation of a boundary tangle whose ends are the ends of the rectangles of `(c, a)` other
than the two ends of the strands; the transversals of its bands through the points of the part
`x₀ ≤ 5/2` of the half-ball lie in this part; and it runs along `(c, a)`, and conversely, at
the parameters whose core point is not in this part and not over the boundary. -/
theorem IsStrandParam.exists_isTangleParam_of_isPieceSystem [T2Space S]
    (h : IsStrandParam o ψ f c a ju jl eu el μu μl) (hq' : ∀ w, 0 < deriv q w)
    (hq0 : ∀ w ≤ 0, q w = -√(3 / 4 - μu / (μu + μl) * w))
    (hq1 : ∀ w, 1 / 2 ≤ w → q w = √(3 / 4 + μl / (μu + μl) * (w - 1 / 2)))
    (hsys : IsPieceSystem (I.prod 𝓘(ℝ, ℝ)) (capPieceMap ju jl eu el μu μl ψ f q c a)
      (capPieceLen ju jl eu el μu μl) (capPieceMate ju jl eu el) (1 / (8 * (μu + μl))))
    {B₃ : Set (S × ℝ)}
    (hT : ⋃ p, capPieceMap ju jl eu el μu μl ψ f q c a p ''
      (Icc 0 (capPieceLen ju jl eu el μu μl p) ×ˢ Icc (-1) 1) = B₃) :
    ∃ (n₃ m₃ : ℕ) (c₃ : Fin n₃ → ℝ × ℝ → S × ℝ) (a₃ : Fin m₃ → ℝ × ℝ → S × ℝ),
      IsTangleParam I (I.boundary S) c₃ a₃ ∧ bandSystemSet c₃ a₃ = B₃ ∧
      (∀ (j : Fin m₃) (η : Bool), ∃ (j₀ : Fin m) (η₀ : Bool), (j₀, η₀) ≠ (ju, eu) ∧
        (j₀, η₀) ≠ (jl, el) ∧ ∀ t ∈ Icc (-1 : ℝ) 1,
          a₃ j (if η then 1 else 0, t) = a j₀ (if η₀ then 1 else 0, t)) ∧
      (∀ (j₀ : Fin m) (η₀ : Bool), (j₀, η₀) ≠ (ju, eu) → (j₀, η₀) ≠ (jl, el) →
        ∃ (j : Fin m₃) (η : Bool), ∀ t ∈ Icc (-1 : ℝ) 1,
          a₃ j (if η then 1 else 0, t) = a j₀ (if η₀ then 1 else 0, t)) ∧
      (∀ x, ∀ s ∈ coreDom (n := n₃) (m := m₃) x, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ t' ∈ Icc (-1 : ℝ) 1,
        Sum.elim c₃ a₃ x (s, t) ∈
          Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 5 / 2}) →
        Sum.elim c₃ a₃ x (s, t') ∈
          Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 5 / 2})) ∧
      (∀ x, ∀ s ∈ coreDom (n := n) (m := m) x,
        core c a x s ∉ Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 5 / 2}) →
        (core c a x s).1 ∉ I.boundary S → RunsAlongAt c a c₃ a₃ x s) ∧
      ∀ x, ∀ s ∈ coreDom (n := n₃) (m := m₃) x,
        core c₃ a₃ x s ∉ Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 5 / 2}) →
        (core c₃ a₃ x s).1 ∉ I.boundary S → RunsAlongAt c₃ a₃ c a x s := by
  obtain ⟨n₃, m₃, c₃, a₃, hbs, hset, hwin, hend, hend'⟩ :=
    exists_isBandSystem_of_isPieceSystem hsys
  obtain ⟨hp₃, hset', he, he', -, htr, hrun, hrun₃⟩ :=
    h.isTangleParam_of_windows hq' hq0 hq1 hsys hT hbs hset hwin hend hend'
  exact ⟨n₃, m₃, c₃, a₃, hp₃, hset', he, he', htr, hrun, hrun₃⟩

/-- **The surgery at the cap, from its pieces.**  If the pieces of the surgery at the cap form
a system of pieces which sweeps out the third tangle of the picture, then the third tangle has a
parametrisation which runs along the parametrisation with standard strands of the first, and
conversely, at the parameters whose core point is not in the part `x₀ ≤ 5/2` of the half-ball;
the transversals through the points of this part lie in it. -/
theorem IsStrandParam.hasCapParam_of_isPieceSystem [T2Space S]
    (h : IsStrandParam o ψ f c a ju jl eu el μu μl) (hq' : ∀ w, 0 < deriv q w)
    (hq0 : ∀ w ≤ 0, q w = -√(3 / 4 - μu / (μu + μl) * w))
    (hq1 : ∀ w, 1 / 2 ≤ w → q w = √(3 / 4 + μl / (μu + μl) * (w - 1 / 2)))
    (hsys : IsPieceSystem (I.prod 𝓘(ℝ, ℝ)) (capPieceMap ju jl eu el μu μl ψ f q c a)
      (capPieceLen ju jl eu el μu μl) (capPieceMate ju jl eu el) (1 / (8 * (μu + μl))))
    {T₃ : StatedSurfaceTangle I S}
    (hT : ⋃ p, capPieceMap ju jl eu el μu μl ψ f q c a p ''
      (Icc 0 (capPieceLen ju jl eu el μu μl p) ×ˢ Icc (-1) 1) = T₃.1.1) :
    HasCapParam I ψ f c a T₃ := by
  obtain ⟨n₃, m₃, c₃, a₃, hp₃, hset, -, -, htr, hrun, hrun₃⟩ :=
    h.exists_isTangleParam_of_isPieceSystem hq' hq0 hq1 hsys hT
  obtain ⟨σ₃, hσ₃⟩ := T₃.exists_labels_of_bands_eq hp₃ hset.symm
  exact ⟨n₃, m₃, c₃, a₃, σ₃, hp₃, Subtype.ext (Prod.ext hset.symm hσ₃), htr, hrun, hrun₃⟩

/-- **The surgery at the cap.**  In the picture `(ψ, f)` let `(c, a)` be a parametrisation with
standard strands of a tangle, and let `T₃` be the stated tangle which has the standard cap in
the half-ball of the picture and the bands of `(c, a)` outside it.  Then `T₃` has a
parametrisation which runs along `(c, a)`, and conversely, at the parameters whose core point is
not in the part `x₀ ≤ 5/2` of the half-ball and not over the boundary; its transversals through
the points of this part lie in it.  The two strands may lie on two rectangles of `(c, a)`, which
the cap joins to one rectangle, or on one rectangle, which the cap closes to a closed band. -/
theorem IsStrandParam.hasCapParam [FiniteDimensional ℝ E] [T2Space S]
    (h : IsStrandParam o ψ f c a ju jl eu el μu μl) {T₃ : StatedSurfaceTangle I S}
    (h₃ : T₃.1.1 ∩ Prod.map ψ f '' standardHalfBall =
      Prod.map ψ f '' (endCap ∩ standardHalfBall))
    (hout : bandSystemSet c a \ Prod.map ψ f '' standardHalfBall =
      T₃.1.1 \ Prod.map ψ f '' standardHalfBall) :
    HasCapParam I ψ f c a T₃ := by
  have hμu := h.speed_upper_pos
  have hμl := h.speed_lower_pos
  have hμ : 0 < μu + μl := add_pos hμu hμl
  obtain ⟨q, hq, hq', hq0, hq1⟩ := exists_capParam (div_pos hμu hμ)
    ((div_le_one hμ).2 (by linarith)) (div_pos hμl hμ) ((div_le_one hμ).2 (by linarith))
  exact h.hasCapParam_of_isPieceSystem hq' hq0 hq1 (h.isPieceSystem_capPieceMap hq hq' hq0 hq1)
    (h.iUnion_image_capPieceMap hq hq' hq0 hq1 h₃ hout)

end Skein.KRel
