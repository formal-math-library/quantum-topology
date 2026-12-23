/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.EndGluing.Smooth
import Canon.Lemmas.Skein.BandGerm

/-!
# Gluing rectangles at their mated ends

Finitely many rectangles joined at their mated ends (`Skein.EndGluing.IsJoined`) are the pieces of
closed bands and of longer rectangles: the chains of the strips of the pieces along the cycles and
along the walks of an itinerary.  Everything depends smoothly on the parameter of the rectangles.

## Main results

* `Skein.EndGluing.IsJoined.eq_or_junction`: two points of the pieces of an itinerary coincide
  only if they are the same point or the two points of a junction.
* `Skein.EndGluing.IsJoined.exists_glued`: the closed bands and the longer rectangles.
-/

open Set Function

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein

namespace EndGluing

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {P : Type*}

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- A rectangle read from an end is the rectangle at the turned point. -/
theorem endChart_eq (r : P → ℝ × ℝ → V) (δ : P × Bool) (q : ℝ × ℝ) :
    endChart r δ q = r δ.1 (if δ.2 then ((1 - q.1, -q.2) : ℝ × ℝ) else q) := by
  unfold endChart
  split_ifs <;> rfl

/-- The turned point lies in the rectangle. -/
theorem turn_mem_rect (δ : P × Bool) {q : ℝ × ℝ} (hq : q ∈ rect) :
    (if δ.2 then ((1 - q.1, -q.2) : ℝ × ℝ) else q) ∈ rect := by
  split_ifs
  · exact flip_mem_rect hq
  · exact hq

/-- A point of a rectangle, read from the end `δ`, which lies on the end `(δ.1, e)` of the
rectangle, is at the beginning of `δ` and this end is `δ`, or it is at the end of `δ` and this end
is the other one. -/
theorem end_cases {δ : P × Bool} {x t : ℝ} {e : Bool}
    (hx : (if δ.2 then ((1 - x, -t) : ℝ × ℝ) else (x, t)).1 = if e then 1 else 0) :
    (x = 0 ∧ (δ.1, e) = δ) ∨ (x = 1 ∧ (δ.1, e) = flip δ) := by
  obtain ⟨p, dir⟩ := δ
  cases dir <;> cases e <;> simp [flip] at hx ⊢ <;> linarith

namespace IsJoined

variable {r : ℝ → P → ℝ × ℝ → V} {mate : P × Bool → Option (P × Bool)} {ρ : ℝ}

/-- Two points of a rectangle at the same distance from an end are equal if they have the same
image. -/
theorem eq_of_endChart_eq (h : IsJoined r mate ρ) (u : ℝ) (δ : P × Bool) {x t t' : ℝ}
    (hq : (x, t) ∈ rect) (hq' : (x, t') ∈ rect)
    (heq : endChart (r u) δ (x, t) = endChart (r u) δ (x, t')) : t = t' := by
  rw [endChart_eq, endChart_eq] at heq
  rcases h.injective u δ.1 δ.1 _ (turn_mem_rect δ hq) _ (turn_mem_rect δ hq') heq with
    ⟨-, h2⟩ | ⟨e, e', hm, h1, h2⟩
  · obtain ⟨p, dir⟩ := δ
    cases dir <;> simp at h2 <;> exact h2
  · exfalso
    have hee : e = e' := by
      obtain ⟨p, dir⟩ := δ
      cases dir <;> cases e <;> cases e' <;> simp at h1 h2 ⊢ <;> linarith
    subst hee
    exact h.irrefl _ hm

/-- **Two points of the pieces of an itinerary coincide only at a junction.**  Let `D` be a set
of directed pieces which contains each piece in at most one direction and, with a directed piece,
the directed pieces which run into it and out of it through mated ends.  If two points of the
strips of directed pieces of `D` coincide, they are the same point of the same piece, or the first
is at the end of its piece, which runs on into the piece of the second, and the second at the
beginning of its piece, at the same place across; or the same with the two points exchanged. -/
theorem eq_or_junction (h : IsJoined r mate ρ) {S : P × Bool → ℝ × ℝ × ℝ → V}
    (hSe : ∀ δ u, ∀ q ∈ rect, S δ (u, q) = endChart (r u) δ q)
    (hSj : ∀ δ δ', mate (flip δ) = some δ' → ∀ u x t, |x| < ρ → |t| ≤ 1 →
      S δ' (u, x, t) = S δ (u, 1 + x, t))
    {D : Set (P × Bool)} (hD1 : ∀ δ ∈ D, ∀ δ' ∈ D, δ.1 = δ'.1 → δ = δ')
    (hD2 : ∀ δ ∈ D, ∀ η, mate δ = some η → flip η ∈ D)
    (hD3 : ∀ δ ∈ D, ∀ η, mate (flip δ) = some η → η ∈ D)
    {δ δ' : P × Bool} (hδ : δ ∈ D) (hδ' : δ' ∈ D) (u : ℝ) {x t x' t' : ℝ}
    (hq : (x, t) ∈ rect) (hq' : (x', t') ∈ rect) (heq : S δ (u, x, t) = S δ' (u, x', t')) :
    (δ = δ' ∧ x = x' ∧ t = t') ∨ (mate (flip δ) = some δ' ∧ x = 1 ∧ x' = 0 ∧ t = t') ∨
      (mate (flip δ') = some δ ∧ x = 0 ∧ x' = 1 ∧ t = t') := by
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hne : ∀ η : P × Bool, η ∈ D → flip η ∈ D → False := fun η h1 h2 =>
    flip_ne η (hD1 _ h2 _ h1 rfl)
  have heq' := heq
  rw [hSe δ u _ hq, hSe δ' u _ hq', endChart_eq, endChart_eq] at heq'
  rcases h.injective u δ.1 δ'.1 _ (turn_mem_rect δ hq) _ (turn_mem_rect δ' hq') heq' with
    ⟨h1, h2⟩ | ⟨e, e', hm, h1, h2⟩
  · have hδδ' : δ = δ' := hD1 δ hδ δ' hδ' h1
    subst hδδ'
    refine Or.inl ⟨rfl, ?_⟩
    obtain ⟨p, dir⟩ := δ
    cases dir <;> simp at h2 <;> exact h2
  · rcases end_cases h1 with ⟨hx, he⟩ | ⟨hx, he⟩ <;>
      rcases end_cases h2 with ⟨hx', he'⟩ | ⟨hx', he'⟩ <;> rw [he, he'] at hm <;> subst hx hx'
    · exact (hne δ' hδ' (hD2 δ hδ δ' hm)).elim
    · -- the second piece runs on into the first
      have hm' : mate (flip δ') = some δ := h.symm _ _ hm
      refine Or.inr (Or.inr ⟨hm', rfl, rfl, ?_⟩)
      have h3 := hSj δ' δ hm' u 0 t (by simpa using h.pos) (abs_le.2 hq.2)
      rw [add_zero] at h3
      have hq1 : ((1, t) : ℝ × ℝ) ∈ rect := ⟨h11, hq.2⟩
      rw [h3, hSe δ' u _ hq1, hSe δ' u _ hq'] at heq
      exact h.eq_of_endChart_eq u δ' hq1 hq' heq
    · -- the first piece runs on into the second
      refine Or.inr (Or.inl ⟨hm, rfl, rfl, ?_⟩)
      have h3 := hSj δ δ' hm u 0 t' (by simpa using h.pos) (abs_le.2 hq'.2)
      rw [add_zero] at h3
      have hq1 : ((1, t') : ℝ × ℝ) ∈ rect := ⟨h11, hq'.2⟩
      rw [h3, hSe δ u _ hq, hSe δ u _ hq1] at heq
      exact h.eq_of_endChart_eq u δ hq hq1 heq
    · have := hD3 δ hδ _ hm
      exact (hne δ' hδ' this).elim

/-- **Gluing.**  Rectangles joined at their mated ends are the pieces of closed bands `B` and of
longer rectangles `A`, which depend smoothly on the parameter: the closed bands are pairwise
disjoint embedded annuli, the rectangles are embedded, pairwise disjoint and disjoint from the
bands, and together they sweep out the union of the pieces.  Every piece is a window of a closed
band or of a rectangle; the rectangle `A u j` is the chain of `K j` pieces, each of length
`1 / K j`, from the free end `h₀ j` to the free end `h₁ j`, and every free end is one of these. -/
theorem exists_glued [CompleteSpace V] [Finite P] (h : IsJoined r mate ρ) :
    ∃ (N M : ℕ) (B : ℝ → Fin N → ℝ × ℝ → V) (A : ℝ → Fin M → ℝ × ℝ → V)
      (h₀ h₁ : Fin M → P × Bool) (K : Fin M → ℕ),
      (∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => B q.1 i q.2) ∧
      (∀ u, IsBandFamily 𝓘(ℝ, V) (B u)) ∧
      (∀ j, ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => A q.1 j q.2) (univ ×ˢ rect)) ∧
      (∀ u j, ∀ x ∈ rect, Injective (fderivWithin ℝ (A u j) rect x)) ∧
      (∀ u j j', ∀ x ∈ rect, ∀ x' ∈ rect, A u j x = A u j' x' → j = j' ∧ x = x') ∧
      (∀ u i j s t, |t| ≤ 1 → ∀ x ∈ rect, B u i (s, t) ≠ A u j x) ∧
      (∀ u, bandSet (B u) ∪ arcSet (A u) = ⋃ p, r u p '' rect) ∧
      (∀ p, (∃ (i : Fin N) (α w e : ℝ), w ≠ 0 ∧ |e| = 1 ∧
          ∀ u, ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
            B u i (α + w * x, e * t) = r u p (x, t)) ∨
        ∃ j, ∃ k < K j,
          (∀ u, ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
            A u j ((k + x) / K j, t) = r u p (x, t)) ∨
          ∀ u, ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
            A u j ((k + 1 - x) / K j, -t) = r u p (x, t)) ∧
      (∀ j, 0 < K j ∧ mate (h₀ j) = none ∧ mate (h₁ j) = none ∧
        ∀ u, ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
          A u j (x / K j, t) = endChart (r u) (h₀ j) (x, t) ∧
          A u j (1 - x / K j, t) = endChart (r u) (h₁ j) (x, -t)) ∧
      ∀ h', mate h' = none → ∃ j, h' = h₀ j ∨ h' = h₁ j := by
  classical
  obtain ⟨S, hSs, hSe, hSd, hSj⟩ := h.exists_strips
  obtain ⟨M, K, w, N, K', c, hK, hK', hw0, hw1, hwn, hcn, hcw, hcov, hwinj, hcinj, hwc⟩ :=
    exists_itinerary mate h.symm h.irrefl
  have hρ := h.pos
  have hρ1 := h.le
  -- the junctions
  have hwj : ∀ j k, k + 1 < K j → ∀ u x t, |x| < ρ → |t| ≤ 1 →
      S (w j (k + 1)) (u, x, t) = S (w j k) (u, 1 + x, t) := fun j k hk => hSj _ _ (hwn j k hk)
  have hcj : ∀ i k, k + 1 < K' i → ∀ u x t, |x| < ρ → |t| ≤ 1 →
      S (c i (k + 1)) (u, x, t) = S (c i k) (u, 1 + x, t) := fun i k hk => hSj _ _ (hcn i k hk)
  have hcwrap : ∀ i, ∀ u x t, |x| < ρ → |t| ≤ 1 →
      S (c i 0) (u, x, t) = S (c i (K' i - 1)) (u, 1 + x, t) := fun i => hSj _ _ (hcw i)
  -- the closed bands
  have hβ : ∀ i, ∃ β : ℝ × ℝ × ℝ → V, ContDiff ℝ ∞ β ∧ (∀ s τ, β (s + 1, τ) = β (s, τ)) ∧
      ∀ s u t, |t| ≤ 1 → β (s, u, t) = cycleMap S (c i) (K' i) u (s, t) := fun i =>
    exists_contDiff_cycleMap hSs hρ hρ1 (hK' i) (hcj i) (hcwrap i)
  choose β hβs hβp hβe using hβ
  -- the directed pieces of the itinerary
  set D : Set (P × Bool) :=
    {δ | (∃ j k, k < K j ∧ δ = w j k) ∨ ∃ i k, k < K' i ∧ δ = c i k} with hD
  have hD1 : ∀ δ ∈ D, ∀ δ' ∈ D, δ.1 = δ'.1 → δ = δ' := by
    rintro δ (⟨j, k, hk, rfl⟩ | ⟨i, k, hk, rfl⟩) δ' (⟨j', k', hk', rfl⟩ | ⟨i', k', hk', rfl⟩) e
    · obtain ⟨rfl, rfl⟩ := hwinj j k j' k' hk hk' e
      rfl
    · exact (hwc j k i' k' hk hk' e).elim
    · exact (hwc j' k' i k hk' hk e.symm).elim
    · obtain ⟨rfl, rfl⟩ := hcinj i k i' k' hk hk' e
      rfl
  have hD2 : ∀ δ ∈ D, ∀ η, mate δ = some η → flip η ∈ D := by
    rintro δ (⟨j, k, hk, rfl⟩ | ⟨i, k, hk, rfl⟩) η hm
    · rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [hw0 j] at hm
        cases hm
      · obtain ⟨k₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0.ne'
        rw [h.symm _ _ (hwn j k₀ hk)] at hm
        obtain rfl := Option.some.inj hm
        rw [flip_flip]
        exact Or.inl ⟨j, k₀, by omega, rfl⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [h.symm _ _ (hcw i)] at hm
        obtain rfl := Option.some.inj hm
        rw [flip_flip]
        exact Or.inr ⟨i, K' i - 1, Nat.sub_lt (hK' i) one_pos, rfl⟩
      · obtain ⟨k₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0.ne'
        rw [h.symm _ _ (hcn i k₀ hk)] at hm
        obtain rfl := Option.some.inj hm
        rw [flip_flip]
        exact Or.inr ⟨i, k₀, by omega, rfl⟩
  have hD3 : ∀ δ ∈ D, ∀ η, mate (flip δ) = some η → η ∈ D := by
    rintro δ (⟨j, k, hk, rfl⟩ | ⟨i, k, hk, rfl⟩) η hm
    · rcases Nat.lt_or_ge (k + 1) (K j) with hk1 | hk1
      · rw [hwn j k hk1] at hm
        obtain rfl := Option.some.inj hm
        exact Or.inl ⟨j, k + 1, hk1, rfl⟩
      · obtain rfl : k = K j - 1 := by omega
        rw [hw1 j] at hm
        cases hm
    · rcases Nat.lt_or_ge (k + 1) (K' i) with hk1 | hk1
      · rw [hcn i k hk1] at hm
        obtain rfl := Option.some.inj hm
        exact Or.inr ⟨i, k + 1, hk1, rfl⟩
      · obtain rfl : k = K' i - 1 := by omega
        rw [hcw i] at hm
        obtain rfl := Option.some.inj hm
        exact Or.inr ⟨i, 0, hK' i, rfl⟩
  have hjunc := fun {δ δ' : P × Bool} (hδ : δ ∈ D) (hδ' : δ' ∈ D) (u : ℝ) {x t x' t' : ℝ}
      (hq : (x, t) ∈ rect) (hq' : (x', t') ∈ rect) (heq : S δ (u, x, t) = S δ' (u, x', t')) =>
    h.eq_or_junction hSe hSj hD1 hD2 hD3 hδ hδ' u hq hq' heq
  have hwD : ∀ j k, k < K j → w j k ∈ D := fun j k hk => Or.inl ⟨j, k, hk, rfl⟩
  have hcD : ∀ i k, k < K' i → c i k ∈ D := fun i k hk => Or.inr ⟨i, k, hk, rfl⟩
  -- the points of the bands and of the rectangles are points of strips
  have hBstrip : ∀ u i s t, |t| ≤ 1 → ∃ k < K' i, ∃ x ∈ Ico (0 : ℝ) 1, ∃ z : ℤ,
      s = (k + x) / K' i + z ∧ β i (s, u, t) = S (c i k) (u, x, t) := by
    intro u i s t ht
    obtain ⟨k, hk, x, hx, z, hs, e⟩ := cycleMap_eq_strip S (c i) (hK' i) u s t
    exact ⟨k, hk, x, hx, z, hs, (hβe i s u t ht).trans e⟩
  -- a strip of a directed piece is the piece, forwards or backwards
  have hpiece : ∀ (δ : P × Bool) (p : P), δ.1 = p →
      (∀ u, ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, S δ (u, x, t) = r u p (x, t)) ∨
      ∀ u, ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, S δ (u, 1 - x, -t) = r u p (x, t) := by
    rintro ⟨p, dir⟩ _ rfl
    cases dir
    · refine Or.inl fun u x hx t ht => ?_
      rw [hSe _ u _ ⟨hx, ht⟩]
      simp [endChart]
    · refine Or.inr fun u x hx t ht => ?_
      rw [hSe _ u _ (flip_mem_rect (q := (x, t)) ⟨hx, ht⟩)]
      simp [endChart]
  have hneg : ∀ t ∈ Icc (-1 : ℝ) 1, -t ∈ Icc (-1 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hone : ∀ x ∈ Icc (0 : ℝ) 1, 1 - x ∈ Icc (0 : ℝ) 1 := fun x hx =>
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  -- every piece is a window
  have hwin : ∀ p, (∃ i, ∃ k < K' i,
        (∀ u, ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
          β i ((k + x) / K' i, u, t) = r u p (x, t)) ∨
        ∀ u, ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
          β i ((k + 1 - x) / K' i, u, -t) = r u p (x, t)) ∨
      ∃ j, ∃ k < K j,
        (∀ u, ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
          walkMap S (w j) (K j) u ((k + x) / K j, t) = r u p (x, t)) ∨
        ∀ u, ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
          walkMap S (w j) (K j) u ((k + 1 - x) / K j, -t) = r u p (x, t) := by
    intro p
    rcases hcov p with ⟨j, k, hk, hp⟩ | ⟨i, k, hk, hp⟩
    · refine Or.inr ⟨j, k, hk, ?_⟩
      rcases hpiece _ p hp with hf | hb
      · refine Or.inl fun u x hx t ht => ?_
        rw [walkMap_window hρ hρ1 (hK j) (hwj j) hk hx.1 hx.2 u (abs_le.2 ht)]
        exact hf u x hx t ht
      · refine Or.inr fun u x hx t ht => ?_
        rw [add_sub_assoc, walkMap_window hρ hρ1 (hK j) (hwj j) hk (hone x hx).1 (hone x hx).2 u
          (abs_le.2 (hneg t ht))]
        exact hb u x hx t ht
    · refine Or.inl ⟨i, k, hk, ?_⟩
      rcases hpiece _ p hp with hf | hb
      · refine Or.inl fun u x hx t ht => ?_
        rw [hβe i _ u t (abs_le.2 ht),
          cycleMap_window hρ hρ1 (hK' i) (hcj i) (hcwrap i) hk hx.1 hx.2 u (abs_le.2 ht)]
        exact hf u x hx t ht
      · refine Or.inr fun u x hx t ht => ?_
        rw [add_sub_assoc, hβe i _ u _ (abs_le.2 (hneg t ht)),
          cycleMap_window hρ hρ1 (hK' i) (hcj i) (hcwrap i) hk (hone x hx).1 (hone x hx).2 u
            (abs_le.2 (hneg t ht))]
        exact hb u x hx t ht
  -- the lengthwise parameter of a point of a piece lies in `[0, 1]`
  have hpar : ∀ {K₀ k : ℕ}, k < K₀ → ∀ x ∈ Icc (0 : ℝ) 1,
      0 ≤ ((k : ℝ) + x) / K₀ ∧ ((k : ℝ) + x) / K₀ ≤ 1 := by
    intro K₀ k hk x hx
    have hK₀ : (0 : ℝ) < K₀ := by exact_mod_cast (Nat.zero_le k).trans_lt hk
    have hk' : (k : ℝ) + 1 ≤ K₀ := by exact_mod_cast hk
    exact ⟨div_nonneg (by linarith [hx.1, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) hK₀.le,
      (div_le_one hK₀).2 (by linarith [hx.2])⟩
  refine ⟨N, M, fun u i q => β i (q.1, u, q.2), fun u j => walkMap S (w j) (K j) u,
    fun j => w j 0, fun j => flip (w j (K j - 1)), K, fun i => (hβs i).comp (by fun_prop),
    fun u => ?_, fun j => contDiffOn_walkMap hSs hρ hρ1 (hK j) (hwj j),
    fun u j x hx => injective_fderivWithin_walkMap hSs hSd hρ hρ1 (hK j) (hwj j) u hx,
    ?_, ?_, fun u => ?_, fun p => ?_, fun j => ?_, fun h' hm => ?_⟩
  · -- the closed bands are a family of bands
    rw [isBandFamily_iff_fderiv]
    refine ⟨fun i => (hβs i).comp (by fun_prop), fun i s t => hβp i s (u, t),
      fun i s t ht => ?_, fun i i' s t s' t' ht ht' heq => ?_⟩
    · exact injective_fderiv_of_cycleMap hSs hSd hρ hρ1 (hK' i) (hcj i) (hcwrap i)
        (b := fun q : ℝ × ℝ => β i (q.1, u, q.2)) ((hβs i).comp (by fun_prop)) u
        (fun s t ht => hβe i s u t ht) s t ht
    · obtain ⟨k, hk, x, hx, z, hs, e1⟩ := hBstrip u i s t ht
      obtain ⟨k', hk', x', hx', z', hs', e2⟩ := hBstrip u i' s' t' ht'
      have heq' : S (c i k) (u, x, t) = S (c i' k') (u, x', t') := by
        rw [← e1, ← e2]
        exact heq
      rcases hjunc (hcD i k hk) (hcD i' k' hk') u ⟨⟨hx.1, hx.2.le⟩, abs_le.1 ht⟩
        ⟨⟨hx'.1, hx'.2.le⟩, abs_le.1 ht'⟩ heq' with ⟨e, rfl, rfl⟩ | ⟨-, rfl, -⟩ | ⟨-, -, rfl, -⟩
      · obtain ⟨rfl, rfl⟩ := hcinj i k i' k' hk hk' (congrArg Prod.fst e)
        exact ⟨rfl, rfl, z' - z, by rw [hs, hs']; push_cast; ring⟩
      · exact (lt_irrefl _ hx.2).elim
      · exact (lt_irrefl _ hx'.2).elim
  · -- the rectangles are embedded and pairwise disjoint
    rintro u j j' ⟨s, t⟩ ⟨hs, ht⟩ ⟨s', t'⟩ ⟨hs', ht'⟩ heq
    obtain ⟨k, hk, x, hx, hsx, e1⟩ := walkMap_eq_strip S (w j) (hK j) u (s := s) hs.1 hs.2 t
    obtain ⟨k', hk', x', hx', hsx', e2⟩ :=
      walkMap_eq_strip S (w j') (hK j') u (s := s') hs'.1 hs'.2 t'
    have heq' : S (w j k) (u, x, t) = S (w j' k') (u, x', t') := by
      rw [← e1, ← e2]
      exact heq
    rcases hjunc (hwD j k hk) (hwD j' k' hk') u ⟨hx, ht⟩ ⟨hx', ht'⟩ heq' with
      ⟨e, rfl, rfl⟩ | ⟨hm, rfl, rfl, rfl⟩ | ⟨hm, rfl, rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := hwinj j k j' k' hk hk' (congrArg Prod.fst e)
      exact ⟨rfl, by rw [hsx, hsx']⟩
    · rcases Nat.lt_or_ge (k + 1) (K j) with hk1 | hk1
      · rw [hwn j k hk1] at hm
        obtain ⟨rfl, rfl⟩ := hwinj j (k + 1) j' k' hk1 hk'
          (congrArg Prod.fst (Option.some.inj hm))
        refine ⟨rfl, ?_⟩
        rw [hsx, hsx']
        push_cast
        ring_nf
      · obtain rfl : k = K j - 1 := by omega
        rw [hw1 j] at hm
        cases hm
    · rcases Nat.lt_or_ge (k' + 1) (K j') with hk1 | hk1
      · rw [hwn j' k' hk1] at hm
        obtain ⟨rfl, rfl⟩ := hwinj j' (k' + 1) j k hk1 hk
          (congrArg Prod.fst (Option.some.inj hm))
        refine ⟨rfl, ?_⟩
        rw [hsx, hsx']
        push_cast
        ring_nf
      · obtain rfl : k' = K j' - 1 := by omega
        rw [hw1 j'] at hm
        cases hm
  · -- the closed bands are disjoint from the rectangles
    rintro u i j s t ht ⟨s', t'⟩ ⟨hs', ht'⟩ heq
    obtain ⟨k, hk, x, hx, z, -, e1⟩ := hBstrip u i s t ht
    obtain ⟨k', hk', x', hx', -, e2⟩ := walkMap_eq_strip S (w j) (hK j) u hs'.1 hs'.2 t'
    have heq' : S (c i k) (u, x, t) = S (w j k') (u, x', t') := by
      rw [← e1, ← e2]
      exact heq
    rcases hjunc (hcD i k hk) (hwD j k' hk') u ⟨⟨hx.1, hx.2.le⟩, abs_le.1 ht⟩ ⟨hx', ht'⟩ heq'
      with ⟨e, -, -⟩ | ⟨-, rfl, -⟩ | ⟨hm, -, -, -⟩
    · exact hwc j k' i k hk' hk (congrArg Prod.fst e).symm
    · exact lt_irrefl _ hx.2
    · rcases Nat.lt_or_ge (k' + 1) (K j) with hk1 | hk1
      · rw [hwn j k' hk1] at hm
        exact hwc j (k' + 1) i k hk1 hk (congrArg Prod.fst (Option.some.inj hm))
      · obtain rfl : k' = K j - 1 := by omega
        rw [hw1 j] at hm
        cases hm
  · -- the union
    ext y
    simp only [mem_union, mem_iUnion, mem_image, bandSet, arcSet, mem_ofPred_eq]
    constructor
    · rintro (⟨i, s, t, ht, rfl⟩ | ⟨j, s, t, hs0, hs1, ht, rfl⟩)
      · obtain ⟨k, hk, x, hx, z, -, e1⟩ := hBstrip u i s t ht
        have hq : ((x, t) : ℝ × ℝ) ∈ rect := ⟨⟨hx.1, hx.2.le⟩, abs_le.1 ht⟩
        refine ⟨(c i k).1, _, turn_mem_rect (c i k) hq, ?_⟩
        rw [e1, hSe _ u _ hq, endChart_eq]
      · obtain ⟨k, hk, x, hx, -, e1⟩ := walkMap_eq_strip S (w j) (hK j) u hs0 hs1 t
        have hq : ((x, t) : ℝ × ℝ) ∈ rect := ⟨hx, abs_le.1 ht⟩
        refine ⟨(w j k).1, _, turn_mem_rect (w j k) hq, ?_⟩
        rw [e1, hSe _ u _ hq, endChart_eq]
    · rintro ⟨p, ⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      rcases hwin p with ⟨i, k, hk, hf | hb⟩ | ⟨j, k, hk, hf | hb⟩
      · exact Or.inl ⟨i, _, t, abs_le.2 ht, hf u x hx t ht⟩
      · exact Or.inl ⟨i, _, -t, abs_le.2 (hneg t ht), hb u x hx t ht⟩
      · exact Or.inr ⟨j, _, t, (hpar hk x hx).1, (hpar hk x hx).2, abs_le.2 ht, hf u x hx t ht⟩
      · have := hpar hk (1 - x) (hone x hx)
        rw [← add_sub_assoc] at this
        exact Or.inr ⟨j, _, -t, this.1, this.2, abs_le.2 (hneg t ht), hb u x hx t ht⟩
  · -- the windows
    rcases hwin p with ⟨i, k, hk, hf | hb⟩ | ⟨j, k, hk, h'⟩
    · have hKne : (K' i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hK' i).ne'
      refine Or.inl ⟨i, k / K' i, 1 / K' i, 1, one_div_ne_zero hKne, by simp,
        fun u x hx t ht => ?_⟩
      have e : (k : ℝ) / K' i + 1 / K' i * x = (k + x) / K' i := by ring
      simp only [e, one_mul]
      exact hf u x hx t ht
    · have hKne : (K' i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hK' i).ne'
      refine Or.inl ⟨i, (k + 1) / K' i, -(1 / K' i), -1, neg_ne_zero.2 (one_div_ne_zero hKne),
        by simp, fun u x hx t ht => ?_⟩
      have e : ((k : ℝ) + 1) / K' i + -(1 / K' i) * x = (k + 1 - x) / K' i := by ring
      simp only [e, neg_one_mul]
      exact hb u x hx t ht
    · exact Or.inr ⟨j, k, hk, h'⟩
  · -- the ends of the rectangles
    refine ⟨hK j, hw0 j, hw1 j, fun u x hx t ht => ⟨?_, ?_⟩⟩
    · have h1 := walkMap_window hρ hρ1 (hK j) (hwj j) (hK j) hx.1 hx.2 u (abs_le.2 ht)
      rw [Nat.cast_zero, zero_add] at h1
      exact h1.trans (hSe _ u _ ⟨hx, ht⟩)
    · have hk : K j - 1 < K j := Nat.sub_lt (hK j) one_pos
      have h1 := walkMap_window hρ hρ1 (hK j) (hwj j) hk (hone x hx).1 (hone x hx).2 u
        (abs_le.2 ht)
      have hKne : (K j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hK j).ne'
      have e : (((K j - 1 : ℕ) : ℝ) + (1 - x)) / K j = 1 - x / K j := by
        rw [Nat.cast_sub (hK j)]
        field_simp
        ring
      rw [e] at h1
      refine h1.trans ?_
      rw [hSe _ u _ ⟨hone x hx, ht⟩, endChart_flip', sub_sub_cancel]
  · -- the free ends
    rcases hcov h'.1 with ⟨j, k, hk, hp⟩ | ⟨i, k, hk, hp⟩
    · rcases eq_or_eq_flip_of_fst_eq hp.symm with rfl | rfl
      · rcases Nat.eq_zero_or_pos k with rfl | hk0
        · exact ⟨j, Or.inl rfl⟩
        · obtain ⟨k₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0.ne'
          rw [h.symm _ _ (hwn j k₀ hk)] at hm
          cases hm
      · rcases Nat.lt_or_ge (k + 1) (K j) with hk1 | hk1
        · rw [hwn j k hk1] at hm
          cases hm
        · obtain rfl : k = K j - 1 := by omega
          exact ⟨j, Or.inr rfl⟩
    · rcases eq_or_eq_flip_of_fst_eq hp.symm with rfl | rfl
      · rcases Nat.eq_zero_or_pos k with rfl | hk0
        · rw [h.symm _ _ (hcw i)] at hm
          cases hm
        · obtain ⟨k₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0.ne'
          rw [h.symm _ _ (hcn i k₀ hk)] at hm
          cases hm
      · rcases Nat.lt_or_ge (k + 1) (K' i) with hk1 | hk1
        · rw [hcn i k hk1] at hm
          cases hm
        · obtain rfl : k = K' i - 1 := by omega
          rw [hcw i] at hm
          cases hm

end IsJoined

end EndGluing

end Skein
