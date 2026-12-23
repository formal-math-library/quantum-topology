/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.MullerBasisProof.Corners.ChainHomotopy
import Canon.Lemmas.Surface.IdealRealization.BoundaryFan

/-!
# Paths around the fan of a cusp on the boundary

A path of a glued space of ideal triangles goes around a fan of corners when it is cut into one
piece in every corner, starts on the boundary side which leaves the cusp and ends on the one
which arrives at it.  The half-circles around the cusp go around its fan, sliding the ends along
the two sides keeps this, and two such paths with the same ends are homotopic with fixed ends.
A path without turning back which is homotopic to one of them crosses the same sides.

## Main definitions and statements

* `Surface.IdealRealization.IsFanPath`: the path goes around the corners of a fan.
* `Surface.IdealRealization.IsBoundaryFan.isFanPath_halfCircle`: the half-circles do.
* `Surface.IdealRealization.IsFanPath.trans_left`, `Surface.IdealRealization.IsFanPath.trans_right`:
  the ends slide along the sides.
* `Surface.IdealRealization.IsFanPath.homotopicRel`: two of them with the same ends are
  homotopic with fixed ends.
* `Surface.IdealRealization.IsFanPath.itinerary_eq`: a homotopic path which does not turn back
  crosses the sides of the fan.
-/

open Set Topology
open scoped unitInterval

noncomputable section

namespace Surface.IdealRealization

variable {F E : Type*} {side : F → Fin 3 → E}

/-- A point of a boundary side has one representative. -/
theorem eq_of_mk_eq_mk_of_isBoundarySide (hs : SideLeTwo side) {f g : F} {k : Fin 3}
    {x y : idealTriangle} (hx : (x : Fin 3 → ℝ) (k + 2) = 0) (hb : IsBoundarySide side f k)
    (h : mk side f x = mk side g y) : g = f ∧ y = x := by
  rcases (mk_eq_mk_iff hs).1 h with ⟨rfl, rfl⟩ | ⟨k', l, hne, hl, hxk, -, -, -⟩
  · exact ⟨rfl, rfl⟩
  · obtain rfl : k = k' := side_unique x.2 hx hxk
    exact absurd (hb (g, l) hl.symm).symm hne

/-- The path `γ` on `[0, 1]` goes around the corners `(a j, k j)`, `j < n`, of a fan: it runs
through the triangles `a j`, leaving each of the first `n - 1` along the side `k j + 2` into the
next one, from the side `k 0` of the first to the side `k (n - 1) + 2` of the last. -/
def IsFanPath (side : F → Fin 3 → E) (n : ℕ) (a : ℕ → F) (k : ℕ → Fin 3)
    (γ : ℝ → IdealRealization side) : Prop :=
  ∃ (t : ℕ → ℝ) (x : ℕ → ℝ → idealTriangle),
    IsCrossingChain side γ (n - 1) t a (fun j => k j + 2) x ∧
      (∀ i ≤ n - 1, t i < t (i + 1)) ∧ (x 0 0 : Fin 3 → ℝ) (k 0 + 2) = 0 ∧
      (x (n - 1) 1 : Fin 3 → ℝ) (k (n - 1) + 1) = 0

section Fan

universe u v

variable {F : Type u} {E : Type v} {side : F → Fin 3 → E} [Finite F] [Nonempty F]
  [hs : Fact (SideLeTwo side)] {c₀ : (F ⊕ F) × Fin 3} {n : ℕ} {a : ℕ → F} {k : ℕ → Fin 3}

/-- **The half-circles around a cusp go around its fan.** -/
theorem IsBoundaryFan.isFanPath_halfCircle (h : IsBoundaryFan hs.out c₀ n a k) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ < 1 / 4) {γ : ℝ → IdealRealization side}
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ cuspDomain side ∧ bCuspMapC hs.out (γ t) =
      bCuspCentre hs.out c₀ +
        ρ * Complex.exp ((Real.pi * t - Real.pi / 2 : ℝ) * Complex.I)) :
    IsFanPath side n a k γ := by
  have hn : (0 : ℝ) < n := by exact_mod_cast h.pos
  have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel h.pos
  set x : ℕ → ℝ → idealTriangle := fun j s =>
    ⟨fanPoint ρ (k j) (projIcc (0 : ℝ) 1 zero_le_one (n * s - j)),
      fanPoint_mem_idealTriangle hρ hρ' _ (Subtype.prop _)⟩ with hx
  have hxc : ∀ j, Continuous (x j) := fun j => by
    exact ((contDiff_fanPoint ρ (k j)).continuous.comp (by fun_prop)).subtype_mk _
  have hex : ∀ j : ℕ, (x j ((j + 1 : ℕ) / n) : Fin 3 → ℝ) (k j + 1) = 0 := by
    intro j
    simp only [hx]
    rw [mul_div_cancel₀ _ hn.ne', Nat.cast_add_one, add_sub_cancel_left, projIcc_right]
    exact fanPoint_one_add_one ρ _
  have hen : ∀ j : ℕ, (x j ((j : ℕ) / n) : Fin 3 → ℝ) (k j + 2) = 0 := by
    intro j
    simp only [hx]
    rw [mul_div_cancel₀ _ hn.ne', sub_self, projIcc_left]
    exact fanPoint_zero_add_two ρ _
  refine ⟨fun i => (i : ℝ) / n, x, ⟨by simp, ?_, fun i _ => ?_, fun j _ => (hxc j).continuousOn,
    fun j hj s hs' => ?_, fun j hj => h.not_isBoundarySide j (by omega),
    fun j hj => by rw [h.partner_eq j (by omega)], fun j _ => ?_, fun j hj => ?_⟩,
    fun i _ => ?_, ?_, ?_⟩
  · rw [hn1, div_self hn.ne']
  · gcongr
    simp
  · have hjn : j < n := by omega
    have hlam : n * s - j ∈ Icc (0 : ℝ) 1 := by
      obtain ⟨h1, h2⟩ := hs'
      rw [div_le_iff₀ hn] at h1
      rw [le_div_iff₀ hn] at h2
      push_cast at h2
      exact ⟨by linarith, by linarith⟩
    have e := h.eq_fanArc hρ hρ' hγ hjn hlam
    rw [show (j + (n * s - j)) / (n : ℝ) = s by field_simp; ring, fanArc_apply _ hρ hρ' _ hlam]
      at e
    rw [e]
    congr 1
    exact Subtype.ext (by simp only [hx, projIcc_of_mem _ hlam])
  · rw [add_two_add_two]
    exact hex j
  · rw [h.partner_eq j (by omega)]
    exact hen (j + 1)
  · exact (div_lt_div_iff_of_pos_right hn).2 (by push_cast; linarith)
  · simpa using hen 0
  · have := hex (n - 1)
    rwa [hn1, div_self hn.ne'] at this

end Fan

namespace IsFanPath

variable {n : ℕ} {a : ℕ → F} {k : ℕ → Fin 3} {z₀ z₁ z₂ : IdealRealization side}

/-- **The first end slides along the first side.** -/
theorem trans_left (hs : SideLeTwo side) {p : Path z₁ z₂} (hp : IsFanPath side n a k p.extend)
    (hb : IsBoundarySide side (a 0) (k 0)) {q : Path z₀ z₁} {w : ℝ → idealTriangle}
    (hw : ContinuousOn w (Icc 0 1)) (hw0 : ∀ s ∈ Icc (0 : ℝ) 1, (w s : Fin 3 → ℝ) (k 0 + 2) = 0)
    (hqw : ∀ s ∈ Icc (0 : ℝ) 1, q.extend s = mk side (a 0) (w s)) :
    IsFanPath side n a k (q.trans p).extend := by
  classical
  obtain ⟨t, x, h, hlt, hfirst, hlast⟩ := hp
  have hw1 : x 0 0 = w 1 := by
    refine (eq_of_mk_eq_mk_of_isBoundarySide hs (g := a 0) (hw0 1 (by simp)) hb ?_).2
    rw [← hqw 1 (by simp), q.extend_one, ← h.eq_mk 0 (Nat.zero_le _) 0
      ⟨h.start.le, (h.time_mem (i := 0 + 1) (by omega)).1⟩, p.extend_zero]
  set t' : ℕ → ℝ := fun i => if i = 0 then 0 else (1 + t i) / 2 with ht'
  set x' : ℕ → ℝ → idealTriangle := fun i s =>
    if i = 0 ∧ s ≤ 1 / 2 then w (2 * s) else x i (2 * s - 1) with hx'
  have ht1 : ∀ i, t' (i + 1) = (1 + t (i + 1)) / 2 := fun i => if_neg (Nat.succ_ne_zero i)
  have hhalf : ∀ i ≤ n - 1, (1 : ℝ) / 2 < t' (i + 1) := fun i hi => by
    have := IsCrossingChain.time_strict hlt (Nat.succ_pos i) (j := i + 1) (by omega)
    rw [h.start] at this
    rw [ht1]
    linarith
  refine ⟨t', x', ⟨rfl, ?_, fun i hi => ?_, fun i hi => ?_, fun i hi s hs' => ?_,
    h.not_isBoundarySide, h.face_eq, fun i hi => ?_, fun i hi => ?_⟩, fun i hi => ?_, ?_, ?_⟩
  · rw [ht1, h.finish]
    norm_num
  · rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact (show t' 0 ≤ 1 / 2 by norm_num [ht']).trans (hhalf 0 hi).le
    · rw [ht1, show t' i = (1 + t i) / 2 from if_neg hi0.ne']
      linarith [h.le i hi]
  · rcases Nat.eq_zero_or_pos i with rfl | hi0
    · have h1 : Icc (t' 0) (t' (0 + 1)) = Icc 0 (1 / 2) ∪ Icc (1 / 2) (t' 1) := by
        rw [Icc_union_Icc_eq_Icc (by norm_num) (hhalf 0 hi).le]
        simp [ht']
      rw [h1]
      refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
      · refine (hw.comp (f := fun s : ℝ => 2 * s)
        (by fun_prop) fun s hs' => ?_).congr
          fun s hs' => if_pos ⟨rfl, hs'.2⟩
        exact ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
      · refine ((h.continuousOn 0 hi).comp (f := fun s : ℝ => 2 * s - 1)
        (by fun_prop) fun s hs' => ?_).congr fun s hs' => ?_
        · have h2 := hs'.2
          rw [ht1] at h2
          refine ⟨by rw [h.start]; linarith [hs'.1], by linarith⟩
        · rcases hs'.1.eq_or_lt with e | e
          · simp only [hx', ← e, le_refl, and_self, if_true, Function.comp_apply]
            norm_num [hw1]
          · exact if_neg fun h' => absurd h'.2 (not_le.2 e)
    · refine ((h.continuousOn i hi).comp (f := fun s : ℝ => 2 * s - 1)
        (by fun_prop) fun s hs' => ?_).congr fun s _ => if_neg fun h' => hi0.ne' h'.1
      rw [ht1, show t' i = (1 + t i) / 2 from if_neg hi0.ne'] at hs'
      exact ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
  · rw [ht1] at hs'
    by_cases hlow : i = 0 ∧ s ≤ 1 / 2
    · obtain ⟨rfl, hs2⟩ := hlow
      have hs0 : 0 ≤ s := by simpa [ht'] using hs'.1
      rw [Path.extend_trans_of_le_half _ _ hs2, hqw _ ⟨by linarith, by linarith⟩]
      simp only [hx', and_self, hs2, if_true]
    · have hmem : 1 / 2 ≤ s ∧ t i ≤ 2 * s - 1 := by
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · have : 1 / 2 < s := not_le.1 fun e => hlow ⟨rfl, e⟩
          exact ⟨this.le, by rw [h.start]; linarith⟩
        · rw [show t' i = (1 + t i) / 2 from if_neg hi0.ne'] at hs'
          exact ⟨by linarith [hs'.1, (h.time_mem (i := i) (by omega)).1], by linarith [hs'.1]⟩
      rw [Path.extend_trans_of_half_le _ _ hmem.1, h.eq_mk i hi _ ⟨hmem.2, by linarith [hs'.2]⟩]
      simp only [hx', hlow, if_false]
  · have h2 := hhalf i (by omega)
    simp only [hx', not_le.2 h2, and_false, if_false]
    rw [ht1, show 2 * ((1 + t (i + 1)) / 2) - 1 = t (i + 1) by ring]
    exact h.exit_eq i hi
  · simp only [hx', Nat.succ_ne_zero, false_and, if_false]
    rw [ht1, show 2 * ((1 + t (i + 1)) / 2) - 1 = t (i + 1) by ring]
    exact h.enter_eq i hi
  · rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact (show t' 0 < 1 / 2 by norm_num [ht']).trans (hhalf 0 hi)
    · rw [ht1, show t' i = (1 + t i) / 2 from if_neg hi0.ne']
      linarith [hlt i hi]
  · simp only [hx', true_and, show (0 : ℝ) ≤ 1 / 2 by norm_num, if_true, mul_zero]
    exact hw0 0 (by simp)
  · simp only [hx', show ¬ ((1 : ℝ) ≤ 1 / 2) by norm_num, and_false, if_false]
    norm_num
    exact hlast

/-- **The last end slides along the last side.** -/
theorem trans_right (hs : SideLeTwo side) {p : Path z₀ z₁} (hp : IsFanPath side n a k p.extend)
    (hb : IsBoundarySide side (a (n - 1)) (k (n - 1) + 2)) {q : Path z₁ z₂}
    {w : ℝ → idealTriangle} (hw : ContinuousOn w (Icc 0 1))
    (hw0 : ∀ s ∈ Icc (0 : ℝ) 1, (w s : Fin 3 → ℝ) (k (n - 1) + 1) = 0)
    (hqw : ∀ s ∈ Icc (0 : ℝ) 1, q.extend s = mk side (a (n - 1)) (w s)) :
    IsFanPath side n a k (p.trans q).extend := by
  classical
  obtain ⟨t, x, h, hlt, hfirst, hlast⟩ := hp
  have hw1 : x (n - 1) 1 = w 0 := by
    refine (eq_of_mk_eq_mk_of_isBoundarySide hs (g := a (n - 1)) (k := k (n - 1) + 2)
      (x := w 0) (by rw [add_two_add_two]; exact hw0 0 (by simp)) hb ?_).2
    rw [← hqw 0 (by simp), q.extend_zero, ← h.eq_mk (n - 1) le_rfl 1
      ⟨(h.time_mem (i := n - 1) (by omega)).2, h.finish.ge⟩, p.extend_one]
  set t' : ℕ → ℝ := fun i => if i ≤ n - 1 then t i / 2 else 1 with ht'
  set x' : ℕ → ℝ → idealTriangle := fun i s =>
    if i = n - 1 ∧ 1 / 2 ≤ s then w (2 * s - 1) else x i (2 * s) with hx'
  have ht1 : ∀ i ≤ n - 1, t' i = t i / 2 := fun i hi => if_pos hi
  have htn : t' (n - 1 + 1) = 1 := if_neg (by omega)
  have hhalf : ∀ i ≤ n - 1, t' i < 1 / 2 := fun i hi => by
    have := IsCrossingChain.time_strict hlt (Nat.lt_succ_of_le hi) (j := n - 1 + 1) le_rfl
    rw [h.finish] at this
    rw [ht1 i hi]
    linarith
  refine ⟨t', x', ⟨?_, htn, fun i hi => ?_, fun i hi => ?_, fun i hi s hs' => ?_,
    h.not_isBoundarySide, h.face_eq, fun i hi => ?_, fun i hi => ?_⟩, fun i hi => ?_, ?_, ?_⟩
  · rw [ht1 0 (Nat.zero_le _), h.start, zero_div]
  · rcases hi.lt_or_eq with hi' | rfl
    · rw [ht1 i hi, ht1 (i + 1) (by omega)]
      linarith [h.le i hi]
    · rw [htn]
      linarith [hhalf _ hi]
  · rcases hi.lt_or_eq with hi' | rfl
    · refine ((h.continuousOn i hi).comp (f := fun s : ℝ => 2 * s)
        (by fun_prop) fun s hs' => ?_).congr fun s _ => if_neg fun h' => hi'.ne h'.1
      rw [ht1 i hi, ht1 (i + 1) (by omega)] at hs'
      exact ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
    · rw [htn, ← Icc_union_Icc_eq_Icc (hhalf _ le_rfl).le (by norm_num : (1 : ℝ) / 2 ≤ 1)]
      refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
      · refine ((h.continuousOn (n - 1) le_rfl).comp (f := fun s : ℝ => 2 * s)
        (by fun_prop) fun s hs' => ?_).congr fun s hs' => ?_
        · have h2 := hs'.1
          rw [ht1 _ le_rfl] at h2
          exact ⟨by linarith, by rw [h.finish]; linarith [hs'.2]⟩
        · rcases hs'.2.eq_or_lt with e | e
          · simp only [hx', e, le_refl, and_self, if_true, Function.comp_apply]
            norm_num [hw1]
          · exact if_neg fun h' => absurd h'.2 (not_le.2 e)
      · refine (hw.comp (f := fun s : ℝ => 2 * s - 1)
        (by fun_prop) fun s hs' => ?_).congr fun s hs' => if_pos ⟨rfl, hs'.1⟩
        exact ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
  · by_cases hhigh : i = n - 1 ∧ 1 / 2 ≤ s
    · obtain ⟨rfl, hs2⟩ := hhigh
      rw [htn] at hs'
      rw [Path.extend_trans_of_half_le _ _ hs2, hqw _ ⟨by linarith, by linarith [hs'.2]⟩]
      simp only [hx', and_self, hs2, if_true]
    · have hmem : s ≤ 1 / 2 ∧ 2 * s ≤ t (i + 1) := by
        rcases hi.lt_or_eq with hi' | rfl
        · rw [ht1 (i + 1) (by omega)] at hs'
          exact ⟨by linarith [hs'.2, (h.time_mem (i := i + 1) (by omega)).2], by linarith [hs'.2]⟩
        · have : s < 1 / 2 := not_le.1 fun e => hhigh ⟨rfl, e⟩
          exact ⟨this.le, by rw [h.finish]; linarith⟩
      rw [ht1 i hi] at hs'
      rw [Path.extend_trans_of_le_half _ _ hmem.1, h.eq_mk i hi _ ⟨by linarith [hs'.1], hmem.2⟩]
      simp only [hx', hhigh, if_false]
  · simp only [hx', hi.ne, false_and, if_false]
    rw [ht1 (i + 1) (by omega), show 2 * (t (i + 1) / 2) = t (i + 1) by ring]
    exact h.exit_eq i hi
  · have h2 := hhalf (i + 1) (by omega)
    simp only [hx', not_le.2 h2, and_false, if_false]
    rw [ht1 (i + 1) (by omega), show 2 * (t (i + 1) / 2) = t (i + 1) by ring]
    exact h.enter_eq i hi
  · rcases hi.lt_or_eq with hi' | rfl
    · rw [ht1 i hi, ht1 (i + 1) (by omega)]
      linarith [hlt i hi]
    · rw [htn]
      linarith [hhalf _ hi]
  · simp only [hx', show ¬ ((1 : ℝ) / 2 ≤ 0) by norm_num, and_false, if_false, mul_zero]
    exact hfirst
  · simp only [hx', show (1 : ℝ) / 2 ≤ 1 by norm_num, and_self, if_true]
    norm_num
    exact hw0 1 (by simp)

variable {γ γ' : ℝ → IdealRealization side}

/-- **Two paths around a fan with the same ends are homotopic with fixed ends.** -/
theorem homotopicRel (hs : SideLeTwo side) (h : IsFanPath side n a k γ)
    (h' : IsFanPath side n a k γ') (hb₀ : IsBoundarySide side (a 0) (k 0))
    (hb₁ : IsBoundarySide side (a (n - 1)) (k (n - 1) + 2)) (h0 : γ 0 = γ' 0) (h1 : γ 1 = γ' 1)
    {c c' : C(I, IdealRealization side)} (hc : ∀ s : I, c s = γ s) (hc' : ∀ s : I, c' s = γ' s) :
    c.HomotopicRel c' {0, 1} := by
  obtain ⟨t, x, hx, hlt, hfirst, hlast⟩ := h
  obtain ⟨t', x', hx', hlt', -, -⟩ := h'
  refine hx.homotopicRel hs hx' hlt hlt' ?_ ?_ hc hc'
  · refine (eq_of_mk_eq_mk_of_isBoundarySide hs (g := a 0) hfirst hb₀ ?_).2
    rw [← hx.eq_mk 0 (Nat.zero_le _) 0 ⟨hx.start.le, (hx.time_mem (i := 0 + 1) (by omega)).1⟩, h0,
      hx'.eq_mk 0 (Nat.zero_le _) 0 ⟨hx'.start.le, (hx'.time_mem (i := 0 + 1) (by omega)).1⟩]
  · refine (eq_of_mk_eq_mk_of_isBoundarySide hs (g := a (n - 1)) (k := k (n - 1) + 2)
      (x := x (n - 1) 1) (by rw [add_two_add_two]; exact hlast) hb₁ ?_).2
    rw [← hx.eq_mk (n - 1) le_rfl 1 ⟨(hx.time_mem (i := n - 1) (by omega)).2, hx.finish.ge⟩, h1,
      hx'.eq_mk (n - 1) le_rfl 1 ⟨(hx'.time_mem (i := n - 1) (by omega)).2, hx'.finish.ge⟩]

/-- **A homotopic path which does not turn back crosses the sides of the fan.** -/
theorem itinerary_eq (hs : SideLeTwo side) (h : IsFanPath side n a k γ)
    (hb₀ : IsBoundarySide side (a 0) (k 0))
    (hb₁ : IsBoundarySide side (a (n - 1)) (k (n - 1) + 2))
    (hpart : ∀ j, j + 1 < n → partner side (a j) (k j + 2) = (a (j + 1), k (j + 1)))
    {m : ℕ} {t' : ℕ → ℝ} {f' : ℕ → F} {k' : ℕ → Fin 3} {x' : ℕ → ℝ → idealTriangle}
    (h' : IsCrossingChain side γ' m t' f' k' x')
    (hturn : ∀ i, i + 1 < m → k' (i + 1) ≠ (partner side (f' i) (k' i)).2)
    (h0 : γ 0 = γ' 0) (h1 : γ 1 = γ' 1)
    {c c' : C(I, IdealRealization side)} (hc : ∀ s : I, c s = γ s) (hc' : ∀ s : I, c' s = γ' s)
    (hh : c.HomotopicRel c' {0, 1}) :
    m = n - 1 ∧ ∀ i < n - 1, (f' i, k' i) = (a i, k i + 2) := by
  obtain ⟨t, x, hx, hlt, hfirst, hlast⟩ := h
  have e0 := eq_of_mk_eq_mk_of_isBoundarySide hs hfirst hb₀ (g := f' 0) (y := x' 0 0) (by
    rw [← hx.eq_mk 0 (Nat.zero_le _) 0 ⟨hx.start.le, (hx.time_mem (i := 0 + 1) (by omega)).1⟩,
      h0, h'.eq_mk 0 (Nat.zero_le _) 0 ⟨h'.start.le, (h'.time_mem (i := 0 + 1) (by omega)).1⟩])
  have e1 := eq_of_mk_eq_mk_of_isBoundarySide hs (k := k (n - 1) + 2) (x := x (n - 1) 1)
    (by rw [add_two_add_two]; exact hlast) hb₁ (g := f' m) (y := x' m 1) (by
    rw [← hx.eq_mk (n - 1) le_rfl 1 ⟨(hx.time_mem (i := n - 1) (by omega)).2, hx.finish.ge⟩, h1,
      h'.eq_mk m le_rfl 1 ⟨(h'.time_mem (i := m) (by omega)).2, h'.finish.ge⟩])
  have hturn0 : ∀ i, i + 1 < n - 1 →
      k (i + 1) + 2 ≠ (partner side (a i) (k i + 2)).2 := fun i hi => by
    rw [hpart i (by omega)]
    simp
  obtain ⟨hn, hall⟩ := hx.eq_of_homotopicRel hs h' e0 e1 hc hc' hh hturn0 hturn
  exact ⟨hn.symm, fun i hi => (hall i hi).symm⟩

end IsFanPath

end Surface.IdealRealization
