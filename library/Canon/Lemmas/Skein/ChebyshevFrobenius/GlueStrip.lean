/-
Gluing pieces of a strip which agree on windows.
-/
import Canon.Lemmas.Analysis.SmoothReparam

/-!
# Gluing pieces of a strip which agree on windows

A band which runs through several charts is given piece by piece: each piece is a smooth map
of the plane of the parameters `(t, s)`, and two consecutive pieces agree on a *window*
`a' < t < b'`, `|s| < r`.  This file glues such pieces into one smooth map, without any
definition by cases: with a smooth step `u` from `0` to `1` inside the window, the glue of `P`
and `Q` is `P + u • (Q - P)`.  It is smooth because `P` and `Q` are, and near every point with
`|s| < r` it coincides with `P` (before the end of the window) or with `Q` (after the beginning
of the window), so that derivatives and images are read off the pieces.

## Main definitions and statements

* `Skein.KCF.glueStrip a b P Q`: the glue of two pieces, with the step from `a` to `b`.
* `Skein.KCF.glueStrip_eq_left`, `Skein.KCF.glueStrip_eq_right`: the glue coincides with the
  pieces.
* `Skein.KCF.glueSeq a b P k`: the glue of the pieces `P 0`, …, `P k`.
* `Skein.KCF.IsGlueData`: consecutive pieces agree on increasing windows.
* `Skein.KCF.IsGlueData.glueSeq_eq`, `Skein.KCF.IsGlueData.glueSeq_eventuallyEq`: in the `j`-th
  zone, from the beginning of the window before it to the end of the window after it, the glue
  is the piece `P j`.
-/

open Set SmoothReparam Filter
open scoped ContDiff Topology

noncomputable section

namespace Skein.KCF

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### Two pieces -/

/-- The glue of two maps of the plane of the parameters `(t, s)`: the map `P` for `t ≤ a`, the
map `Q` for `b ≤ t`, and in between the combination `P + u • (Q - P)` with a smooth step `u`;
where `P` and `Q` agree it is their common value. -/
def glueStrip (a b : ℝ) (P Q : ℝ × ℝ → F) (q : ℝ × ℝ) : F :=
  P q + step a b q.1 • (Q q - P q)

section Two

variable {a b a' b' r : ℝ} {P Q : ℝ × ℝ → F} {q : ℝ × ℝ}

theorem glueStrip_of_le (hab : a < b) (hq : q.1 ≤ a) : glueStrip a b P Q q = P q := by
  rw [glueStrip, step_of_le hab hq, zero_smul, add_zero]

theorem glueStrip_of_ge (hab : a < b) (hq : b ≤ q.1) : glueStrip a b P Q q = Q q := by
  rw [glueStrip, step_of_ge hab hq, one_smul, add_sub_cancel]

theorem glueStrip_of_eq (h : P q = Q q) : glueStrip a b P Q q = P q := by
  rw [glueStrip, h, sub_self, smul_zero, add_zero]

theorem contDiff_glueStrip {n : ℕ∞} (a b : ℝ) (hP : ContDiff ℝ n P) (hQ : ContDiff ℝ n Q) :
    ContDiff ℝ n (glueStrip a b P Q) := by
  have h1 : ContDiff ℝ n fun q : ℝ × ℝ => step a b q.1 :=
    ((contDiff_step a b).of_le (by exact_mod_cast le_top)).comp contDiff_fst
  exact hP.add (h1.smul (hQ.sub hP))

/-- Before the end of a window on which the two pieces agree, the glue is the first piece. -/
theorem glueStrip_eq_left (hab : a < b) (hPQ : EqOn P Q (Ioo a' b' ×ˢ Ioo (-r) r)) (ha : a' < a)
    (h1 : q.1 < b') (h2 : |q.2| < r) : glueStrip a b P Q q = P q := by
  rcases le_or_gt q.1 a with h | h
  · exact glueStrip_of_le hab h
  · exact glueStrip_of_eq (hPQ ⟨⟨ha.trans h, h1⟩, abs_lt.1 h2⟩)

/-- After the beginning of a window on which the two pieces agree, the glue is the second
piece. -/
theorem glueStrip_eq_right (hab : a < b) (hPQ : EqOn P Q (Ioo a' b' ×ˢ Ioo (-r) r)) (hb : b < b')
    (h1 : a' < q.1) (h2 : |q.2| < r) : glueStrip a b P Q q = Q q := by
  rcases le_or_gt b q.1 with h | h
  · exact glueStrip_of_ge hab h
  · have h' := hPQ ⟨⟨h1, h.trans hb⟩, abs_lt.1 h2⟩
    rw [glueStrip_of_eq h', h']

end Two

/-! ### Finitely many pieces -/

/-- The glue of the pieces `P 0`, …, `P k`: the `j`-th step, from `a j` to `b j`, passes from
the piece `P j` to the piece `P (j + 1)`. -/
def glueSeq (a b : ℕ → ℝ) (P : ℕ → ℝ × ℝ → F) : ℕ → ℝ × ℝ → F
  | 0 => P 0
  | k + 1 => glueStrip (a k) (b k) (glueSeq a b P k) (P (k + 1))

@[simp]
theorem glueSeq_zero (a b : ℕ → ℝ) (P : ℕ → ℝ × ℝ → F) : glueSeq a b P 0 = P 0 := rfl

theorem glueSeq_succ (a b : ℕ → ℝ) (P : ℕ → ℝ × ℝ → F) (k : ℕ) :
    glueSeq a b P (k + 1) = glueStrip (a k) (b k) (glueSeq a b P k) (P (k + 1)) := rfl

/-- Glue data for the pieces `P 0`, …, `P k`: for `j < k` the pieces `P j` and `P (j + 1)`
agree on the window `a' j < t < b' j`, `|s| < r`, which contains the step `[a j, b j]`, and the
windows follow each other along the line. -/
structure IsGlueData (a b a' b' : ℕ → ℝ) (r : ℝ) (P : ℕ → ℝ × ℝ → F) (k : ℕ) : Prop where
  lt_a : ∀ j < k, a' j < a j
  a_lt_b : ∀ j < k, a j < b j
  b_lt : ∀ j < k, b j < b' j
  le_succ : ∀ j, j + 1 < k → b' j ≤ a' (j + 1)
  eqOn : ∀ j < k, EqOn (P j) (P (j + 1)) (Ioo (a' j) (b' j) ×ˢ Ioo (-r) r)

namespace IsGlueData

variable {a b a' b' : ℕ → ℝ} {r : ℝ} {P : ℕ → ℝ × ℝ → F} {k : ℕ}

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- Glue data for `k + 1` steps restrict to glue data for `k` steps. -/
theorem of_succ (h : IsGlueData a b a' b' r P (k + 1)) : IsGlueData a b a' b' r P k where
  lt_a j hj := h.lt_a j (by omega)
  a_lt_b j hj := h.a_lt_b j (by omega)
  b_lt j hj := h.b_lt j (by omega)
  le_succ j hj := h.le_succ j (by omega)
  eqOn j hj := h.eqOn j (by omega)

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem lt_window (h : IsGlueData a b a' b' r P k) {j : ℕ} (hj : j < k) : a' j < b' j :=
  ((h.lt_a j hj).trans (h.a_lt_b j hj)).trans (h.b_lt j hj)

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- The ends of the windows increase. -/
theorem b'_le (h : IsGlueData a b a' b' r P k) {i j : ℕ} (hij : i ≤ j) (hj : j < k) :
    b' i ≤ b' j := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact le_rfl
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h' | h'
    · exact ((ih (by omega) (by omega)).trans (h.le_succ j hj)).trans
        (h.lt_window hj).le
    · obtain rfl : i = j + 1 := by omega
      exact le_rfl

/-- **The glue is the `j`-th piece in the `j`-th zone**: after the beginning of the window
before the piece (if any) and before the end of the window after it (if any). -/
theorem glueSeq_eq (h : IsGlueData a b a' b' r P k) {j : ℕ} (hj : j ≤ k) {q : ℝ × ℝ}
    (hs : |q.2| < r) (h1 : ∀ i, i + 1 = j → a' i < q.1) (h2 : j < k → q.1 < b' j) :
    glueSeq a b P k q = P j q := by
  induction k generalizing j q with
  | zero =>
    obtain rfl : j = 0 := by omega
    rfl
  | succ k ih =>
    have hk := h.of_succ
    -- the glue of the first pieces agrees with the last piece on the last window
    have hE : EqOn (glueSeq a b P k) (P (k + 1)) (Ioo (a' k) (b' k) ×ˢ Ioo (-r) r) := by
      intro p hp
      rw [ih hk le_rfl (abs_lt.2 hp.2) (fun i hi => ?_) (fun hlt => absurd hlt (lt_irrefl k))]
      · exact h.eqOn k (by omega) hp
      · subst hi
        exact ((h.lt_window (by omega)).trans_le (h.le_succ i (by omega))).trans hp.1.1
    rw [glueSeq_succ]
    rcases Nat.lt_or_ge j (k + 1) with hjk | hjk
    · have hq : q.1 < b' k := (h2 hjk).trans_le (h.b'_le (by omega) (by omega))
      rw [glueStrip_eq_left (h.a_lt_b k (by omega)) hE (h.lt_a k (by omega)) hq hs]
      exact ih hk (by omega) hs h1 fun hlt => h2 (by omega)
    · obtain rfl : j = k + 1 := by omega
      exact glueStrip_eq_right (h.a_lt_b k (by omega)) hE (h.b_lt k (by omega)) (h1 k rfl) hs

/-- Near every point of the `j`-th zone the glue is the `j`-th piece. -/
theorem glueSeq_eventuallyEq (h : IsGlueData a b a' b' r P k) {j : ℕ} (hj : j ≤ k) {q : ℝ × ℝ}
    (hs : |q.2| < r) (h1 : ∀ i, i + 1 = j → a' i < q.1) (h2 : j < k → q.1 < b' j) :
    glueSeq a b P k =ᶠ[𝓝 q] P j := by
  have e0 : ∀ᶠ p : ℝ × ℝ in 𝓝 q, |p.2| < r :=
    (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds hs
  have e1 : ∀ᶠ p : ℝ × ℝ in 𝓝 q, ∀ i, i + 1 = j → a' i < p.1 := by
    rcases j with _ | j'
    · exact Filter.Eventually.of_forall fun p i hi => absurd hi (by omega)
    · filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds (h1 j' rfl)]
        with p hp i hi
      obtain rfl : i = j' := by omega
      exact hp
  have e2 : ∀ᶠ p : ℝ × ℝ in 𝓝 q, j < k → p.1 < b' j := by
    by_cases hjk : j < k
    · filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds (h2 hjk)] with p hp _
      exact hp
    · exact Filter.Eventually.of_forall fun p hlt => absurd hlt hjk
  filter_upwards [e0, e1, e2] with p hp0 hp1 hp2
  exact h.glueSeq_eq hj hp0 hp1 hp2

end IsGlueData

theorem contDiff_glueSeq {n : ℕ∞} (a b : ℕ → ℝ) {P : ℕ → ℝ × ℝ → F} {k : ℕ}
    (hP : ∀ j ≤ k, ContDiff ℝ n (P j)) : ContDiff ℝ n (glueSeq a b P k) := by
  induction k with
  | zero => exact hP 0 le_rfl
  | succ k ih =>
    exact contDiff_glueStrip _ _ (ih fun j hj => hP j (by omega)) (hP (k + 1) le_rfl)

end Skein.KCF
