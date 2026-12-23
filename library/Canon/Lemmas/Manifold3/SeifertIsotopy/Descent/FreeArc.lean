/-
A level periodic line leaves an arc free across each strip.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.FreePath
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.LevelIn
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Strips
import Canon.Lemmas.Topology.ArcInPath

/-!
# The free arc

Let a simple periodic line off the spots be level relative to a winding `d` in the strips of one
part and cross one of them. In a strip each point of its translates has the level of the last
side time. Those of level at least zero and the others form two closed sets, so a path from the
spot on the left at height zero to that on the right at height `d` misses both; an arc in it is
disjoint from its translates, the crossing being between.

## Main results

* `Manifold3.SeifertIsotopy.exists_free_arc`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Topology Filter Complex

noncomputable section

namespace Manifold3.SeifertIsotopy

open BandCoord

/-- The coordinates of a point of the lattice are unique. -/
theorem lattice_inj {a b c e : ℤ} (h : (a : ℂ) + b * I = c + e * I) : a = c ∧ b = e := by
  constructor
  · exact_mod_cast (by simpa using congrArg Complex.re h : (a : ℝ) = c)
  · exact_mod_cast (by simpa using congrArg Complex.im h : (b : ℝ) = e)

/-- The strip `0 ≤ re ≤ 1` put onto the first strip of part `i`. -/
def cellPt (i : Fin 3) (w : ℂ) : ℂ :=
  ((parity i : ℝ) / 2 : ℝ) + ((w.re / 2 : ℝ) : ℂ) + (w.im : ℂ) * I

@[simp] theorem cellPt_re (i : Fin 3) (w : ℂ) :
    (cellPt i w).re = (parity i : ℝ) / 2 + w.re / 2 := by simp [cellPt]

@[simp] theorem cellPt_im (i : Fin 3) (w : ℂ) : (cellPt i w).im = w.im := by simp [cellPt]

theorem continuous_cellPt (i : Fin 3) : Continuous (cellPt i) := by
  unfold cellPt
  fun_prop

theorem cellPt_add_int (i : Fin 3) (w : ℂ) (n : ℤ) :
    cellPt i (w + (n : ℂ) * I) = cellPt i w + (n : ℂ) * I :=
  Complex.ext (by simp) (by simp)

theorem cellPt_injective (i : Fin 3) : Injective (cellPt i) := fun v w h => by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp at hr hi
  exact Complex.ext hr hi

/-- The level of the translate by `(m, n)` of a time of a line in the first strip of part `i`. -/
def cellLevel (i : Fin 3) (d : ℤ) (g : ℝ → ℂ) (m n : ℤ) (t : ℝ) : ℝ :=
  sideLevel d (parity i - 2 * m) (g (IsLevelIn.lastSide (parity i - 2 * m) g t)) + n

theorem translate_mem_cell_iff (i : Fin 3) (g : ℝ → ℂ) (m n : ℤ) (t : ℝ) :
    g t + (m + n * I) ∈ spotStrip (parity i) ↔ g t ∈ spotStrip (parity i - 2 * m) := by
  conv_lhs => rw [show parity i = parity i - 2 * m + 2 * m by ring]
  exact add_mem_spotStrip_iff _ m n _

theorem lastSide_add_one {p q : ℤ} {g : ℝ → ℂ} (hper : ∀ t, g (t + 1) = g t + (p + q * I))
    (k : ℤ) {t : ℝ} (hne : ∃ u ≤ t, g u ∈ stripSides (k - 2 * p)) :
    IsLevelIn.lastSide k g (t + 1) = IsLevelIn.lastSide (k - 2 * p) g t + 1 := by
  unfold IsLevelIn.lastSide
  have hiff : ∀ u, g (u + 1) ∈ stripSides k ↔ g u ∈ stripSides (k - 2 * p) := fun u => by
    rw [hper]
    conv_lhs => rw [show k = k - 2 * p + 2 * p by ring]
    exact add_mem_stripSides_iff _ p q _
  set Q := {u | u ≤ t ∧ g u ∈ stripSides (k - 2 * p)}
  have hset : {u | u ≤ t + 1 ∧ g u ∈ stripSides k} = (fun u => u + 1) '' Q := by
    ext u
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨u - 1, ⟨by linarith, (hiff _).1 (by simpa using h')⟩, by ring⟩
    · rintro ⟨w, ⟨h, h'⟩, rfl⟩
      exact ⟨by linarith, (hiff _).2 h'⟩
  rw [hset]
  exact (Monotone.map_csSup_of_continuousAt (f := fun u : ℝ => u + 1) (by fun_prop)
    (fun a b h => by simpa using h) hne ⟨t, fun u hu => hu.1⟩).symm

/-- **The free arc.** -/
theorem exists_free_arc {i : Fin 3} (hi : i ≠ 0) {d p q : ℤ} (hp : p ≠ 0) {g : ℝ → ℂ}
    (hg : Continuous g) (hper : ∀ t, g (t + 1) = g t + (p + q * I))
    (hsimple : ∀ s t, ∀ m n : ℤ, g t = g s + (m + n * I) → ∃ j : ℤ, t = s + j)
    (hoff : ∀ t, g t ∉ spots) (hlev : ∀ k, stripPart k = i → IsLevelIn d k g)
    (hpass : ∃ k, stripPart k = i ∧ ∃ a b : ℝ, a < b ∧
      ((g a).re = (k : ℝ) / 2 ∧ (g b).re = ((k : ℝ) + 1) / 2 ∨
        (g a).re = ((k : ℝ) + 1) / 2 ∧ (g b).re = (k : ℝ) / 2) ∧
      ∀ u ∈ Ioo a b, (g u).re ∈ Ioo ((k : ℝ) / 2) ((k + 1) / 2)) :
    ∃ l : ℝ → ℂ, IsStripArc l ∧ l 0 = 0 ∧ l 1 = 1 + (d : ℂ) * I ∧
      (∀ n : ℤ, n ≠ 0 → ∀ t ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Ioo (0 : ℝ) 1, l t ≠ stripShift n l s) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, ∀ m n : ℤ, g s + (m + n * I) ≠ cellPt i (l t) := by
  classical
  set k₀ := parity i
  have hpart : ∀ m : ℤ, stripPart (k₀ - 2 * m) = i := fun m =>
    (stripPart_eq_iff hi _).2 ⟨-m, by ring⟩
  -- the line keeps to a band along its period
  obtain ⟨C, hC⟩ : ∃ C, ∀ t, ‖g t - (t : ℂ) * (p + q * I)‖ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (f := fun t : ℝ => g t - (t : ℂ) * (p + q * I)) (by fun_prop)
    refine ⟨C, fun t => ?_⟩
    have hP : Periodic (fun t : ℝ => g t - (t : ℂ) * (p + q * I)) 1 := fun t => by
      simp only [hper, ofReal_add, ofReal_one]
      ring
    obtain ⟨s, hs, hse⟩ := hP.exists_mem_Ico₀ one_pos t
    exact (congrArg norm hse).le.trans (hC s (Ico_subset_Icc_self hs))
  have hbre : ∀ t, |(g t).re - t * p| ≤ C := fun t =>
    ((le_of_eq (by simp)).trans (abs_re_le_norm _)).trans (hC t)
  have hbim : ∀ t, |(g t).im - t * q| ≤ C := fun t =>
    ((le_of_eq (by simp)).trans (abs_im_le_norm _)).trans (hC t)
  have hp1 : (1 : ℝ) ≤ |(p : ℝ)| := by exact_mod_cast Int.one_le_abs hp
  have hout : ∀ k : ℤ, ∀ s, ∃ u ≤ s, g u ∉ spotStrip k := by
    intro k s
    refine ⟨min s (-(|(k : ℝ)| + C + 2)), min_le_left _ _, fun h => ?_⟩
    set u := min s (-(|(k : ℝ)| + C + 2))
    have hu : |(k : ℝ)| + C + 2 ≤ |u| := by
      have h1 : u ≤ -(|(k : ℝ)| + C + 2) := min_le_right _ _
      linarith [neg_le_abs u]
    have h1 : |(g u).re| ≤ |(k : ℝ)| + 1 := by
      rw [abs_le]
      constructor <;> linarith [h.1, h.2, neg_abs_le (k : ℝ), le_abs_self (k : ℝ)]
    have h3 : |u * p| ≤ |(k : ℝ)| + 1 + C := by
      have := abs_sub_abs_le_abs_sub (u * (p : ℝ)) (g u).re
      rw [abs_sub_comm] at this
      linarith [hbre u]
    rw [abs_mul] at h3
    have h4 := mul_le_mul_of_nonneg_left hp1 (abs_nonneg u)
    linarith
  set lam := cellLevel i d g
  have hspec : ∀ (m n : ℤ) t, g t + (m + n * I) ∈ spotStrip k₀ →
      IsLevelIn.lastSide (parity i - 2 * m) g t ≤ t ∧
      g (IsLevelIn.lastSide (parity i - 2 * m) g t) ∈ stripSides (parity i - 2 * m) ∧
      MapsTo g (Icc (IsLevelIn.lastSide (parity i - 2 * m) g t) t)
        (spotStrip (parity i - 2 * m)) := fun m n t h =>
    IsLevelIn.lastSide_spec hg ((translate_mem_cell_iff i g m n t).1 h) (hout _ t)
  -- levels are near the heights
  set T₀ : ℝ := 2 * C + 1
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = T₀ * |(q : ℝ)| + 2 * C + 1 + |(d : ℝ)| := ⟨_, rfl⟩
  have hnear : ∀ (m n : ℤ) t, g t + (m + n * I) ∈ spotStrip k₀ →
      |(g t).im + n - lam m n t| ≤ B := by
    intro m n t h
    obtain ⟨hu, hus, hum⟩ := hspec m n t h
    set u := IsLevelIn.lastSide (parity i - 2 * m) g t
    have a := hum (right_mem_Icc.2 hu)
    have b := hum (left_mem_Icc.2 hu)
    have hd' : |(g t).re - (g u).re| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
    have hlen : |t - u| ≤ T₀ := by
      have h3 : |(t - u) * p| ≤ 2 * C + 1 := by
        have e : (t - u) * (p : ℝ) = (t * p - (g t).re) + ((g t).re - (g u).re) + ((g u).re - u * p) :=
          by ring
        rw [e]
        refine (abs_add_three _ _ _).trans ?_
        rw [abs_sub_comm (t * (p : ℝ))]
        linarith [hbre t, hbre u]
      rw [abs_mul] at h3
      have h4 := mul_le_mul_of_nonneg_left hp1 (abs_nonneg (t - u))
      linarith
    have him : |(g t).im - (g u).im| ≤ T₀ * |(q : ℝ)| + 2 * C := by
      have e : (g t).im - (g u).im = ((g t).im - t * q) + (t - u) * q + (u * q - (g u).im) := by ring
      rw [e]
      refine (abs_add_three _ _ _).trans ?_
      rw [abs_sub_comm (u * (q : ℝ)), abs_mul]
      nlinarith [hbim t, hbim u, mul_le_mul_of_nonneg_right hlen (abs_nonneg (q : ℝ))]
    have hX : |2 * (g u).re - ((parity i - 2 * m : ℤ) : ℝ)| ≤ 1 := by
      rcases hus with e | e <;> rw [e, abs_le] <;> constructor <;> linarith
    have hdX := mul_le_mul_of_nonneg_left hX (abs_nonneg (d : ℝ))
    rw [← abs_mul, mul_one] at hdX
    simp only [lam, cellLevel, sideLevel]
    rw [abs_le] at him hdX ⊢
    constructor <;> linarith [Int.floor_le (g u).im, Int.lt_floor_add_one (g u).im]
  have hperlev : ∀ (m n : ℤ) t, g (t + 1) + (m + n * I) ∈ spotStrip k₀ →
      lam m n (t + 1) = lam (m + p) (n + q) t := by
    intro m n t h
    have h' : g t + (((m + p : ℤ) : ℂ) + ((n + q : ℤ) : ℂ) * I) ∈ spotStrip k₀ := by
      rw [show g t + (((m + p : ℤ) : ℂ) + ((n + q : ℤ) : ℂ) * I) = g (t + 1) + (m + n * I) by
        rw [hper]; push_cast; ring]
      exact h
    obtain ⟨hu, hus, -⟩ := hspec _ _ t h'
    rw [show parity i - 2 * (m + p) = parity i - 2 * m - 2 * p by ring] at hu hus
    simp only [lam, cellLevel, lastSide_add_one hper _ ⟨_, hu, hus⟩, hper,
      show parity i - 2 * m - 2 * p = parity i - 2 * (m + p) by ring]
    conv_lhs => arg 1; arg 2; rw [show parity i - 2 * m = parity i - 2 * (m + p) + 2 * p by ring]
    rw [sideLevel_add]
    push_cast
    ring
  have hperN : ∀ (j : ℕ) (m n : ℤ) t, g (t + j) + (m + n * I) ∈ spotStrip k₀ →
      g (t + j) + (m + n * I) = g t + (((m + j * p : ℤ) : ℂ) + ((n + j * q : ℤ) : ℂ) * I) ∧
      lam m n (t + j) = lam (m + j * p) (n + j * q) t := by
    intro j
    induction j with
    | zero => intro m n t _; simp
    | succ j ih =>
      intro m n t h
      have e : t + (j + 1 : ℕ) = t + j + 1 := by push_cast; ring
      rw [e] at h ⊢
      have e2 : g (t + j + 1) + (m + n * I) =
          g (t + j) + (((m + p : ℤ) : ℂ) + ((n + q : ℤ) : ℂ) * I) := by
        rw [hper]; push_cast; ring
      rw [e2] at h
      obtain ⟨i1, i2⟩ := ih _ _ t h
      rw [e2, i1, hperlev m n (t + j) (e2 ▸ h), i2,
        show m + p + j * p = m + ((j + 1 : ℕ) : ℤ) * p by push_cast; ring,
        show n + q + j * q = n + ((j + 1 : ℕ) : ℤ) * q by push_cast; ring]
      exact ⟨rfl, rfl⟩
  have hunique : ∀ (m n m' n' : ℤ) t t', g t + (m + n * I) ∈ spotStrip k₀ →
      g t + (m + n * I) = g t' + (m' + n' * I) → lam m n t = lam m' n' t' := by
    intro m n m' n' t t' h e
    obtain ⟨j, hj⟩ := hsimple t t' (m - m') (n - n') (by push_cast; linear_combination -e)
    rcases le_total 0 j with hj0 | hj0
    · obtain ⟨J, rfl⟩ := Int.eq_ofNat_of_zero_le hj0
      obtain ⟨i1, i2⟩ := hperN J m' n' t (by
        rw [show t + (J : ℝ) = t' by rw [hj]; simp]
        exact e ▸ h)
      rw [show t + (J : ℝ) = t' by rw [hj]; simp] at i1 i2
      have e' := e.trans i1
      obtain ⟨rfl, rfl⟩ := lattice_inj (add_left_cancel e')
      exact i2.symm
    · obtain ⟨J, hJ⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 hj0)
      have ht : t' + (J : ℝ) = t := by
        have : ((-j : ℤ) : ℝ) = (J : ℝ) := by exact_mod_cast hJ
        rw [hj, ← this]; push_cast; ring
      obtain ⟨i1, i2⟩ := hperN J m n t' (by rw [ht]; exact h)
      rw [ht] at i1 i2
      obtain ⟨rfl, rfl⟩ := lattice_inj (add_left_cancel (e.symm.trans i1))
      exact i2
  -- the passage in the first strip, from the left above zero
  obtain ⟨kF, hkF, a, b, hab, hends, hin⟩ := hpass
  obtain ⟨mF, hmF⟩ : ∃ mF : ℤ, kF = k₀ - 2 * mF := by
    obtain ⟨m, hm⟩ := (stripPart_eq_iff hi _).1 hkF
    exact ⟨-m, by rw [hm]; ring⟩
  obtain ⟨F, y₀, hF, hy₀, hy₁, hFC⟩ : ∃ (F : ℝ → ℂ) (y₀ : ℝ), IsStripArc F ∧ y₀ ∈ Ioo (0 : ℝ) 1 ∧
      (F 0).im = y₀ ∧ ∀ s, ∃ t, ∃ n : ℤ, cellPt i (F s) = g t + (mF + n * I) := by
    obtain ⟨u, v, hu, hv, huv, hre⟩ : ∃ u v : ℝ, (g u).re = (kF : ℝ) / 2 ∧
        (g v).re = ((kF : ℝ) + 1) / 2 ∧ u ≠ v ∧
        ∀ s ∈ Ioo (0 : ℝ) 1, (g (u + (v - u) * s)).re ∈ Ioo ((kF : ℝ) / 2) ((kF + 1) / 2) := by
      rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨a, b, h1, h2, hab.ne, fun s hs => hin _ ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩⟩
      · exact ⟨b, a, h2, h1, hab.ne', fun s hs => hin _ ⟨by nlinarith [hs.2], by nlinarith [hs.1]⟩⟩
    set n : ℤ := -⌊(g u).im⌋
    set F : ℝ → ℂ := fun s => ((2 * (g (u + (v - u) * s)).re - kF : ℝ) : ℂ) +
      (((g (u + (v - u) * s)).im + n : ℝ) : ℂ) * I
    have hFe : ∀ s, cellPt i (F s) = g (u + (v - u) * s) + (mF + n * I) := fun s => by
      have : (kF : ℝ) = (k₀ : ℝ) - 2 * mF := by rw [hmF]; push_cast; ring
      apply Complex.ext <;> simp [F, k₀, this] <;> ring
    refine ⟨F, (F 0).im, ⟨by fun_prop, fun s hs t ht h => ?_, by simp [F, hu]; ring,
      by simp [F, hv]; ring, fun s hs => ?_⟩, ?_, rfl, fun s => ⟨_, n, hFe s⟩⟩
    · have h' := congrArg (cellPt i) h
      rw [hFe, hFe] at h'
      obtain ⟨j, hj⟩ := hsimple (u + (v - u) * s) (u + (v - u) * t) 0 0
        (by simpa using (add_right_cancel h').symm)
      by_contra hne
      have hj0 : j ≠ 0 := by
        rintro rfl
        simp only [Int.cast_zero, add_zero, add_right_inj] at hj
        exact hne (mul_left_cancel₀ (sub_ne_zero.2 huv.symm) hj).symm
      -- equal points have one period between them, so not in one strip
      have e1 := congrArg Complex.re (add_right_cancel h')
      have hP : ∀ (j : ℤ) x, (g (x + j)).re = (g x).re + j * p := by
        have hP : Periodic (fun x : ℝ => (g x).re - x * p) 1 := fun x => by simp [hper]; ring
        intro j x
        have := hP.int_mul j x
        simp only [mul_one] at this
        linarith
      rw [hj, hP] at e1
      have : (j : ℝ) * p ≠ 0 := mul_ne_zero (Int.cast_ne_zero.2 hj0) (Int.cast_ne_zero.2 hp)
      exact this (by linarith)
    · have := hre s hs
      simp only [F, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, sub_zero,
        add_zero]
      constructor <;> linarith [this.1, this.2]
    · have hne := im_ne_intCast_of_side (k := kF) (Or.inl hu) (hoff u) ⌊(g u).im⌋
      simp only [F, n, mul_zero, add_zero, add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re,
        mul_one, zero_add, Int.cast_neg]
      exact ⟨by linarith [lt_of_le_of_ne (Int.floor_le (g u).im) hne.symm],
        by linarith [Int.lt_floor_add_one (g u).im]⟩
  -- the window
  obtain ⟨N, hN⟩ : ∃ N : ℝ, B + |(d : ℝ)| + 2 ≤ N := ⟨_, le_rfl⟩
  set R : Set ℂ := Icc (0 : ℝ) 1 ×ℂ Icc (-N) N with hRdef
  have hRc : Convex ℝ R :=
    ((convex_Icc (0 : ℝ) 1).linear_preimage reLm).inter ((convex_Icc (-N) N).linear_preimage imLm)
  have hRk : IsCompact R := isCompact_Icc.reProdIm isCompact_Icc
  have hcell : ∀ {w : ℂ}, w ∈ R → cellPt i w ∈ spotStrip k₀ := fun {w} hw => by
    obtain ⟨⟨h1, h2⟩, -⟩ := hw
    simp only [spotStrip, mem_setOf_eq, cellPt_re, mem_Icc, k₀]
    constructor <;> linarith
  set U : Set ℂ := {w ∈ R | ∃ (m n : ℤ) (t : ℝ), cellPt i w = g t + (m + n * I) ∧ 0 ≤ lam m n t}
  set V : Set ℂ := {w ∈ R | ∃ (m n : ℤ) (t : ℝ), cellPt i w = g t + (m + n * I) ∧ lam m n t < 0}
  have hUV : Disjoint U V := disjoint_left.2 fun w ⟨hw, m, n, t, e, hl⟩ ⟨_, m', n', t', e', hl'⟩ =>
    hl'.not_ge (hl.trans (hunique m n m' n' t t' (e ▸ hcell hw) (e.symm.trans e')).le)
  -- finitely many translates reach the window
  obtain ⟨Z, hZ⟩ : ∃ Z : ℤ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ m n : ℤ, ∀ w ∈ R,
      cellPt i w = g t + (m + n * I) → m ∈ Icc (-Z) Z ∧ n ∈ Icc (-Z) Z := by
    obtain ⟨G, hG⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hg.continuousOn
    refine ⟨⌈G + N + |(k₀ : ℝ)| + 1⌉, fun t ht m n w hw e => ?_⟩
    have hr := congrArg Complex.re e
    have him := congrArg Complex.im e
    simp at hr him
    have g1 := abs_le.1 ((abs_re_le_norm _).trans (hG t ht))
    have g2 := abs_le.1 ((abs_im_le_norm _).trans (hG t ht))
    obtain ⟨⟨w1, w2⟩, w3, w4⟩ := hw
    have hk := abs_le.1 (le_refl |(k₀ : ℝ)|)
    have hc := Int.le_ceil (G + N + |(k₀ : ℝ)| + 1)
    have h1 : |(m : ℝ)| ≤ (⌈G + N + |(k₀ : ℝ)| + 1⌉ : ℝ) := by
      rw [abs_le]
      constructor <;> linarith
    have h2 : |(n : ℝ)| ≤ (⌈G + N + |(k₀ : ℝ)| + 1⌉ : ℝ) := by
      rw [abs_le]
      constructor <;> linarith
    rw [← Int.cast_abs, Int.cast_le, abs_le] at h1 h2
    exact ⟨h1, h2⟩
  have hnorm : ∀ w ∈ R, ∀ (m n : ℤ) t, cellPt i w = g t + (m + n * I) →
      ∃ m' n' : ℤ, ∃ t' ∈ Icc (0 : ℝ) 1, cellPt i w = g t' + (m' + n' * I) := by
    intro w _ m n t e
    have hP : Periodic (fun x : ℝ => g x - (x : ℂ) * (p + q * I)) 1 := fun x => by
      simp only [hper, ofReal_add, ofReal_one]; ring
    have := hP.sub_int_mul_eq ⌊t⌋ (x := t)
    simp only [mul_one, Int.self_sub_floor] at this
    refine ⟨m + ⌊t⌋ * p, n + ⌊t⌋ * q, Int.fract t,
      ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, e.trans ?_⟩
    have hf : ((Int.fract t : ℝ) : ℂ) = (t : ℂ) - (⌊t⌋ : ℂ) := by
      rw [Int.fract]; push_cast; ring
    rw [hf] at this
    push_cast
    linear_combination -this
  have hclosed : ∀ P : ℝ → Prop, IsClosed {w ∈ R | ∃ (m n : ℤ) (t : ℝ), cellPt i w = g t + (m + n * I) ∧
      P (lam m n t)} := by
    intro P
    set W : ℤ → ℤ → Set ℝ := fun m n => {t ∈ Icc (0 : ℝ) 1 | g t + (m + n * I) ∈ spotStrip k₀ ∧
      P (lam m n t)}
    have hW : ∀ m n, IsCompact (W m n) := fun m n => by
      refine isCompact_Icc.of_isClosed_subset (isClosed_of_closure_subset fun t ht => ?_)
        fun t ht => ht.1
      have hS : g t + (m + n * I) ∈ spotStrip k₀ :=
        ((isClosed_spotStrip k₀).preimage (hg.add continuous_const)).closure_subset_iff.2
          (fun x (hx : x ∈ W m n) => hx.2.1) ht
      obtain ⟨x, hx, hxW⟩ := mem_closure_iff_nhds.1 ht _
        ((hlev _ (hpart m)).eventually_lastSide_eq hg hoff
          ((translate_mem_cell_iff i g m n t).1 hS) (hout _))
      refine ⟨isClosed_Icc.closure_subset_iff.2 (fun x (hx : x ∈ W m n) => hx.1) ht, hS, ?_⟩
      have e : lam m n x = lam m n t := by
        simp only [lam, cellLevel]
        rw [hx ((translate_mem_cell_iff i g m n x).1 hxW.2.1)]
      exact e ▸ hxW.2.2
    have heq : {w ∈ R | ∃ (m n : ℤ) (t : ℝ), cellPt i w = g t + (m + n * I) ∧ P (lam m n t)} =
        R ∩ cellPt i ⁻¹' (⋃ m ∈ Icc (-Z) Z, ⋃ n ∈ Icc (-Z) Z,
          (fun t => g t + (m + n * I)) '' W m n) := by
      ext w
      constructor
      · rintro ⟨hw, m, n, t, e, hPl⟩
        obtain ⟨m', n', t', ht', e'⟩ := hnorm w hw m n t e
        obtain ⟨hm', hn'⟩ := hZ t' ht' m' n' w hw e'
        refine ⟨hw, mem_iUnion₂.2 ⟨m', hm', mem_iUnion₂.2 ⟨n', hn', t', ⟨ht', e' ▸ hcell hw, ?_⟩,
          e'.symm⟩⟩⟩
        exact hunique m n m' n' t t' (e ▸ hcell hw) (e.symm.trans e') ▸ hPl
      · rintro ⟨hw, hu⟩
        simp only [mem_preimage, mem_iUnion] at hu
        obtain ⟨m, -, n, -, t, ht, e⟩ := hu
        exact ⟨hw, m, n, t, e.symm, ht.2.2⟩
    rw [heq]
    refine hRk.isClosed.inter (IsClosed.preimage (continuous_cellPt i) ?_)
    exact (finite_Icc _ _).isClosed_biUnion fun m _ => (finite_Icc _ _).isClosed_biUnion fun n _ =>
      ((hW m n).image (hg.add continuous_const)).isClosed
  -- the levels on the rim
  have hrim : ∀ w ∈ R, ∀ (m n : ℤ) t, cellPt i w = g t + (m + n * I) →
      (w.re = 0 → lam m n t = ⌊w.im⌋) ∧ (w.re = 1 → lam m n t = ⌊w.im⌋ - d) ∧
      |w.im - lam m n t| ≤ B ∧ (w.re = 0 → w.im ≠ 0) ∧ (w.re = 1 → w.im ≠ d) := by
    intro w hw m n t e
    have hs := e ▸ hcell hw
    have him : (g t).im + n = w.im := by
      have := congrArg Complex.im e
      simp at this
      linarith
    have hre : (g t).re + m = (k₀ : ℝ) / 2 + w.re / 2 := by
      have := congrArg Complex.re e
      simp at this
      linarith
    have hside : (w.re = 0 ∨ w.re = 1) → g t ∈ stripSides (k₀ - 2 * m) ∧
        lam m n t = ⌊w.im⌋ - d * w.re := by
      intro h
      have hts : g t ∈ stripSides (k₀ - 2 * m) := by
        rcases h with h | h
        · exact Or.inl (by push_cast; linarith)
        · exact Or.inr (by push_cast; linarith)
      refine ⟨hts, ?_⟩
      have hu : IsLevelIn.lastSide (parity i - 2 * m) g t = t :=
        le_antisymm (hspec m n t hs).1 (le_csSup ⟨t, fun u hu => hu.1⟩ ⟨le_rfl, hts⟩)
      simp only [lam, cellLevel, hu, sideLevel, ← him, Int.floor_add_intCast, k₀] at hre ⊢
      push_cast
      have hrw : 2 * (g t).re - ((parity i : ℝ) - 2 * m) = w.re := by linarith
      rw [hrw]
      ring
    have hnon : (w.re = 0 ∨ w.re = 1) → ∀ z : ℤ, w.im ≠ z := fun h z e' =>
      im_ne_intCast_of_side (hside h).1 (hoff t) (z - n) (by push_cast; linarith)
    exact ⟨fun h => by rw [(hside (Or.inl h)).2, h]; ring,
      fun h => by rw [(hside (Or.inr h)).2, h]; ring,
      by rw [← him]; exact hnear m n t hs,
      fun h => by simpa using hnon (Or.inl h) 0, fun h => hnon (Or.inr h) d⟩
  -- the two paths round the rim
  set A₀ : ℂ := 0
  set B₀ : ℂ := 1 + (d : ℂ) * I
  have hd := abs_le.1 (le_refl |(d : ℝ)|)
  have hB : 0 ≤ B := by
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    rw [hBdef]
    positivity
  have hrims : ∀ σ : ℝ, (σ = N ∨ σ = -N) → ∃ π' : Path A₀ B₀, ∀ s, π' s ∈ R ∧
      ((π' s).re = 0 ∧ (π' s).im ∈ uIcc 0 σ ∨ (π' s).im = σ ∨
        (π' s).re = 1 ∧ (π' s).im ∈ uIcc (d : ℝ) σ) := by
    intro σ hσ
    set P₁ : ℂ := (σ : ℂ) * I
    set P₂ : ℂ := 1 + (σ : ℂ) * I
    refine ⟨((Path.segment A₀ P₁).trans (Path.segment P₁ P₂)).trans (Path.segment P₂ B₀), fun s => ?_⟩
    have hs := mem_range_self (f := ((Path.segment A₀ P₁).trans (Path.segment P₁ P₂)).trans
      (Path.segment P₂ B₀)) s
    simp only [Path.trans_range, Path.range_segment, mem_union] at hs
    have hpt : ∀ z : ℂ, z.re ∈ Icc (0 : ℝ) 1 → z.im ∈ Icc (-N) N → z ∈ R := fun z h h' => ⟨h, h'⟩
    have hσN : σ ∈ Icc (-N) N := by rcases hσ with rfl | rfl <;> constructor <;> linarith
    rcases hs with (hs | hs) | hs <;> obtain ⟨u, v, hu, hv, huv, e⟩ := hs <;>
      have hre := congrArg Complex.re e <;> have him := congrArg Complex.im e <;>
      simp [A₀, B₀, P₁, P₂] at hre him
    · have hm : v * σ ∈ uIcc 0 σ := by
        rw [← segment_eq_uIcc]
        exact ⟨u, v, hu, hv, huv, by simp⟩
      refine ⟨hpt _ (by rw [← hre]; simp) ?_, Or.inl ⟨hre.symm, him ▸ hm⟩⟩
      rw [← him]
      exact (uIcc_subset_Icc ⟨by linarith, by linarith⟩ hσN) hm
    · refine ⟨hpt _ ⟨by linarith, by linarith⟩ ?_, Or.inr (Or.inl ?_)⟩
      · rw [← him, ← add_mul, huv, one_mul]; exact hσN
      · rw [← him, ← add_mul, huv, one_mul]
    · have hm : u * σ + v * d ∈ uIcc (d : ℝ) σ := by
        rw [uIcc_comm, ← segment_eq_uIcc]
        exact ⟨u, v, hu, hv, huv, by simp⟩
      refine ⟨hpt _ ⟨by linarith, by linarith⟩ ?_, Or.inr (Or.inr ⟨by linarith, him ▸ hm⟩)⟩
      rw [← him]
      exact (uIcc_subset_Icc ⟨by linarith, by linarith⟩ hσN) hm
  obtain ⟨γ, hγ⟩ := hrims N (Or.inl rfl)
  obtain ⟨δ, hδ⟩ := hrims (-N) (Or.inr rfl)
  have hγV : ∀ s, γ s ∉ V := by
    rintro s ⟨hw, m, n, t, e, hl⟩
    obtain ⟨r0, r1, rB, n0, nd⟩ := hrim _ hw m n t e
    rcases (hγ s).2 with ⟨h, h'⟩ | h | ⟨h, h'⟩
    · rw [uIcc_of_le (by linarith)] at h'
      rw [r0 h] at hl
      have : (0 : ℤ) ≤ ⌊(γ s).im⌋ := Int.floor_nonneg.2 h'.1
      exact hl.not_ge (by exact_mod_cast this)
    · linarith [(abs_le.1 rB).1, (abs_le.1 rB).2, abs_nonneg (d : ℝ)]
    · rw [uIcc_of_le (by linarith)] at h'
      rw [r1 h] at hl
      have : d ≤ ⌊(γ s).im⌋ := Int.le_floor.2 h'.1
      have : (d : ℝ) ≤ (⌊(γ s).im⌋ : ℝ) := by exact_mod_cast this
      linarith
  have hδU : ∀ s, δ s ∉ U := by
    rintro s ⟨hw, m, n, t, e, hl⟩
    obtain ⟨r0, r1, rB, n0, nd⟩ := hrim _ hw m n t e
    rcases (hδ s).2 with ⟨h, h'⟩ | h | ⟨h, h'⟩
    · rw [uIcc_of_ge (by linarith)] at h'
      rw [r0 h] at hl
      have : ⌊(δ s).im⌋ < 0 :=
        Int.floor_lt.2 (by push_cast; exact lt_of_le_of_ne h'.2 (n0 h))
      exact hl.not_gt (by exact_mod_cast this)
    · linarith [(abs_le.1 rB).1, (abs_le.1 rB).2, abs_nonneg (d : ℝ)]
    · rw [uIcc_of_ge (by linarith)] at h'
      rw [r1 h] at hl
      have : ⌊(δ s).im⌋ < d := Int.floor_lt.2 (lt_of_le_of_ne h'.2 (nd h))
      have : (⌊(δ s).im⌋ : ℝ) + 1 ≤ d := by exact_mod_cast this
      linarith
  have hsp : ∀ w, cellPt i w ∈ spots → w ∉ U ∪ V := by
    rintro w hw (⟨-, m, n, t, e, -⟩ | ⟨-, m, n, t, e, -⟩) <;>
    · obtain ⟨x, y, hx, hy⟩ := hw
      rw [e] at hx hy
      simp at hx hy
      exact hoff t ⟨x - 2 * m, y - n, by push_cast; linarith, by push_cast; linarith⟩
  have hA₀ : cellPt i A₀ ∈ spots := ⟨k₀, 0, by simp [A₀, k₀], by simp [A₀]⟩
  have hB₀ : cellPt i B₀ ∈ spots := ⟨k₀ + 1, d, by simp [B₀, k₀]; ring, by simp [B₀]⟩
  obtain ⟨π₀, hπ₀⟩ := exists_path_off_union hRc hRk (hclosed (0 ≤ ·)) (hclosed (· < 0)) hUV γ δ
    (fun s => (hγ s).1) hγV (fun s => (hδ s).1) hδU (fun h => hsp _ hA₀ (Or.inl h))
    fun h => hsp _ hB₀ (Or.inr h)
  -- pushed into the open strip
  obtain ⟨ε, hε, hε1, hεoff⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ e ∈ Icc (0 : ℝ) ε, ∀ s,
      (1 - e : ℂ) * π₀ s + (e : ℂ) * (1 / 2 : ℂ) ∉ U ∪ V := by
    have hK : IsCompact (range π₀) := isCompact_range π₀.continuous
    obtain ⟨η, hη, hηsub⟩ := hK.exists_thickening_subset_open
      ((hclosed (0 ≤ ·)).union (hclosed (· < 0))).isOpen_compl
      (by rintro _ ⟨s, rfl⟩; exact (hπ₀ s).2)
    obtain ⟨D, hD⟩ := hRk.exists_bound_of_continuousOn continuousOn_id
    have hD' : 0 < D + 1 := by
      linarith [(norm_nonneg _).trans (hD _ (hπ₀ 0).1)]
    refine ⟨min (1 / 2) (η / (2 * (D + 1))), lt_min (by norm_num) (by positivity),
      (min_le_left _ _).trans_lt (by norm_num), fun e he s => hηsub ?_⟩
    refine Metric.mem_thickening_iff.2 ⟨π₀ s, mem_range_self s, ?_⟩
    rw [dist_eq_norm, show (1 - e : ℂ) * π₀ s + (e : ℂ) * (1 / 2 : ℂ) - π₀ s =
      (e : ℂ) * (1 / 2 - π₀ s) by ring, norm_mul, norm_real, Real.norm_of_nonneg he.1]
    have h1 : ‖(1 / 2 : ℂ) - π₀ s‖ ≤ D + 1 := by
      refine (norm_sub_le _ _).trans ?_
      have := hD _ (hπ₀ s).1
      simp at this ⊢
      linarith
    have h2 := mul_le_mul (he.2.trans (min_le_right _ _)) h1 (norm_nonneg _) (by positivity)
    have e : η / (2 * (D + 1)) * (D + 1) = η / 2 := by field_simp
    linarith
  set Ω : Set ℂ := {w ∈ R | w ∉ U ∪ V ∧ (w = A₀ ∨ w = B₀ ∨ w.re ∈ Ioo (0 : ℝ) 1)}
  have hcR : (1 / 2 : ℂ) ∈ R := ⟨by constructor <;> norm_num,
    by show (1 / 2 : ℂ).im ∈ Icc (-N) N; constructor <;> norm_num <;> linarith [abs_nonneg (d : ℝ)]⟩
  have hmid : ∀ e ∈ Ioc (0 : ℝ) ε, ∀ s, (1 - e : ℂ) * π₀ s + (e : ℂ) * (1 / 2 : ℂ) ∈ Ω := by
    intro e he s
    have he1 : e < 1 := he.2.trans_lt hε1
    refine ⟨?_, hεoff e ⟨he.1.le, he.2⟩ s, Or.inr (Or.inr ?_)⟩
    · have := hRc (hπ₀ s).1 hcR (sub_nonneg.2 he1.le) he.1.le (sub_add_cancel 1 e)
      simpa [Complex.real_smul] using this
    · have h := (hπ₀ s).1.1
      simp only [mem_preimage] at h
      simp
      constructor <;> nlinarith [h.1, h.2, he.1]
  have hleg : ∀ z ∈ range π₀, (z = A₀ ∨ z = B₀) →
      JoinedIn Ω z ((1 - ε : ℂ) * z + (ε : ℂ) * (1 / 2 : ℂ)) := by
    rintro _ ⟨s, rfl⟩ hz
    refine ⟨⟨⟨fun u => (1 - (u : ℝ) * ε : ℂ) * π₀ s + ((u : ℝ) * ε : ℂ) * (1 / 2 : ℂ), by fun_prop⟩,
      by simp, by simp⟩, fun u => ?_⟩
    show (1 - (u : ℝ) * ε : ℂ) * π₀ s + ((u : ℝ) * ε : ℂ) * (1 / 2 : ℂ) ∈ Ω
    rcases (u.2.1 : (0 : ℝ) ≤ u).eq_or_lt with hu | hu
    · rw [← hu]
      simp only [ofReal_zero, zero_mul, sub_zero, one_mul, add_zero]
      exact ⟨(hπ₀ s).1, (hπ₀ s).2, hz.elim Or.inl fun h => Or.inr (Or.inl h)⟩
    · have := hmid ((u : ℝ) * ε) ⟨mul_pos hu hε, mul_le_of_le_one_left hε.le u.2.2⟩ s
      simpa using this
  obtain ⟨π₁, hπ₁⟩ : JoinedIn Ω A₀ B₀ := by
    refine (hleg A₀ ⟨0, π₀.source⟩ (Or.inl rfl)).trans
      (JoinedIn.trans ?_ (hleg B₀ ⟨1, π₀.target⟩ (Or.inr rfl)).symm)
    exact ⟨⟨⟨fun s => (1 - ε : ℂ) * π₀ s + (ε : ℂ) * (1 / 2 : ℂ), by fun_prop⟩, by simp, by simp⟩,
      fun s => hmid ε ⟨hε, le_rfl⟩ s⟩
  have hAB : A₀ ≠ B₀ := fun h => by simpa [A₀, B₀] using congrArg Complex.re h
  obtain ⟨π₂, hπ₂i, hπ₂⟩ := π₁.exists_injective_range_subset hAB
  set l : ℝ → ℂ := fun t => π₂.extend t
  have hlΩ : ∀ t ∈ Icc (0 : ℝ) 1, l t ∈ Ω := fun t ht => by
    obtain ⟨s, hs⟩ := hπ₂ (mem_range_self (⟨t, ht⟩ : unitInterval))
    rw [show l t = π₂ ⟨t, ht⟩ from π₂.extend_apply ht, ← hs]
    exact hπ₁ s
  have hl : IsStripArc l := by
    refine ⟨π₂.continuous_extend.continuousOn, fun x hx y hy h => ?_, by simp [l, A₀],
      by simp [l, B₀], fun t ht => ?_⟩
    · have h' : π₂ ⟨x, hx⟩ = π₂ ⟨y, hy⟩ := by
        rw [← π₂.extend_apply hx, ← π₂.extend_apply hy]; exact h
      exact congrArg Subtype.val (hπ₂i h')
    · have ht' := Ioo_subset_Icc_self ht
      rcases (hlΩ t ht').2.2 with h | h | h
      · have := hπ₂i (show π₂ ⟨t, ht'⟩ = π₂ 0 by rw [π₂.source, ← π₂.extend_apply ht']; exact h)
        exact absurd (congrArg Subtype.val this) ht.1.ne'
      · have := hπ₂i (show π₂ ⟨t, ht'⟩ = π₂ 1 by rw [π₂.target, ← π₂.extend_apply ht']; exact h)
        exact absurd (congrArg Subtype.val this) ht.2.ne
      · exact h
  have havoid : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, ∀ m n : ℤ, g s + (m + n * I) ≠ cellPt i (l t) :=
    fun t ht s m n e => (hlΩ t ht).2.1 <| by
      by_cases h : 0 ≤ lam m n s
      · exact Or.inl ⟨(hlΩ t ht).1, m, n, s, e.symm, h⟩
      · exact Or.inr ⟨(hlΩ t ht).1, m, n, s, e.symm, not_le.1 h⟩
  refine ⟨l, hl, by simp [l, A₀], by simp [l, B₀], fun n hn t ht s hs => ?_, havoid⟩
  -- the passage lies between the translates
  have hoffF : ∀ (m : ℤ), ∀ x ∈ Ioo (0 : ℝ) 1, ∀ u ∈ Ioo (0 : ℝ) 1,
      ∀ j : ℤ, stripShift j l x ≠ stripShift m F u := fun m x hx u _ j e => by
    obtain ⟨w, r, hw⟩ := hFC u
    refine havoid x (Ioo_subset_Icc_self hx) w mF (r + (m - j)) ?_
    have e' := congrArg (cellPt i) e
    simp only [stripShift, cellPt_add_int, hw] at e'
    push_cast
    linear_combination -e'
  have hl0 : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ m : ℤ, l x ≠ stripShift m F u :=
    fun x hx u hu m => by simpa [stripShift_zero] using hoffF m x hx u hu 0
  rcases (by omega : 1 ≤ n ∨ n ≤ -1) with h | h
  · refine hF.ne_of_between hl (hl.shift n) (fun x hx u hu => by
      simpa [stripShift_zero] using hl0 x hx u hu 0) (fun x hx u hu => by
      simpa [stripShift_zero] using hoffF 0 x hx u hu n) (Or.inl ⟨?_, ?_⟩) ht hs
    · simp [l, A₀, hy₁, hy₀.1]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h
      simp [l, A₀, hy₁]
      linarith [hy₀.2]
  · refine ((hF.shift (-1)).ne_of_between (hl.shift n) hl (fun x hx u hu => hoffF (-1) x hx u hu n)
      (fun x hx u hu => hl0 x hx u hu (-1)) (Or.inl ⟨?_, ?_⟩) hs ht).symm
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast h
      simp [l, A₀, hy₁]
      linarith [hy₀.1]
    · simp [l, A₀, hy₁]
      linarith [hy₀.2]

end Manifold3.SeifertIsotopy

end
