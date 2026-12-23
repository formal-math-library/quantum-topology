/-
Cables turning about a vertical axis, as braids of graphs over the height.
-/
import Canon.Lemmas.Tangle.GraphBraid.Family

/-!
# Cables turning about a vertical axis

The strands of a cable stand over the points `(x i, 0)` of the line `y = 0`, and the `i`-th
strand turns about the vertical axis over `(A, 0)` by the phase `ψ i z` at the height `z`
(`TangleB.spinStrands`). When the circles described by the strands fit into the box
(`TangleB.IsCableConfig`) this is a braid of graphs as soon as no two strands meet, for instance
when all strands have the same phase, or when the axis is on the right of all strands
(`TangleB.IsCableConfig.isGraphBraid`). The straight path between two such cables with the same
phases at the ends is an isotopy with free ends (`FramedTangleB.freeEndIsotopic_spin`).
-/

open Set
open scoped ContDiff

namespace TangleB

variable {n : ℕ} {W H A : ℝ} {x : Fin n → ℝ}

/-- The strands of a cable turning about the vertical axis over `(A, 0)`: the `i`-th strand
stands over `(x i, 0)` where its phase `ψ i z` vanishes, and is turned about the axis by its
phase. -/
noncomputable def spinStrands (A : ℝ) (x : Fin n → ℝ) (ψ : Fin n → ℝ → ℝ) (i : Fin n) (z : ℝ) :
    ℝ × ℝ :=
  (A + (x i - A) * Real.cos (ψ i z), (x i - A) * Real.sin (ψ i z))

/-- The abscissas `x` of the strands of a cable and the abscissa `A` of its axis fit into the
box of width `W`: the abscissas increase, and the circle described by each strand about the axis
has radius less than `1` and lies over the open interval from `0` to `W`. -/
structure IsCableConfig (W A : ℝ) (x : Fin n → ℝ) : Prop where
  width_pos : 0 < W
  strictMono : StrictMono x
  lt_one : ∀ i, |x i - A| < 1
  lt_left : ∀ i, |x i - A| < A
  lt_right : ∀ i, |x i - A| < W - A

/-- A convex combination of strict inequalities. -/
theorem convex_lt {u p₀ p₁ q₀ q₁ : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (h₀ : p₀ < q₀) (h₁ : p₁ < q₁) :
    (1 - u) * p₀ + u * p₁ < (1 - u) * q₀ + u * q₁ := by
  have e : (1 - u) * q₀ + u * q₁ - ((1 - u) * p₀ + u * p₁) =
      (1 - u) * (q₀ - p₀) + u * (q₁ - p₁) := by ring
  have key : 0 < (1 - u) * (q₀ - p₀) + u * (q₁ - p₁) := by
    rcases le_or_gt u (1 / 2) with h | h
    · have h2 := mul_pos (show (0 : ℝ) < 1 - u by linarith) (sub_pos.2 h₀)
      have h3 := mul_nonneg hu.1 (sub_pos.2 h₁).le
      linarith
    · have h2 := mul_pos (show (0 : ℝ) < u by linarith) (sub_pos.2 h₁)
      have h3 := mul_nonneg (show (0 : ℝ) ≤ 1 - u by linarith [hu.2]) (sub_pos.2 h₀).le
      linarith
  linarith

namespace IsCableConfig

/-- The configurations of cables in a box form a convex set. -/
theorem convex {A₀ A₁ : ℝ} {x₀ x₁ : Fin n → ℝ} (h₀ : IsCableConfig W A₀ x₀)
    (h₁ : IsCableConfig W A₁ x₁) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsCableConfig W ((1 - u) * A₀ + u * A₁) fun i => (1 - u) * x₀ i + u * x₁ i := by
  have key : ∀ i, |(1 - u) * x₀ i + u * x₁ i - ((1 - u) * A₀ + u * A₁)| ≤
      (1 - u) * |x₀ i - A₀| + u * |x₁ i - A₁| := by
    intro i
    have e : (1 - u) * x₀ i + u * x₁ i - ((1 - u) * A₀ + u * A₁) =
        (1 - u) * (x₀ i - A₀) + u * (x₁ i - A₁) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 1 - u by linarith [hu.2]),
      abs_of_nonneg hu.1]
  refine ⟨h₀.width_pos, fun i j hij => convex_lt hu (h₀.strictMono hij) (h₁.strictMono hij),
    fun i => ?_, fun i => ?_, fun i => ?_⟩
  · have := convex_lt hu (h₀.lt_one i) (h₁.lt_one i)
    linarith [key i]
  · exact (key i).trans_lt (convex_lt hu (h₀.lt_left i) (h₁.lt_left i))
  · have := convex_lt hu (h₀.lt_right i) (h₁.lt_right i)
    linarith [key i]

/-- The strands of a cable stand inside the box. -/
theorem pos (hc : IsCableConfig W A x) (i : Fin n) : 0 < x i := by
  have := (abs_lt.1 (hc.lt_left i)).1
  linarith

theorem lt_width (hc : IsCableConfig W A x) (i : Fin n) : x i < W := by
  have := (abs_lt.1 (hc.lt_right i)).2
  linarith

/-- **A turning cable is a braid of graphs** when the phases are smooth, multiples of the half
turn at the bottom and at the top, and any two strands have, at every height, the same phase or
different distances from the axis. -/
theorem isGraphBraid (hc : IsCableConfig W A x) (hH : 0 < H) {ψ : Fin n → ℝ → ℝ}
    (hψ : ∀ i, ContDiff ℝ ∞ (ψ i)) (hbot : ∀ i, Real.sin (ψ i 0) = 0)
    (htop : ∀ i, Real.sin (ψ i H) = 0)
    (hinj : ∀ i j, i ≠ j → ∀ z ∈ Icc (0 : ℝ) H, ψ i z = ψ j z ∨ |x i - A| ≠ |x j - A|) :
    IsGraphBraid W H (spinStrands A x ψ) where
  width_pos := hc.width_pos
  height_pos := hH
  contDiff := fun i =>
    (contDiff_const.add (contDiff_const.mul (Real.contDiff_cos.comp (hψ i)))).prodMk
      (contDiff_const.mul (Real.contDiff_sin.comp (hψ i)))
  mem := fun i z _ => by
    have h1 : |(x i - A) * Real.cos (ψ i z)| ≤ |x i - A| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have h2 : |(x i - A) * Real.sin (ψ i z)| ≤ |x i - A| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    have h1' := abs_le.1 h1
    have h2' := abs_le.1 h2
    have := hc.lt_one i
    have := hc.lt_left i
    have := hc.lt_right i
    exact ⟨by show 0 < A + _; linarith, by show A + _ < W; linarith,
      by show -1 < (x i - A) * _; linarith, by show (x i - A) * _ < 1; linarith⟩
  bot := fun i => by
    show (x i - A) * Real.sin (ψ i 0) = 0
    rw [hbot i, mul_zero]
  top := fun i => by
    show (x i - A) * Real.sin (ψ i H) = 0
    rw [htop i, mul_zero]
  inj := fun i j z hz e => by
    by_contra hij
    have e1 : A + (x i - A) * Real.cos (ψ i z) = A + (x j - A) * Real.cos (ψ j z) :=
      congrArg Prod.fst e
    have e2 : (x i - A) * Real.sin (ψ i z) = (x j - A) * Real.sin (ψ j z) := congrArg Prod.snd e
    have hi := Real.sin_sq_add_cos_sq (ψ i z)
    have hj := Real.sin_sq_add_cos_sq (ψ j z)
    rcases hinj i j hij z hz with h | h
    · rw [← h] at e1 e2
      have h3 : x i - A = x j - A := by
        have e3 : x i - A = (x i - A) * (Real.sin (ψ i z) ^ 2 + Real.cos (ψ i z) ^ 2) := by
          rw [hi, mul_one]
        have e4 : x j - A = (x j - A) * (Real.sin (ψ i z) ^ 2 + Real.cos (ψ i z) ^ 2) := by
          rw [hi, mul_one]
        rw [e3, e4]
        have e5 : (x i - A) * Real.cos (ψ i z) = (x j - A) * Real.cos (ψ i z) := by linarith
        linear_combination Real.sin (ψ i z) * e2 + Real.cos (ψ i z) * e5
      exact hij (hc.strictMono.injective (by linarith))
    · refine h (abs_eq_abs.2 ?_)
      have e5 : (x i - A) * Real.cos (ψ i z) = (x j - A) * Real.cos (ψ j z) := by linarith
      have h3 : (x i - A) ^ 2 = (x j - A) ^ 2 := by
        have e3 : (x i - A) ^ 2 = ((x i - A) * Real.sin (ψ i z)) ^ 2 +
            ((x i - A) * Real.cos (ψ i z)) ^ 2 := by
          rw [mul_pow, mul_pow, ← mul_add, hi, mul_one]
        have e4 : (x j - A) ^ 2 = ((x j - A) * Real.sin (ψ j z)) ^ 2 +
            ((x j - A) * Real.cos (ψ j z)) ^ 2 := by
          rw [mul_pow, mul_pow, ← mul_add, hj, mul_one]
        rw [e3, e4, e2, e5]
      exact sq_eq_sq_iff_eq_or_eq_neg.1 h3

end IsCableConfig

/-- Angles that vanish at the bottom and are multiples of the full turn at the top give a
framing of a braid of graphs. -/
theorem isGraphFraming_of_ends {θ : Fin n → ℝ → ℝ} (hθ : ∀ i, ContDiff ℝ ∞ (θ i))
    (h0 : ∀ i, θ i 0 = 0) (h1 : ∀ i, ∃ k : ℤ, θ i H = k * (2 * Real.pi)) :
    IsGraphFraming H θ where
  contDiff := hθ
  sin_bot := fun i => by rw [h0 i, Real.sin_zero]
  cos_bot := fun i => by rw [h0 i, Real.cos_zero]
  sin_top := fun i => by
    obtain ⟨k, hk⟩ := h1 i
    rw [hk]
    exact Real.sin_eq_zero_iff.2 ⟨2 * k, by push_cast; ring⟩
  cos_top := fun i => by
    obtain ⟨k, hk⟩ := h1 i
    rw [hk, Real.cos_int_mul_two_pi]

end TangleB

namespace FramedTangleB

open TangleB

variable {n : ℕ} {W H : ℝ}

/-- **The straight path between two turning cables.** Two turning cables in the same box, with
the same phases and framing angles at the bottom and at the top, are isotopic with free ends
when along the straight path from the one to the other no two strands ever meet: at every
moment and every height, two strands have the same phase or different distances from the
axis. -/
theorem freeEndIsotopic_spin {A₀ A₁ : ℝ} {x₀ x₁ : Fin n → ℝ} {ψ₀ ψ₁ θ₀ θ₁ : Fin n → ℝ → ℝ}
    (hc₀ : IsCableConfig W A₀ x₀) (hc₁ : IsCableConfig W A₁ x₁) (hH : 0 < H)
    (hψ₀ : ∀ i, ContDiff ℝ ∞ (ψ₀ i)) (hψ₁ : ∀ i, ContDiff ℝ ∞ (ψ₁ i))
    (hθ₀ : ∀ i, ContDiff ℝ ∞ (θ₀ i)) (hθ₁ : ∀ i, ContDiff ℝ ∞ (θ₁ i))
    (hψb₀ : ∀ i, ψ₀ i 0 = 0) (hψb₁ : ∀ i, ψ₁ i 0 = 0)
    (hψt : ∀ i, ∃ k : ℤ, ψ₀ i H = k * (2 * Real.pi) ∧ ψ₁ i H = k * (2 * Real.pi))
    (hθb₀ : ∀ i, θ₀ i 0 = 0) (hθb₁ : ∀ i, θ₁ i 0 = 0)
    (hθt : ∀ i, ∃ k : ℤ, θ₀ i H = k * (2 * Real.pi) ∧ θ₁ i H = k * (2 * Real.pi))
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j, i ≠ j → ∀ z ∈ Icc (0 : ℝ) H,
      (1 - u) * ψ₀ i z + u * ψ₁ i z = (1 - u) * ψ₀ j z + u * ψ₁ j z ∨
        |(1 - u) * x₀ i + u * x₁ i - ((1 - u) * A₀ + u * A₁)| ≠
          |(1 - u) * x₀ j + u * x₁ j - ((1 - u) * A₀ + u * A₁)|)
    (d : Fin n → Bool) (h0 : IsGraphBraid W H (spinStrands A₀ x₀ ψ₀))
    (f0 : IsGraphFraming H θ₀) (h1 : IsGraphBraid W H (spinStrands A₁ x₁ ψ₁))
    (f1 : IsGraphFraming H θ₁) :
    (graphBraid h0 f0 d).FreeEndIsotopic (graphBraid h1 f1 d) := by
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ → Fin n → ℝ → ℝ × ℝ, P = fun u =>
      spinStrands ((1 - u) * A₀ + u * A₁) (fun i => (1 - u) * x₀ i + u * x₁ i)
        (fun i z => (1 - u) * ψ₀ i z + u * ψ₁ i z) := ⟨_, rfl⟩
  obtain ⟨Θ, hΘdef⟩ : ∃ Θ : ℝ → Fin n → ℝ → ℝ, Θ = fun u i z =>
      (1 - u) * θ₀ i z + u * θ₁ i z := ⟨_, rfl⟩
  have hmix : ∀ f g : ℝ → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      ContDiff ℝ ∞ fun q : ℝ × ℝ => (1 - q.1) * f q.2 + q.1 * g q.2 := fun f g hf hg =>
    ((contDiff_const.sub contDiff_fst).mul (hf.comp contDiff_snd)).add
      (contDiff_fst.mul (hg.comp contDiff_snd))
  have hP : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => P q.1 i q.2 := by
    intro i
    rw [hPdef]
    have hA : ContDiff ℝ ∞ fun q : ℝ × ℝ => (1 - q.1) * A₀ + q.1 * A₁ :=
      ((contDiff_const.sub contDiff_fst).mul contDiff_const).add (contDiff_fst.mul contDiff_const)
    have hx : ContDiff ℝ ∞ fun q : ℝ × ℝ => (1 - q.1) * x₀ i + q.1 * x₁ i :=
      ((contDiff_const.sub contDiff_fst).mul contDiff_const).add (contDiff_fst.mul contDiff_const)
    have hψ := hmix _ _ (hψ₀ i) (hψ₁ i)
    exact (hA.add ((hx.sub hA).mul (Real.contDiff_cos.comp hψ))).prodMk
      ((hx.sub hA).mul (Real.contDiff_sin.comp hψ))
  have hΘ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => Θ q.1 i q.2 := by
    intro i
    rw [hΘdef]
    exact hmix _ _ (hθ₀ i) (hθ₁ i)
  have hends : ∀ (f g : ℝ → ℝ) (u : ℝ), f 0 = 0 → g 0 = 0 →
      (∃ k : ℤ, f H = k * (2 * Real.pi) ∧ g H = k * (2 * Real.pi)) →
      (1 - u) * f 0 + u * g 0 = 0 ∧ ∃ k : ℤ, (1 - u) * f H + u * g H = k * (2 * Real.pi) := by
    rintro f g u hf hg ⟨k, hk, hk'⟩
    exact ⟨by rw [hf, hg]; ring, k, by rw [hk, hk']; ring⟩
  have h : ∀ u ∈ Icc (0 : ℝ) 1, IsGraphBraid W H (P u) := by
    intro u hu
    rw [hPdef]
    refine (hc₀.convex hc₁ hu).isGraphBraid hH
      (fun i => (contDiff_const.mul (hψ₀ i)).add (contDiff_const.mul (hψ₁ i)))
      (fun i => ?_) (fun i => ?_) (hinj u hu)
    · rw [(hends _ _ u (hψb₀ i) (hψb₁ i) (hψt i)).1, Real.sin_zero]
    · obtain ⟨k, hk⟩ := (hends _ _ u (hψb₀ i) (hψb₁ i) (hψt i)).2
      rw [hk]
      exact Real.sin_eq_zero_iff.2 ⟨2 * k, by push_cast; ring⟩
  have hf : ∀ u ∈ Icc (0 : ℝ) 1, IsGraphFraming H (Θ u) := by
    intro u _
    rw [hΘdef]
    exact isGraphFraming_of_ends
      (fun i => (contDiff_const.mul (hθ₀ i)).add (contDiff_const.mul (hθ₁ i)))
      (fun i => (hends _ _ u (hθb₀ i) (hθb₁ i) (hθt i)).1)
      (fun i => (hends _ _ u (hθb₀ i) (hθb₁ i) (hθt i)).2)
  have key : ∀ (Q₀ Q₁ : Fin n → ℝ → ℝ × ℝ) (T₀ T₁ : Fin n → ℝ → ℝ), P 0 = Q₀ → P 1 = Q₁ →
      Θ 0 = T₀ → Θ 1 = T₁ → ∀ (h0 : IsGraphBraid W H Q₀) (f0 : IsGraphFraming H T₀)
      (h1 : IsGraphBraid W H Q₁) (f1 : IsGraphFraming H T₁),
      (graphBraid h0 f0 d).FreeEndIsotopic (graphBraid h1 f1 d) := by
    rintro _ _ _ _ rfl rfl rfl rfl h0 f0 h1 f1
    exact freeEndIsotopic_graphBraid P Θ hP hΘ h hf d h0 f0 h1 f1
  refine key _ _ _ _ ?_ ?_ ?_ ?_ h0 f0 h1 f1
  · rw [hPdef]
    funext i z
    simp [spinStrands]
  · rw [hPdef]
    funext i z
    simp [spinStrands]
  · rw [hΘdef]
    funext i z
    simp
  · rw [hΘdef]
    funext i z
    simp

end FramedTangleB
