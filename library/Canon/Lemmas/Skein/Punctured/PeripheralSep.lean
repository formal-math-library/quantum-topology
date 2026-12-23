/-
A band over a topological circle: its boundary circles contain no vertical segment.
-/
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Bands over a topological circle

Let `b : ℝ × ℝ → X × ℝ` be a continuous map of period `1` in the first variable which is
injective on the strip `ℝ × [-1, 1]` modulo the period, and whose image of the strip is
`C × [-1, 1]` for a topological circle `C` of `X`.  Then no arc of a boundary line `t = ±1` of
the strip is sent onto a vertical segment `{x₀} × J`: near a point of such an arc the image of
the strip minus the vertical would be connected, but it meets both sides of `x₀` in `C`.
-/

open Set Topology

namespace Skein.Punctured

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- A map on the plane of period `1` in the first variable is unchanged by the shifts of the
first variable by integers. -/
theorem apply_add_intCast {Y : Type*} {b : ℝ × ℝ → Y} (hper : ∀ s t, b (s + 1, t) = b (s, t))
    (k : ℤ) (s t : ℝ) : b (s + k, t) = b (s, t) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih => rw [← ih, Int.cast_add, Int.cast_one, ← add_assoc, hper]
  | pred i ih =>
    rw [← ih, ← hper (s + ((-(i : ℤ) - 1 : ℤ) : ℝ)) t]
    congr 2
    push_cast
    ring

/-- A band is an embedding of the annulus: the points of the strip with images near the image
of `q₀` are, after a shift by a period, near `q₀`. -/
theorem exists_isOpen_forall_dist_lt {b : ℝ × ℝ → X} (hbc : Continuous b)
    (hper : ∀ s t, b (s + 1, t) = b (s, t))
    (hinj : ∀ s t s' t', |t| ≤ 1 → |t'| ≤ 1 → b (s, t) = b (s', t') →
      t = t' ∧ ∃ k : ℤ, s' = s + k)
    {q₀ : ℝ × ℝ} (hq₀ : |q₀.2| ≤ 1) {r : ℝ} (hr : 0 < r) :
    ∃ O : Set X, IsOpen O ∧ b q₀ ∈ O ∧
      ∀ q : ℝ × ℝ, |q.2| ≤ 1 → b q ∈ O → ∃ k : ℤ, dist (q.1 + k, q.2) q₀ < r := by
  set K : Set (ℝ × ℝ) := {q | |q.1 - q₀.1| ≤ 1 / 2 ∧ |q.2| ≤ 1 ∧ r ≤ dist q q₀} with hK
  have hKc : IsCompact K := by
    refine IsCompact.of_isClosed_subset
      ((isCompact_Icc (a := q₀.1 - 1 / 2) (b := q₀.1 + 1 / 2)).prod
        (isCompact_Icc (a := (-1 : ℝ)) (b := 1))) ?_ ?_
    · have h1 : IsClosed {q : ℝ × ℝ | |q.1 - q₀.1| ≤ 1 / 2} :=
        isClosed_le (by fun_prop) continuous_const
      have h2 : IsClosed {q : ℝ × ℝ | |q.2| ≤ 1} := isClosed_le (by fun_prop) continuous_const
      have h3 : IsClosed {q : ℝ × ℝ | r ≤ dist q q₀} := isClosed_le continuous_const (by fun_prop)
      exact h1.inter (h2.inter h3)
    · rintro ⟨s, t⟩ ⟨h1, h2, -⟩
      have h1' := abs_le.1 h1
      exact ⟨⟨by linarith [h1'.1], by linarith [h1'.2]⟩, abs_le.1 h2⟩
  have hbK : IsClosed (b '' K) := (hKc.image hbc).isClosed
  refine ⟨(b '' K)ᶜ, hbK.isOpen_compl, ?_, fun q hq2 hqO => ?_⟩
  · rintro ⟨q, ⟨h1, h2, h3⟩, hq⟩
    obtain ⟨ht, k, hk⟩ := hinj q.1 q.2 q₀.1 q₀.2 h2 hq₀ hq
    have hk0 : k = 0 := by
      by_contra hne
      have h4 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have h5 : (k : ℝ) = -(q.1 - q₀.1) := by linarith
      rw [h5, abs_neg] at h4
      linarith
    have hqq : q = q₀ := by
      refine Prod.ext ?_ ht
      rw [hk, hk0, Int.cast_zero, add_zero]
    rw [hqq, dist_self] at h3
    linarith
  · refine ⟨-round (q.1 - q₀.1), ?_⟩
    by_contra hlt
    refine hqO ⟨(q.1 + (-round (q.1 - q₀.1) : ℤ), q.2), ⟨?_, hq2, not_lt.1 hlt⟩, ?_⟩
    · have h := abs_sub_round (q.1 - q₀.1)
      have e : q.1 + ((-round (q.1 - q₀.1) : ℤ) : ℝ) - q₀.1 =
          q.1 - q₀.1 - round (q.1 - q₀.1) := by
        push_cast
        ring
      show |q.1 + ((-round (q.1 - q₀.1) : ℤ) : ℝ) - q₀.1| ≤ 1 / 2
      rw [e]
      exact h
    · exact apply_add_intCast hper _ q.1 q.2

/-- A complex number of norm `1` is a point of the punctured closed unit disc. -/
theorem mem_closedBall_diff_zero_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) :
    w ∈ Metric.closedBall (0 : ℂ) 1 \ {0} := by
  refine ⟨by rw [mem_closedBall_zero_iff, hw], fun h => ?_⟩
  rw [mem_singleton_iff.1 h, norm_zero] at hw
  exact zero_ne_one hw

/-- Two complex numbers of norm `1` whose quotient is real are equal or opposite. -/
theorem eq_or_eq_neg_of_im_mul_conj_eq_zero {ζ ζ₀ : ℂ} (hζ : ‖ζ‖ = 1) (hζ₀ : ‖ζ₀‖ = 1)
    (h : (ζ * (starRingEnd ℂ) ζ₀).im = 0) : ζ = ζ₀ ∨ ζ = -ζ₀ := by
  have hw : ζ = ζ * (starRingEnd ℂ) ζ₀ * ζ₀ := by
    rw [mul_assoc, Complex.conj_mul', hζ₀]
    simp
  have hn : ‖ζ * (starRingEnd ℂ) ζ₀‖ = 1 := by
    rw [norm_mul, RCLike.norm_conj, hζ, hζ₀, mul_one]
  generalize ζ * (starRingEnd ℂ) ζ₀ = w at h hw hn
  have hre : w.re = 1 ∨ w.re = -1 := by
    have h2 := Complex.sq_norm w
    rw [hn, Complex.normSq_apply, h] at h2
    have h3 : (w.re - 1) * (w.re + 1) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hw' : w = (w.re : ℂ) := Complex.ext rfl (by simp [h])
  rcases hre with h1 | h1
  · left
    rw [hw, hw', h1]
    simp
  · right
    rw [hw, hw', h1]
    simp

/-- **A boundary circle of a band over a topological circle contains no vertical segment.**
Let `C` be the image of the unit circle under an embedding `f` of the punctured closed disc
into `X`, and let `b` be a band whose image of the strip `ℝ × [-1, 1]` is `C × [-1, 1]`.  Then
it is impossible that on an interval `|s - s₀| < η` of a boundary line `t = t₁`, `|t₁| = 1`,
the first coordinate of `b` is constant while the second coordinate takes all values near its
value at `s₀`. -/
theorem false_of_vertical_boundary {C : Set X}
    {f : ↥(Metric.closedBall (0 : ℂ) 1 \ {0}) → X} (hf : IsEmbedding f)
    (hfC : f '' {z | ‖(z : ℂ)‖ = 1} = C) {b : ℝ × ℝ → X × ℝ} (hbc : Continuous b)
    (hper : ∀ s t, b (s + 1, t) = b (s, t))
    (hinj : ∀ s t s' t', |t| ≤ 1 → |t'| ≤ 1 → b (s, t) = b (s', t') →
      t = t' ∧ ∃ k : ℤ, s' = s + k)
    (himg : C ×ˢ Icc (-1 : ℝ) 1 = b '' {q | |q.2| ≤ 1}) {s₀ t₁ η ε : ℝ} (ht₁ : |t₁| = 1)
    (hη : 0 < η) (hε : 0 < ε)
    (hconst : ∀ s, |s - s₀| < η → (b (s, t₁)).1 = (b (s₀, t₁)).1)
    (hsurj : ∀ z, |z - (b (s₀, t₁)).2| < ε → ∃ s, |s - s₀| < η ∧ (b (s, t₁)).2 = z) : False := by
  -- every point of the band lies over a point of the circle
  have hcirc : ∀ q : ℝ × ℝ, |q.2| ≤ 1 → ∃ ζ : ↥(Metric.closedBall (0 : ℂ) 1 \ {0}),
      ‖(ζ : ℂ)‖ = 1 ∧ f ζ = (b q).1 := by
    intro q hq
    have h : b q ∈ C ×ˢ Icc (-1 : ℝ) 1 := by
      rw [himg]
      exact ⟨q, hq, rfl⟩
    have h' := h.1
    rw [← hfC] at h'
    exact h'
  have hp : b (s₀, t₁) ∈ C ×ˢ Icc (-1 : ℝ) 1 := by
    rw [himg]
    exact ⟨(s₀, t₁), ht₁.le, rfl⟩
  obtain ⟨ζ₀, hζ₀, hfζ₀⟩ := hcirc (s₀, t₁) ht₁.le
  -- the antipode of `ζ₀`
  have hζ₁ : ‖-(ζ₀ : ℂ)‖ = 1 := by rw [norm_neg, hζ₀]
  obtain ⟨ζ₁, hζ₁v⟩ : ∃ ζ₁ : ↥(Metric.closedBall (0 : ℂ) 1 \ {0}), (ζ₁ : ℂ) = -(ζ₀ : ℂ) :=
    ⟨⟨_, mem_closedBall_diff_zero_of_norm_eq_one hζ₁⟩, rfl⟩
  -- the two sides of `ζ₀` in the punctured disc and in `X`
  have hcont : Continuous fun z : ↥(Metric.closedBall (0 : ℂ) 1 \ {0}) =>
      ((z : ℂ) * (starRingEnd ℂ) (ζ₀ : ℂ)).im :=
    Complex.continuous_im.comp (continuous_subtype_val.mul continuous_const)
  obtain ⟨Op, hOp, hfOp⟩ := hf.isInducing.isOpen_iff.1 (isOpen_lt continuous_const hcont)
  obtain ⟨Om, hOm, hfOm⟩ := hf.isInducing.isOpen_iff.1 (isOpen_lt hcont continuous_const)
  have hmemp : ∀ ζ : ↥(Metric.closedBall (0 : ℂ) 1 \ {0}),
      f ζ ∈ Op ↔ 0 < ((ζ : ℂ) * (starRingEnd ℂ) (ζ₀ : ℂ)).im :=
    fun ζ => Set.ext_iff.1 hfOp ζ
  have hmemm : ∀ ζ : ↥(Metric.closedBall (0 : ℂ) 1 \ {0}),
      f ζ ∈ Om ↔ ((ζ : ℂ) * (starRingEnd ℂ) (ζ₀ : ℂ)).im < 0 :=
    fun ζ => Set.ext_iff.1 hfOm ζ
  -- a ball around `(s₀, t₁)` where the height stays near that of `p` and the antipode is avoided
  have hU : IsOpen {y : X × ℝ | |y.2 - (b (s₀, t₁)).2| < ε ∧ y.1 ≠ f ζ₁} := by
    have h1 : IsOpen {y : X × ℝ | |y.2 - (b (s₀, t₁)).2| < ε} :=
      isOpen_lt (by fun_prop) continuous_const
    have h2 : IsOpen {y : X × ℝ | y.1 ≠ f ζ₁} :=
      (isClosed_singleton.preimage continuous_fst).isOpen_compl
    exact h1.inter h2
  have hne₁ : (b (s₀, t₁)).1 ≠ f ζ₁ := by
    rw [← hfζ₀]
    intro h
    have h' : (ζ₀ : ℂ) = (ζ₁ : ℂ) := congrArg Subtype.val (hf.injective h)
    rw [hζ₁v] at h'
    have h0 : (ζ₀ : ℂ) = 0 := by linear_combination (1 / 2 : ℂ) * h'
    rw [h0, norm_zero] at hζ₀
    exact zero_ne_one hζ₀
  obtain ⟨r', hr', hball⟩ := Metric.isOpen_iff.1 (hU.preimage hbc) (s₀, t₁)
    ⟨by simpa using hε, hne₁⟩
  obtain ⟨r, hr, hrr', hrη, hr1⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ r' ∧ r ≤ η ∧ r ≤ 1 :=
    ⟨min r' (min η 1), lt_min hr' (lt_min hη one_pos), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hD : ∀ q : ℝ × ℝ, dist q (s₀, t₁) < r → |q.1 - s₀| < r ∧ |q.2 - t₁| < r ∧
      |(b q).2 - (b (s₀, t₁)).2| < ε ∧ (b q).1 ≠ f ζ₁ := by
    intro q hq
    have h3 := hball (Metric.mem_ball.2 (hq.trans_le hrr'))
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hq
    exact ⟨hq.1, hq.2, h3.1, h3.2⟩
  -- near `(s₀, t₁)` the band is over `f ζ₀` exactly on the boundary line
  have claim1 : ∀ q : ℝ × ℝ, dist q (s₀, t₁) < r → |q.2| ≤ 1 →
      ((b q).1 = (b (s₀, t₁)).1 ↔ q.2 = t₁) := by
    intro q hq hq2
    obtain ⟨h1, -, h3, -⟩ := hD q hq
    constructor
    · intro hx
      obtain ⟨s, hs, hz⟩ := hsurj _ h3
      have e : b (s, t₁) = b (q.1, q.2) := Prod.ext ((hconst s hs).trans hx.symm) hz
      exact (hinj s t₁ q.1 q.2 ht₁.le hq2 e).1.symm
    · intro ht
      have e : q = (q.1, t₁) := Prod.ext rfl ht
      rw [e]
      exact hconst q.1 (h1.trans_le hrη)
  -- the open half ball `G` and its connected image
  obtain ⟨G, hGdef⟩ : ∃ G : Set (ℝ × ℝ),
      G = Metric.ball (s₀, t₁) r ∩ (univ ×ˢ Ioo (-1 : ℝ) 1) := ⟨_, rfl⟩
  have hGpre : IsPreconnected (b '' G) := by
    rw [hGdef]
    exact (((convex_ball _ _).inter (convex_univ.prod (convex_Ioo _ _))).isPreconnected).image b
      hbc.continuousOn
  have hGmem : ∀ q ∈ G, dist q (s₀, t₁) < r ∧ |q.2| < 1 := by
    intro q hq
    rw [hGdef] at hq
    exact ⟨Metric.mem_ball.1 hq.1, abs_lt.2 hq.2.2⟩
  have hside : ∀ q ∈ G, ∃ ζ : ↥(Metric.closedBall (0 : ℂ) 1 \ {0}), f ζ = (b q).1 ∧
      ((ζ : ℂ) * (starRingEnd ℂ) (ζ₀ : ℂ)).im ≠ 0 := by
    intro q hq
    obtain ⟨hqD, hq1⟩ := hGmem q hq
    obtain ⟨ζ, hζ, hfζ⟩ := hcirc q hq1.le
    refine ⟨ζ, hfζ, fun him => ?_⟩
    rcases eq_or_eq_neg_of_im_mul_conj_eq_zero hζ hζ₀ him with h | h
    · have h' : ζ = ζ₀ := Subtype.ext h
      have hx : (b q).1 = (b (s₀, t₁)).1 := by rw [← hfζ, h', hfζ₀]
      have ht := (claim1 q hqD hq1.le).1 hx
      rw [ht, ht₁] at hq1
      exact lt_irrefl _ hq1
    · have h' : ζ = ζ₁ := Subtype.ext (h.trans hζ₁v.symm)
      exact (hD q hqD).2.2.2 (by rw [← hfζ, h'])
  -- the points of the band over the circle near `ζ₀`, at the height of `p`
  obtain ⟨O, hO, hpO, hOq⟩ :=
    exists_isOpen_forall_dist_lt hbc hper hinj (q₀ := (s₀, t₁)) ht₁.le hr
  have hnorm : ∀ θ : ℝ, ‖(ζ₀ : ℂ) * Complex.exp (θ * Complex.I)‖ = 1 := by
    intro θ
    rw [norm_mul, hζ₀, Complex.norm_exp_ofReal_mul_I, mul_one]
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ → ↥(Metric.closedBall (0 : ℂ) 1 \ {0}),
      ∀ θ : ℝ, (γ θ : ℂ) = (ζ₀ : ℂ) * Complex.exp (θ * Complex.I) :=
    ⟨fun θ => ⟨_, mem_closedBall_diff_zero_of_norm_eq_one (hnorm θ)⟩, fun _ => rfl⟩
  have hγc : Continuous fun θ : ℝ => (f (γ θ), (b (s₀, t₁)).2) := by
    refine (hf.continuous.comp (continuous_induced_rng.2 ?_)).prodMk continuous_const
    have e : (Subtype.val ∘ γ) = fun θ : ℝ => (ζ₀ : ℂ) * Complex.exp (θ * Complex.I) :=
      funext hγ
    rw [e]
    fun_prop
  have hγ0 : (f (γ 0), (b (s₀, t₁)).2) = b (s₀, t₁) := by
    have e : γ 0 = ζ₀ := Subtype.ext (by rw [hγ]; simp)
    rw [e, hfζ₀]
  obtain ⟨δ, hδ, hδO⟩ := Metric.isOpen_iff.1 (hO.preimage hγc) 0
    (by rw [mem_preimage, hγ0]; exact hpO)
  have him : ∀ θ : ℝ, ((γ θ : ℂ) * (starRingEnd ℂ) (ζ₀ : ℂ)).im = Real.sin θ := by
    intro θ
    have e : (γ θ : ℂ) * (starRingEnd ℂ) (ζ₀ : ℂ) = Complex.exp (θ * Complex.I) := by
      rw [hγ, mul_right_comm, Complex.mul_conj', hζ₀]
      simp
    rw [e, Complex.exp_ofReal_mul_I_im]
  have key : ∀ θ : ℝ, |θ| < δ → Real.sin θ ≠ 0 → ∃ q ∈ G, (b q).1 = f (γ θ) := by
    intro θ hθ hsin
    have hγO : (f (γ θ), (b (s₀, t₁)).2) ∈ O :=
      hδO (by rwa [Metric.mem_ball, Real.dist_eq, sub_zero])
    have hγC : (f (γ θ), (b (s₀, t₁)).2) ∈ C ×ˢ Icc (-1 : ℝ) 1 := by
      refine ⟨?_, hp.2⟩
      rw [← hfC]
      exact ⟨γ θ, (congrArg norm (hγ θ)).trans (hnorm θ), rfl⟩
    rw [himg] at hγC
    obtain ⟨q, hq2, hq⟩ := hγC
    replace hq2 : |q.2| ≤ 1 := hq2
    obtain ⟨k, hk⟩ := hOq q hq2 (by rw [hq]; exact hγO)
    have hbq : b (q.1 + k, q.2) = (f (γ θ), (b (s₀, t₁)).2) :=
      (apply_add_intCast hper k q.1 q.2).trans hq
    have hne : q.2 ≠ t₁ := by
      intro ht
      have hx := (claim1 (q.1 + k, q.2) hk hq2).2 ht
      rw [hbq, ← hfζ₀] at hx
      have h0 : γ θ = ζ₀ := hf.injective hx
      apply hsin
      rw [← him θ, h0, Complex.mul_conj']
      norm_cast
    have hd := abs_lt.1 (hD (q.1 + k, q.2) hk).2.1
    have hq2' := abs_le.1 hq2
    refine ⟨(q.1 + k, q.2), ?_, by rw [hbq]⟩
    rw [hGdef]
    refine ⟨Metric.mem_ball.2 hk, mem_univ _, ?_⟩
    rcases (abs_eq zero_le_one).1 ht₁ with h | h
    · rw [h] at hne hd
      exact ⟨by linarith [hd.1], lt_of_le_of_ne hq2'.2 hne⟩
    · rw [h] at hne hd
      exact ⟨lt_of_le_of_ne hq2'.1 (Ne.symm hne), by linarith [hd.2]⟩
  -- both sides of `ζ₀` are met, which contradicts the connectedness
  obtain ⟨θ₀, hθpos, hθδ, hθ1⟩ : ∃ θ₀ : ℝ, 0 < θ₀ ∧ θ₀ < δ ∧ θ₀ ≤ 1 :=
    ⟨min (δ / 2) 1, lt_min (half_pos hδ) one_pos,
      (min_le_left _ _).trans_lt (half_lt_self hδ), min_le_right _ _⟩
  have hsin : 0 < Real.sin θ₀ :=
    Real.sin_pos_of_pos_of_lt_pi hθpos (by linarith [Real.two_le_pi])
  obtain ⟨qp, hqpG, hqp⟩ := key θ₀ (by rwa [abs_of_pos hθpos]) hsin.ne'
  obtain ⟨qm, hqmG, hqm⟩ := key (-θ₀) (by rwa [abs_neg, abs_of_pos hθpos])
    (by rw [Real.sin_neg]; exact (neg_neg_of_pos hsin).ne)
  have hsub : b '' G ⊆ Prod.fst ⁻¹' Op ∪ Prod.fst ⁻¹' Om := by
    rintro _ ⟨q, hqG, rfl⟩
    obtain ⟨ζ, hfζ, hne⟩ := hside q hqG
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inr (show (b q).1 ∈ Om by rw [← hfζ]; exact (hmemm ζ).2 h)
    · exact Or.inl (show (b q).1 ∈ Op by rw [← hfζ]; exact (hmemp ζ).2 h)
  have hp' : (b qp).1 ∈ Op := by
    rw [hqp]
    exact (hmemp _).2 (by rw [him]; exact hsin)
  have hm' : (b qm).1 ∈ Om := by
    rw [hqm]
    exact (hmemm _).2 (by rw [him, Real.sin_neg]; exact neg_neg_of_pos hsin)
  obtain ⟨_, ⟨q, hqG, rfl⟩, hyp, hym⟩ := hGpre (Prod.fst ⁻¹' Op) (Prod.fst ⁻¹' Om)
    (hOp.preimage continuous_fst) (hOm.preimage continuous_fst) hsub
    ⟨b qp, ⟨qp, hqpG, rfl⟩, hp'⟩ ⟨b qm, ⟨qm, hqmG, rfl⟩, hm'⟩
  obtain ⟨ζ, hfζ, -⟩ := hside q hqG
  have h1 : 0 < ((ζ : ℂ) * (starRingEnd ℂ) (ζ₀ : ℂ)).im :=
    (hmemp ζ).1 (by rw [hfζ]; exact hyp)
  have h2 : ((ζ : ℂ) * (starRingEnd ℂ) (ζ₀ : ℂ)).im < 0 :=
    (hmemm ζ).1 (by rw [hfζ]; exact hym)
  exact lt_asymm h1 h2

end Skein.Punctured
