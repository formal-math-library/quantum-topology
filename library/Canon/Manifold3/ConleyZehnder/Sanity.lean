/-
Tests of the Conley–Zehnder index.
-/
import Canon.Lemmas.Manifold3.ConleyZehnder.Unique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Tests of the Conley–Zehnder index

On the arcs of the source, which consist of area preserving maps and whose last map has no
eigenvalue `1`, the index is `2k` exactly when some vector makes `k` turns and `2k + 1` exactly when
all vectors make more than `k` and less than `k + 1` turns.  It is the only integer function of
these arcs with the properties by which Hofer, Wysocki and Zehnder characterise it: it is constant
along homotopies, a loop adds twice its degree, the inverse arc has the opposite index, and half a
turn has index `1`.  Its values on the covers of elliptic and of hyperbolic orbits follow.
-/

noncomputable section

namespace Manifold3.ConleyZehnderTests

open Set Complex Real

variable {Φ L : ℝ → ℂ →L[ℝ] ℂ} {μ : (ℝ → ℂ →L[ℝ] ℂ) → ℤ} {T θ : ℝ} {m : ℤ}

/-- The arcs whose index the source defines: continuous on `[0, T]`, of determinant `1`, from the
identity to a map without the eigenvalue `1`. -/
def arcs (T : ℝ) : Set (ℝ → ℂ →L[ℝ] ℂ) :=
  {Φ | ContinuousOn Φ (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, (Φ t).det = 1) ∧
    Φ 0 = ContinuousLinearMap.id ℝ ℂ ∧ ∀ v, Φ T v = v → v = 0}

/-- The loops at the identity of maps of determinant `1` that turn the vector `1` by `m` turns. -/
def loops (T : ℝ) (m : ℤ) : Set (ℝ → ℂ →L[ℝ] ℂ) :=
  {L | ContinuousOn L (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, (L t).det = 1) ∧
    L 0 = ContinuousLinearMap.id ℝ ℂ ∧ L T = ContinuousLinearMap.id ℝ ℂ ∧ turns L T 1 = m}

/-- The axioms of the index: it is constant along homotopies of arcs, grows by twice the degree when
a loop is multiplied in, changes its sign for the inverse arc and is `1` on half a turn. -/
structure Axioms (T : ℝ) (μ : (ℝ → ℂ →L[ℝ] ℂ) → ℤ) : Prop where
  homotopy : ∀ Ψ : ℝ → ℝ → ℂ →L[ℝ] ℂ,
    ContinuousOn (fun p : ℝ × ℝ => Ψ p.1 p.2) (Icc 0 1 ×ˢ Icc 0 T) →
      (∀ s ∈ Icc (0 : ℝ) 1, Ψ s ∈ arcs T) → μ (Ψ 0) = μ (Ψ 1)
  loop : ∀ Φ ∈ arcs T, ∀ m, ∀ L ∈ loops T m, μ (fun t => (L t).comp (Φ t)) = μ Φ + 2 * m
  inverse : ∀ Φ ∈ arcs T, ∀ Ψ : ℝ → ℂ →L[ℝ] ℂ,
    (∀ t ∈ Icc 0 T, (Ψ t).comp (Φ t) = ContinuousLinearMap.id ℝ ℂ) → μ Ψ = -μ Φ
  halfTurn : μ (fun t => exp ((π * t / T : ℝ) * I) • ContinuousLinearMap.id ℝ ℂ) = 1

theorem mem_arcs : Φ ∈ arcs T ↔ IsNondegenerateArc Φ T :=
  ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩, fun h => ⟨h.1, h.2, h.3, h.4⟩⟩

theorem mem_loops (hT : 0 < T) : L ∈ loops T m ↔ IsLoopOfDegree L T m := by
  refine ⟨fun ⟨hc, hd, h0, h1, hm⟩ => ⟨hc, hd, h0, h1, ?_⟩, fun h =>
    ⟨h.1, h.2, h.3, h.4, h.turns_eq hT.le one_ne_zero⟩⟩
  obtain ⟨φ, hφ, e⟩ := exists_argument hT.le hc fun t ht =>
    (map_ne_zero_iff _ (injective_of_det_eq_one (hd t ht))).2 one_ne_zero
  rw [turns_eq hT.le hφ e, div_eq_iff Real.two_pi_pos.ne', mul_comm] at hm
  exact ⟨φ, hφ, e, hm⟩

theorem axioms_iff (hT : 0 < T) : Axioms T μ ↔ IsConleyZehnder T μ :=
  ⟨fun h => ⟨fun Ψ hc hΨ => h.homotopy Ψ hc fun s hs => mem_arcs.2 (hΨ s hs),
    fun Φ L m hΦ hL => h.loop Φ (mem_arcs.2 hΦ) m L ((mem_loops hT).2 hL),
    fun Φ Ψ hΦ => h.inverse Φ (mem_arcs.2 hΦ) Ψ, h.halfTurn⟩,
  fun h => ⟨fun Ψ hc hΨ => h.homotopy Ψ hc fun s hs => mem_arcs.1 (hΨ s hs),
    fun Φ hΦ m L hL => h.loop Φ L m (mem_arcs.1 hΦ) ((mem_loops hT).1 hL),
    fun Φ hΦ Ψ => h.inverse Φ Ψ (mem_arcs.1 hΦ), h.halfTurn⟩⟩

/-- **The even case of the source's definition.** -/
theorem conleyZehnderIndex_eq_two_mul_iff (hT : 0 < T) (h : Φ ∈ arcs T) (k : ℤ) :
    conleyZehnderIndex Φ T = 2 * k ↔ ∃ v : ℂ, ‖v‖ = 1 ∧ turns Φ T v = k :=
  (mem_arcs.1 h).conleyZehnderIndex_eq_two_mul_iff hT.le

/-- **The odd case of the source's definition.** -/
theorem conleyZehnderIndex_eq_two_mul_add_one_iff (hT : 0 < T) (h : Φ ∈ arcs T) (k : ℤ) :
    conleyZehnderIndex Φ T = 2 * k + 1 ↔
      ∀ v : ℂ, ‖v‖ = 1 → (k : ℝ) < turns Φ T v ∧ turns Φ T v < k + 1 :=
  (mem_arcs.1 h).conleyZehnderIndex_eq_two_mul_add_one_iff hT.le

/-- **Parity**: the index is even exactly when `det (Φ T - 1)` is negative, so for an end with two
positive eigenvalues. -/
theorem even_conleyZehnderIndex_iff (hT : 0 < T) (h : Φ ∈ arcs T) :
    Even (conleyZehnderIndex Φ T) ↔ (Φ T - ContinuousLinearMap.id ℝ ℂ).det < 0 :=
  (mem_arcs.1 h).even_conleyZehnderIndex_iff hT

/-- The index satisfies the axioms. -/
theorem axioms_conleyZehnderIndex (hT : 0 < T) : Axioms T fun Φ => conleyZehnderIndex Φ T :=
  (axioms_iff hT).2 (isConleyZehnder_conleyZehnderIndex hT)

/-- **Uniqueness**: the axioms determine the index of every arc. -/
theorem eq_conleyZehnderIndex (hT : 0 < T) (hμ : Axioms T μ) (h : Φ ∈ arcs T) :
    μ Φ = conleyZehnderIndex Φ T :=
  ((axioms_iff hT).1 hμ).eq hT (mem_arcs.1 h)

/-- Every vector makes `θT` turns under a rotation of `θ` turns in each unit of time. -/
theorem turns_elliptic (hT : 0 < T) {v : ℂ} (hv : v ≠ 0) :
    turns (fun t => exp ((2 * π * θ * t : ℝ) * I) • ContinuousLinearMap.id ℝ ℂ) T v = θ * T := by
  rw [turns_eq hT.le (φ := fun t => 2 * π * θ * t + arg v) (by fun_prop) fun t _ =>
    ⟨‖v‖, norm_pos_iff.2 hv, ?_⟩]
  · field_simp
    ring
  · nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I v]
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul]
    ring

/-- The diagonal vector makes one turn under one rotation of the plane. -/
theorem turns_fullTurn :
    turns (fun t => exp ((2 * π * t : ℝ) * I) • ContinuousLinearMap.id ℝ ℂ) 1 (1 + I) = 1 := by
  simpa using turns_elliptic (θ := 1) one_pos
    (fun h => by simpa using congrArg Complex.re h : (1 + I : ℂ) ≠ 0)

/-- **Elliptic covers**: the `T`-fold cover of an orbit of rotation number `θ` has index
`2⌊θT⌋ + 1`. -/
theorem conleyZehnderIndex_elliptic (hT : 0 < T) (h : ∀ k : ℤ, θ * T ≠ k) :
    conleyZehnderIndex (fun t => exp ((2 * π * θ * t : ℝ) * I) • ContinuousLinearMap.id ℝ ℂ) T =
      2 * ⌊θ * T⌋ + 1 :=
  conleyZehnderIndex_eq_two_mul_add_one fun v hv => by
    rw [turns_elliptic hT (ne_zero_of_norm_eq_one hv)]
    exact ⟨(Int.floor_le _).lt_of_ne' (h _), Int.lt_floor_add_one _⟩

/-- A third of a turn has index `1`. -/
theorem conleyZehnderIndex_thirdTurn :
    conleyZehnderIndex (fun t => exp ((2 * π / 3 * t : ℝ) * I) • ContinuousLinearMap.id ℝ ℂ) 1 =
      1 := by
  have e : ⌊(1 / 3 : ℝ) * 1⌋ = 0 := by norm_num [Int.floor_eq_iff]
  have := conleyZehnderIndex_elliptic (θ := 1 / 3) one_pos fun k hk => by
    rw [hk, Int.floor_intCast] at e
    norm_num [e] at hk
  rwa [e, mul_one_div] at this

/-- Seven thirds of a turn have index `5`. -/
theorem conleyZehnderIndex_sevenThirds :
    conleyZehnderIndex (fun t => exp ((14 * π / 3 * t : ℝ) * I) • ContinuousLinearMap.id ℝ ℂ) 1 =
      5 := by
  have e : ⌊(7 / 3 : ℝ) * 1⌋ = 2 := by norm_num [Int.floor_eq_iff]
  have := conleyZehnderIndex_elliptic (θ := 7 / 3) one_pos fun k hk => by
    rw [hk, Int.floor_intCast] at e
    norm_num [e] at hk
  rwa [e, show 2 * π * (7 / 3) = 14 * π / 3 by ring] at this

/-- **Hyperbolic covers**: the `n`-fold cover of a hyperbolic orbit whose axes make `m` half-turns
has index `mn`. -/
theorem conleyZehnderIndex_hyperbolic (m : ℤ) {n : ℕ} (hn : 0 < n) :
    conleyZehnderIndex (fun t => exp ((π * m * t : ℝ) * I) •
      (Real.exp t • Complex.reCLM.smulRight (1 : ℂ) +
        Real.exp (-t) • Complex.imCLM.smulRight I)) n = m * n := by
  have hs : ∀ t : ℝ, √(1 + normSq (exp ((π * m * t : ℝ) * I) * Real.sinh t)) = Real.cosh t :=
    fun t => by
      rw [normSq_mul, normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, normSq_ofReal, one_pow,
        one_mul, ← sq, add_comm, ← Real.cosh_sq, Real.sqrt_sq (Real.cosh_pos t).le]
  have e : (fun t => exp ((π * m * t : ℝ) * I) • (Real.exp t • Complex.reCLM.smulRight (1 : ℂ) +
      Real.exp (-t) • Complex.imCLM.smulRight I)) =
      polarArc (fun t => π * m * t) fun t => exp ((π * m * t : ℝ) * I) * Real.sinh t := by
    funext t
    refine ContinuousLinearMap.ext fun z => ?_
    rw [polarArc, pairMap_apply, hs, smul_apply, smul_eq_mul, ← Real.cosh_add_sinh,
      ← Real.cosh_sub_sinh]
    generalize exp ((π * m * t : ℝ) * I) = u, Real.cosh t = c, Real.sinh t = s
    apply Complex.ext <;> simp <;> ring
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h := isConleyZehnder_conleyZehnderIndex hn'
  have hc : 1 < Real.cosh n := Real.one_lt_cosh.2 hn'.ne'
  have hθ : ContinuousOn (fun t : ℝ => π * m * t) (Icc 0 n) := by fun_prop
  have hb : ContinuousOn (fun t : ℝ => exp ((π * m * t : ℝ) * I) * Real.sinh t) (Icc 0 n) := by
    fun_prop
  have hcos : ∀ k r : ℤ, m * n = 2 * k + r → Real.cos (π * m * n) = Real.cos (r * π) :=
    fun k r hk => by
      have : (m * n : ℝ) = 2 * k + r := mod_cast hk
      rw [mul_assoc, this, ← Real.cos_add_int_mul_two_pi (r * π) k]
      congr 1
      ring
  rw [e]
  rcases Int.even_or_odd' (m * n) with ⟨k, hk | hk⟩
  · rw [h.polarArc_of_one_lt hn' hθ hb (by simp) (by simp) (by
      rw [hs, hcos k 0 (by rw [hk, add_zero])]; simpa using hc), hk]
    have : (m * n : ℝ) = 2 * k := mod_cast hk
    rw [mul_assoc, this, show π * (2 * k) / (2 * π) = k by field_simp, round_intCast]
  · rw [h.polarArc_of_lt_one hn' hθ hb (by simp) (by simp) (by
      rw [hs, hcos k 1 hk]; simp; linarith), hk]
    have : (m * n : ℝ) = 2 * k + 1 := mod_cast hk
    have hfl : ⌊π * m * n / (2 * π)⌋ = k := by
      rw [mul_assoc, this, show π * (2 * k + 1) / (2 * π) = k + 1 / 2 by field_simp,
        Int.floor_intCast_add]
      norm_num
    rw [hfl]

/-- The saddle path has index `0`. -/
theorem conleyZehnderIndex_saddle :
    conleyZehnderIndex (fun t => Real.exp t • Complex.reCLM.smulRight (1 : ℂ) +
      Real.exp (-t) • Complex.imCLM.smulRight I) 1 = 0 := by
  simpa using conleyZehnderIndex_hyperbolic 0 one_pos

end Manifold3.ConleyZehnderTests

end
