/-
The degree of a field of the disc which is horizontal nowhere on a pole along the boundary.
-/
import Canon.Lemmas.Topology.CircleLog

/-!
# The pole degree of a field on the disc

A map `v = (a, c)` of the closed unit disc to `ℝ × ℂ` without zeros lifts to a spinor: a non-zero
pair `s` of complex numbers which is the eigenvector for the eigenvalue `|v|` of the matrix
`[[a, c̄], [c, -a]]`.  The lift is unique up to a non-vanishing function of the disc.  If `c` has
no zeros on the boundary circle then `s.1` has none either, and the number of its turns around
the circle is the pole degree of `v`.

## Main definitions and results

* `PoleDegree.IsSpinor`, `PoleDegree.Winds`, `PoleDegree.HasPoleDegree`: the notions.
* `PoleDegree.exists_spinor`: a homotopy of maps without zeros has a continuous lift.
* `PoleDegree.HasPoleDegree.unique`, `PoleDegree.hasPoleDegree_homotopy`: the degree is unique
  and invariant under homotopies that keep `c` without zeros on the boundary.
* `PoleDegree.hasPoleDegree_of_not_south`, `PoleDegree.hasPoleDegree_of_not_north`: two values.
-/

open Set Metric ComplexConjugate

noncomputable section

namespace PoleDegree

/-- The Euclidean length of a vector of `ℝ × ℂ`. -/
def len (v : ℝ × ℂ) : ℝ := Real.sqrt (v.1 ^ 2 + ‖v.2‖ ^ 2)

/-- The pair `s` is an eigenvector of `[[a, c̄], [c, -a]]` for the eigenvalue `|v|`,
`v = (a, c)`. -/
def IsSpinor (v : ℝ × ℂ) (s : ℂ × ℂ) : Prop :=
  conj v.2 * s.2 = ((len v - v.1 : ℝ) : ℂ) * s.1 ∧ v.2 * s.1 = ((len v + v.1 : ℝ) : ℂ) * s.2

/-- The projection of a pair to the eigenvectors for the eigenvalue `|v|`, up to the factor
`2 |v|`. -/
def project (v : ℝ × ℂ) (s : ℂ × ℂ) : ℂ × ℂ :=
  (((len v + v.1 : ℝ) : ℂ) * s.1 + conj v.2 * s.2, v.2 * s.1 + ((len v - v.1 : ℝ) : ℂ) * s.2)

/-- The loop `θ ↦ g θ` turns `n` times around the origin for `0 ≤ θ ≤ 2π`. -/
def Winds (g : ℝ → ℂ) (n : ℤ) : Prop :=
  ∃ ℓ : ℝ → ℂ, Continuous ℓ ∧ (∀ θ, Complex.exp (ℓ θ) = g θ) ∧
    ℓ (2 * Real.pi) - ℓ 0 = n * (2 * Real.pi * Complex.I)

/-- The boundary circle of the disc. -/
def rim (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I)

/-- The map `f` of the closed disc has the pole degree `n`: the first coordinate of a continuous
lift to spinors without zeros turns `n` times around the boundary. -/
def HasPoleDegree (f : ℂ → ℝ × ℂ) (n : ℤ) : Prop :=
  ∃ s : ℂ → ℂ × ℂ, ContinuousOn s (closedBall 0 1) ∧
    (∀ ζ ∈ closedBall (0 : ℂ) 1, IsSpinor (f ζ) (s ζ) ∧ s ζ ≠ 0) ∧
    Winds (fun θ => (s (rim θ)).1) n

/-! ### Spinors -/

/-- The length is continuous. -/
theorem continuous_len : Continuous len := by
  unfold len
  fun_prop

/-- The square of the length. -/
theorem len_sq (v : ℝ × ℂ) : len v ^ 2 = v.1 ^ 2 + ‖v.2‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- The length of a vector which is not zero is positive. -/
theorem len_pos {v : ℝ × ℂ} (hv : v ≠ 0) : 0 < len v := by
  refine Real.sqrt_pos.2 ?_
  rcases eq_or_ne v.2 0 with h | h
  · have h1 : v.1 ≠ 0 := fun h1 => hv (Prod.ext h1 h)
    positivity
  · have := norm_pos_iff.2 h
    positivity

/-- The product `c c̄` in terms of the length. -/
theorem mul_conj_snd (v : ℝ × ℂ) :
    v.2 * conj v.2 = ((len v + v.1 : ℝ) : ℂ) * ((len v - v.1 : ℝ) : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul]
  congr 1
  linear_combination -(len_sq v)

/-- A multiple of a spinor is a spinor. -/
theorem IsSpinor.mul {v : ℝ × ℂ} {s : ℂ × ℂ} (h : IsSpinor v s) (μ : ℂ) :
    IsSpinor v (μ * s.1, μ * s.2) :=
  ⟨by linear_combination μ * h.1, by linear_combination μ * h.2⟩

/-- Projections are spinors. -/
theorem isSpinor_project (v : ℝ × ℂ) (s : ℂ × ℂ) : IsSpinor v (project v s) :=
  ⟨by unfold project; linear_combination s.1 * mul_conj_snd v,
    by unfold project; linear_combination s.2 * mul_conj_snd v⟩

/-- A spinor determines the direction of the vector. -/
theorem IsSpinor.eq {v : ℝ × ℂ} {s : ℂ × ℂ} (h : IsSpinor v s) :
    (v.1 : ℂ) * (s.1 * conj s.1 + s.2 * conj s.2) =
        (len v : ℂ) * (s.1 * conj s.1 - s.2 * conj s.2) ∧
      v.2 * (s.1 * conj s.1 + s.2 * conj s.2) = 2 * (len v : ℂ) * (conj s.1 * s.2) := by
  obtain ⟨h1, h2⟩ := h
  have h1' := congrArg conj h1
  have h2' := congrArg conj h2
  simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal] at h1' h2'
  push_cast at h1 h2 h1' h2'
  exact ⟨by linear_combination conj s.1 * h1 - s.2 * h2',
    by linear_combination conj s.1 * h2 + s.2 * h1'⟩

/-- A pair which is not zero has a positive square norm. -/
theorem sum_conj_ne_zero {s : ℂ × ℂ} (hs : s ≠ 0) :
    s.1 * conj s.1 + s.2 * conj s.2 ≠ 0 := by
  rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add, Complex.ofReal_ne_zero]
  intro h
  have h1 := Complex.normSq_nonneg s.1
  have h2 := Complex.normSq_nonneg s.2
  exact hs (Prod.ext (Complex.normSq_eq_zero.1 (by linarith : Complex.normSq s.1 = 0))
    (Complex.normSq_eq_zero.1 (by linarith : Complex.normSq s.2 = 0)))

/-- A non-zero spinor of a vector with `c ≠ 0` has a first coordinate. -/
theorem IsSpinor.fst_ne_zero {v : ℝ × ℂ} {s : ℂ × ℂ} (h : IsSpinor v s) (hs : s ≠ 0)
    (hc : v.2 ≠ 0) : s.1 ≠ 0 := fun h0 => by
  have h1 := h.eq.2
  simp [h0, hc] at h1
  exact hs (Prod.ext h0 h1)

/-- A non-zero spinor of a vector off the negative pole has a first coordinate. -/
theorem IsSpinor.fst_ne_zero_of_not_south {v : ℝ × ℂ} {s : ℂ × ℂ} (h : IsSpinor v s) (hs : s ≠ 0)
    (hv : len v + v.1 ≠ 0) : s.1 ≠ 0 := fun h0 => by
  have h2 := h.2
  rw [h0, mul_zero, eq_comm, mul_eq_zero, Complex.ofReal_eq_zero] at h2
  exact hs (Prod.ext h0 (h2.resolve_left hv))

/-- A vector with `c ≠ 0` is off the negative pole. -/
theorem not_south_of_snd_ne_zero {v : ℝ × ℂ} (hc : v.2 ≠ 0) : len v + v.1 ≠ 0 := fun h => by
  have := norm_pos_iff.2 hc
  have h2 : len v ^ 2 = v.1 ^ 2 := by rw [show len v = -v.1 by linarith]; ring
  nlinarith [len_sq v]

/-- The direction of a vector. -/
def unit (v : ℝ × ℂ) : ℝ × ℂ := (len v)⁻¹ • v

/-- If the directions of two vectors are nearer than `1 / 2`, the projection to the second does
not kill a spinor of the first. -/
theorem project_ne_zero {a b : ℝ × ℂ} {s : ℂ × ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (h : IsSpinor a s)
    (hs : s ≠ 0) (hd : dist (unit a) (unit b) < 1 / 2) : project b s ≠ 0 := by
  intro h0
  have h1 : ((len b + b.1 : ℝ) : ℂ) * s.1 + conj b.2 * s.2 = 0 := congrArg Prod.fst h0
  have h2 : b.2 * s.1 + ((len b - b.1 : ℝ) : ℂ) * s.2 = 0 := congrArg Prod.snd h0
  have hlen : len (-b) = len b := by simp [len]
  have hneg : IsSpinor (-b) s := by
    unfold IsSpinor
    rw [hlen]
    simp only [Prod.fst_neg, Prod.snd_neg, map_neg]
    push_cast at h1 h2 ⊢
    exact ⟨by linear_combination -h1, by linear_combination -h2⟩
  have hS := sum_conj_ne_zero hs
  obtain ⟨a1, a2⟩ := h.eq
  obtain ⟨b1, b2⟩ := hneg.eq
  rw [hlen] at b1 b2
  simp only [Prod.fst_neg, Prod.snd_neg, Complex.ofReal_neg] at b1 b2
  have hla := (len_pos ha).ne'
  have hlb := (len_pos hb).ne'
  have e1 : (len b)⁻¹ * b.1 = -((len a)⁻¹ * a.1) := by
    have e : (a.1 : ℂ) * len b + b.1 * len a = 0 := by
      refine (mul_eq_zero.1 (?_ : ((a.1 : ℂ) * len b + b.1 * len a) *
        (s.1 * conj s.1 + s.2 * conj s.2) = 0)).resolve_right hS
      linear_combination (len b : ℂ) * a1 - (len a : ℂ) * b1
    have e' : a.1 * len b + b.1 * len a = 0 := by exact_mod_cast e
    field_simp
    linear_combination e'
  have e2 : (((len b)⁻¹ : ℝ) : ℂ) * b.2 = -((((len a)⁻¹ : ℝ) : ℂ) * a.2) := by
    have e : a.2 * len b + b.2 * len a = 0 := by
      refine (mul_eq_zero.1 (?_ : (a.2 * len b + b.2 * len a) *
        (s.1 * conj s.1 + s.2 * conj s.2) = 0)).resolve_right hS
      linear_combination (len b : ℂ) * a2 - (len a : ℂ) * b2
    have c1 : (len a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hla
    have c2 : (len b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hlb
    push_cast
    field_simp
    linear_combination e
  have hu : unit b = -unit a := by
    refine Prod.ext ?_ ?_
    · simpa [unit] using e1
    · simpa [unit, Complex.real_smul] using e2
  rw [hu, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, Real.norm_two] at hd
  have hn : ‖unit a‖ < 1 / 4 := by linarith
  have hu1 : len (unit a) = 1 := by
    have hp := len_pos ha
    rw [← sq_eq_sq₀ (show 0 ≤ len (unit a) from Real.sqrt_nonneg _) zero_le_one, len_sq]
    simp only [unit, Prod.smul_fst, Prod.smul_snd, norm_smul, smul_eq_mul, Real.norm_eq_abs,
      abs_inv, abs_of_pos hp]
    field_simp
    linear_combination -(len_sq a)
  have hs1 := len_sq (unit a)
  rw [hu1] at hs1
  rw [Prod.norm_def, max_lt_iff, Real.norm_eq_abs] at hn
  nlinarith [sq_abs (unit a).1, abs_nonneg (unit a).1, norm_nonneg (unit a).2]

/-- A lift of `g` is projected to a lift of a map `g'` with nearby directions. -/
theorem exists_spinor_step {X : Type*} [TopologicalSpace X] {K : Set X} {g g' : X → ℝ × ℂ}
    {s : X → ℂ × ℂ} (hg' : ContinuousOn g' K) (hs : ContinuousOn s K)
    (hg0 : ∀ x ∈ K, g x ≠ 0) (hg0' : ∀ x ∈ K, g' x ≠ 0)
    (hsx : ∀ x ∈ K, IsSpinor (g x) (s x) ∧ s x ≠ 0)
    (hd : ∀ x ∈ K, dist (unit (g x)) (unit (g' x)) < 1 / 2) :
    ∃ s' : X → ℂ × ℂ, ContinuousOn s' K ∧ ∀ x ∈ K, IsSpinor (g' x) (s' x) ∧ s' x ≠ 0 := by
  have hl : ContinuousOn (fun x => len (g' x)) K := continuous_len.comp_continuousOn hg'
  refine ⟨fun x => project (g' x) (s x), ?_, fun x hx => ⟨isSpinor_project _ _,
    project_ne_zero (hg0 x hx) (hg0' x hx) (hsx x hx).1 (hsx x hx).2 (hd x hx)⟩⟩
  exact (((Complex.continuous_ofReal.comp_continuousOn (hl.add hg'.fst)).mul hs.fst).add
    ((Complex.continuous_conj.comp_continuousOn hg'.snd).mul hs.snd)).prodMk
    ((hg'.snd.mul hs.fst).add
      ((Complex.continuous_ofReal.comp_continuousOn (hl.sub hg'.fst)).mul hs.snd))

/-- **Lifting.**  A continuous family of vectors without zeros on `[0, 1] × D` has a continuous
lift to non-zero spinors. -/
theorem exists_spinor (f : ℝ × ℂ → ℝ × ℂ)
    (hf : ContinuousOn f (Icc 0 1 ×ˢ closedBall 0 1))
    (h0 : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1, f x ≠ 0) :
    ∃ s : ℝ × ℂ → ℂ × ℂ, ContinuousOn s (Icc 0 1 ×ˢ closedBall 0 1) ∧
      ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1, IsSpinor (f x) (s x) ∧ s x ≠ 0 := by
  set K := Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1 with hK
  have hu : ContinuousOn (fun x => unit (f x)) K :=
    ((continuous_len.comp_continuousOn hf).inv₀ fun x hx => (len_pos (h0 x hx)).ne').smul hf
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc.prod (isCompact_closedBall (0 : ℂ) 1)).uniformContinuousOn_of_continuous hu)
    (1 / 2) one_half_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hmem : ∀ k ≤ N, ∀ x ∈ K, ((k : ℝ) / N) • x ∈ K := by
    intro k hk x hx
    have h1 : (k : ℝ) / N ≤ 1 := by rw [div_le_one hNpos]; exact_mod_cast hk
    have h2 : (0 : ℝ) ≤ (k : ℝ) / N := by positivity
    refine ⟨⟨mul_nonneg h2 hx.1.1, mul_le_one₀ h1 hx.1.1 hx.1.2⟩, ?_⟩
    have h3 := hx.2
    rw [mem_closedBall_zero_iff] at h3 ⊢
    rw [Prod.smul_snd, norm_smul, Real.norm_eq_abs, abs_of_nonneg h2]
    exact mul_le_one₀ h1 (norm_nonneg _) h3
  have hstep : ∀ (k : ℕ) (x : ℝ × ℂ), x ∈ K →
      dist (((k : ℝ) / N) • x) ((((k + 1 : ℕ) : ℝ) / N) • x) < δ := by
    intro k x hx
    have hx' : ‖x‖ ≤ 1 := by
      rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_of_nonneg hx.1.1]
      exact ⟨hx.1.2, mem_closedBall_zero_iff.1 hx.2⟩
    rw [dist_eq_norm, ← sub_smul, norm_smul]
    have e : (k : ℝ) / N - ((k + 1 : ℕ) : ℝ) / N = -(1 / N) := by push_cast; ring
    rw [e, norm_neg, Real.norm_eq_abs, abs_of_pos (by positivity)]
    refine lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) hx') ?_
    rw [div_lt_iff₀ hNpos]
    rw [div_lt_iff₀ hδ] at hN
    linarith
  have key : ∀ k ≤ N, ∃ s : ℝ × ℂ → ℂ × ℂ, ContinuousOn s K ∧
      ∀ x ∈ K, IsSpinor (f (((k : ℝ) / N) • x)) (s x) ∧ s x ≠ 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      have hv : f 0 ≠ 0 := h0 0 ⟨⟨le_rfl, zero_le_one⟩, mem_closedBall_self zero_le_one⟩
      obtain ⟨p, hp⟩ : ∃ p, project (f 0) p ≠ 0 := by
        by_contra h
        push Not at h
        have e1 : ((len (f 0) + (f 0).1 : ℝ) : ℂ) * 1 + conj (f 0).2 * 0 = 0 :=
          congrArg Prod.fst (h (1, 0))
        have e2 : (f 0).2 * 0 + ((len (f 0) - (f 0).1 : ℝ) : ℂ) * 1 = 0 :=
          congrArg Prod.snd (h (0, 1))
        simp only [mul_one, mul_zero, add_zero, zero_add, Complex.ofReal_eq_zero] at e1 e2
        linarith [len_pos hv]
      refine ⟨fun _ => project (f 0) p, continuousOn_const, fun x _ => ⟨?_, hp⟩⟩
      rw [Nat.cast_zero, zero_div, zero_smul]
      exact isSpinor_project (f 0) p
    | succ k ih =>
      intro hk
      have hk' : k ≤ N := Nat.le_of_succ_le hk
      obtain ⟨s, hs, hsx⟩ := ih hk'
      exact exists_spinor_step (g := fun x => f (((k : ℝ) / N) • x))
        (g' := fun x => f ((((k + 1 : ℕ) : ℝ) / N) • x))
        (hf.comp (continuous_const_smul _).continuousOn fun x hx => hmem (k + 1) hk x hx) hs
        (fun x hx => h0 _ (hmem k hk' x hx)) (fun x hx => h0 _ (hmem (k + 1) hk x hx)) hsx
        fun x hx => hunif _ (hmem k hk' x hx) _ (hmem (k + 1) hk x hx) (hstep k x hx)
  obtain ⟨s, hs, hsx⟩ := key N le_rfl
  refine ⟨s, hs, fun x hx => ?_⟩
  have := hsx x hx
  rwa [div_self hNpos.ne', one_smul] at this

/-! ### Turns around the origin -/

/-- Two continuous logarithms with the same exponential differ by a constant. -/
theorem log_sub_eq {ℓ ℓ' : ℝ → ℂ} (h : Continuous ℓ) (h' : Continuous ℓ')
    (he : ∀ θ, Complex.exp (ℓ θ) = Complex.exp (ℓ' θ)) (θ : ℝ) : ℓ θ - ℓ 0 = ℓ' θ - ℓ' 0 := by
  have e : ℓ = fun t => ℓ' t + (ℓ 0 - ℓ' 0) := by
    refine Complex.isCoveringMap_exp.eq_of_comp_eq h (h'.add continuous_const) ?_ 0 (by simp)
    funext t
    refine Subtype.ext ?_
    simp only [Function.comp_apply]
    rw [Complex.exp_add, Complex.exp_sub, he 0, div_self (Complex.exp_ne_zero _), mul_one, he]
  have := congrFun e θ
  linear_combination this

/-- The number of turns of a loop is unique. -/
theorem Winds.unique {g : ℝ → ℂ} {n n' : ℤ} (h : Winds g n) (h' : Winds g n') : n = n' := by
  obtain ⟨ℓ, hc, he, hn⟩ := h
  obtain ⟨ℓ', hc', he', hn'⟩ := h'
  have := log_sub_eq hc hc' (fun θ => (he θ).trans (he' θ).symm) (2 * Real.pi)
  rw [hn, hn'] at this
  exact_mod_cast mul_right_cancel₀ Complex.two_pi_I_ne_zero this

/-- Turns add under multiplication. -/
theorem Winds.mul {g g' : ℝ → ℂ} {n n' : ℤ} (h : Winds g n) (h' : Winds g' n') :
    Winds (fun θ => g θ * g' θ) (n + n') := by
  obtain ⟨ℓ, hc, he, hn⟩ := h
  obtain ⟨ℓ', hc', he', hn'⟩ := h'
  refine ⟨fun θ => ℓ θ + ℓ' θ, hc.add hc', fun θ => by rw [Complex.exp_add, he, he'], ?_⟩
  push_cast
  linear_combination hn + hn'

/-- Conjugation reverses the turns. -/
theorem Winds.conj {g : ℝ → ℂ} {n : ℤ} (h : Winds g n) : Winds (fun θ => conj (g θ)) (-n) := by
  obtain ⟨ℓ, hc, he, hn⟩ := h
  refine ⟨fun θ => starRingEnd ℂ (ℓ θ), Complex.continuous_conj.comp hc,
    fun θ => by rw [Complex.exp_conj, he], ?_⟩
  rw [← map_sub, hn]
  simp [map_ofNat]

/-- The boundary circle turns once. -/
theorem winds_rim : Winds rim 1 :=
  ⟨fun θ => θ * Complex.I, by fun_prop, fun _ => rfl, by push_cast; ring⟩

/-- The boundary circle lies in the disc. -/
theorem rim_mem (θ : ℝ) : rim θ ∈ closedBall (0 : ℂ) 1 := by
  rw [rim, mem_closedBall_zero_iff, Complex.norm_exp_ofReal_mul_I]

/-- The boundary circle has unit modulus. -/
theorem norm_rim (θ : ℝ) : ‖rim θ‖ = 1 := by rw [rim, Complex.norm_exp_ofReal_mul_I]

/-- The boundary circle is continuous. -/
theorem continuous_rim : Continuous rim := by unfold rim; fun_prop

/-- The boundary circle closes up. -/
theorem rim_two_pi : rim (2 * Real.pi) = rim 0 := by
  unfold rim
  simp [Complex.exp_two_pi_mul_I]

/-- A function of the disc without zeros does not turn around the boundary. -/
theorem winds_of_ne_zero {g : ℂ → ℂ} (hg : ContinuousOn g (closedBall 0 1))
    (h0 : ∀ ζ ∈ closedBall (0 : ℂ) 1, g ζ ≠ 0) : Winds (fun θ => g (rim θ)) 0 := by
  obtain ⟨l, hl, he⟩ := CircleLog.exists_continuousOn_log_closedBall g hg h0
  refine ⟨fun θ => l (rim θ), hl.comp continuous_rim, fun θ => he _ (rim_mem θ), ?_⟩
  dsimp only
  rw [rim_two_pi, sub_self]
  simp

/-- A closed loop in the right half plane does not turn. -/
theorem winds_of_re_pos {g : ℝ → ℂ} (hg : Continuous g) (h : ∀ θ, 0 < (g θ).re)
    (hp : g (2 * Real.pi) = g 0) : Winds g 0 := by
  have h0 : ∀ θ, g θ ≠ 0 := fun θ e => by simpa [e] using h θ
  refine ⟨fun θ => Complex.log (g θ), hg.clog fun θ => Or.inl (h θ),
    fun θ => Complex.exp_log (h0 θ), ?_⟩
  dsimp only
  rw [hp, sub_self]
  simp

/-! ### The degree -/

variable {f f' : ℂ → ℝ × ℂ} {n n' : ℤ}

/-- Two lifts differ by a function of the disc. -/
theorem exists_factor {v : ℝ × ℂ} {s s' : ℂ × ℂ} (hv : v ≠ 0) (h : IsSpinor v s) (hs : s ≠ 0)
    (h' : IsSpinor v s') :
    s' = ((conj s.1 * s'.1 + conj s.2 * s'.2) / (s.1 * conj s.1 + s.2 * conj s.2) * s.1,
      (conj s.1 * s'.1 + conj s.2 * s'.2) / (s.1 * conj s.1 + s.2 * conj s.2) * s.2) := by
  have hl : (2 * len v : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 (len_pos hv).ne')
  have h1 := h.1
  have h2 := h.2
  have g1 := h'.1
  have g2 := h'.2
  push_cast at h1 h2 g1 g2
  have hd : s.1 * s'.2 - s.2 * s'.1 = 0 := by
    refine (mul_eq_zero.1 (?_ : (2 * len v : ℂ) * (s.1 * s'.2 - s.2 * s'.1) = 0)).resolve_left hl
    linear_combination -s'.2 * h1 + s.2 * g1 + s'.1 * h2 - s.1 * g2
  have hS := sum_conj_ne_zero hs
  refine Prod.ext ?_ ?_
  · dsimp only
    rw [div_mul_eq_mul_div, eq_div_iff hS]
    linear_combination -conj s.2 * hd
  · dsimp only
    rw [div_mul_eq_mul_div, eq_div_iff hS]
    linear_combination conj s.1 * hd

/-- The lift on a single disc. -/
theorem exists_hasPoleDegree_lift (hf : ContinuousOn f (closedBall 0 1))
    (h0 : ∀ ζ ∈ closedBall (0 : ℂ) 1, f ζ ≠ 0) :
    ∃ s : ℂ → ℂ × ℂ, ContinuousOn s (closedBall 0 1) ∧
      ∀ ζ ∈ closedBall (0 : ℂ) 1, IsSpinor (f ζ) (s ζ) ∧ s ζ ≠ 0 := by
  obtain ⟨s, hs, hsx⟩ := exists_spinor (fun x => f x.2)
    (hf.comp continuous_snd.continuousOn fun x hx => hx.2) fun x hx => h0 _ hx.2
  have hmem : ∀ ζ ∈ closedBall (0 : ℂ) 1, ((0 : ℝ), ζ) ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1 :=
    fun ζ hζ => ⟨⟨le_rfl, zero_le_one⟩, hζ⟩
  exact ⟨fun ζ => s (0, ζ), hs.comp (Continuous.continuousOn (by fun_prop)) hmem,
    fun ζ hζ => hsx _ (hmem ζ hζ)⟩

/-- A map which never points to the negative pole on the boundary has a degree. -/
theorem exists_hasPoleDegree_of_not_south_rim (hf : ContinuousOn f (closedBall 0 1))
    (h0 : ∀ ζ ∈ closedBall (0 : ℂ) 1, f ζ ≠ 0)
    (hb : ∀ θ, len (f (rim θ)) + (f (rim θ)).1 ≠ 0) :
    ∃ n, HasPoleDegree f n := by
  obtain ⟨s, hs, hsx⟩ := exists_hasPoleDegree_lift hf h0
  have hne : ∀ θ, (s (rim θ)).1 ≠ 0 := fun θ =>
    (hsx _ (rim_mem θ)).1.fst_ne_zero_of_not_south (hsx _ (rim_mem θ)).2 (hb θ)
  obtain ⟨ℓ, hℓ, he⟩ := CircleLog.exists_continuous_log (fun θ => (s (rim θ)).1)
    (continuous_fst.comp (hs.comp_continuous continuous_rim rim_mem)) hne
  have : Complex.exp (ℓ (2 * Real.pi) - ℓ 0) = 1 := by
    rw [Complex.exp_sub, he, he, rim_two_pi, div_self (hne 0)]
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 this
  exact ⟨n, s, hs, hsx, ℓ, hℓ, he, hn⟩

/-- A map with non-zero `c` on the boundary has a degree. -/
theorem exists_hasPoleDegree (hf : ContinuousOn f (closedBall 0 1))
    (h0 : ∀ ζ ∈ closedBall (0 : ℂ) 1, f ζ ≠ 0) (hb : ∀ θ, (f (rim θ)).2 ≠ 0) :
    ∃ n, HasPoleDegree f n :=
  exists_hasPoleDegree_of_not_south_rim hf h0 fun θ => not_south_of_snd_ne_zero (hb θ)

/-- Every lift turns as often as the degree says. -/
theorem HasPoleDegree.winds_of_lift (h0 : ∀ ζ ∈ closedBall (0 : ℂ) 1, f ζ ≠ 0)
    (h : HasPoleDegree f n) {s' : ℂ → ℂ × ℂ} (hs' : ContinuousOn s' (closedBall 0 1))
    (hsx' : ∀ ζ ∈ closedBall (0 : ℂ) 1, IsSpinor (f ζ) (s' ζ) ∧ s' ζ ≠ 0) :
    Winds (fun θ => (s' (rim θ)).1) n := by
  obtain ⟨s, hs, hsx, hw⟩ := h
  set μ : ℂ → ℂ := fun ζ => (conj (s ζ).1 * (s' ζ).1 + conj (s ζ).2 * (s' ζ).2) /
    ((s ζ).1 * conj (s ζ).1 + (s ζ).2 * conj (s ζ).2) with hμ
  have heq : ∀ ζ ∈ closedBall (0 : ℂ) 1, s' ζ = (μ ζ * (s ζ).1, μ ζ * (s ζ).2) := fun ζ hζ =>
    exists_factor (h0 ζ hζ) (hsx ζ hζ).1 (hsx ζ hζ).2 (hsx' ζ hζ).1
  have hμc : ContinuousOn μ (closedBall 0 1) :=
    ((((Complex.continuous_conj.comp_continuousOn hs.fst).mul hs'.fst).add
      ((Complex.continuous_conj.comp_continuousOn hs.snd).mul hs'.snd))).div
      ((hs.fst.mul (Complex.continuous_conj.comp_continuousOn hs.fst)).add
        (hs.snd.mul (Complex.continuous_conj.comp_continuousOn hs.snd)))
      fun ζ hζ => sum_conj_ne_zero (hsx ζ hζ).2
  have hμ0 : ∀ ζ ∈ closedBall (0 : ℂ) 1, μ ζ ≠ 0 := fun ζ hζ e =>
    (hsx' ζ hζ).2 (by rw [heq ζ hζ, e]; simp)
  have hwμ := (winds_of_ne_zero hμc hμ0).mul hw
  rw [zero_add] at hwμ
  obtain ⟨ℓ, hℓ, he, hn⟩ := hwμ
  exact ⟨ℓ, hℓ, fun θ => (he θ).trans (congrArg Prod.fst (heq _ (rim_mem θ))).symm, hn⟩

/-- The degree does not depend on the lift. -/
theorem HasPoleDegree.unique (h0 : ∀ ζ ∈ closedBall (0 : ℂ) 1, f ζ ≠ 0) (h : HasPoleDegree f n)
    (h' : HasPoleDegree f n') : n = n' := by
  obtain ⟨s', hs', hsx', hw'⟩ := h'
  exact (h.winds_of_lift h0 hs' hsx').unique hw'

/-- **Homotopy invariance**, for maps which on the boundary avoid the negative pole. -/
theorem hasPoleDegree_homotopy_of_not_south_rim {F : ℝ × ℂ → ℝ × ℂ}
    (hF : ContinuousOn F (Icc 0 1 ×ˢ closedBall 0 1))
    (h0 : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1, F x ≠ 0)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ, len (F (t, rim θ)) + (F (t, rim θ)).1 ≠ 0)
    (hf : ∀ ζ ∈ closedBall (0 : ℂ) 1, F (0, ζ) = f ζ)
    (hf' : ∀ ζ ∈ closedBall (0 : ℂ) 1, F (1, ζ) = f' ζ) (h : HasPoleDegree f n) :
    HasPoleDegree f' n := by
  obtain ⟨S, hS, hSx⟩ := exists_spinor F hF h0
  set g : ℝ × ℝ → ℂ := fun p => (S (max 0 (min p.1 1), rim p.2)).1
  have hm : ∀ p : ℝ × ℝ,
      (max 0 (min p.1 1), rim p.2) ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1 := fun p =>
    ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩, rim_mem _⟩
  have hg : Continuous g :=
    continuous_fst.comp (hS.comp_continuous
      ((by fun_prop : Continuous fun p : ℝ × ℝ => max 0 (min p.1 1)).prodMk
        (continuous_rim.comp continuous_snd)) hm)
  have hg0 : ∀ p, g p ≠ 0 := fun p =>
    (hSx _ (hm p)).1.fst_ne_zero_of_not_south (hSx _ (hm p)).2 (hb _ (hm p).1 _)
  obtain ⟨L, hL, hLe⟩ := CircleLog.exists_continuous_log g hg hg0
  have hper : ∀ t, Complex.exp (L (t, 2 * Real.pi) - L (t, 0)) = 1 := fun t => by
    rw [Complex.exp_sub, hLe, hLe, div_eq_one_iff_eq (hg0 _)]
    change (S (_, rim _)).1 = (S (_, rim _)).1
    rw [rim_two_pi]
  have hd : Continuous fun t : ℝ => L (t, 2 * Real.pi) - L (t, 0) :=
    (hL.comp (by fun_prop)).sub (hL.comp (by fun_prop))
  have hconst := log_sub_eq hd (continuous_const (y := (0 : ℂ)))
    (fun t => by rw [hper, Complex.exp_zero]) 1
  rw [sub_self, sub_eq_zero] at hconst
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ζ ∈ closedBall (0 : ℂ) 1,
      (t, ζ) ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1 := fun t ht ζ hζ => ⟨ht, hζ⟩
  have hlift : ∀ t ∈ Icc (0 : ℝ) 1, ∀ m : ℤ,
      L (t, 2 * Real.pi) - L (t, 0) = m * (2 * Real.pi * Complex.I) →
      HasPoleDegree (fun ζ => F (t, ζ)) m := by
    intro t ht m hm'
    refine ⟨fun ζ => S (t, ζ), hS.comp (Continuous.continuousOn (by fun_prop)) (hmem t ht),
      fun ζ hζ => hSx _ (hmem t ht ζ hζ), fun θ => L (t, θ), hL.comp (by fun_prop),
      fun θ => ?_, hm'⟩
    rw [hLe]
    simp [g, min_eq_left ht.2, max_eq_right ht.1]
  obtain ⟨m, hm'⟩ := Complex.exp_eq_one_iff.1 (hper 0)
  obtain ⟨s, hs, hsx, hw⟩ := h
  have e : m = n := (hlift 0 ⟨le_rfl, zero_le_one⟩ m hm').unique
    (fun ζ hζ => h0 _ (hmem 0 ⟨le_rfl, zero_le_one⟩ ζ hζ))
    ⟨s, hs, fun ζ hζ => ⟨by dsimp only; rw [hf ζ hζ]; exact (hsx ζ hζ).1, (hsx ζ hζ).2⟩, hw⟩
  subst e
  obtain ⟨s', hs', hsx', hw'⟩ := hlift 1 ⟨zero_le_one, le_rfl⟩ m (hconst.trans hm')
  exact ⟨s', hs', fun ζ hζ => ⟨by rw [← hf' ζ hζ]; exact (hsx' ζ hζ).1, (hsx' ζ hζ).2⟩, hw'⟩

/-- **Homotopy invariance.** -/
theorem hasPoleDegree_homotopy {F : ℝ × ℂ → ℝ × ℂ}
    (hF : ContinuousOn F (Icc 0 1 ×ˢ closedBall 0 1))
    (h0 : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1, F x ≠ 0)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ, (F (t, rim θ)).2 ≠ 0)
    (hf : ∀ ζ ∈ closedBall (0 : ℂ) 1, F (0, ζ) = f ζ)
    (hf' : ∀ ζ ∈ closedBall (0 : ℂ) 1, F (1, ζ) = f' ζ) (h : HasPoleDegree f n) :
    HasPoleDegree f' n :=
  hasPoleDegree_homotopy_of_not_south_rim hF h0
    (fun t ht θ => not_south_of_snd_ne_zero (hb t ht θ)) hf hf' h

/-- **Value.**  A map which never points to the negative pole has the degree `0`. -/
theorem hasPoleDegree_of_not_south (hf : ContinuousOn f (closedBall 0 1))
    (h : ∀ ζ ∈ closedBall (0 : ℂ) 1, len (f ζ) + (f ζ).1 ≠ 0) : HasPoleDegree f 0 := by
  refine ⟨fun ζ => (((len (f ζ) + (f ζ).1 : ℝ) : ℂ), (f ζ).2), ?_, fun ζ hζ => ⟨?_, ?_⟩, ?_⟩
  · exact (Complex.continuous_ofReal.comp_continuousOn
      ((continuous_len.comp_continuousOn hf).add hf.fst)).prodMk hf.snd
  · exact ⟨by linear_combination mul_conj_snd (f ζ), by ring⟩
  · exact fun e => h ζ hζ (Complex.ofReal_eq_zero.1 (congrArg Prod.fst e))
  · exact winds_of_ne_zero (g := fun ζ => ((len (f ζ) + (f ζ).1 : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp_continuousOn
        ((continuous_len.comp_continuousOn hf).add hf.fst))
      fun ζ hζ => Complex.ofReal_ne_zero.2 (h ζ hζ)

/-- **Value.**  A map which never points to the positive pole and whose `c` points outwards on
the boundary has the degree `-1`. -/
theorem hasPoleDegree_of_not_north (hf : ContinuousOn f (closedBall 0 1))
    (h : ∀ ζ ∈ closedBall (0 : ℂ) 1, len (f ζ) - (f ζ).1 ≠ 0)
    (hb : ∀ θ, 0 < ((f (rim θ)).2 * conj (rim θ)).re) : HasPoleDegree f (-1) := by
  refine ⟨fun ζ => (conj (f ζ).2, ((len (f ζ) - (f ζ).1 : ℝ) : ℂ)), ?_, fun ζ hζ => ⟨?_, ?_⟩, ?_⟩
  · exact (Complex.continuous_conj.comp_continuousOn hf.snd).prodMk
      (Complex.continuous_ofReal.comp_continuousOn
        ((continuous_len.comp_continuousOn hf).sub hf.fst))
  · exact ⟨by ring, by linear_combination mul_conj_snd (f ζ)⟩
  · exact fun e => h ζ hζ (Complex.ofReal_eq_zero.1 (congrArg Prod.snd e))
  · have hc : Continuous fun θ => conj (f (rim θ)).2 * rim θ :=
      (Complex.continuous_conj.comp (hf.snd.comp_continuous continuous_rim rim_mem)).mul
        continuous_rim
    have h1 := (winds_rim.conj).mul (winds_of_re_pos hc (fun θ => ?_) (by rw [rim_two_pi]))
    · obtain ⟨ℓ, hℓ, he, hn⟩ := h1
      refine ⟨ℓ, hℓ, fun θ => ?_, by simpa using hn⟩
      rw [he]
      have : rim θ * conj (rim θ) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_rim]
        norm_num
      linear_combination conj (f (rim θ)).2 * this
    · have := hb θ
      rwa [← Complex.conj_re, map_mul, Complex.conj_conj] at this

end PoleDegree
