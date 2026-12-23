import Canon.NumberTheory.QuadraticForm.HasseMinkowski
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Sqrt

open QuadraticMap Finset

/-- A diagonal form with unit weights takes the value `aᵢ` at the basis vector `eᵢ`. -/
theorem hmSanity_wss_single {K : Type*} [Field K] {n : ℕ} (a : Fin n → Kˣ) (i : Fin n) :
    weightedSumSquares K a (Pi.single i 1) = a i := by
  rw [weightedSumSquares_apply, Finset.sum_eq_single i]
  · simp [Units.smul_def]
  · intro k _ hk
    simp [hk]
  · simp

/-- The polar form of a diagonal form with unit weights. -/
theorem hmSanity_polar_wss {K : Type*} [Field K] {n : ℕ} (a : Fin n → Kˣ) (x y : Fin n → K) :
    polar (weightedSumSquares K a) x y = ∑ k, (a k : K) * (2 * (x k * y k)) := by
  simp only [polar, weightedSumSquares_apply, Pi.add_apply, Units.smul_def, smul_eq_mul]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- A diagonal form with `n` unit weights has rank `n` when `2 ≠ 0`. -/
theorem hmSanity_rank_wss {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ} (a : Fin n → Kˣ) :
    (weightedSumSquares K a).rank = n := by
  have hinj : Function.Injective (polarBilin (weightedSumSquares K a)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    funext i
    have h := LinearMap.congr_fun hv (Pi.single i 1)
    rw [polarBilin_apply_apply, hmSanity_polar_wss] at h
    simpa [Pi.single_apply, h2, (a i).ne_zero] using h
  rw [QuadraticMap.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]

/-- A form equivalent to a diagonal form in `n` variables lives on `Kⁿ`. -/
theorem hmSanity_dim {K : Type*} [Field K] {m n : ℕ} {Q : QuadraticForm K (Fin m → K)}
    {a : Fin n → Kˣ} (h : Q.Equivalent (weightedSumSquares K a)) : m = n := by
  obtain ⟨e⟩ := h
  simpa using e.toLinearEquiv.finrank_eq

/-- A diagonal form is diagonalized by its own weights. -/
theorem hmSanity_ex {K : Type*} [Field K] {m : ℕ} (c : Fin m → Kˣ) :
    ∃ n, ∃ a : Fin n → Kˣ, (weightedSumSquares K c).Equivalent (weightedSumSquares K a) :=
  ⟨m, c, ⟨.refl _⟩⟩

/-- The form `∑ c Xᵢ²` with a constant weight. -/
theorem hmSanity_wss_const_apply {n : ℕ} (c : ℝˣ) (v : Fin n → ℝ) :
    weightedSumSquares ℝ (fun _ : Fin n => c) v = c * ∑ i, v i * v i := by
  simp [weightedSumSquares_apply, Units.smul_def, Finset.mul_sum]

/-- `∑ vᵢ² > 0` for a nonzero real vector. -/
theorem hmSanity_sum_sq_pos {n : ℕ} {v : Fin n → ℝ} (hv : v ≠ 0) : 0 < ∑ i, v i * v i := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, mem_univ _, mul_self_pos.2 hi⟩

/-- Every diagonalization of a negative definite real form has negative weights. -/
theorem hmSanity_weights_neg {V : Type*} [AddCommGroup V] [Module ℝ V] {Q : QuadraticForm ℝ V}
    (hQ : ∀ v, v ≠ 0 → Q v < 0) {n : ℕ} {a : Fin n → ℝˣ}
    (h : Q.Equivalent (weightedSumSquares ℝ a)) (i : Fin n) : (a i : ℝ) < 0 := by
  obtain ⟨e⟩ := h
  have h1 := e.symm.map_app (Pi.single i 1)
  rw [hmSanity_wss_single] at h1
  rw [← h1]
  exact hQ _ (by simp)

/-- Every diagonalization of a positive definite real form has positive weights. -/
theorem hmSanity_weights_pos {V : Type*} [AddCommGroup V] [Module ℝ V] {Q : QuadraticForm ℝ V}
    (hQ : ∀ v, v ≠ 0 → 0 < Q v) {n : ℕ} {a : Fin n → ℝˣ}
    (h : Q.Equivalent (weightedSumSquares ℝ a)) (i : Fin n) : 0 < (a i : ℝ) := by
  obtain ⟨e⟩ := h
  have h1 := e.symm.map_app (Pi.single i 1)
  rw [hmSanity_wss_single] at h1
  rw [← h1]
  exact hQ _ (by simp)

/-- `-∑ Xᵢ²` is negative definite. -/
theorem hmSanity_negDef {n : ℕ} (v : Fin n → ℝ) (hv : v ≠ 0) :
    weightedSumSquares ℝ (fun _ : Fin n => (-1 : ℝˣ)) v < 0 := by
  rw [hmSanity_wss_const_apply, Units.val_neg, Units.val_one, neg_one_mul, neg_lt_zero]
  exact hmSanity_sum_sq_pos hv

/-- `∑ Xᵢ²` is positive definite. -/
theorem hmSanity_posDef {n : ℕ} (v : Fin n → ℝ) (hv : v ≠ 0) :
    0 < weightedSumSquares ℝ (fun _ : Fin n => (1 : ℝˣ)) v := by
  rw [hmSanity_wss_const_apply, Units.val_one, one_mul]
  exact hmSanity_sum_sq_pos hv

/-- A positive real is trivial in `ℝ^×/ℝ^×²`. -/
theorem hmSanity_class_eq_one {u : ℝˣ} (hu : 0 < (u : ℝ)) :
    (QuotientGroup.mk u : ℝˣ ⧸ (powMonoidHom 2 : ℝˣ →* ℝˣ).range) = 1 := by
  rw [QuotientGroup.eq_one_iff]
  refine ⟨Units.mk0 (√(u : ℝ)) (Real.sqrt_pos.2 hu).ne', ?_⟩
  ext
  simp [Real.sq_sqrt hu.le]

/-- `(a², b) = 1` for all `a, b ∈ K^×`, over every field: `X² - a²Y² - bZ²` vanishes at
`(a, 1, 0)`. Catches the sign flip `X² + aY² + bZ²` and the swapped values `±1`.
Catalogue: nt-def-hilbert-symbol-3. -/
theorem quadraticHilbertSymbol_sq_left {K : Type*} [Field K] (a b : Kˣ) :
    quadraticHilbertSymbol (a ^ 2) b = 1 := by
  rw [quadraticHilbertSymbol, if_pos]
  refine ⟨![(a : K), 1, 0], fun h => by simpa using congr_fun h 1, ?_⟩
  simp [weightedSumSquares_apply, Fin.sum_univ_three, _root_.sq]

/-- Over `ℝ`, `(a, b) = -1` when `a < 0` and `b < 0`: `X² - aY² - bZ²` is positive definite. In
particular `(-1, -1) = -1`. Catches a symbol that lets the zero vector represent `0` (always `1`).
Catalogue: nt-def-hilbert-symbol-3. -/
theorem quadraticHilbertSymbol_real_of_neg {a b : ℝˣ} (ha : (a : ℝ) < 0) (hb : (b : ℝ) < 0) :
    quadraticHilbertSymbol a b = -1 := by
  rw [quadraticHilbertSymbol, if_neg]
  rintro ⟨v, hv, h0⟩
  simp [weightedSumSquares_apply, Fin.sum_univ_three] at h0
  have p1 := mul_nonneg (neg_nonneg.2 ha.le) (mul_self_nonneg (v 1))
  have p2 := mul_nonneg (neg_nonneg.2 hb.le) (mul_self_nonneg (v 2))
  have p0 := mul_self_nonneg (v 0)
  have e0 : v 0 = 0 := mul_self_eq_zero.1 (by nlinarith)
  have h1 : -(a : ℝ) * (v 1 * v 1) = 0 := by nlinarith
  have h2 : -(b : ℝ) * (v 2 * v 2) = 0 := by nlinarith
  have e1 : v 1 = 0 := mul_self_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (neg_pos.2 ha).ne')
  have e2 : v 2 = 0 := mul_self_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (neg_pos.2 hb).ne')
  exact hv (by ext i; fin_cases i <;> simp [e0, e1, e2])

/-- Over `ℂ`, every Hilbert symbol is `1` (every element of `ℂ^×` is a square). Catches a symbol
that is `-1` off the squares.
Catalogue: nt-def-hilbert-symbol-3. -/
theorem quadraticHilbertSymbol_complex (a b : ℂˣ) : quadraticHilbertSymbol a b = 1 := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self (a : ℂ)
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hz
  have ha : a = Units.mk0 z hz0 ^ 2 := by
    ext
    simp [hz, _root_.sq]
  rw [ha]
  exact quadraticHilbertSymbol_sq_left _ _

/-- Over `ℝ`, with all weights negative, a product of Hilbert symbols over any set of
pairs of indices is `(-1)^{#pairs}`. -/
theorem hmSanity_prod_neg {n : ℕ} (a : Fin n → ℝˣ) (ha : ∀ i, (a i : ℝ) < 0)
    (s : Finset (Fin n × Fin n)) :
    ∏ p ∈ s, quadraticHilbertSymbol (a p.1) (a p.2) = (-1) ^ s.card := by
  rw [Finset.prod_congr rfl (fun p _ => quadraticHilbertSymbol_real_of_neg (ha p.1) (ha p.2)),
    Finset.prod_const]

/-- Test (Milne, p. 256, `t = 1`): over `ℝ`, `S(-X²) = (-1, -1) = -1 = (-1)^{t(t+1)/2}`. Catches
Serre's `∏_{i<j}` in place of Milne's `∏_{i≤j}` (which gives `1`).
Catalogue: nt-def-hasse-invariant. -/
theorem hasseInvariant_neg_sq_real :
    (weightedSumSquares ℝ (fun _ : Fin 1 => (-1 : ℝˣ))).hasseInvariant = -1 := by
  have key : ∀ n (a : Fin n → ℝˣ), (weightedSumSquares ℝ (fun _ : Fin 1 => (-1 : ℝˣ))).Equivalent
      (weightedSumSquares ℝ a) → hasseInvariantOfWeights a = -1 := by
    intro n a h
    obtain rfl := hmSanity_dim h
    rw [hasseInvariantOfWeights, hmSanity_prod_neg a (hmSanity_weights_neg hmSanity_negDef h)]
    decide
  have hex := hmSanity_ex (K := ℝ) (fun _ : Fin 1 => (-1 : ℝˣ))
  rw [hasseInvariant, dif_pos hex]
  exact key _ _ hex.choose_spec.choose_spec

/-- Over `ℝ`, `d(-X²)` is the class of `-1` in `ℝ^×/ℝ^×²`. Catches a discriminant that ignores
the weights.
Catalogue: nt-def-hasse-invariant. -/
theorem discrClass_neg_sq_real :
    (weightedSumSquares ℝ (fun _ : Fin 1 => (-1 : ℝˣ))).discrClass = QuotientGroup.mk (-1) := by
  have key : ∀ n (a : Fin n → ℝˣ), (weightedSumSquares ℝ (fun _ : Fin 1 => (-1 : ℝˣ))).Equivalent
      (weightedSumSquares ℝ a) →
      (QuotientGroup.mk (∏ i, a i) : ℝˣ ⧸ (powMonoidHom 2 : ℝˣ →* ℝˣ).range) =
        QuotientGroup.mk (-1) := by
    intro n a h
    obtain rfl := hmSanity_dim h
    have h0 := hmSanity_weights_neg hmSanity_negDef h 0
    rw [Fin.prod_univ_one, QuotientGroup.eq, ← QuotientGroup.eq_one_iff]
    exact hmSanity_class_eq_one (by simp [h0])
  have hex := hmSanity_ex (K := ℝ) (fun _ : Fin 1 => (-1 : ℝˣ))
  rw [discrClass, dif_pos hex]
  exact key _ _ hex.choose_spec.choose_spec

/-- Over `ℝ`, `d(X² + Y²) = 1` in `ℝ^×/ℝ^×²`. Catches the signed discriminant
`(-1)^{n(n-1)/2} a₁⋯aₙ`, which gives the class of `-1`.
Catalogue: nt-def-hasse-invariant. -/
theorem discrClass_sq_add_sq_real :
    (weightedSumSquares ℝ (fun _ : Fin 2 => (1 : ℝˣ))).discrClass = 1 := by
  have key : ∀ n (a : Fin n → ℝˣ), (weightedSumSquares ℝ (fun _ : Fin 2 => (1 : ℝˣ))).Equivalent
      (weightedSumSquares ℝ a) →
      (QuotientGroup.mk (∏ i, a i) : ℝˣ ⧸ (powMonoidHom 2 : ℝˣ →* ℝˣ).range) = 1 := by
    intro n a h
    obtain rfl := hmSanity_dim h
    rw [Fin.prod_univ_two]
    exact hmSanity_class_eq_one (by
      rw [Units.val_mul]
      exact mul_pos (hmSanity_weights_pos hmSanity_posDef h 0)
        (hmSanity_weights_pos hmSanity_posDef h 1))
  have hex := hmSanity_ex (K := ℝ) (fun _ : Fin 2 => (1 : ℝˣ))
  rw [discrClass, dif_pos hex]
  exact key _ _ hex.choose_spec.choose_spec

/-- Degenerate case: the form on the zero space `K⁰` has `d = 1`, `S = 1` and `ε = 1`, over every
field.
Catalogue: nt-def-hasse-invariant. -/
theorem invariants_zero_space {K : Type*} [Field K] (Q : QuadraticForm K (Fin 0 → K)) :
    Q.discrClass = 1 ∧ Q.hasseInvariant = 1 ∧ Q.serreInvariant = 1 := by
  by_cases h : ∃ n, ∃ a : Fin n → Kˣ, Q.Equivalent (weightedSumSquares K a)
  · have key : ∀ n (a : Fin n → Kˣ), Q.Equivalent (weightedSumSquares K a) →
        (QuotientGroup.mk (∏ i, a i) : Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range) = 1 ∧
          hasseInvariantOfWeights a = 1 ∧ serreInvariantOfWeights a = 1 := by
      intro n a hQ
      obtain rfl := hmSanity_dim hQ
      simp [hasseInvariantOfWeights, serreInvariantOfWeights]
    obtain ⟨h1, h2, h3⟩ := key _ _ h.choose_spec.choose_spec
    exact ⟨by rw [discrClass, dif_pos h]; exact h1, by rw [hasseInvariant, dif_pos h]; exact h2,
      by rw [serreInvariant, dif_pos h]; exact h3⟩
  · exact ⟨by rw [discrClass, dif_neg h], by rw [hasseInvariant, dif_neg h],
      by rw [serreInvariant, dif_neg h]⟩

/-- Test (Milne, p. 256): over `ℂ`, `S(q) = 1` for every quadratic form `q`.
Catalogue: nt-def-hasse-invariant-2. -/
theorem hasseInvariant_complex {V : Type*} [AddCommGroup V] [Module ℂ V]
    (Q : QuadraticForm ℂ V) : Q.hasseInvariant = 1 := by
  by_cases h : ∃ n, ∃ a : Fin n → ℂˣ, Q.Equivalent (weightedSumSquares ℂ a)
  · rw [hasseInvariant, dif_pos h, hasseInvariantOfWeights]
    exact Finset.prod_eq_one fun p _ => quadraticHilbertSymbol_complex _ _
  · rw [hasseInvariant, dif_neg h]

/-- Test (Milne, p. 256, `t = 2`): over `ℝ`, `S(-X² - Y²) = (-1)^{t(t+1)/2} = -1` and
`d(-X² - Y²) = (-1)^t = 1`.
Catalogue: nt-def-hasse-invariant-2. -/
theorem invariants_neg_sq_add_neg_sq_real :
    (weightedSumSquares ℝ (fun _ : Fin 2 => (-1 : ℝˣ))).hasseInvariant = -1 ∧
      (weightedSumSquares ℝ (fun _ : Fin 2 => (-1 : ℝˣ))).discrClass = 1 := by
  have key : ∀ n (a : Fin n → ℝˣ), (weightedSumSquares ℝ (fun _ : Fin 2 => (-1 : ℝˣ))).Equivalent
      (weightedSumSquares ℝ a) → hasseInvariantOfWeights a = -1 ∧
        (QuotientGroup.mk (∏ i, a i) : ℝˣ ⧸ (powMonoidHom 2 : ℝˣ →* ℝˣ).range) = 1 := by
    intro n a h
    obtain rfl := hmSanity_dim h
    have hneg := hmSanity_weights_neg hmSanity_negDef h
    refine ⟨?_, ?_⟩
    · rw [hasseInvariantOfWeights, hmSanity_prod_neg a hneg]
      decide
    · rw [Fin.prod_univ_two]
      exact hmSanity_class_eq_one (by
        rw [Units.val_mul]
        exact mul_pos_of_neg_of_neg (hneg 0) (hneg 1))
  have hex := hmSanity_ex (K := ℝ) (fun _ : Fin 2 => (-1 : ℝˣ))
  obtain ⟨h1, h2⟩ := key _ _ hex.choose_spec.choose_spec
  exact ⟨by rw [hasseInvariant, dif_pos hex]; exact h1, by rw [discrClass, dif_pos hex]; exact h2⟩

/-- Over `ℝ`, `ε(-X²) = 1` (an empty product), while `S(-X²) = -1`. Catches `ε` computed with
`∏_{i≤j}` (Milne's `S`).
Catalogue: nt-def-serre-s-invariant-q-and-its-relation-to-the-hasse-invariant. -/
theorem serreInvariant_neg_sq_real :
    (weightedSumSquares ℝ (fun _ : Fin 1 => (-1 : ℝˣ))).serreInvariant = 1 := by
  have key : ∀ n (a : Fin n → ℝˣ), (weightedSumSquares ℝ (fun _ : Fin 1 => (-1 : ℝˣ))).Equivalent
      (weightedSumSquares ℝ a) → serreInvariantOfWeights a = 1 := by
    intro n a h
    obtain rfl := hmSanity_dim h
    rw [serreInvariantOfWeights, hmSanity_prod_neg a (hmSanity_weights_neg hmSanity_negDef h)]
    decide
  have hex := hmSanity_ex (K := ℝ) (fun _ : Fin 1 => (-1 : ℝˣ))
  rw [serreInvariant, dif_pos hex]
  exact key _ _ hex.choose_spec.choose_spec

/-- Over `ℝ`, `ε(-X² - Y²) = (-1, -1) = -1`. Catches an `ε` that drops the off-diagonal terms.
Catalogue: nt-def-serre-s-invariant-q-and-its-relation-to-the-hasse-invariant. -/
theorem serreInvariant_neg_sq_add_neg_sq_real :
    (weightedSumSquares ℝ (fun _ : Fin 2 => (-1 : ℝˣ))).serreInvariant = -1 := by
  have key : ∀ n (a : Fin n → ℝˣ), (weightedSumSquares ℝ (fun _ : Fin 2 => (-1 : ℝˣ))).Equivalent
      (weightedSumSquares ℝ a) → serreInvariantOfWeights a = -1 := by
    intro n a h
    obtain rfl := hmSanity_dim h
    rw [serreInvariantOfWeights, hmSanity_prod_neg a (hmSanity_weights_neg hmSanity_negDef h)]
    decide
  have hex := hmSanity_ex (K := ℝ) (fun _ : Fin 2 => (-1 : ℝˣ))
  rw [serreInvariant, dif_pos hex]
  exact key _ _ hex.choose_spec.choose_spec

/-- The relation `S(q) = ε(q) · (-1, d(q))` for `q = -X²` over `ℝ`, where `d(q) = -1`:
`-1 = 1 · (-1, -1)`.
Catalogue: nt-def-serre-s-invariant-q-and-its-relation-to-the-hasse-invariant. -/
theorem hasseInvariant_eq_serreInvariant_mul_neg_sq_real :
    (weightedSumSquares ℝ (fun _ : Fin 1 => (-1 : ℝˣ))).hasseInvariant =
      (weightedSumSquares ℝ (fun _ : Fin 1 => (-1 : ℝˣ))).serreInvariant *
        quadraticHilbertSymbol (-1 : ℝˣ) (-1) := by
  rw [hasseInvariant_neg_sq_real, serreInvariant_neg_sq_real,
    quadraticHilbertSymbol_real_of_neg (by norm_num) (by norm_num), one_mul]

/-- Degenerate case: over every field, `(0, d, s)` is realizable exactly when `d = 1` and `s = 1`.
Catalogue: nt-def-realizable-system-of-invariants-of-a-quadratic-form. -/
theorem isRealizable_zero_iff {K : Type*} [Field K]
    (d : Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range) (s : ℤˣ) :
    IsRealizable K 0 d s ↔ d = 1 ∧ s = 1 := by
  constructor
  · rintro ⟨q, -, hd, hs⟩
    obtain ⟨h1, h2, -⟩ := invariants_zero_space q
    exact ⟨hd.symm.trans h1, hs.symm.trans h2⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨0, ?_, (invariants_zero_space 0).1, (invariants_zero_space 0).2.1⟩
    rw [QuadraticMap.rank, LinearMap.finrank_range_of_inj (fun x y _ => Subsingleton.elim x y),
      Module.finrank_fin_fun]

/-- Non-instance: over `ℂ` no system `(n, d, -1)` is realizable. Catches a realizability that
ignores the Hasse invariant.
Catalogue: nt-def-realizable-system-of-invariants-of-a-quadratic-form. -/
theorem not_isRealizable_complex (n : ℕ) (d : ℂˣ ⧸ (powMonoidHom 2 : ℂˣ →* ℂˣ).range) :
    ¬ IsRealizable ℂ n d (-1) := by
  rintro ⟨q, -, -, hs⟩
  rw [hasseInvariant_complex] at hs
  exact absurd hs (by decide)

/-- Over `ℝ`, `(1, -1, -1)` is realizable, by `-X²`.
Catalogue: nt-def-realizable-system-of-invariants-of-a-quadratic-form. -/
theorem isRealizable_real_neg_sq : IsRealizable ℝ 1 (QuotientGroup.mk (-1)) (-1) :=
  ⟨weightedSumSquares ℝ (fun _ : Fin 1 => (-1 : ℝˣ)), hmSanity_rank_wss two_ne_zero _,
    discrClass_neg_sq_real, hasseInvariant_neg_sq_real⟩

/-- Over `ℝ`, `(n, d, s, t) = (1, -1, -1, 1)` is realizable, by `-X²` (index of negativity `1`).
Catches an index of negativity read as the number of positive squares.
Catalogue: nt-def-realizable-system-of-invariants-of-a-quadratic-form. -/
theorem isRealizableReal_neg_sq : IsRealizableReal 1 (QuotientGroup.mk (-1)) (-1) 1 := by
  refine ⟨weightedSumSquares ℝ (fun _ : Fin 1 => (-1 : ℝˣ)), hmSanity_rank_wss two_ne_zero _,
    discrClass_neg_sq_real, hasseInvariant_neg_sq_real, ?_⟩
  have he : weightedSumSquares ℝ (fun _ : Fin 1 => (-1 : ℝˣ)) =
      weightedSumSquares ℝ (fun _ : Fin 1 => (-1 : ℝ)) := by
    ext v
    simp [weightedSumSquares_apply, Units.smul_def]
  rw [he, QuadraticForm.sigNeg_weightedSumSquares]
  simp

/-- Degenerate case: over `ℝ`, `(0, d, s, t)` is realizable exactly when `d = 1`, `s = 1` and
`t = 0` (the form on the zero space).
Catalogue: nt-def-realizable-system-of-invariants-of-a-quadratic-form. -/
theorem isRealizableReal_zero_iff (d : ℝˣ ⧸ (powMonoidHom 2 : ℝˣ →* ℝˣ).range) (s : ℤˣ)
    (t : ℕ) : IsRealizableReal 0 d s t ↔ d = 1 ∧ s = 1 ∧ t = 0 := by
  have ht : ∀ q : QuadraticForm ℝ (Fin 0 → ℝ), sigNeg q = 0 := fun q =>
    Nat.eq_zero_of_le_zero (by simpa using sigPos_le_finrank (-q))
  constructor
  · rintro ⟨q, -, hd, hs, hq⟩
    obtain ⟨h1, h2, -⟩ := invariants_zero_space q
    exact ⟨hd.symm.trans h1, hs.symm.trans h2, hq.symm.trans (ht q)⟩
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨0, ?_, (invariants_zero_space 0).1, (invariants_zero_space 0).2.1, ht 0⟩
    rw [QuadraticMap.rank, LinearMap.finrank_range_of_inj (fun x y _ => Subsingleton.elim x y),
      Module.finrank_fin_fun]

/-- A real unit whose class in `ℝ^×/ℝ^×²` is trivial is positive. -/
theorem hmSanity_pos_of_class_eq_one {u : ℝˣ}
    (hu : (QuotientGroup.mk u : ℝˣ ⧸ (powMonoidHom 2 : ℝˣ →* ℝˣ).range) = 1) : 0 < (u : ℝ) := by
  obtain ⟨y, hy⟩ := (QuotientGroup.eq_one_iff u).1 hu
  rw [← hy]
  simp [_root_.sq, y.ne_zero]

/-- A real form of rank `n` on `ℝⁿ` is diagonalized by units. -/
theorem hmSanity_ex_of_rank {n : ℕ} {q : QuadraticForm ℝ (Fin n → ℝ)} (hr : q.rank = n) :
    ∃ m, ∃ a : Fin m → ℝˣ, q.Equivalent (weightedSumSquares ℝ a) := by
  have hker : LinearMap.ker (polarBilin q) = ⊥ := by
    have h := LinearMap.finrank_range_add_finrank_ker (polarBilin q)
    rw [← QuadraticMap.rank, hr, Module.finrank_fin_fun] at h
    exact Submodule.finrank_eq_zero.1 (by omega)
  have hsep : (associated (R := ℝ) q).SeparatingLeft := by
    intro x hx
    have hx' : polarBilin q x = 0 := by
      refine LinearMap.ext fun y => ?_
      have := hx y
      rw [associated_apply] at this
      rw [polarBilin_apply_apply, LinearMap.zero_apply, polar]
      simpa [Module.End.smul_def] using this
    simpa [hker] using (LinearMap.mem_ker.2 hx' : x ∈ LinearMap.ker (polarBilin q))
  obtain ⟨w, hw⟩ := q.equivalent_weightedSumSquares_units_of_nondegenerate' hsep
  exact ⟨_, w, hw⟩

/-- Non-instance: over `ℝ`, `(n, d, s, t) = (2, 1, 1, 1)` is not realizable. A form of rank `2`
with index of negativity `1` has one positive and one negative weight, so `d` is the class of
`-1`. Catches a realizability that drops `n(q) = n`: the degenerate form `-X₁²` on `ℝ²` has no
diagonalization by units, so `d = 1` and `S = 1` by the fallback, and index of negativity `1`.
Catalogue: nt-def-realizable-system-of-invariants-of-a-quadratic-form. -/
theorem not_isRealizableReal_two_one_one_one : ¬ IsRealizableReal 2 1 1 1 := by
  rintro ⟨q, hr, hd, -, ht⟩
  have key : ∀ n (a : Fin n → ℝˣ), q.Equivalent (weightedSumSquares ℝ a) →
      (QuotientGroup.mk (∏ i, a i) : ℝˣ ⧸ (powMonoidHom 2 : ℝˣ →* ℝˣ).range) ≠ 1 := by
    intro n a h hmk
    obtain rfl := hmSanity_dim h
    have he : weightedSumSquares ℝ a = weightedSumSquares ℝ (fun i => (a i : ℝ)) := by
      ext v
      simp [weightedSumSquares_apply, Units.smul_def]
    rw [he] at h
    have hc := QuadraticForm.sigNeg_of_equiv_weightedSumSquares h
    rw [ht] at hc
    have hp := hmSanity_pos_of_class_eq_one hmk
    rw [Fin.prod_univ_two, Units.val_mul] at hp
    rcases (a 0).ne_zero.lt_or_gt with h0 | h0 <;> rcases (a 1).ne_zero.lt_or_gt with h1 | h1
    · have : {i : Fin 2 | (a i : ℝ) < 0} = Set.univ := by
        ext i; fin_cases i <;> simp [h0, h1]
      rw [this, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hc
      omega
    · nlinarith
    · nlinarith
    · have : {i : Fin 2 | (a i : ℝ) < 0} = ∅ := by
        ext i; fin_cases i <;> simp [h0.le, h1.le, not_lt.2]
      rw [this, Set.ncard_empty] at hc
      omega
  have hex := hmSanity_ex_of_rank hr
  rw [discrClass, dif_pos hex] at hd
  exact key _ _ hex.choose_spec.choose_spec hd

