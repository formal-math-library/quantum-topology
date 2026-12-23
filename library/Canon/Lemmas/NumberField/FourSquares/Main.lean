import Canon.Lemmas.NumberField.FourSquares.NormTheorem
import Mathlib.Algebra.Ring.Identities

/-!
# Totally positive elements of number fields are sums of four squares

Siegel's four-square theorem. A totally positive `x` is multiplied by a sum of four squares `g`
so that in `L = K(√(-xg))` both `2` and `3` have even order at the primes above them. By the norm
theorem `-2 = y² + 3 z²` in `L`, so the sum of four squares is isotropic over `L`, and then `xg`
is a sum of four squares in `K`.
-/

open IsDedekindDomain WithZero NumberField

namespace NumberField

open LocalSquares

namespace LocalSquares

variable {K : Type*} [Field K]

/-- Being a sum of four squares. -/
def IsSumFourSq (c : K) : Prop := ∃ a b e f : K, c = a ^ 2 + b ^ 2 + e ^ 2 + f ^ 2

/-- Sums of four squares are closed under multiplication. -/
theorem IsSumFourSq.mul {c d : K} (hc : IsSumFourSq c) (hd : IsSumFourSq d) :
    IsSumFourSq (c * d) := by
  obtain ⟨a, b, e, f, rfl⟩ := hc
  obtain ⟨a', b', e', f', rfl⟩ := hd
  exact ⟨_, _, _, _, (sum_four_sq_mul_sum_four_sq ..)⟩

/-- Squares are sums of four squares. -/
theorem IsSumFourSq.sq (t : K) : IsSumFourSq (t ^ 2) := ⟨t, 0, 0, 0, by ring⟩

/-- A sum of four squares divided by a nonzero one is a sum of four squares. -/
theorem IsSumFourSq.div {c d : K} (hc : IsSumFourSq c) (hd : IsSumFourSq d) :
    IsSumFourSq (c / d) := by
  rcases eq_or_ne d 0 with rfl | h
  · simpa using IsSumFourSq.sq (0 : K)
  · rw [show c / d = c * d * d⁻¹ ^ 2 by field_simp]
    exact (hc.mul hd).mul (IsSumFourSq.sq _)

/-- If the sum of four squares is isotropic, everything is a sum of four squares. -/
theorem isSumFourSq_of_isotropic [CharZero K] {a b e f : K}
    (h : a ^ 2 + b ^ 2 + e ^ 2 + f ^ 2 = 0) (hne : a ≠ 0 ∨ b ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0) (t : K) :
    IsSumFourSq t := by
  have key : ∀ a b e f : K, a ^ 2 + b ^ 2 + e ^ 2 + f ^ 2 = 0 → a ≠ 0 → IsSumFourSq t := by
    intro a b e f h ha
    refine ⟨(t + 1) / 2, b / a * ((t - 1) / 2), e / a * ((t - 1) / 2), f / a * ((t - 1) / 2), ?_⟩
    field_simp
    linear_combination (-((t - 1) ^ 2)) * h
  rcases hne with h' | h' | h' | h'
  · exact key a b e f h h'
  · exact key b a e f (by linear_combination h) h'
  · exact key e b a f (by linear_combination h) h'
  · exact key f b e a (by linear_combination h) h'

variable [NumberField K]

/-- A value in the valuation group is a square exactly when its logarithm is even. -/
theorem exists_sq_iff (v : HeightOneSpectrum (𝓞 K)) {γ : ℤᵐ⁰} (hγ : γ ≠ 0) :
    (∃ t : K, γ = v.valuation K t ^ 2) ↔ 2 ∣ log γ := by
  constructor
  · rintro ⟨t, rfl⟩
    rw [log_pow]
    exact ⟨log (v.valuation K t), by simp⟩
  · rintro ⟨m, hm⟩
    obtain ⟨t, ht⟩ := v.valuation_surjective K (exp m)
    refine ⟨t, ?_⟩
    rw [ht, ← exp_nsmul, nsmul_eq_mul, Nat.cast_ofNat, ← hm, exp_log hγ]

/-- Over `2`, every unit is a local class of a value of `y² + 3 z²`. -/
theorem unit_mem_localNorms_neg_three (v : HeightOneSpectrum (𝓞 K)) (h2 : v.valuation K 2 < 1)
    {u : Kˣ} (hu : v.valuation K (u : K) = 1) : u ∈ localNorms v (-3) := by
  set c : K := (u : K)⁻¹ with hc
  have hc1 : v.valuation K c = 1 := by rw [hc, map_inv₀, hu, inv_one]
  obtain ⟨Y, hY, hY'⟩ := exists_sq_residue v h2 hc1.le
  have hY1 : v.valuation K Y = 1 := by
    refine le_antisymm hY (not_lt.1 fun h => ?_)
    have := (v.valuation K).map_add_lt hY'
      (show v.valuation K (Y ^ 2) < 1 by rw [map_pow]; exact pow_lt_one₀ zero_le h two_ne_zero)
    rw [sub_add_cancel, hc1] at this
    exact this.false
  have hY0 : Y ≠ 0 := fun h => by simp [h] at hY1
  have step : ∀ n : ℕ, ∃ δ : K, v.valuation K δ ≤ 1 ∧
      v.valuation K (c - (δ ^ 2 + δ * Y + Y ^ 2)) ≤ exp (-(n + 1 : ℤ)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨0, by simp, ?_⟩
      rw [show c - ((0 : K) ^ 2 + 0 * Y + Y ^ 2) = c - Y ^ 2 by ring]
      rcases eq_or_ne (v.valuation K (c - Y ^ 2)) 0 with h | h
      · rw [h]; exact zero_le
      · rw [← exp_log h, ← exp_zero, exp_lt_exp] at hY'
        rw [← exp_log h, exp_le_exp]; omega
    | succ n ih =>
      obtain ⟨δ, hδ, hE⟩ := ih
      set E := c - (δ ^ 2 + δ * Y + Y ^ 2) with hEdef
      have hE1 : v.valuation K E < 1 := hE.trans_lt (by rw [← exp_zero, exp_lt_exp]; omega)
      refine ⟨δ + E / Y, (v.valuation K).map_add_le hδ
        (by rw [map_div₀, hY1, div_one]; exact hE1.le), ?_⟩
      rw [show c - ((δ + E / Y) ^ 2 + (δ + E / Y) * Y + Y ^ 2)
        = -(E / Y * (2 * δ + E / Y)) by rw [hEdef]; field_simp; ring,
        Valuation.map_neg, map_mul, map_div₀, hY1, div_one]
      have hfac : v.valuation K (2 * δ + E / Y) ≤ exp (-1 : ℤ) := by
        refine (v.valuation K).map_add_le ?_ ?_
        · rw [map_mul, valuation_two]
          refine (mul_le_of_le_one_right' hδ).trans ?_
          rw [valuation_two, ← exp_zero, exp_lt_exp] at h2
          rw [exp_le_exp]; omega
        · rw [map_div₀, hY1, div_one]
          exact hE.trans (by rw [exp_le_exp]; omega)
      refine (mul_le_mul' hE hfac).trans ?_
      rw [← exp_add, exp_le_exp]
      omega
  obtain ⟨δ, -, hδ⟩ := step (2 * twoExp v)
  refine (mem_localNorms v).2 ⟨δ + Y / 2, Y / 2, ?_⟩
  rw [show (u : K) * ((δ + Y / 2) ^ 2 - -3 * (Y / 2) ^ 2) - 1
    = -((u : K) * (c - (δ ^ 2 + δ * Y + Y ^ 2))) by rw [hc]; field_simp; ring,
    Valuation.map_neg, map_mul, hu, one_mul, valuation_four]
  refine hδ.trans_lt ?_
  rw [exp_lt_exp]
  omega

/-- If `2` and `3` have square valuations, `-2` is a local norm from the extension by `√-3`. -/
theorem neg_two_mem_localNorms (v : HeightOneSpectrum (𝓞 K))
    (h2 : ∃ t : K, v.valuation K 2 = v.valuation K t ^ 2)
    (h3 : ∃ t : K, v.valuation K 3 = v.valuation K t ^ 2) :
    Units.mk0 (-2 : K) (by norm_num) ∈ localNorms v (-3) := by
  obtain ⟨t, ht⟩ := h2
  obtain ⟨s, hs⟩ := h3
  have ht0 : t ≠ 0 := fun h => by simp [h] at ht
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  set u : Kˣ := Units.mk0 (-2 : K) (by norm_num) * (Units.mk0 t ht0 ^ 2)⁻¹ with hu
  have hu1 : v.valuation K (u : K) = 1 := by
    simp [hu, ht, ht0]
  rw [show Units.mk0 (-2 : K) (by norm_num) = u * Units.mk0 t ht0 ^ 2 by rw [hu, inv_mul_cancel_right]]
  refine mul_mem ?_ (Subgroup.mem_sup_right (sq_mem_localSquares v _))
  rcases (valuation_two_le_one v).lt_or_eq with h2 | h2
  · exact unit_mem_localNorms_neg_three v h2 hu1
  · rw [show (-3 : K) = -3 * s⁻¹ ^ 2 * s ^ 2 by field_simp, localNorms, norms_mul_sq _ hs0,
      ← localNorms]
    refine unit_mem_localNorms_of_odd v h2 ?_ hu1
    rw [map_mul, Valuation.map_neg, hs, map_pow, map_inv₀, inv_pow, mul_inv_cancel₀]
    exact pow_ne_zero 2 ((v.valuation K).ne_zero_iff.2 hs0)

/-- In a totally complex field in which `2` and `3` have even order everywhere, the sum of four
squares is isotropic. -/
theorem exists_isotropic [IsTotallyComplex K]
    (h : ∀ v : HeightOneSpectrum (𝓞 K), (∃ t : K, v.valuation K 2 = v.valuation K t ^ 2) ∧
      ∃ t : K, v.valuation K 3 = v.valuation K t ^ 2) :
    ∃ a b e f : K, a ^ 2 + b ^ 2 + e ^ 2 + f ^ 2 = 0 ∧ (a ≠ 0 ∨ b ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0) := by
  by_cases hsq : IsSquare (-3 : K)
  · obtain ⟨s, hs⟩ := hsq
    exact ⟨s, 1, 1, 1, by linear_combination -hs, Or.inr (Or.inl one_ne_zero)⟩
  have hgood : ∀ v : HeightOneSpectrum (𝓞 K),
      v.valuation K (-3 : K) = 1 ∨ v.valuation K 2 = 1 := by
    intro v
    rw [Valuation.map_neg]
    rcases (valuation_two_le_one v).lt_or_eq with h2 | h2
    · left
      rw [show (3 : K) = 1 + 2 by norm_num]
      exact Valuation.map_one_add_of_lt _ h2
    · exact Or.inr h2
  obtain ⟨y, z, hyz⟩ := mem_norms.1 (mem_norms_of_forall (x := (-3 : K)) (by norm_num) hsq hgood
    fun v => neg_two_mem_localNorms v (h v).1 (h v).2)
  rw [Units.val_mk0] at hyz
  refine ⟨y, z + 1, z - 1, z, by linear_combination -hyz, ?_⟩
  by_cases hz : z + 1 = 0
  · exact Or.inr (Or.inr (Or.inl fun h => two_ne_zero (α := K) (by linear_combination hz - h)))
  · exact Or.inr (Or.inl hz)

/-- A totally positive `b` with odd order at the places over `6` where `2` or `3` has odd order
is a sum of four squares. -/
theorem isSumFourSq_of_parity {b : K} (hb0 : b ≠ 0) (hpos : ∀ f : K →+* ℝ, 0 < f b)
    (hpar : ∀ v : HeightOneSpectrum (𝓞 K),
      (2 ∣ log (v.valuation K 2) ∧ 2 ∣ log (v.valuation K 3)) ∨ ¬ 2 ∣ log (v.valuation K b)) :
    IsSumFourSq b := by
  by_cases hsq : IsSquare (-b)
  · obtain ⟨r, hr⟩ := hsq
    have : IsTotallyComplex K := ⟨fun v => by
      by_contra hv
      rw [InfinitePlace.not_isComplex_iff_isReal] at hv
      have := hpos (InfinitePlace.embedding_of_isReal hv)
      rw [show b = -(r * r) by rw [← hr, neg_neg], map_neg, map_mul] at this
      nlinarith [mul_self_nonneg (InfinitePlace.embedding_of_isReal hv r)]⟩
    have hpar' : ∀ v : HeightOneSpectrum (𝓞 K), 2 ∣ log (v.valuation K b) := fun v => by
      have hr0 : r ≠ 0 := fun h => hb0 (by simpa [h] using hr)
      rw [show b = -(r * r) by rw [← hr, neg_neg], Valuation.map_neg, map_mul,
        log_mul (by simpa using hr0) (by simpa using hr0)]
      exact ⟨_, (two_mul _).symm⟩
    obtain ⟨a, c, e, f, he, hne⟩ := exists_isotropic fun v => by
      have hv := (hpar v).resolve_right (not_not.2 (hpar' v))
      exact ⟨(exists_sq_iff v (by simp)).2 hv.1, (exists_sq_iff v (by simp)).2 hv.2⟩
    exact isSumFourSq_of_isotropic he hne b
  obtain ⟨M, _, _, _, ⟨D⟩⟩ := exists_quadraticData hsq
  have : IsTotallyComplex M := ⟨fun v => by
    by_contra hv
    rw [InfinitePlace.not_isComplex_iff_isReal] at hv
    set F := InfinitePlace.embedding_of_isReal hv
    have h1 := hpos (F.comp (algebraMap K M))
    have h2 := congrArg F D.sq_j
    simp only [map_pow, map_neg, RingHom.comp_apply] at h1 h2
    nlinarith [sq_nonneg (F D.j)]⟩
  obtain ⟨a, c, e, f, he, hne⟩ := exists_isotropic (K := M) fun w => by
    set v := QuadraticData.below (K := K) w with hv
    set n := QuadraticData.ram (K := K) w with hn
    have hlog : ∀ k : K, log (w.valuation M (algebraMap K M k)) = (n : ℤ) * log (v.valuation K k) :=
      fun k => by rw [QuadraticData.valuation_algebraMap (K := K), log_pow, nsmul_eq_mul]
    have key : ∀ k : K, k = 2 ∨ k = 3 → 2 ∣ log (w.valuation M (algebraMap K M k)) := by
      intro k hk
      rw [hlog]
      rcases hpar v with ⟨h2, h3⟩ | hodd
      · rcases hk with rfl | rfl
        exacts [Dvd.dvd.mul_left h2 _, Dvd.dvd.mul_left h3 _]
      · have hwb : 2 ∣ log (w.valuation M (algebraMap K M b)) := by
          rw [show b = -(-b) by ring, map_neg, ← D.sq_j, Valuation.map_neg, map_pow, log_pow]
          exact ⟨_, by rw [nsmul_eq_mul, Nat.cast_ofNat]⟩
        rw [hlog] at hwb
        exact Dvd.dvd.mul_right ((Int.prime_two.dvd_mul.1 hwb).resolve_right hodd) _
    have k2 := key 2 (Or.inl rfl)
    have k3 := key 3 (Or.inr rfl)
    rw [map_ofNat] at k2 k3
    exact ⟨(exists_sq_iff w (by simp)).2 k2, (exists_sq_iff w (by simp)).2 k3⟩
  obtain ⟨p₁, q₁, rfl⟩ := D.coords a
  obtain ⟨p₂, q₂, rfl⟩ := D.coords c
  obtain ⟨p₃, q₃, rfl⟩ := D.coords e
  obtain ⟨p₄, q₄, rfl⟩ := D.coords f
  set P := p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 + p₄ ^ 2 with hP
  set Q := q₁ ^ 2 + q₂ ^ 2 + q₃ ^ 2 + q₄ ^ 2 with hQ
  set R := p₁ * q₁ + p₂ * q₂ + p₃ * q₃ + p₄ * q₄ with hR
  have hPQ : P - b * Q = 0 := by
    have he' := congrArg D.σ he
    simp only [map_add, map_pow, map_mul, AlgEquiv.commutes, D.σ_j, map_zero] at he'
    apply FaithfulSMul.algebraMap_injective K M
    have hj : D.j ^ 2 = - algebraMap K M b := by rw [D.sq_j, map_neg]
    simp only [hP, hQ, map_sub, map_mul, map_add, map_pow, map_zero]
    have h2 : (2 : M) ≠ 0 := two_ne_zero
    apply mul_left_cancel₀ h2
    linear_combination he + he' - 2 * (algebraMap K M q₁ ^ 2 + algebraMap K M q₂ ^ 2 +
      algebraMap K M q₃ ^ 2 + algebraMap K M q₄ ^ 2) * hj
  by_cases hQ0 : Q = 0
  · by_cases hq : q₁ = 0 ∧ q₂ = 0 ∧ q₃ = 0 ∧ q₄ = 0
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := hq
      refine isSumFourSq_of_isotropic (a := p₁) (b := p₂) (e := p₃) (f := p₄)
        (by rw [← hP]; simpa [hQ0] using hPQ) ?_ b
      simpa using hne
    · refine isSumFourSq_of_isotropic (a := q₁) (b := q₂) (e := q₃) (f := q₄) hQ0 ?_ b
      tauto
  · rw [show b = P / Q by field_simp; linear_combination -hPQ]
    exact IsSumFourSq.div ⟨_, _, _, _, rfl⟩ ⟨_, _, _, _, rfl⟩

end LocalSquares

/-- **Siegel's theorem**: a totally positive element of a number field is a sum of four squares. -/
theorem exists_sum_four_squares {K : Type*} [Field K] [NumberField K] {x : K}
    (hx : ∀ f : K →+* ℝ, 0 < f x) : ∃ a b c d : K, x = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  classical
  rcases eq_or_ne x 0 with rfl | hx0
  · exact ⟨0, 0, 0, 0, by ring⟩
  obtain ⟨T₂, hT₂⟩ := exists_finset_valuation_eq_one (K := K) (m := 2) two_ne_zero
  obtain ⟨T₃, hT₃⟩ := exists_finset_valuation_eq_one (K := K) (m := 3) three_ne_zero
  set S := T₂ ∪ T₃ with hS
  -- pick the wanted multiplier at each place
  let tgt : HeightOneSpectrum (𝓞 K) → ℕ := fun v =>
    if 2 ∣ log (v.valuation K x) then
      (if ¬ 2 ∣ log (v.valuation K 2) then 2 else if ¬ 2 ∣ log (v.valuation K 3) then 3 else 1)
    else 1
  obtain ⟨g, hg4, hg0, hgv⟩ : ∃ g : K, IsSumFourSq g ∧ g ≠ 0 ∧
      ∀ v ∈ S, v.valuation K g = v.valuation K (tgt v : K) := by
    rcases S.eq_empty_or_nonempty with hempty | ⟨v₀, hv₀⟩
    · exact ⟨1, ⟨1, 0, 0, 0, by ring⟩, one_ne_zero, by simp [hempty]⟩
    have htgt : ∀ v, tgt v = 1 ∨ tgt v = 2 ∨ tgt v = 3 := fun v => by
      simp only [tgt]; split_ifs <;> simp
    have htne : ∀ v : HeightOneSpectrum (𝓞 K), v.valuation K (tgt v : K) ≠ 0 := fun v => by
      rcases htgt v with h | h | h <;> rw [h] <;> simp
    have hle : ∀ v : HeightOneSpectrum (𝓞 K), v.valuation K (tgt v : K) ≤ 1 := fun v => by
      rw [show (tgt v : K) = algebraMap (𝓞 K) K (tgt v) from (map_natCast _ _).symm]
      exact v.valuation_le_one _
    choose a ha using fun i : ℕ => exists_approx S (fun v => if i < tgt v then (1 : K) else 0)
      fun v => log (v.valuation K (tgt v : K))
    refine ⟨a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2, ⟨_, _, _, _, rfl⟩, ?_⟩
    have key : ∀ v ∈ S, v.valuation K (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2)
        = v.valuation K (tgt v : K) := by
      intro v hv
      have hclose : ∀ i, v.valuation K (a i ^ 2 - (if i < tgt v then (1 : K) else 0))
          < v.valuation K (tgt v : K) := by
        intro i
        have h := ha i v hv
        rw [exp_log (htne v)] at h
        set c : K := if i < tgt v then (1 : K) else 0 with hc
        have hc1 : v.valuation K c ≤ 1 := by rw [hc]; split_ifs <;> simp
        have hcc : c * c = c := by rw [hc]; split_ifs <;> simp
        have hai : v.valuation K (a i) ≤ 1 := by
          rw [show a i = (a i - c) + c by ring]
          exact (v.valuation K).map_add_le (h.le.trans (hle v)) hc1
        rw [show a i ^ 2 - c = (a i - c) * (a i + c) by linear_combination hcc, map_mul]
        exact (mul_le_of_le_one_right' ((v.valuation K).map_add_le hai hc1)).trans_lt h
      have hsum : (tgt v : K) = (if 0 < tgt v then (1 : K) else 0) + (if 1 < tgt v then 1 else 0)
          + (if 2 < tgt v then 1 else 0) + (if 3 < tgt v then 1 else 0) := by
        rcases htgt v with h | h | h <;> rw [h] <;> norm_num
      refine (v.valuation K).map_eq_of_sub_lt ?_
      conv_lhs => rw [hsum]
      rw [show a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2 - ((if 0 < tgt v then (1 : K) else 0) +
          (if 1 < tgt v then 1 else 0) + (if 2 < tgt v then 1 else 0) +
          (if 3 < tgt v then 1 else 0))
        = (a 0 ^ 2 - (if 0 < tgt v then (1 : K) else 0)) +
          (a 1 ^ 2 - (if 1 < tgt v then (1 : K) else 0)) +
          (a 2 ^ 2 - (if 2 < tgt v then (1 : K) else 0)) +
          (a 3 ^ 2 - (if 3 < tgt v then (1 : K) else 0)) by ring]
      exact (v.valuation K).map_add_lt ((v.valuation K).map_add_lt
        ((v.valuation K).map_add_lt (hclose 0) (hclose 1)) (hclose 2)) (hclose 3)
    exact ⟨fun h0 => htne v₀ (by rw [← key v₀ hv₀, h0, map_zero]), key⟩
  have hb0 : x * g ≠ 0 := mul_ne_zero hx0 hg0
  have hbpos : ∀ f : K →+* ℝ, 0 < f (x * g) := fun f => by
    rw [map_mul]
    refine mul_pos (hx f) (lt_of_le_of_ne ?_ fun h => hg0 ((map_eq_zero f).1 h.symm))
    obtain ⟨a, b, e, f', rfl⟩ := hg4
    simp only [map_add, map_pow]
    positivity
  have hb : IsSumFourSq (x * g) := isSumFourSq_of_parity hb0 hbpos fun v => by
    by_cases hvS : v ∈ S
    · rw [map_mul, log_mul (by simpa using hx0) (by simpa using hg0), hgv v hvS]
      by_cases hboth : 2 ∣ log (v.valuation K 2) ∧ 2 ∣ log (v.valuation K 3)
      · exact Or.inl hboth
      refine Or.inr ?_
      by_cases hxp : 2 ∣ log (v.valuation K x)
      · rw [Int.dvd_add_right hxp]
        by_cases hp2 : 2 ∣ log (v.valuation K 2)
        · have hp3 : ¬ 2 ∣ log (v.valuation K 3) := fun h => hboth ⟨hp2, h⟩
          simp only [tgt, if_pos hxp, if_neg (not_not.2 hp2), if_pos hp3]
          rwa [Nat.cast_ofNat]
        · simp only [tgt, if_pos hxp, if_pos hp2]
          rwa [Nat.cast_ofNat]
      · simp [tgt, hxp]
    · simp only [hS, Finset.mem_union, not_or] at hvS
      left
      rw [hT₂ v hvS.1, hT₃ v hvS.2, log_one]
      exact ⟨dvd_zero 2, dvd_zero 2⟩
  have := hb.div hg4
  rwa [mul_div_cancel_right₀ _ hg0] at this

end NumberField
