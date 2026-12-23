import Canon.Lemmas.NumberField.FourSquares.LocalNorms
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-!
# Places of a quadratic extension of a number field

A quadratic extension is given by a root `j` of a nonsquare `x` and the automorphism `σ` with
`σ j = -j`. This file relates the finite places of the extension to those below.
-/

open IsDedekindDomain WithZero NumberField

namespace NumberField.LocalSquares

/-- A quadratic extension `M = K(j)`, `j² = x`, with its conjugation `σ`. -/
structure QuadraticData {K : Type*} [Field K] (x : K) (M : Type*) [Field M] [Algebra K M] where
  /-- The square root. -/
  j : M
  /-- The conjugation. -/
  σ : M ≃ₐ[K] M
  sq_j : j ^ 2 = algebraMap K M x
  σ_j : σ j = -j
  coords : ∀ m : M, ∃ y z : K, m = algebraMap K M y + algebraMap K M z * j
  j_ne : j ≠ 0

variable {K M : Type*} [Field K] [Field M] [Algebra K M] {x : K} (D : QuadraticData x M)

namespace QuadraticData

include D in
/-- The conjugate of `y + z j` is `y - z j`. -/
theorem σ_coords (y z : K) :
    D.σ (algebraMap K M y + algebraMap K M z * D.j)
      = algebraMap K M y - algebraMap K M z * D.j := by
  simp [D.σ_j, sub_eq_add_neg]

/-- Conjugation is an involution. -/
theorem σ_σ (m : M) : D.σ (D.σ m) = m := by
  obtain ⟨y, z, rfl⟩ := D.coords m
  simp [D.σ_j]

/-- The fixed elements are those of the ground field. -/
theorem exists_of_fixed [CharZero M] {m : M} (h : D.σ m = m) : ∃ k : K, algebraMap K M k = m := by
  obtain ⟨y, z, rfl⟩ := D.coords m
  rw [D.σ_coords] at h
  refine ⟨y, ?_⟩
  have hz : algebraMap K M z * D.j = 0 := by
    have : algebraMap K M z * D.j * 2 = 0 := by linear_combination -h
    simpa using this
  rw [hz, add_zero]

/-- The norm of `y + z j` is `y² - x z²`. -/
theorem norm_coords (y z : K) :
    (algebraMap K M y + algebraMap K M z * D.j) * D.σ (algebraMap K M y + algebraMap K M z * D.j)
      = algebraMap K M (y ^ 2 - x * z ^ 2) := by
  rw [D.σ_coords, map_sub, map_mul, map_pow, map_pow, ← D.sq_j]
  ring

include D in
/-- A quadratic extension has twice the degree. -/
theorem finrank_eq [CharZero M] : Module.finrank K M = 2 := by
  let f : (K × K) →ₗ[K] M :=
    (Algebra.linearMap K M).coprod ((LinearMap.mulRight K D.j).comp (Algebra.linearMap K M))
  have hb : Function.Bijective f := by
    constructor
    · rw [injective_iff_map_eq_zero]
      rintro ⟨y, z⟩ h
      have h' : algebraMap K M y + algebraMap K M z * D.j = 0 := h
      have h'' := congrArg D.σ h'
      rw [D.σ_coords, map_zero] at h''
      have hy : algebraMap K M y * 2 = 0 := by linear_combination h' + h''
      have hy' : y = 0 := by simpa using hy
      rw [hy', map_zero, zero_add, mul_eq_zero] at h'
      have hz : z = 0 := by simpa using h'.resolve_right D.j_ne
      simp [hy', hz]
    · intro m
      obtain ⟨y, z, rfl⟩ := D.coords m
      exact ⟨(y, z), rfl⟩
  rw [← (LinearEquiv.ofBijective f hb).finrank_eq, Module.finrank_prod, Module.finrank_self]

variable [NumberField K] [NumberField M]

include D in
/-- A quadratic extension of a totally complex field has twice as many infinite places. -/
theorem card_infinitePlace [IsTotallyComplex K] :
    Fintype.card (InfinitePlace M) = 2 * Fintype.card (InfinitePlace K) := by
  have : IsTotallyComplex M := isTotallyComplex_of_algebra K M
  have hK := InfinitePlace.card_add_two_mul_card_eq_rank K
  have hM := InfinitePlace.card_add_two_mul_card_eq_rank M
  have hKM := Module.finrank_mul_finrank ℚ K M
  rw [D.finrank_eq] at hKM
  have hK0 := (nrRealPlaces_eq_zero_iff (K := K)).2 inferInstance
  have hM0 := (nrRealPlaces_eq_zero_iff (K := M)).2 inferInstance
  rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  omega

/-- The place of the ground field below a place. -/
def below (w : HeightOneSpectrum (𝓞 M)) : HeightOneSpectrum (𝓞 K) where
  asIdeal := w.asIdeal.under (𝓞 K)
  isPrime := inferInstance
  ne_bot := Ideal.under_ne_bot (𝓞 K) w.ne_bot

/-- The ramification exponent of a place over the place below it. -/
noncomputable def ram (w : HeightOneSpectrum (𝓞 M)) : ℕ :=
  (below (K := K) w).asIdeal.ramificationIdx' w.asIdeal

omit [NumberField K] [NumberField M] in
/-- A place lies over the place below it. -/
theorem liesOver_below (w : HeightOneSpectrum (𝓞 M)) :
    w.asIdeal.LiesOver (below (K := K) w).asIdeal :=
  ⟨rfl⟩

/-- The valuation of an element of the ground field at a place above. -/
theorem valuation_algebraMap (w : HeightOneSpectrum (𝓞 M)) (k : K) :
    w.valuation M (algebraMap K M k) = (below (K := K) w).valuation K k ^ ram (K := K) w := by
  have := liesOver_below (K := K) w
  rw [ram, HeightOneSpectrum.valuation_liesOver M]

/-- The ramification exponent is positive. -/
theorem ram_pos (w : HeightOneSpectrum (𝓞 M)) : 0 < ram (K := K) w := by
  refine Nat.pos_of_ne_zero fun h => ?_
  obtain ⟨π, hπ⟩ := (below (K := K) w).valuation_exists_uniformizer' K
  have h1 := valuation_algebraMap (K := K) w (algebraMap _ K π)
  rw [h, pow_zero, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 M) M, w.valuation_eq_one_iff_notMem] at h1
  refine h1 ?_
  have : π ∈ (below (K := K) w).asIdeal := by
    rw [← valuation_algebraMap_lt_one (K := K), hπ, ← exp_zero, exp_lt_exp]
    omega
  exact this

/-- Comparisons of valuations from the ground field carry over to a place above. -/
theorem valuation_algebraMap_lt (w : HeightOneSpectrum (𝓞 M)) {a b : K}
    (h : (below (K := K) w).valuation K a < (below (K := K) w).valuation K b) :
    w.valuation M (algebraMap K M a) < w.valuation M (algebraMap K M b) := by
  rw [valuation_algebraMap (K := K), valuation_algebraMap (K := K)]
  exact pow_lt_pow_left₀ h zero_le (ram_pos w).ne'

/-- The conjugation on the integers. -/
noncomputable def σO : 𝓞 M ≃+* 𝓞 M := RingOfIntegers.mapRingEquiv D.σ.toRingEquiv

/-- The conjugate of a place. -/
noncomputable def conj (w : HeightOneSpectrum (𝓞 M)) : HeightOneSpectrum (𝓞 M) where
  asIdeal := w.asIdeal.comap D.σO
  isPrime := Ideal.comap_isPrime _ _
  ne_bot := fun h => w.ne_bot (by
    rw [← Ideal.map_comap_of_surjective D.σO D.σO.surjective w.asIdeal, h, Ideal.map_bot])

omit [NumberField K] in
/-- The valuation at the conjugate place is the valuation of the conjugate. -/
theorem valuation_conj (w : HeightOneSpectrum (𝓞 M)) (m : M) :
    (D.conj w).valuation M m = w.valuation M (D.σ m) := by
  have hpow : ∀ n, (D.conj w).asIdeal ^ n = (w.asIdeal ^ n).comap D.σO := fun n => by
    show (w.asIdeal.comap D.σO) ^ n = _
    rw [← Ideal.map_symm, ← Ideal.map_pow, Ideal.map_symm]
  have hint : ∀ r : 𝓞 M, (D.conj w).intValuation r = w.intValuation (D.σO r) := by
    intro r
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    have hr' : D.σO r ≠ 0 := by simpa using hr
    obtain ⟨a, ha⟩ : ∃ a : ℕ, (D.conj w).intValuation r = exp (-(a : ℤ)) :=
      ⟨_, (D.conj w).intValuation_if_neg hr⟩
    obtain ⟨b, hb⟩ : ∃ b : ℕ, w.intValuation (D.σO r) = exp (-(b : ℤ)) :=
      ⟨_, w.intValuation_if_neg hr'⟩
    have key : ∀ n : ℕ, (n ≤ a) ↔ (n ≤ b) := fun n => by
      have h := (Iff.rfl : r ∈ (D.conj w).asIdeal ^ n ↔ _)
      conv_rhs at h => rw [hpow, Ideal.mem_comap, ← w.intValuation_le_pow_iff_mem, hb, exp_le_exp]
      rw [← (D.conj w).intValuation_le_pow_iff_mem, ha, exp_le_exp] at h
      omega
    rw [ha, hb, le_antisymm ((key a).1 le_rfl) ((key b).2 le_rfl)]
  obtain ⟨r, s, _, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 M) m
  rw [map_div₀, map_div₀ D.σ, map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, hint, hint,
    ← HeightOneSpectrum.valuation_of_algebraMap (K := M),
    ← HeightOneSpectrum.valuation_of_algebraMap (K := M)]
  rfl

omit [NumberField K] [NumberField M] in
/-- A place and its conjugate lie over the same place. -/
theorem below_conj (w : HeightOneSpectrum (𝓞 M)) :
    below (K := K) (D.conj w) = below (K := K) w := by
  refine HeightOneSpectrum.ext (Ideal.ext fun r => ?_)
  show D.σO (algebraMap _ _ r) ∈ w.asIdeal ↔ algebraMap _ _ r ∈ w.asIdeal
  have : D.σO (algebraMap (𝓞 K) (𝓞 M) r) = algebraMap (𝓞 K) (𝓞 M) r :=
    RingOfIntegers.ext (D.σ.commutes (r : K))
  rw [this]

omit [NumberField K] in
/-- Only a place and its conjugate lie over the place below. -/
theorem eq_or_eq_conj {w u : HeightOneSpectrum (𝓞 M)}
    (h : below (K := K) u = below (K := K) w) : u = w ∨ u = D.conj w := by
  classical
  by_contra! hne
  obtain ⟨r, hr⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal
    (s := ({u, w, D.conj w} : Finset _))
    (fun q : HeightOneSpectrum (𝓞 M) => q.asIdeal) (fun _ => 1) (fun q _ => q.prime)
    (fun a _ b _ hab hab' => hab (HeightOneSpectrum.ext hab'))
    (fun q => if q.1 = u then 0 else 1)
  have hu := hr u (by simp)
  have hw := hr w (by simp)
  have hc := hr (D.conj w) (by simp)
  simp only [pow_one, ↓reduceIte, sub_zero] at hu
  simp only [pow_one, if_neg hne.1.symm] at hw
  simp only [pow_one, if_neg hne.2.symm] at hc
  have hrw : r ∉ w.asIdeal := fun h1 => w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
    (by simpa using w.asIdeal.sub_mem h1 hw))
  have hrc : D.σO r ∉ w.asIdeal := fun h1 => (D.conj w).isPrime.ne_top
    ((Ideal.eq_top_iff_one _).2 (by
      simpa using (D.conj w).asIdeal.sub_mem (show r ∈ (D.conj w).asIdeal from h1) hc))
  obtain ⟨k, hk⟩ := D.exists_of_fixed (m := (r : M) * D.σ (r : M))
    (by rw [map_mul, D.σ_σ, mul_comm])
  have hint : IsIntegral ℤ k := by
    rw [← isIntegral_algebraMap_iff (FaithfulSMul.algebraMap_injective K M), hk]
    exact (RingOfIntegers.isIntegral_coe r).mul (RingOfIntegers.isIntegral_coe (D.σO r))
  set k' : 𝓞 K := ⟨k, hint⟩
  have hk' : algebraMap (𝓞 K) (𝓞 M) k' = r * D.σO r := RingOfIntegers.ext hk
  have hmem : k' ∈ (below (K := K) u).asIdeal := by
    show algebraMap _ _ k' ∈ u.asIdeal
    rw [hk']; exact u.asIdeal.mul_mem_right _ hu
  rw [h] at hmem
  have : r * D.σO r ∈ w.asIdeal := hk' ▸ hmem
  exact (w.isPrime.mem_or_mem this).elim hrw hrc

omit [NumberField M] in
/-- Every place of the ground field has a place above it. -/
theorem exists_below_eq (v : HeightOneSpectrum (𝓞 K)) :
    ∃ w : HeightOneSpectrum (𝓞 M), below (K := K) w = v := by
  obtain ⟨Q, hQ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 M) v.asIdeal
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1
      (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 M))]; exact bot_le)
  have hQ0 : Q ≠ ⊥ := fun h0 => v.ne_bot (by
    rw [← hQ.2, h0]
    exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective _ _))
  exact ⟨⟨Q, hQ.1.isPrime, hQ0⟩, HeightOneSpectrum.ext hQ.2⟩

/-- Where `x` is a square, a place differs from its conjugate. -/
theorem conj_ne (hx : x ≠ 0) (w : HeightOneSpectrum (𝓞 M))
    (h : Units.mk0 x hx ∈ localSquares (below (K := K) w)) : D.conj w ≠ w := by
  intro heq
  obtain ⟨y, hy⟩ := h
  set J := D.j * algebraMap K M y with hJ
  have hprod : w.valuation M ((J - 1) * (J + 1)) < w.valuation M (algebraMap K M 4) := by
    have e : (J - 1) * (J + 1) = algebraMap K M (x * y ^ 2 - 1) := by
      rw [hJ, map_sub, map_mul, map_pow, map_one, ← D.sq_j]; ring
    rw [e]
    exact valuation_algebraMap_lt w hy
  have heqv : w.valuation M (J + 1) = w.valuation M (J - 1) := by
    have := D.valuation_conj w (J + 1)
    rw [heq, show D.σ (J + 1) = -(J - 1) by simp [hJ, D.σ_j]; ring, Valuation.map_neg] at this
    exact this
  rw [map_mul, ← heqv, map_ofNat, show (4 : M) = 2 * 2 by norm_num, map_mul] at hprod
  have h2 : w.valuation M 2 ≤ w.valuation M (J + 1) := by
    rw [show (2 : M) = (J + 1) - (J - 1) by ring]
    exact (w.valuation M).map_sub_le le_rfl heqv.ge
  exact (mul_le_mul' h2 h2).not_gt hprod

include D in
/-- Above a place prime to `2` at which `x` is a unit every valuation comes from below. -/
theorem exists_valuation_eq (w : HeightOneSpectrum (𝓞 M))
    (hx : (below (K := K) w).valuation K x = 1) (h2 : (below (K := K) w).valuation K 2 = 1)
    {m : M} (hm : m ≠ 0) :
    ∃ k : K, w.valuation M m = w.valuation M (algebraMap K M k) := by
  obtain ⟨y, z, rfl⟩ := D.coords m
  set vK := (below (K := K) w).valuation K
  have hj : w.valuation M D.j = 1 := by
    have : w.valuation M D.j ^ 2 = 1 := by
      rw [← map_pow, D.sq_j, valuation_algebraMap (K := K), hx, one_pow]
    exact (pow_eq_one_iff.1 this).resolve_right two_ne_zero
  have hzj : w.valuation M (algebraMap K M z * D.j) = w.valuation M (algebraMap K M z) := by
    rw [map_mul, hj, mul_one]
  rcases lt_trichotomy (w.valuation M (algebraMap K M y)) (w.valuation M (algebraMap K M z))
    with h | h | h
  · exact ⟨z, by rw [(w.valuation M).map_add_eq_of_lt_right (hzj.symm ▸ h), hzj]⟩
  · have hz : z ≠ 0 := by
      rintro rfl
      simp only [map_zero, Valuation.zero_iff] at h
      exact hm (by simp [h])
    have hr : w.valuation M (algebraMap K M (y / z)) = 1 := by
      rw [map_div₀, map_div₀, h, div_self ((w.valuation M).ne_zero_iff.2 (by simpa using hz))]
    set R := algebraMap K M (y / z)
    have e : algebraMap K M y + algebraMap K M z * D.j = algebraMap K M z * (R + D.j) := by
      simp only [R]
      rw [mul_add, ← map_mul, mul_div_cancel₀ _ hz]
    rw [e]
    have hle : w.valuation M (R + D.j) ≤ 1 := (w.valuation M).map_add_le hr.le hj.le
    rcases hle.lt_or_eq with hlt | heq
    · refine ⟨z * ((y / z) ^ 2 - x), ?_⟩
      have h2' : w.valuation M 2 = 1 := by
        rw [← map_ofNat (algebraMap K M) 2, valuation_algebraMap (K := K), h2, one_pow]
      have hsub : w.valuation M (R - D.j) = 1 := by
        rw [show R - D.j = 2 * R - (R + D.j) by ring, (w.valuation M).map_sub_eq_of_lt_left
          (by rwa [map_mul, h2', hr, one_mul]), map_mul, h2', hr, one_mul]
      have e2 : algebraMap K M ((y / z) ^ 2 - x) = (R + D.j) * (R - D.j) := by
        rw [map_sub, map_pow, ← D.sq_j]; ring
      rw [map_mul, map_mul (algebraMap K M), map_mul, e2, map_mul, hsub, mul_one]
    · exact ⟨z, by rw [map_mul, heq, mul_one]⟩
  · exact ⟨y, by rw [(w.valuation M).map_add_eq_of_lt_left (hzj.symm ▸ h)]⟩

end QuadraticData

/-- A nonsquare gives a quadratic extension. -/
theorem exists_quadraticData.{u} {K : Type u} [Field K] [NumberField K] {x : K}
    (hx : ¬ IsSquare x) :
    ∃ (M : Type u) (_ : Field M) (_ : Algebra K M) (_ : NumberField M),
      Nonempty (QuadraticData x M) := by
  have hf : Fact (∀ r : K, r ^ 2 ≠ x + 0 * r) :=
    ⟨fun r h => hx ⟨r, by rw [← sq, h]; ring⟩⟩
  have : Module.Finite K (QuadraticAlgebra K x 0) := inferInstance
  have : CharZero (QuadraticAlgebra K x 0) :=
    charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective K _)
  have : NumberField (QuadraticAlgebra K x 0) := NumberField.of_module_finite K _
  let σ : QuadraticAlgebra K x 0 ≃ₐ[K] QuadraticAlgebra K x 0 :=
    AlgEquiv.ofRingEquiv (f :=
      { toFun := star, invFun := star, left_inv := star_star, right_inv := star_star,
        map_mul' := fun a b => by rw [star_mul, mul_comm], map_add' := star_add })
      (fun r => by ext <;> simp [QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im])
  exact ⟨QuadraticAlgebra K x 0, inferInstance, inferInstance, inferInstance,
    ⟨{ j := (⟨0, 1⟩ : QuadraticAlgebra K x 0)
       σ := σ
       sq_j := by ext <;> simp [sq]
       σ_j := by ext <;> simp [σ]
       coords := fun (m : QuadraticAlgebra K x 0) => ⟨m.re, m.im, by ext <;> simp⟩
       j_ne := fun h => by simpa using congrArg QuadraticAlgebra.im h }⟩⟩

end NumberField.LocalSquares
