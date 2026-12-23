import Canon.Published3.QuantumCluster.ScatteringSeries
import Mathlib.Data.Sign.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# Ordered factorisations of formal series in quasi-commuting variables

Every series with constant coefficient `1` has exactly one ordered factorisation at every point, and
there is exactly one scattering series of a compatible pair. Both follow from a fixed point lemma
for maps that improve the agreement of two families of coefficients by one degree.

## Main results

* `Published3.QuantumPowerSeries.existsUnique_fixedPoint`: the fixed point lemma.
* `Published3.QuantumCluster.existsUnique_isFactorizationAt`: the ordered factorisation.
* `Published3.QuantumCluster.existsUnique_isScatteringSeries`: the scattering series.
-/

namespace Published3

namespace QuantumPowerSeries

variable {R : Type*} [CommRing R] {σ : Type*} {q : Rˣ} {ω : (σ →₀ ℕ) →+ (σ →₀ ℕ) →+ ℤ}

/-- A map of families indexed by exponents that improves the agreement of any two families by one
degree has exactly one fixed point. -/
theorem existsUnique_fixedPoint {M : Type*} [Zero M] (S : ((σ →₀ ℕ) → M) → (σ →₀ ℕ) → M)
    (hS : ∀ (N : ℕ) (F F' : (σ →₀ ℕ) → M), (∀ n, n.degree < N → F n = F' n) →
      ∀ n, n.degree < N + 1 → S F n = S F' n) : ∃! F, S F = F := by
  have h1 (N K : ℕ) (n : σ →₀ ℕ) (hn : n.degree < N) : S^[N + K] 0 n = S^[N] 0 n := by
    induction N generalizing n with
    | zero => exact absurd hn (Nat.not_lt_zero _)
    | succ N ih =>
      rw [Nat.add_right_comm, Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hS N _ _ ih n hn
  have h2 (N : ℕ) (n : σ →₀ ℕ) (hn : n.degree < N) : S^[n.degree + 1] 0 n = S^[N] 0 n := by
    obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hn)
    exact (h1 _ K n (Nat.lt_succ_self _)).symm
  refine ⟨fun n => S^[n.degree + 1] 0 n, funext fun n => ?_, fun F hF => funext fun n => ?_⟩
  · rw [Function.iterate_succ_apply']
    exact hS _ _ _ (fun m hm => h2 _ m hm) n (Nat.lt_succ_self _)
  · have h3 (N : ℕ) : ∀ n : σ →₀ ℕ, n.degree < N → F n = S^[N] 0 n := by
      induction N with
      | zero => exact fun n hn => absurd hn (Nat.not_lt_zero _)
      | succ N ih =>
        intro n hn
        rw [← hF, Function.iterate_succ_apply']
        exact hS N _ _ ih n hn
    exact h3 _ n (Nat.lt_succ_self _)

/-- The series has no terms of degree less than `N`. -/
def IsHigh (N : ℕ) (f : QuantumPowerSeries R q ω) : Prop :=
  ∀ n, n.degree < N → coeff n f = 0

/-- In degrees up to `N`, a series without terms of degree less than `N` is multiplied only by the
constant coefficient of another series on the right. -/
theorem IsHigh.coeff_mul_left {N : ℕ} {u : QuantumPowerSeries R q ω} (hu : IsHigh N u)
    (g : QuantumPowerSeries R q ω) {n : σ →₀ ℕ} (hn : n.degree ≤ N) :
    coeff n (u * g) = coeff n u * coeff 0 g := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (n, 0)]
  · simp [factor]
  · rintro ⟨a, b⟩ hab hne
    obtain rfl : a + b = n := by simpa using hab
    have hb : b ≠ 0 := by
      rintro rfl
      exact hne (by simp)
    have h1 : 0 < b.degree := Nat.pos_of_ne_zero fun h => hb ((Finsupp.degree_eq_zero_iff b).1 h)
    rw [map_add] at hn
    rw [hu a (by omega), zero_mul, mul_zero]
  · simp

/-- In degrees up to `N`, a series without terms of degree less than `N` is multiplied only by the
constant coefficient of another series on the left. -/
theorem IsHigh.coeff_mul_right {N : ℕ} {u : QuantumPowerSeries R q ω} (hu : IsHigh N u)
    (g : QuantumPowerSeries R q ω) {n : σ →₀ ℕ} (hn : n.degree ≤ N) :
    coeff n (g * u) = coeff 0 g * coeff n u := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (0, n)]
  · simp [factor]
  · rintro ⟨a, b⟩ hab hne
    obtain rfl : a + b = n := by simpa using hab
    have ha : a ≠ 0 := by
      rintro rfl
      exact hne (by simp)
    have h1 : 0 < a.degree := Nat.pos_of_ne_zero fun h => ha ((Finsupp.degree_eq_zero_iff a).1 h)
    rw [map_add] at hn
    rw [hu b (by omega), mul_zero, mul_zero]
  · simp

/-- The constant coefficient of a product. -/
theorem coeff_zero_mul (f g : QuantumPowerSeries R q ω) :
    coeff 0 (f * g) = coeff 0 f * coeff 0 g :=
  IsHigh.coeff_mul_left (N := 0) (fun _ h => absurd h (Nat.not_lt_zero _)) g (by simp)

/-- The series without terms of degree less than `N` form a right ideal. -/
theorem IsHigh.mul_right {N : ℕ} {u : QuantumPowerSeries R q ω} (hu : IsHigh N u)
    (g : QuantumPowerSeries R q ω) : IsHigh N (u * g) := fun n hn => by
  rw [hu.coeff_mul_left g hn.le, hu n hn, zero_mul]

/-- The series without terms of degree less than `N` form a left ideal. -/
theorem IsHigh.mul_left {N : ℕ} {u : QuantumPowerSeries R q ω} (hu : IsHigh N u)
    (g : QuantumPowerSeries R q ω) : IsHigh N (g * u) := fun n hn => by
  rw [hu.coeff_mul_right g hn.le, hu n hn, mul_zero]

/-- If the factors of two products of three series with constant coefficient `1` agree in degrees
less than `N`, then in degree `N` the products differ by the sum of the differences of the factors.
-/
theorem coeff_mul_mul_sub {N : ℕ} {a b c a' b' c' : QuantumPowerSeries R q ω}
    (ha' : coeff 0 a' = 1) (hb : coeff 0 b = 1) (hb' : coeff 0 b' = 1) (hc : coeff 0 c = 1)
    (h₁ : IsHigh N (a - a')) (h₂ : IsHigh N (b - b')) (h₃ : IsHigh N (c - c'))
    {n : σ →₀ ℕ} (hn : n.degree ≤ N) :
    coeff n (a * b * c) - coeff n (a' * b' * c') =
      (coeff n a - coeff n a') + (coeff n b - coeff n b') + (coeff n c - coeff n c') := by
  have h : a * b * c - a' * b' * c' =
      (a - a') * (b * c) + a' * ((b - b') * c) + a' * b' * (c - c') := by
    simp only [sub_mul, mul_sub, mul_assoc]
    abel
  rw [← map_sub, h, map_add, map_add, h₁.coeff_mul_left _ hn, (h₂.mul_right c).coeff_mul_right _ hn,
    h₂.coeff_mul_left _ hn, h₃.coeff_mul_right _ hn, coeff_zero_mul, coeff_zero_mul, ha', hb, hb', hc,
    map_sub, map_sub, map_sub]
  ring

end QuantumPowerSeries

namespace QuantumCluster

open QuantumPowerSeries

variable {R : Type*} [CommRing R] {σ : Type*} {q : Rˣ} {ω : (σ →₀ ℕ) →+ (σ →₀ ℕ) →+ ℤ}

section Factorization

variable {x : (σ →₀ ℕ) →+ ℝ} {N : ℕ}

/-- If two series with ordered factorisations agree in degrees less than `N`, so do the factors. -/
theorem IsFactorizationAt.isHigh_sub {g g' a b c a' b' c' : QuantumPowerSeries R q ω}
    (h : IsFactorizationAt x g a b c) (h' : IsFactorizationAt x g' a' b' c') (hg : IsHigh N (g - g')) :
    IsHigh N (a - a') ∧ IsHigh N (b - b') ∧ IsHigh N (c - c') := by
  induction N with
  | zero => exact ⟨fun _ hn => absurd hn (Nat.not_lt_zero _), fun _ hn => absurd hn (Nat.not_lt_zero _),
      fun _ hn => absurd hn (Nat.not_lt_zero _)⟩
  | succ N ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih fun n hn => hg n (hn.trans (Nat.lt_succ_self N))
    have key (n : σ →₀ ℕ) (hn : n.degree < N + 1) :
        coeff n (a - a') = 0 ∧ coeff n (b - b') = 0 ∧ coeff n (c - c') = 0 := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [h.coeff_zero, h'.coeff_zero]
      · have h0 := coeff_mul_mul_sub h'.coeff_zero.1 h.coeff_zero.2.1 h'.coeff_zero.2.1
          h.coeff_zero.2.2 h₁ h₂ h₃ (Nat.le_of_lt_succ hn)
        rw [← h.eq_mul, ← h'.eq_mul, ← map_sub, hg n hn] at h0
        have hz {f : QuantumPowerSeries R q ω} {p : Prop} (hf : coeff n f ≠ 0 → p) (hp : ¬ p) :
            coeff n f = 0 := by_contra fun h => hp (hf h)
        simp only [map_sub]
        rcases lt_trichotomy (x n) 0 with hx | hx | hx
        · rw [hz (h.zero n hn0) hx.ne, hz (h'.zero n hn0) hx.ne, hz (h.pos n hn0) hx.not_gt,
            hz (h'.pos n hn0) hx.not_gt] at h0 ⊢
          simpa using h0.symm
        · rw [hz (h.neg n hn0) hx.not_lt, hz (h'.neg n hn0) hx.not_lt, hz (h.pos n hn0) hx.not_gt,
            hz (h'.pos n hn0) hx.not_gt] at h0 ⊢
          simpa using h0.symm
        · rw [hz (h.zero n hn0) hx.ne', hz (h'.zero n hn0) hx.ne', hz (h.neg n hn0) hx.not_gt,
            hz (h'.neg n hn0) hx.not_gt] at h0 ⊢
          simpa using h0.symm
    exact ⟨fun n hn => (key n hn).1, fun n hn => (key n hn).2.1, fun n hn => (key n hn).2.2⟩

/-- A series has at most one ordered factorisation at a point. -/
theorem IsFactorizationAt.unique {g a b c a' b' c' : QuantumPowerSeries R q ω}
    (h : IsFactorizationAt x g a b c) (h' : IsFactorizationAt x g a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  have key (N : ℕ) := h.isHigh_sub h' (N := N) fun n _ => by simp
  refine ⟨?_, ?_, ?_⟩ <;> ext n <;> rw [← sub_eq_zero, ← map_sub]
  exacts [(key _).1 n (Nat.lt_succ_self _), (key _).2.1 n (Nat.lt_succ_self _),
    (key _).2.2 n (Nat.lt_succ_self _)]

open Classical in
/-- The series with constant coefficient `1` whose other coefficients are those of the family `F` in
the degrees with the property `p`, and `0` in the others. -/
noncomputable def partSeries (q : Rˣ) (ω : (σ →₀ ℕ) →+ (σ →₀ ℕ) →+ ℤ) (p : (σ →₀ ℕ) → Prop)
    (F : (σ →₀ ℕ) → R) : QuantumPowerSeries R q ω :=
  fun n => if n = 0 then 1 else if p n then F n else 0

theorem coeff_partSeries_zero (p : (σ →₀ ℕ) → Prop) (F : (σ →₀ ℕ) → R) :
    coeff 0 (partSeries q ω p F) = 1 := by
  change partSeries q ω p F 0 = 1
  exact if_pos rfl

theorem coeff_partSeries_of_pos {p : (σ →₀ ℕ) → Prop} (F : (σ →₀ ℕ) → R) {n : σ →₀ ℕ} (hn : n ≠ 0)
    (hp : p n) : coeff n (partSeries q ω p F) = F n :=
  (if_neg hn).trans (if_pos hp)

theorem coeff_partSeries_of_neg {p : (σ →₀ ℕ) → Prop} (F : (σ →₀ ℕ) → R) {n : σ →₀ ℕ} (hn : n ≠ 0)
    (hp : ¬ p n) : coeff n (partSeries q ω p F) = 0 :=
  (if_neg hn).trans (if_neg hp)

theorem isHigh_partSeries_sub (p : (σ →₀ ℕ) → Prop) {F F' : (σ →₀ ℕ) → R}
    (h : ∀ n, n.degree < N → F n = F' n) :
    IsHigh N (partSeries q ω p F - partSeries q ω p F') := fun n hn => by
  rw [map_sub, sub_eq_zero]
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [coeff_partSeries_zero, coeff_partSeries_zero]
  · by_cases hp : p n
    · rw [coeff_partSeries_of_pos F hn0 hp, coeff_partSeries_of_pos F' hn0 hp, h n hn]
    · rw [coeff_partSeries_of_neg F hn0 hp, coeff_partSeries_of_neg F' hn0 hp]

/-- **Ordered factorisation.**  Every series with constant coefficient `1` has exactly one ordered
factorisation at every point. -/
theorem existsUnique_isFactorizationAt (x : (σ →₀ ℕ) →+ ℝ) {g : QuantumPowerSeries R q ω}
    (hg : coeff 0 g = 1) :
    ∃! t : QuantumPowerSeries R q ω × QuantumPowerSeries R q ω × QuantumPowerSeries R q ω,
      IsFactorizationAt x g t.1 t.2.1 t.2.2 := by
  classical
  set A := partSeries q ω fun n => x n < 0 with hA
  set B := partSeries q ω fun n => x n = 0 with hB
  set C := partSeries q ω fun n => 0 < x n with hC
  obtain ⟨F, hF, -⟩ := existsUnique_fixedPoint (σ := σ)
    (fun (F : (σ →₀ ℕ) → R) n => if n = 0 then 0 else coeff n g - coeff n (A F * B F * C F) + F n) (by
      intro N F F' hFF n hn
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · have h0 := coeff_mul_mul_sub (coeff_partSeries_zero _ F') (coeff_partSeries_zero _ F)
          (coeff_partSeries_zero _ F') (coeff_partSeries_zero _ F) (isHigh_partSeries_sub _ hFF)
          (isHigh_partSeries_sub _ hFF) (isHigh_partSeries_sub _ hFF) (q := q) (ω := ω)
          (a := A F) (b := B F) (c := C F) (a' := A F') (b' := B F') (c' := C F')
          (Nat.le_of_lt_succ hn)
        have h1 (G : (σ →₀ ℕ) → R) : coeff n (A G) + coeff n (B G) + coeff n (C G) = G n := by
          rcases lt_trichotomy (x n) 0 with hx | hx | hx
          · rw [hA, hB, hC, coeff_partSeries_of_pos G hn0 hx, coeff_partSeries_of_neg G hn0 hx.ne,
              coeff_partSeries_of_neg G hn0 hx.not_gt, add_zero, add_zero]
          · rw [hA, hB, hC, coeff_partSeries_of_neg G hn0 hx.not_lt, coeff_partSeries_of_pos G hn0 hx,
              coeff_partSeries_of_neg G hn0 hx.not_gt, add_zero, zero_add]
          · rw [hA, hB, hC, coeff_partSeries_of_neg G hn0 hx.not_gt,
              coeff_partSeries_of_neg G hn0 hx.ne', coeff_partSeries_of_pos G hn0 hx, add_zero,
              zero_add]
        simp only [if_neg hn0]
        linear_combination -h0 - h1 F + h1 F')
  have h : IsFactorizationAt x g (A F) (B F) (C F) := by
    refine ⟨?_, ⟨coeff_partSeries_zero _ F, coeff_partSeries_zero _ F, coeff_partSeries_zero _ F⟩,
      fun n hn h => by_contra fun hx => h (coeff_partSeries_of_neg F hn hx),
      fun n hn h => by_contra fun hx => h (coeff_partSeries_of_neg F hn hx),
      fun n hn h => by_contra fun hx => h (coeff_partSeries_of_neg F hn hx)⟩
    ext n
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [hg, coeff_zero_mul, coeff_zero_mul, hA, hB, hC, coeff_partSeries_zero,
        coeff_partSeries_zero, coeff_partSeries_zero, one_mul, one_mul]
    · have h0 := congrFun hF n
      simp only [if_neg hn0] at h0
      linear_combination h0
  refine ⟨(A F, B F, C F), h, fun t ht => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := ht.unique h
  exact Prod.ext h₁ (Prod.ext h₂ h₃)

/-- Points with the same signs give the same ordered factorisations. -/
theorem IsFactorizationAt.congr {x' : (σ →₀ ℕ) →+ ℝ} {g a b c : QuantumPowerSeries R q ω}
    (h : IsFactorizationAt x g a b c) (hx : ∀ n, SignType.sign (x' n) = SignType.sign (x n)) :
    IsFactorizationAt x' g a b c where
  eq_mul := h.eq_mul
  coeff_zero := h.coeff_zero
  neg n hn ha := sign_eq_neg_one_iff.1 ((hx n).trans (sign_eq_neg_one_iff.2 (h.neg n hn ha)))
  zero n hn hb := sign_eq_zero_iff.1 ((hx n).trans (sign_eq_zero_iff.2 (h.zero n hn hb)))
  pos n hn hc := sign_eq_one_iff.1 ((hx n).trans (sign_eq_one_iff.2 (h.pos n hn hc)))

end Factorization

section Log

variable {k : Type*} [Field k] {v : kˣ} {N : ℕ} {u u' b b' : QuantumPowerSeries k v ω}

/-- The powers of series that agree in degrees less than `N` do so too. -/
theorem isHigh_pow_sub (h : IsHigh N (u - u')) (j : ℕ) : IsHigh N (u ^ j - u' ^ j) := by
  induction j with
  | zero => exact fun n _ => by simp
  | succ j ih =>
    have h1 : u ^ (j + 1) - u' ^ (j + 1) = u ^ j * (u - u') + (u ^ j - u' ^ j) * u' := by
      rw [pow_succ, pow_succ, mul_sub, sub_mul]
      abel
    intro n hn
    rw [h1, map_add, h.mul_left _ n hn, ih.mul_right _ n hn, add_zero]

/-- For series without constant coefficient that agree in degrees less than `N`, the higher powers
agree also in degree `N`. -/
theorem coeff_pow_eq (hu : coeff 0 u = 0) (hu' : coeff 0 u' = 0) (h : IsHigh N (u - u')) {j : ℕ}
    (hj : 2 ≤ j) {n : σ →₀ ℕ} (hn : n.degree ≤ N) : coeff n (u ^ j) = coeff n (u' ^ j) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have h1 : u ^ (j + 2) - u' ^ (j + 2) = u ^ (j + 1) * (u - u') + (u ^ (j + 1) - u' ^ (j + 1)) * u' := by
    rw [pow_succ u (j + 1), pow_succ u' (j + 1), mul_sub, sub_mul]
    abel
  rw [← sub_eq_zero, ← map_sub, h1, map_add, h.coeff_mul_right _ hn,
    (isHigh_pow_sub h _).coeff_mul_left _ hn, hu', mul_zero, add_zero, pow_succ, coeff_zero_mul, hu,
    mul_zero, zero_mul]

/-- The coefficients of the logarithm of a series. -/
theorem coeff_seriesLog (g : QuantumPowerSeries k v ω) (n : σ →₀ ℕ) : coeff n (seriesLog g) =
    ∑ j ∈ Finset.Icc 1 n.degree, (-1) ^ (j + 1) / (j : k) * coeff n ((g - 1) ^ j) := rfl

/-- The logarithm of a series has no constant coefficient. -/
theorem coeff_zero_seriesLog (g : QuantumPowerSeries k v ω) : coeff 0 (seriesLog g) = 0 := by
  simp [coeff_seriesLog]

/-- The logarithms of two series that agree in degrees less than `N` differ in degree `N` as the
series do. -/
theorem coeff_seriesLog_sub (hb : coeff 0 b = 1) (hb' : coeff 0 b' = 1) (h : IsHigh N (b - b'))
    {n : σ →₀ ℕ} (hn : n.degree ≤ N) :
    coeff n (seriesLog b) - coeff n (seriesLog b') = coeff n b - coeff n b' := by
  have h0 : coeff 0 (1 : QuantumPowerSeries k v ω) = 1 := by
    classical
    exact (coeff_X 0 0).trans (if_pos rfl)
  have h2 : IsHigh N ((b - 1) - (b' - 1)) := by
    rwa [sub_sub_sub_cancel_right]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [coeff_zero_seriesLog, hb, hb']
  · have hd : 1 ≤ n.degree := Nat.one_le_iff_ne_zero.2 fun h => hn0 ((Finsupp.degree_eq_zero_iff n).1 h)
    rw [coeff_seriesLog, coeff_seriesLog, ← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem 1 (by simpa using hd)]
    · simp
    · intro j hj hj1
      rw [coeff_pow_eq (by simp [hb, h0]) (by simp [hb', h0]) h2
        (by have := (Finset.mem_Icc.1 hj).1; omega) hn, sub_self]

end Log

section Scattering

open Matrix

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {k : Type*} [Field k] {v : kˣ} {B : Matrix ι ex ℤ}
  {Λ : Matrix ι ι ℤ}

/-- The form of a skew-symmetric compatibility matrix vanishes on the diagonal. -/
theorem pairForm_self (hΛ : ∀ i j, Λ i j = -Λ j i) (n : ex →₀ ℕ) : pairForm B Λ n n = 0 := by
  have h1 : Λᵀ = -Λ := by
    ext i j
    exact hΛ j i
  have h2 (w : ι → ℤ) : w ⬝ᵥ Λ *ᵥ w = 0 := by
    have h3 : w ⬝ᵥ Λ *ᵥ w = -(w ⬝ᵥ Λ *ᵥ w) := by
      conv_lhs => rw [dotProduct_mulVec, ← mulVec_transpose, h1, neg_mulVec, neg_dotProduct,
        dotProduct_comm]
    omega
  exact h2 _

/-- The point `p*(n)` of the space of the scattering diagram, given by its values. -/
noncomputable def pairPoint (B : Matrix ι ex ℤ) (Λ : Matrix ι ι ℤ) (n : ex →₀ ℕ) :
    (ex →₀ ℕ) →+ ℝ :=
  (Int.castAddHom ℝ).comp (pairForm B Λ n)

/-- The points of the positive multiples of a vector have the same signs. -/
theorem sign_pairPoint_smul (n : ex →₀ ℕ) {m : ℕ} (hm : 0 < m) (a : ex →₀ ℕ) :
    SignType.sign (pairPoint B Λ (m • n) a) = SignType.sign (pairPoint B Λ n a) := by
  have h1 : pairPoint B Λ (m • n) a = m * pairPoint B Λ n a := by
    simp [pairPoint]
  rw [h1, sign_mul, sign_pos (Nat.cast_pos.2 hm), one_mul]

/-- The coefficients of the logarithm of the functions of the incoming walls. -/
theorem coeff_incomingLog [hι : DecidableEq ι] (n : ex →₀ ℕ) :
    coeff n (incomingLog v B Λ) = ∑ j : ex, if n = Finsupp.single j (n j) ∧ n j ≠ 0 then
      (-1) ^ (n j + 1) / (n j * ((v : k) ^ ((Λ * B) j j * n j) - (v : k) ^ (-((Λ * B) j j * n j))))
      else 0 := by
  obtain rfl : hι = Classical.decEq ι := Subsingleton.elim _ _
  rfl

/-- The logarithm of the functions of the incoming walls has no constant coefficient. -/
theorem coeff_zero_incomingLog : coeff 0 (incomingLog v B Λ) = 0 := by
  classical
  simp [coeff_incomingLog]

/-- **The scattering series exists and is unique**: this is the theorem of Kontsevich and Soibelman
that the middle factors of the ordered factorisations can be prescribed. -/
theorem existsUnique_isScatteringSeries (hΛ : ∀ i j, Λ i j = -Λ j i) :
    ∃! E : QuantumPowerSeries k v (pairForm B Λ), IsScatteringSeries E := by
  classical
  set ω := pairForm B Λ with hω
  -- the series of a family, and its middle factor at the point of `n`
  set E := fun F : (ex →₀ ℕ) → k => partSeries v ω (fun _ => True) F with hE
  have hE0 (F : (ex →₀ ℕ) → k) : coeff 0 (E F) = 1 := coeff_partSeries_zero _ F
  have hEn (F : (ex →₀ ℕ) → k) {n : ex →₀ ℕ} (hn : n ≠ 0) : coeff n (E F) = F n :=
    coeff_partSeries_of_pos F hn trivial
  choose t ht using fun (n : ex →₀ ℕ) (F : (ex →₀ ℕ) → k) =>
    (existsUnique_isFactorizationAt (pairPoint B Λ n) (hE0 F)).exists
  have hnn (n : ex →₀ ℕ) : pairPoint B Λ n n = 0 := by simp [pairPoint, pairForm_self hΛ]
  obtain ⟨F, hF, huniq⟩ := existsUnique_fixedPoint (σ := ex)
    (fun (F : (ex →₀ ℕ) → k) n => if n = 0 then 1 else
      F n - coeff n (seriesLog (t n F).2.1) + coeff n (incomingLog v B Λ)) (by
      intro N F F' hFF n hn
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · have h1 : IsHigh N (E F - E F') := isHigh_partSeries_sub _ hFF
        obtain ⟨ha, hb, hc⟩ := (ht n F).isHigh_sub (ht n F') h1
        have h2 := coeff_mul_mul_sub (ht n F').coeff_zero.1 (ht n F).coeff_zero.2.1
          (ht n F').coeff_zero.2.1 (ht n F).coeff_zero.2.2 ha hb hc (Nat.le_of_lt_succ hn)
        rw [← (ht n F).eq_mul, ← (ht n F').eq_mul, hEn F hn0, hEn F' hn0] at h2
        have h3 := coeff_seriesLog_sub (ht n F).coeff_zero.2.1 (ht n F').coeff_zero.2.1 hb
          (Nat.le_of_lt_succ hn)
        have h4 (G : (ex →₀ ℕ) → k) : coeff n (t n G).1 = 0 :=
          by_contra fun h => ((ht n G).neg n hn0 h).ne (hnn n)
        have h5 (G : (ex →₀ ℕ) → k) : coeff n (t n G).2.2 = 0 :=
          by_contra fun h => ((ht n G).pos n hn0 h).ne' (hnn n)
        rw [h4, h4, h5, h5] at h2
        simp only [if_neg hn0]
        linear_combination h2 - h3)
  refine ⟨E F, ⟨hE0 F, fun n hn => ⟨_, _, _, ht n F, fun m => ?_⟩⟩, fun E' hE' => ?_⟩
  · rcases m.eq_zero_or_pos with rfl | hm
    · rw [zero_smul, coeff_zero_seriesLog, coeff_zero_incomingLog]
    · have hmn : m • n ≠ 0 := smul_ne_zero hm.ne' hn
      have h1 := ((ht n F).congr (sign_pairPoint_smul n hm)).unique (ht (m • n) F)
      have h2 := congrFun hF (m • n)
      simp only [if_neg hmn] at h2
      rw [h1.2.1]
      linear_combination -h2
  · have h1 : E (fun n => coeff n E') = E' := by
      ext n
      rcases eq_or_ne n 0 with rfl | hn
      · rw [hE0, hE'.1]
      · rw [hEn _ hn]
    rw [← h1, huniq (fun n => coeff n E')]
    funext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hE'.1]
    · obtain ⟨a, b, c, h2, h3⟩ := hE'.2 n hn
      have h4 := ht n fun n => coeff n E'
      rw [h1] at h4
      have h5 := h3 1
      rw [one_smul, (IsFactorizationAt.unique h2 h4).2.1] at h5
      simp only [if_neg hn]
      rw [h5, sub_add_cancel]

end Scattering

end QuantumCluster

end Published3
