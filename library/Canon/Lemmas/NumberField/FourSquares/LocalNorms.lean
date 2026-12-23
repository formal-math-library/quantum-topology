import Canon.Lemmas.NumberField.FourSquares.LocalSquares
import Mathlib.FieldTheory.Finite.Basic

/-!
# Norms from a quadratic extension, locally at a finite place

For `a` in a number field, the values of `y² - a z²` together with the squares at a finite place
`v` form a subgroup. It is proper when `a` is a unit that is not a square at a place over `2`,
and it contains all units when `a` is a unit at a place prime to `2`.
-/

open IsDedekindDomain WithZero NumberField

namespace NumberField.LocalSquares

variable {K : Type*} [Field K]

/-- The nonzero values of the binary form `y² - a z²`. -/
def norms (a : K) : Subgroup Kˣ where
  carrier := {u | ∃ y z : K, (u : K) = y ^ 2 - a * z ^ 2}
  one_mem' := ⟨1, 0, by simp⟩
  mul_mem' := by
    rintro p q ⟨y, z, h⟩ ⟨y', z', h'⟩
    exact ⟨y * y' + a * z * z', y * z' + z * y', by push_cast; rw [h, h']; ring⟩
  inv_mem' := by
    rintro p ⟨y, z, h⟩
    refine ⟨y / (p : K), z / (p : K), ?_⟩
    rw [Units.val_inv_eq_inv_val, div_pow, div_pow, mul_div_assoc', ← sub_div, ← h]
    field_simp

/-- Membership among the values of `y² - a z²`. -/
theorem mem_norms {a : K} {u : Kˣ} :
    u ∈ norms a ↔ ∃ y z : K, (u : K) = y ^ 2 - a * z ^ 2 :=
  Iff.rfl

/-- The values of `y² - a z²` do not change when `a` is multiplied by a nonzero square. -/
theorem norms_mul_sq (a : K) {u : K} (hu : u ≠ 0) : norms (a * u ^ 2) = norms a := by
  ext x
  constructor
  · rintro ⟨y, z, h⟩; exact ⟨y, u * z, by rw [h]; ring⟩
  · rintro ⟨y, z, h⟩; exact ⟨y, z / u, by rw [h]; field_simp⟩

variable [NumberField K] (v : HeightOneSpectrum (𝓞 K))

/-- The classes at `v` of the values of `y² - a z²`. -/
noncomputable def localNorms (a : K) : Subgroup Kˣ := norms a ⊔ localSquares v

/-- Membership in the local norm classes, by one congruence. -/
theorem mem_localNorms {a : K} {u : Kˣ} :
    u ∈ localNorms v a ↔
      ∃ y z : K, v.valuation K ((u : K) * (y ^ 2 - a * z ^ 2) - 1) < v.valuation K 4 := by
  constructor
  · intro h
    obtain ⟨n, ⟨y, z, hn⟩, s, ⟨w, hw⟩, rfl⟩ := Subgroup.mem_sup.1 h
    refine ⟨y * w / (n : K), z * w / (n : K), ?_⟩
    convert hw using 3
    push_cast
    field_simp
    linear_combination (-(w ^ 2)) * hn
  · rintro ⟨y, z, h⟩
    have h1 := valuation_eq_one_of_close v h
    have hN : y ^ 2 - a * z ^ 2 ≠ 0 := fun h0 => by rw [h0, mul_zero, map_zero] at h1; simp at h1
    rw [show u = (Units.mk0 _ hN)⁻¹ * (u * Units.mk0 _ hN) by
      rw [mul_comm u, inv_mul_cancel_left]]
    refine Subgroup.mul_mem_sup (inv_mem ⟨y, z, rfl⟩) ⟨1, ?_⟩
    simpa using h

/-- An integer has valuation less than one exactly when it lies in the prime. -/
theorem valuation_algebraMap_lt_one {r : 𝓞 K} :
    v.valuation K (algebraMap _ K r) < 1 ↔ r ∈ v.asIdeal :=
  v.valuation_lt_one_iff_mem r

/-- Residues of integral elements: every integral element is congruent to an integer. -/
theorem exists_integer_residue {x : K} (hx : v.valuation K x ≤ 1) :
    ∃ a : 𝓞 K, v.valuation K (algebraMap _ K a - x) < 1 := by
  obtain ⟨a, ha⟩ := exists_integer_close v hx
  exact ⟨a, ha.trans_le (valuation_four_le_one v)⟩

/-- The residue ring at `v` is finite. -/
theorem finite_residue : Finite (𝓞 K ⧸ v.asIdeal) :=
  Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot

/-- The residue field at a place over `2` has characteristic two. -/
theorem two_eq_zero_residue (h2 : v.valuation K 2 < 1) :
    (2 : 𝓞 K ⧸ v.asIdeal) = 0 := by
  rw [← map_ofNat (Ideal.Quotient.mk v.asIdeal) 2, Ideal.Quotient.eq_zero_iff_mem,
    ← valuation_algebraMap_lt_one v]
  rwa [show algebraMap (𝓞 K) K 2 = 2 from map_ofNat _ 2]

/-- Over `2`, every integral element is congruent to a square. -/
theorem exists_sq_residue (h2 : v.valuation K 2 < 1) {x : K} (hx : v.valuation K x ≤ 1) :
    ∃ r : K, v.valuation K r ≤ 1 ∧ v.valuation K (x - r ^ 2) < 1 := by
  obtain ⟨a, ha⟩ := exists_integer_residue v hx
  have := finite_residue v
  have hs : Function.Surjective (fun r : 𝓞 K ⧸ v.asIdeal => r ^ 2) := by
    rw [← Finite.injective_iff_surjective]
    intro r s hrs
    have h0 := two_eq_zero_residue v h2
    simp only at hrs
    have : (r - s) ^ 2 = 0 := by linear_combination hrs + (s ^ 2 - r * s) * h0
    exact sub_eq_zero.1 (eq_zero_of_pow_eq_zero this)
  obtain ⟨r, hr⟩ := hs (Ideal.Quotient.mk _ a)
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
  refine ⟨algebraMap _ K r, v.valuation_le_one r, ?_⟩
  have h1 : a - r ^ 2 ∈ v.asIdeal := by
    rw [← Ideal.Quotient.eq, map_pow]; exact hr.symm
  rw [← valuation_algebraMap_lt_one v, map_sub, map_pow] at h1
  rw [show x - algebraMap (𝓞 K) K r ^ 2
    = (algebraMap _ K a - algebraMap _ K r ^ 2) - (algebraMap _ K a - x) by ring]
  exact (v.valuation K).map_sub_lt h1 ha

/-- An integral element avoiding the values of `r² + r` modulo `v`. -/
theorem exists_not_artinSchreier :
    ∃ c : K, v.valuation K c ≤ 1 ∧
      ∀ r : K, v.valuation K r ≤ 1 → v.valuation K (r ^ 2 + r - c) = 1 := by
  have := finite_residue v
  have hs : ¬ Function.Surjective (fun r : 𝓞 K ⧸ v.asIdeal => r ^ 2 + r) := by
    rw [← Finite.injective_iff_surjective]
    intro hi
    have h01 : (0 : 𝓞 K ⧸ v.asIdeal) = -1 := hi (by ring)
    have : Nontrivial (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.nontrivial_iff.2 v.isPrime.ne_top
    exact one_ne_zero (neg_eq_zero.1 h01.symm)
  simp only [Function.Surjective, not_forall, not_exists] at hs
  obtain ⟨c, hc⟩ := hs
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  refine ⟨algebraMap _ K c, v.valuation_le_one c, fun r hr => ?_⟩
  refine le_antisymm ((v.valuation K).map_sub_le ((v.valuation K).map_add_le ?_ hr)
    (v.valuation_le_one c)) (le_of_not_gt fun hlt => ?_)
  · rw [map_pow]; exact pow_le_one' hr 2
  obtain ⟨a, ha⟩ := exists_integer_residue v hr
  refine hc (Ideal.Quotient.mk _ a) ?_
  rw [← map_pow, ← map_add, Ideal.Quotient.eq, ← valuation_algebraMap_lt_one v, map_sub,
    map_add, map_pow]
  rw [show algebraMap (𝓞 K) K a ^ 2 + algebraMap _ K a - algebraMap _ K c
    = (r ^ 2 + r - algebraMap _ K c)
      + (algebraMap _ K a - r) * (algebraMap _ K a + r + 1) by ring]
  refine (v.valuation K).map_add_lt hlt ?_
  rw [map_mul]
  exact (mul_le_of_le_one_right' ((v.valuation K).map_add_le
    ((v.valuation K).map_add_le (v.valuation_le_one a) hr) (map_one _).le)).trans_lt ha

/-- A valuation above `4` of the form `1 - w²` is the valuation of a square. -/
theorem exists_sq_valuation_one_sub_sq {w : K}
    (h : v.valuation K 4 < v.valuation K (1 - w ^ 2)) :
    ∃ z : K, v.valuation K (1 - w ^ 2) = v.valuation K z ^ 2 := by
  refine ⟨1 - w, ?_⟩
  have e : 1 - w ^ 2 = (1 - w) * (2 - (1 - w)) := by ring
  rcases lt_or_ge (v.valuation K 2) (v.valuation K (1 - w)) with h' | h'
  · rw [e, map_mul, (v.valuation K).map_sub_eq_of_lt_right h', sq]
  · refine absurd h (not_lt.2 ?_)
    rw [e, map_mul, show (4 : K) = 2 * 2 by norm_num, map_mul]
    exact mul_le_mul' h' ((v.valuation K).map_sub_le le_rfl h')

/-- An unramified normal form has only norms of even valuation. -/
theorem exists_sq_valuation_norm_of_artinSchreier {c : K} (hc : v.valuation K c ≤ 1)
    (h : ∀ r : K, v.valuation K r ≤ 1 → v.valuation K (r ^ 2 + r - c) = 1) (y z : K) :
    ∃ t : K, v.valuation K (y ^ 2 - (1 + 4 * c) * z ^ 2) = v.valuation K t ^ 2 := by
  set R := y - z
  set Z := 2 * z
  have e : y ^ 2 - (1 + 4 * c) * z ^ 2 = R ^ 2 + R * Z - c * Z ^ 2 := by
    simp only [R, Z]; ring
  rw [e]
  rcases le_or_gt (v.valuation K R) (v.valuation K Z) with hle | hlt
  · refine ⟨Z, ?_⟩
    rcases eq_or_ne Z 0 with hZ | hZ
    · have hR : R = 0 := by simpa [hZ] using hle
      simp [hZ, hR]
    · have hr : v.valuation K (R / Z) ≤ 1 := by
        rw [map_div₀]; exact (div_le_one₀ ((v.valuation K).pos_iff.2 hZ)).2 hle
      rw [show R ^ 2 + R * Z - c * Z ^ 2 = Z ^ 2 * ((R / Z) ^ 2 + R / Z - c) by field_simp,
        map_mul, h _ hr, mul_one, map_pow]
  · refine ⟨R, ?_⟩
    have hR : 0 < v.valuation K R := lt_of_le_of_lt zero_le hlt
    rw [show R ^ 2 + R * Z - c * Z ^ 2 = R ^ 2 + (R * Z - c * Z ^ 2) by ring,
      (v.valuation K).map_add_eq_of_lt_left, map_pow]
    rw [map_pow]
    refine (v.valuation K).map_sub_lt ?_ ?_
    · rw [map_mul, sq]; exact mul_lt_mul_of_pos_left hlt hR
    · rw [map_mul, map_pow]
      exact (mul_le_of_le_one_left' hc).trans_lt (pow_lt_pow_left₀ hlt zero_le two_ne_zero)

/-- There is an element whose valuation is not that of a square. -/
theorem exists_valuation_not_sq : ∃ b : Kˣ, ∀ t : K, v.valuation K (b : K) ≠ v.valuation K t ^ 2 := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer K
  refine ⟨Units.mk0 π (fun h => by simp [h] at hπ; exact exp_ne_zero hπ.symm), fun t ht => ?_⟩
  rw [Units.val_mk0, hπ] at ht
  rcases eq_or_ne (v.valuation K t) 0 with h | h
  · rw [h] at ht; simp at ht
  · rw [← exp_log h, ← exp_nsmul, exp_inj] at ht; simp at ht; omega

/-- If all values of `y² - a z²` have square valuation, they miss a class. -/
theorem localNorms_ne_top_of_sq_valuation {a : K}
    (h : ∀ y z : K, ∃ t : K, v.valuation K (y ^ 2 - a * z ^ 2) = v.valuation K t ^ 2) :
    localNorms v a ≠ ⊤ := by
  obtain ⟨b, hb⟩ := exists_valuation_not_sq v
  intro htop
  obtain ⟨y, z, hyz⟩ := (mem_localNorms v).1 (htop ▸ Subgroup.mem_top b)
  obtain ⟨t, ht⟩ := h y z
  have h1 := valuation_eq_one_of_close v hyz
  rw [map_mul, ht] at h1
  refine hb t⁻¹ ?_
  rw [map_inv₀, inv_pow]
  exact eq_inv_of_mul_eq_one_left h1

/-- Over `2`, a normal form `1 + t` with `t` of odd valuation above `4` misses a norm class. -/
theorem localNorms_ne_top_of_odd {t : K} (ht4 : v.valuation K 4 < v.valuation K t)
    (ht1 : v.valuation K t < 1) (hodd : ∀ z : K, v.valuation K t ≠ v.valuation K z ^ 2) :
    localNorms v (1 + t) ≠ ⊤ := by
  obtain ⟨s, hs1, hs⟩ := exists_not_artinSchreier v
  have h4 := valuation_four_pos v
  have ht0' : 0 < v.valuation K t := h4.trans ht4
  have ht0 : t ≠ 0 := (v.valuation K).pos_iff.1 ht0'
  set D := 4 / t with hD
  have hvD : v.valuation K D = v.valuation K 4 / v.valuation K t := map_div₀ _ _ _
  have hD1 : v.valuation K D < 1 := by rw [hvD]; exact (div_lt_one₀ ht0').2 ht4
  have hD4 : v.valuation K 4 < v.valuation K D := by
    rw [hvD, lt_div_iff₀ ht0']; exact mul_lt_of_lt_one_right h4 ht1
  have hDodd : ∀ z : K, v.valuation K D ≠ v.valuation K z ^ 2 := by
    intro z hz
    rw [hvD, div_eq_iff ht0'.ne'] at hz
    refine hodd (2 / z) ?_
    have hz0 : v.valuation K z ≠ 0 := fun h => h4.ne' (by simp [hz, h])
    rw [map_div₀, div_pow, eq_div_iff (pow_ne_zero 2 hz0), mul_comm, ← hz,
      show (4 : K) = 2 * 2 by norm_num, map_mul, sq]
  have hDs : v.valuation K (D * s) < 1 := by
    rw [map_mul]; exact (mul_le_of_le_one_right' hs1).trans_lt hD1
  have hb : v.valuation K (1 + D * s) = 1 := Valuation.map_one_add_of_lt _ hDs
  have hb0 : 1 + D * s ≠ 0 := fun h => by simp [h] at hb
  intro htop
  obtain ⟨y, z, hyz⟩ := (mem_localNorms v).1 (htop ▸ Subgroup.mem_top (Units.mk0 _ hb0))
  rw [Units.val_mk0] at hyz
  have hN := valuation_eq_one_of_close v hyz
  rw [map_mul, hb, one_mul] at hN
  set R := y - z with hR
  rcases eq_or_ne R 0 with hR0 | hR0
  · have hyz' : y = z := sub_eq_zero.1 hR0
    rw [show y ^ 2 - (1 + t) * z ^ 2 = -(t * z ^ 2) by rw [hyz']; ring, Valuation.map_neg,
      map_mul, map_pow] at hN
    exact hodd z⁻¹ (by rw [map_inv₀, inv_pow]; exact eq_inv_of_mul_eq_one_left hN)
  set r := z / R * t / 2 with hr
  set G := 1 + D * (r - r ^ 2) with hG
  have eN : y ^ 2 - (1 + t) * z ^ 2 = R ^ 2 * G := by
    rw [show y = R + z by simp [R], hG, hr, hD]; field_simp; ring
  rw [eN] at hyz hN
  rw [map_mul, map_pow] at hN
  have hR1 : v.valuation K R ≠ 0 := (v.valuation K).ne_zero_iff.2 hR0
  set w := R⁻¹ with hw
  have hclose : v.valuation K ((1 + D * s) * G - w ^ 2)
      < v.valuation K 4 * v.valuation K G := by
    have e1 : (1 + D * s) * G - w ^ 2 = ((1 + D * s) * (R ^ 2 * G) - 1) / R ^ 2 := by
      rw [hw]; field_simp
    rw [e1, map_div₀, map_pow, div_lt_iff₀ (pow_pos (zero_lt_iff.2 hR1) 2), mul_assoc,
      mul_comm (v.valuation K G), hN, mul_one]
    exact hyz
  have key : ∀ X : K, v.valuation K 4 < v.valuation K X → v.valuation K X < 1 →
      (∀ z : K, v.valuation K X ≠ v.valuation K z ^ 2) →
      v.valuation K (X + (1 - w ^ 2)) < v.valuation K 4 → False := by
    intro X h4X hX1 hXodd hsum
    have heq : v.valuation K (1 - w ^ 2) = v.valuation K X := by
      rw [show 1 - w ^ 2 = (X + (1 - w ^ 2)) - X by ring]
      exact (v.valuation K).map_sub_eq_of_lt_right (hsum.trans h4X)
    obtain ⟨z, hz⟩ := exists_sq_valuation_one_sub_sq v (heq ▸ h4X)
    exact hXodd z (heq.symm.trans hz)
  rcases le_or_gt (v.valuation K r) 1 with hr1 | hr1
  · have hrr : v.valuation K (r - r ^ 2) ≤ 1 :=
      (v.valuation K).map_sub_le hr1 (by rw [map_pow]; exact pow_le_one' hr1 2)
    have hG1 : v.valuation K G = 1 :=
      Valuation.map_one_add_of_lt _ (by
        rw [map_mul]; exact (mul_le_of_le_one_right' hrr).trans_lt hD1)
    rw [hG1, mul_one] at hclose
    have hsr : v.valuation K (s + (r - r ^ 2)) = 1 := by
      have := hs (-r) (by rwa [Valuation.map_neg])
      rw [← Valuation.map_neg, show -((-r) ^ 2 + -r - s) = s + (r - r ^ 2) by ring] at this
      exact this
    refine key (D * ((s + (r - r ^ 2)) + D * s * (r - r ^ 2))) ?_ ?_ ?_ ?_
    all_goals
      have hsmall : v.valuation K (D * s * (r - r ^ 2)) < 1 := by
        rw [map_mul]; exact (mul_le_of_le_one_right' hrr).trans_lt hDs
      have hval : v.valuation K (D * ((s + (r - r ^ 2)) + D * s * (r - r ^ 2)))
          = v.valuation K D := by
        rw [map_mul, (v.valuation K).map_add_eq_of_lt_left (hsr.symm ▸ hsmall), hsr, mul_one]
    · rwa [hval]
    · rwa [hval]
    · simpa only [hval] using hDodd
    · rw [show D * ((s + (r - r ^ 2)) + D * s * (r - r ^ 2)) + (1 - w ^ 2)
        = (1 + D * s) * G - w ^ 2 by rw [hG]; ring]
      exact hclose
  · have hr0 : 0 < v.valuation K r := zero_lt_one.trans hr1
    have hrr : v.valuation K (r - r ^ 2) = v.valuation K r ^ 2 := by
      rw [(v.valuation K).map_sub_eq_of_lt_right, map_pow]
      rw [map_pow, sq]
      exact lt_mul_of_one_lt_right hr0 hr1
    set X₀ := D * (r - r ^ 2) with hX₀
    have hX₀v : v.valuation K X₀ = v.valuation K D * v.valuation K r ^ 2 := by
      rw [hX₀, map_mul, hrr]
    have hX₀odd : ∀ z : K, v.valuation K X₀ ≠ v.valuation K z ^ 2 := by
      intro z hz
      refine hDodd (z / r) ?_
      rw [map_div₀ (v.valuation K) z r, div_pow, ← hz, hX₀v, mul_div_assoc,
        div_self (pow_ne_zero 2 hr0.ne'), mul_one]
    rcases lt_trichotomy (v.valuation K X₀) 1 with hX | hX | hX
    · have hG1 : v.valuation K G = 1 := Valuation.map_one_add_of_lt _ hX
      rw [hG1, mul_one] at hclose
      have hDX : v.valuation K D < v.valuation K X₀ := by
        rw [hX₀v]; exact lt_mul_of_one_lt_right (h4.trans hD4) (one_lt_pow₀ hr1 two_ne_zero)
      have hsmall : v.valuation K (D * s * G) < v.valuation K X₀ := by
        rw [map_mul, hG1, mul_one, map_mul]
        exact (mul_le_of_le_one_right' hs1).trans_lt hDX
      have hval : v.valuation K (X₀ + D * s * G) = v.valuation K X₀ :=
        (v.valuation K).map_add_eq_of_lt_left hsmall
      refine key (X₀ + D * s * G) ?_ ?_ ?_ ?_
      · rw [hval]; exact hD4.trans hDX
      · rwa [hval]
      · simpa only [hval] using hX₀odd
      · rw [show X₀ + D * s * G + (1 - w ^ 2) = (1 + D * s) * G - w ^ 2 by
          rw [hG, hX₀]; ring]
        exact hclose
    · exact hX₀odd 1 (by simp [hX])
    · have hGv : v.valuation K G = v.valuation K X₀ := by
        rw [hG, (v.valuation K).map_add_eq_of_lt_right (by rwa [map_one])]
      rw [hGv] at hN
      refine hX₀odd R⁻¹ ?_
      rw [map_inv₀, inv_pow]
      exact eq_inv_of_mul_eq_one_right hN

/-- Over `2`, a unit that is not a square misses a norm class. -/
theorem localNorms_ne_top_of_dyadic (h2 : v.valuation K 2 < 1) {a : K}
    (ha : v.valuation K a = 1) (ha0 : a ≠ 0) (hns : Units.mk0 a ha0 ∉ localSquares v) :
    localNorms v a ≠ ⊤ := by
  classical
  have hlow : ∀ u : K, v.valuation K 4 ≤ v.valuation K (a * u ^ 2 - 1) :=
    fun u => not_lt.1 fun h => hns ⟨u, h⟩
  let P : ℤ → Prop := fun n => ∃ u : K, v.valuation K (a * u ^ 2 - 1) ≤ exp (-n)
  obtain ⟨u₀, hu₀, hu₀'⟩ := exists_sq_residue v h2 (x := a⁻¹) (by simp [ha])
  have hP1 : P 1 := by
    refine ⟨u₀, ?_⟩
    have h := hu₀'
    rw [show a * u₀ ^ 2 - 1 = -(a * (a⁻¹ - u₀ ^ 2)) by field_simp; ring, Valuation.map_neg,
      map_mul, ha, one_mul]
    rcases eq_or_ne (v.valuation K (a⁻¹ - u₀ ^ 2)) 0 with h0 | h0
    · rw [h0]; exact zero_le
    · rw [← exp_log h0, ← exp_zero, exp_lt_exp] at h
      rw [← exp_log h0, exp_le_exp]; omega
  have hbd : ∀ n, P n → n ≤ 2 * twoExp v := by
    rintro n ⟨u, hu⟩
    have := (hlow u).trans hu
    rw [valuation_four, exp_le_exp] at this
    omega
  obtain ⟨n, ⟨u, hu⟩, hmax⟩ := Int.exists_greatest_of_bdd ⟨_, hbd⟩ ⟨1, hP1⟩
  have hn1 : 1 ≤ n := hmax 1 hP1
  set t := a * u ^ 2 - 1 with ht
  have ht0 : v.valuation K t ≠ 0 := ((valuation_four_pos v).trans_le (hlow u)).ne'
  have htn : v.valuation K t = exp (-n) := by
    refine le_antisymm hu (not_lt.1 fun hlt => ?_)
    rw [← exp_log ht0, exp_lt_exp] at hlt
    have := hmax _ ⟨u, (by rw [neg_neg, exp_log ht0] :
      v.valuation K t ≤ exp (- -log (v.valuation K t)))⟩
    omega
  have hu0 : u ≠ 0 := fun h0 => by
    have : v.valuation K t = 1 := by simp [ht, h0]
    rw [htn, ← exp_zero, exp_inj] at this; omega
  have ht1 : v.valuation K t < 1 := by rw [htn, ← exp_zero, exp_lt_exp]; omega
  have hkey : ∀ u' : K, ¬ v.valuation K (a * u' ^ 2 - 1) < v.valuation K t := by
    intro u' hlt
    have h0 : v.valuation K (a * u' ^ 2 - 1) ≠ 0 :=
      ((valuation_four_pos v).trans_le (hlow u')).ne'
    have := hmax _ ⟨u', (by rw [neg_neg, exp_log h0] :
      v.valuation K (a * u' ^ 2 - 1) ≤ exp (- -log (v.valuation K (a * u' ^ 2 - 1))))⟩
    rw [htn, ← exp_log h0, exp_lt_exp] at hlt
    omega
  rw [show a = (1 + t) * (u⁻¹) ^ 2 by simp [ht]; field_simp]
  rw [localNorms, norms_mul_sq _ (inv_ne_zero hu0), ← localNorms]
  rcases (hlow u).eq_or_lt with heq | hlt
  · set c := t / 4 with hc
    have hc1 : v.valuation K c = 1 := by
      rw [hc, map_div₀, heq, div_self ht0]
    have htc : t = 4 * c := by rw [hc]; field_simp
    rw [htc]
    refine localNorms_ne_top_of_sq_valuation v
      (exists_sq_valuation_norm_of_artinSchreier v hc1.le fun r hr => ?_)
    refine le_antisymm ((v.valuation K).map_sub_le ((v.valuation K).map_add_le
      (by rw [map_pow]; exact pow_le_one' hr 2) hr) hc1.le) (not_lt.1 fun hlt => hkey (u * (1 + 2 * r)) ?_)
    have e : a * (u * (1 + 2 * r)) ^ 2 - 1
        = 4 * ((r ^ 2 + r - c) + (2 * c + 4 * c * (r + r ^ 2))) := by
      have : a * u ^ 2 = 1 + 4 * c := by rw [← htc, ht]; ring
      linear_combination (1 + 2 * r) ^ 2 * this
    rw [e, map_mul, ← heq]
    refine mul_lt_of_lt_one_right (valuation_four_pos v) ((v.valuation K).map_add_lt hlt
      ((v.valuation K).map_add_lt ?_ ?_))
    · rw [map_mul, hc1, mul_one]; exact h2
    · rw [map_mul, map_mul, hc1, mul_one]
      refine (mul_le_of_le_one_right' ((v.valuation K).map_add_le hr
        (by rw [map_pow]; exact pow_le_one' hr 2))).trans_lt ?_
      rw [show (4 : K) = 2 * 2 by norm_num, map_mul]
      exact (mul_le_of_le_one_left' h2.le).trans_lt h2
  · refine localNorms_ne_top_of_odd v hlt ht1 fun z hz => ?_
    have hz0 : z ≠ 0 := fun h => ht0 (by simp [hz, h])
    have hτ : v.valuation K (-t / z ^ 2) = 1 := by
      rw [map_div₀, Valuation.map_neg, map_pow, ← hz, div_self ht0]
    obtain ⟨ρ, hρ, hρ'⟩ := exists_sq_residue v h2 hτ.le
    refine hkey (u * (1 + z * ρ)) ?_
    have e : a * (u * (1 + z * ρ)) ^ 2 - 1
        = z ^ 2 * (-(-t / z ^ 2 - ρ ^ 2)) + 2 * z * ρ * (1 + t) + z ^ 2 * ρ ^ 2 * t := by
      have : a * u ^ 2 = 1 + t := by rw [ht]; ring
      field_simp
      linear_combination (1 + z * ρ) ^ 2 * this
    rw [e, hz]
    have hzp : 0 < v.valuation K z ^ 2 := hz ▸ zero_lt_iff.2 ht0
    have h2z : v.valuation K 2 < v.valuation K z := by
      by_contra! h
      refine hlt.not_ge ?_
      rw [hz, show (4 : K) = 2 * 2 by norm_num, map_mul, sq]
      exact mul_le_mul' h h
    refine (v.valuation K).map_add_lt ((v.valuation K).map_add_lt ?_ ?_) ?_
    · rw [map_mul, Valuation.map_neg, map_pow]; exact mul_lt_of_lt_one_right hzp hρ'
    · rw [map_mul, map_mul, map_mul, Valuation.map_one_add_of_lt _ ht1, mul_one, sq]
      refine (mul_le_of_le_one_right' hρ).trans_lt ?_
      exact mul_lt_mul_of_pos_right h2z ((v.valuation K).pos_iff.2 hz0)
    · rw [map_mul, map_mul, map_pow, map_pow]
      exact (mul_le_mul' (mul_le_of_le_one_right' (pow_le_one' hρ 2)) le_rfl).trans_lt
        (mul_lt_of_lt_one_right hzp ht1)

/-- At a place prime to `2`, every unit is a norm class from a quadratic extension by a unit. -/
theorem unit_mem_localNorms_of_odd (h2 : v.valuation K 2 = 1) {a : K}
    (ha : v.valuation K a = 1) {u : Kˣ} (hu : v.valuation K (u : K) = 1) :
    u ∈ localNorms v a := by
  have := finite_residue v
  let := Ideal.Quotient.field v.asIdeal
  let := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  set π := Ideal.Quotient.mk v.asIdeal
  obtain ⟨A, hA⟩ := exists_integer_residue v ha.le
  obtain ⟨C, hC⟩ := exists_integer_residue v
    (x := ((u : K))⁻¹) (by rw [map_inv₀, hu, inv_one])
  have hA0 : π A ≠ 0 := by
    rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem, ← valuation_algebraMap_lt_one v]
    intro h
    have := (v.valuation K).map_sub_lt h hA
    rw [sub_sub_cancel, ha] at this
    exact this.false
  have hodd : Fintype.card (𝓞 K ⧸ v.asIdeal) % 2 = 1 := by
    refine FiniteField.odd_card_of_char_ne_two fun hchar => ?_
    have h0 : π 2 = 0 := by
      have := ringChar.Nat.cast_ringChar (R := 𝓞 K ⧸ v.asIdeal)
      rw [hchar] at this
      simpa [map_ofNat] using this
    rw [Ideal.Quotient.eq_zero_iff_mem, ← valuation_algebraMap_lt_one v, map_ofNat, h2] at h0
    exact h0.false
  open Polynomial in
  obtain ⟨y, z, hyz⟩ := FiniteField.exists_root_sum_quadratic
    (f := (X : (𝓞 K ⧸ v.asIdeal)[X]) ^ 2 - Polynomial.C (π C))
    (g := Polynomial.C (-π A) * X ^ 2) (Polynomial.degree_X_pow_sub_C two_pos _)
    (Polynomial.degree_C_mul_X_pow 2 (neg_ne_zero.2 hA0)) hodd
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_mul] at hyz
  obtain ⟨Y, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨Z, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hmem : Y ^ 2 - A * Z ^ 2 - C ∈ v.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sub, map_mul, map_pow, map_pow]
    linear_combination hyz
  rw [← valuation_algebraMap_lt_one v] at hmem
  simp only [map_sub, map_mul, map_pow] at hmem
  refine (mem_localNorms v).2 ⟨algebraMap _ K Y, algebraMap _ K Z, ?_⟩
  rw [show (4 : K) = 2 * 2 by norm_num, map_mul, h2, one_mul]
  set y' := algebraMap (𝓞 K) K Y
  set z' := algebraMap (𝓞 K) K Z
  have e : (u : K) * (y' ^ 2 - a * z' ^ 2) - 1
      = (u : K) * ((y' ^ 2 - algebraMap _ K A * z' ^ 2 - algebraMap _ K C)
        + ((algebraMap _ K A - a) * z' ^ 2 + (algebraMap _ K C - (u : K)⁻¹))) := by
    field_simp; ring
  rw [e, map_mul, hu, one_mul]
  refine (v.valuation K).map_add_lt hmem ((v.valuation K).map_add_lt ?_ hC)
  rw [map_mul, map_pow]
  exact (mul_le_of_le_one_right' (pow_le_one' (v.valuation_le_one Z) 2)).trans_lt hA

/-- At a place prime to `2` there is a unit that is not a square. -/
theorem exists_unit_not_mem_localSquares (h2 : v.valuation K 2 = 1) :
    ∃ u : Kˣ, v.valuation K (u : K) = 1 ∧ u ∉ localSquares v := by
  by_contra! hall
  have hle : unitsAt v ≤ localSquares v := fun u hu => hall u ((mem_unitsAt v).1 hu)
  have h1 : (localSquares v).relIndex (unitsAt v) = 1 := Subgroup.relIndex_eq_one.2 hle
  have he : twoExp v = 0 := by
    have := valuation_two v
    rw [h2, ← exp_zero, exp_inj] at this
    omega
  have : Finite (𝓞 K ⧸ v.asIdeal ^ deepExp v) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ (pow_ne_zero _ v.ne_bot)
  rw [relIndex_localSquares, he, pow_zero] at h1
  omega

/-- At a place prime to `2`, an element that is not a square misses a norm class. -/
theorem localNorms_ne_top_of_odd_place (h2 : v.valuation K 2 = 1) {a : K} (ha0 : a ≠ 0)
    (hns : Units.mk0 a ha0 ∉ localSquares v) : localNorms v a ≠ ⊤ := by
  have h4 : v.valuation K 4 = 1 := by
    rw [show (4 : K) = 2 * 2 by norm_num, map_mul, h2, one_mul]
  by_cases hev : ∃ t : K, v.valuation K a = v.valuation K t ^ 2
  · obtain ⟨t, ht⟩ := hev
    have hva : v.valuation K a ≠ 0 := (v.valuation K).ne_zero_iff.2 ha0
    have ht0 : t ≠ 0 := fun h => hva (by simp [ht, h])
    set a' := a * t⁻¹ ^ 2 with ha'
    have hva' : v.valuation K a' = 1 := by
      rw [ha', map_mul, map_pow, map_inv₀, inv_pow, ← ht, mul_inv_cancel₀ hva]
    have hns' : ∀ s : K, ¬ v.valuation K (a' * s ^ 2 - 1) < 1 := fun s h => hns
      ⟨t⁻¹ * s, by rw [h4, Units.val_mk0]; convert h using 3; rw [ha']; ring⟩
    rw [show a = a' * t ^ 2 by rw [ha']; field_simp, localNorms, norms_mul_sq _ ht0, ← localNorms]
    refine localNorms_ne_top_of_sq_valuation v fun y z => ?_
    rcases lt_trichotomy (v.valuation K y) (v.valuation K z) with h | h | h
    · refine ⟨z, ?_⟩
      rw [(v.valuation K).map_sub_eq_of_lt_right, map_mul, hva', one_mul, map_pow]
      rw [map_mul, hva', one_mul, map_pow, map_pow]
      exact pow_lt_pow_left₀ h zero_le two_ne_zero
    · refine ⟨y, ?_⟩
      rcases eq_or_ne y 0 with rfl | hy0
      · have hz : z = 0 := (v.valuation K).zero_iff.1 (by rw [← h, map_zero])
        simp [hz]
      · rw [show y ^ 2 - a' * z ^ 2 = -(y ^ 2 * (a' * (z / y) ^ 2 - 1)) by field_simp; ring,
          Valuation.map_neg, map_mul, map_pow]
        refine mul_eq_left₀ (pow_ne_zero 2 ((v.valuation K).ne_zero_iff.2 hy0)) |>.2 ?_
        refine le_antisymm ((v.valuation K).map_sub_le ?_ (map_one _).le) (not_lt.1 (hns' _))
        rw [map_mul, hva', one_mul, map_pow, map_div₀, ← h,
          div_self ((v.valuation K).ne_zero_iff.2 hy0), one_pow]
    · refine ⟨y, ?_⟩
      rw [(v.valuation K).map_sub_eq_of_lt_left, map_pow]
      rw [map_mul, hva', one_mul, map_pow, map_pow]
      exact pow_lt_pow_left₀ h zero_le two_ne_zero
  · push Not at hev
    obtain ⟨b, hb, hbns⟩ := exists_unit_not_mem_localSquares v h2
    intro htop
    obtain ⟨y, z, hyz⟩ := (mem_localNorms v).1 (htop ▸ Subgroup.mem_top b)
    have h1 := valuation_eq_one_of_close v hyz
    rw [map_mul, hb, one_mul] at h1
    have haz : v.valuation K (a * z ^ 2) < 1 := by
      have hne : v.valuation K (y ^ 2) ≠ v.valuation K (a * z ^ 2) ∨ z = 0 := by
        by_cases hz : z = 0
        · exact Or.inr hz
        · refine Or.inl fun h => hev (y / z) ?_
          rw [map_pow, map_mul, map_pow] at h
          rw [map_div₀, div_pow, h, mul_div_cancel_right₀]
          exact pow_ne_zero 2 ((v.valuation K).ne_zero_iff.2 hz)
      rcases hne with hne | rfl
      · rcases lt_or_gt_of_ne hne with h | h
        · exfalso
          rw [(v.valuation K).map_sub_eq_of_lt_right h, map_mul, map_pow] at h1
          have hz : v.valuation K z ≠ 0 := fun h' => by simp [h'] at h1
          exact hev z⁻¹ (by
            rw [map_inv₀, inv_pow]; exact eq_inv_of_mul_eq_one_left h1)
        · rw [(v.valuation K).map_sub_eq_of_lt_left h] at h1
          exact h1 ▸ h
      · simp
    refine hbns ⟨y, ?_⟩
    rw [show (b : K) * y ^ 2 - 1 = ((b : K) * (y ^ 2 - a * z ^ 2) - 1) + (b : K) * (a * z ^ 2)
      by ring]
    refine (v.valuation K).map_add_lt hyz ?_
    rwa [map_mul, hb, one_mul, h4]

/-- An element that is not a square at `v` misses a norm class: for a unit, and at places prime
to `2` for every element. -/
theorem localNorms_ne_top {a : K} (ha0 : a ≠ 0)
    (ha : v.valuation K a = 1 ∨ v.valuation K 2 = 1) (hns : Units.mk0 a ha0 ∉ localSquares v) :
    localNorms v a ≠ ⊤ := by
  rcases (valuation_two_le_one v).lt_or_eq with h2 | h2
  · exact localNorms_ne_top_of_dyadic v h2 (ha.resolve_right h2.ne) ha0 hns
  · exact localNorms_ne_top_of_odd_place v h2 ha0 hns

end NumberField.LocalSquares
