/-
The unknots with framing `±1` coloured by the Kirby colour, for every Cartan datum, and the
roots of unity of order `2` modulo `4` for `sl₂`.
-/
import Canon.Lemmas.QuantumInvariant.Sl2KinkValue
import Canon.Lemmas.QuantumInvariant.KinkTrace
import Canon.Lemmas.Braid.ClosureFraming

/-!
# The unknots with framing `±1` and the Kirby colour

On a sum of highest weight modules a kink acts on the block of colour `μ` by the twist scalar
`v ^ (μ, μ + 2ρ)` (`QuantumInvariant.braidValue_kink_eq_sum_sq`).  So the invariant of the
unknot with framing `±1` coloured by the Kirby colour is the sum over the box of
`dim_q (V_μ) ^ 2 * v ^ (±(μ, μ + 2ρ))`, a Gauss sum weighted by quantum dimensions.  For
`sl₂` the sum vanishes at the roots of unity whose order is `2` modulo `4` and not `2`, which
are therefore not strong Kirby levels.

## Main results

* `WRT.Lie.kirbyValue_kink`: the invariant of the unknots with framing `±1` coloured by the
  Kirby colour, as the evaluation at `ζ` of the weighted Gauss sum over the box.
* `QuantumInvariant.sum_zpow_mul_sq_eq_zero`, `WRT.Lie.kirbyValue_kink_typeA_one_eq_zero`: for
  `sl₂` the sum vanishes at the roots of unity of order `2` modulo `4` other than `-1`.
* `WRT.Lie.not_isStrongKirbyLevel_typeA_one_of_orderOf`: these are not strong Kirby levels.
* `WRT.Lie.IsStrongKirbyLevel.isValue_typeA_one_of_isSurgery_unknot`: the invariant, at a
  strong Kirby level of `sl₂`, of a manifold obtained by surgery along the unknot with an
  integer framing.
-/

open scoped Kronecker

namespace QuantumInvariant

open QuantumGroup IsLinkValue

/-- **The weighted Gauss sum of `sl₂` at a root of unity of order `2` modulo `4`.**  Let the
order of `ζ` be `2 r` with `r ≥ 3` odd, so that `ζ ^ 4` has the order `r`.  The sum over
`0 ≤ k < 4 r` of `ζ ^ (± k (k + 2)) * [k + 1] ^ 2`, with the quantum integers at `v = ζ ^ 2`, is
zero: the shift of `k` by `r` keeps the quantum integer, as `v ^ r = 1`, and changes the sign
of the power of `ζ`, as `ζ ^ r = -1` and `r` is odd. -/
theorem sum_zpow_mul_sq_eq_zero {ζ : ℂ} (hord : orderOf ζ % 4 = 2) (h2 : orderOf ζ ≠ 2)
    (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    ∑ k ∈ Finset.range (4 * orderOf (ζ ^ 4)),
        ζ ^ (ε * ((k : ℤ) * (k + 2))) *
          (∑ j ∈ Finset.range (k + 1), ζ ^ (2 * (2 * (j : ℤ) - k))) ^ 2 = 0 := by
  obtain ⟨t, ht⟩ : ∃ t, orderOf ζ = 4 * t + 2 := ⟨orderOf ζ / 4, by omega⟩
  have ht1 : 1 ≤ t := by omega
  obtain ⟨r, hr⟩ : ∃ r, r = 2 * t + 1 := ⟨_, rfl⟩
  have hsr : orderOf ζ = 2 * r := by omega
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    have h0 : orderOf (0 : ℂ) = 0 := orderOf_eq_zero (by
      rw [isOfFinOrder_iff_pow_eq_one]
      rintro ⟨n, hn, h⟩
      rw [zero_pow hn.ne'] at h
      exact zero_ne_one h)
    omega
  have hζs : ζ ^ (2 * r) = 1 := by rw [← hsr]; exact pow_orderOf_eq_one ζ
  have hζr : ζ ^ r = -1 := by
    have h1 : (ζ ^ r) ^ 2 = 1 := by rw [← pow_mul, mul_comm, hζs]
    rcases sq_eq_one_iff.1 h1 with h | h
    · have := orderOf_dvd_of_pow_eq_one h
      have := Nat.le_of_dvd (by omega) this
      omega
    · exact h
  have hq1 : ζ ^ 4 ≠ 1 := fun h => by
    have := orderOf_dvd_of_pow_eq_one h
    have := Nat.le_of_dvd (by norm_num) this
    have h3 : (4 : ℕ) = (4 * t + 2) * (4 / (4 * t + 2)) := by
      rw [← ht]; exact (Nat.mul_div_cancel' (orderOf_dvd_of_pow_eq_one h)).symm
    have ht' : t = 0 := by
      by_contra h0
      have : 4 / (4 * t + 2) = 0 := Nat.div_eq_of_lt (by omega)
      rw [this] at h3
      omega
    omega
  have hqr : (ζ ^ 4) ^ r = 1 := by
    rw [← pow_mul, show 4 * r = 2 * r * 2 by ring, pow_mul, hζs, one_pow]
  have hgeom : ∑ i ∈ Finset.range r, (ζ ^ 4) ^ i = 0 := by
    rw [geom_sum_eq hq1, hqr, sub_self, zero_div]
  have hord4 : orderOf (ζ ^ 4) = r := by
    rw [orderOf_pow' ζ (by norm_num : (4 : ℕ) ≠ 0), ht]
    have hg : Nat.gcd (4 * t + 2) 4 = 2 := by
      rw [show 4 * t + 2 = 2 * (2 * t + 1) by ring, show (4 : ℕ) = 2 * 2 by norm_num,
        Nat.gcd_mul_left]
      have : Nat.gcd (2 * t + 1) 2 = 1 := by
        rw [Nat.gcd_comm, Nat.gcd_rec]
        simp [Nat.add_mod]
      rw [this]
    rw [hg]
    omega
  rw [hord4]
  -- the terms
  set Q : ℕ → ℂ := fun k => ∑ j ∈ Finset.range (k + 1), ζ ^ (2 * (2 * (j : ℤ) - k)) with hQ
  have hneg2r : ζ ^ (-(2 * (r : ℤ))) = 1 := by
    rw [zpow_neg, show (2 * (r : ℤ)) = ((2 * r : ℕ) : ℤ) by push_cast; ring, zpow_natCast, hζs,
      inv_one]
  have hQshift : ∀ k, Q (k + r) = Q k := fun k => by
    simp only [hQ]
    rw [show k + r + 1 = (k + 1) + r by ring, Finset.sum_range_add]
    have h1 : ∀ j : ℕ, ζ ^ (2 * (2 * (j : ℤ) - ((k + r : ℕ) : ℤ))) =
        ζ ^ (2 * (2 * (j : ℤ) - k)) := fun j => by
      rw [show 2 * (2 * (j : ℤ) - ((k + r : ℕ) : ℤ)) = 2 * (2 * (j : ℤ) - k) + -(2 * (r : ℤ)) by
        push_cast; ring, zpow_add₀ hζ0, hneg2r, mul_one]
    simp only [h1]
    have h2 : ∀ i : ℕ, ζ ^ (2 * (2 * ((k + 1 + i : ℕ) : ℤ) - k)) =
        ζ ^ (2 * (k : ℤ) + 4) * (ζ ^ 4) ^ i := fun i => by
      rw [show 2 * (2 * ((k + 1 + i : ℕ) : ℤ) - k) = 2 * (k : ℤ) + 4 + ((4 * i : ℕ) : ℤ) by
        push_cast; ring, zpow_add₀ hζ0, zpow_natCast, pow_mul]
    simp only [h2]
    rw [← Finset.mul_sum, hgeom, mul_zero, add_zero]
  have hodd : ∀ k : ℕ, Odd (ε * (2 * (k : ℤ) + 2 + r)) := fun k => by
    have h1 : Odd (2 * (k : ℤ) + 2 + r) := by
      rw [hr]
      exact ⟨k + 1 + t, by push_cast; ring⟩
    rcases hε with rfl | rfl
    · rw [one_mul]
      exact h1
    · rw [neg_one_mul]
      exact h1.neg
  have hzshift : ∀ k : ℕ, ζ ^ (ε * (((k + r : ℕ) : ℤ) * (((k + r : ℕ) : ℤ) + 2))) =
      -ζ ^ (ε * ((k : ℤ) * (k + 2))) := fun k => by
    have h5 : ζ ^ ((r : ℤ) * (ε * (2 * (k : ℤ) + 2 + r))) = -1 := by
      rw [zpow_mul, zpow_natCast, hζr, (hodd k).neg_one_zpow]
    rw [show ε * (((k + r : ℕ) : ℤ) * (((k + r : ℕ) : ℤ) + 2)) =
      ε * ((k : ℤ) * (k + 2)) + (r : ℤ) * (ε * (2 * (k : ℤ) + 2 + r)) by push_cast; ring,
      zpow_add₀ hζ0, h5, mul_neg_one]
  set T : ℕ → ℂ := fun k => ζ ^ (ε * ((k : ℤ) * (k + 2))) * Q k ^ 2 with hT
  have hTshift : ∀ k, T (r + k) = -T k := fun k => by
    simp only [hT]
    rw [add_comm r k, hQshift, hzshift, neg_mul]
  change ∑ k ∈ Finset.range (4 * r), T k = 0
  rw [show 4 * r = r + r + r + r by ring, Finset.sum_range_add, Finset.sum_range_add,
    Finset.sum_range_add]
  have h3 : ∀ x, T (r + r + x) = T x := fun x => by
    rw [add_assoc, hTshift, hTshift, neg_neg]
  have h4 : ∀ x, T (r + r + r + x) = -T x := fun x => by
    rw [add_assoc, h3, hTshift]
  simp only [hTshift, h3, h4, Finset.sum_neg_distrib]
  ring

end QuantumInvariant

open scoped Manifold ContDiff

namespace WRT

namespace Lie

open QuantumGroup QuantumInvariant QuantumInvariant.IsLinkValue IsStrongKirbyLevel IsValue
  CartanDatum

section General

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {ζ : ℂ} {N : ℕ}
  {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {col : Fin N → I → ℤ} {w₀ : List I}

/-- The powers of the variable, as units of the field of rational functions. -/
theorem val_ratParam_zpow (n : ℤ) :
    ((ratParam ^ n : (RatFunc ℂ)ˣ) : RatFunc ℂ) = RatFunc.X ^ n := by
  rw [Units.val_zpow_eq_zpow_val]
  rfl

/-- **The unknots with framing `±1` coloured by the Kirby colour.**  In a colour module the
invariant of the closure of the word `σ₀` (for `b` true) or `σ₀⁻¹` (for `b` false) on two
strands, coloured by `Ω(ζ)`, is the evaluation at `ζ` of the sum over the weights `μ` of the box
of `dim_q (V_μ) ^ 2 * v ^ (±(μ, μ + 2ρ))`: a Gauss sum weighted by quantum dimensions.  The box
is given as a finite set `T` of weights. -/
theorem kirbyValue_kink (h : IsColourModule C ζ ρ col w₀) (b : Bool) (T : Finset (I → ℤ))
    (hT : ∀ μ, μ ∈ T ↔ μ ∈ box C ζ) :
    kirbyValue C ζ ρ col (braiding C ratParam ρ ρ w₀) ([(0, b)] : List (Fin (2 - 1) × Bool)) =
      RatFunc.eval (RingHom.id ℂ) ζ
        (∑ μ ∈ T, quantumDim C ratParam ρ col μ ^ 2 *
          RatFunc.X ^ ((if b then 1 else -1) * IsKnotValue.scaledCasimir C μ)) := by
  classical
  have hq : ∀ n : ℕ, n ≠ 0 → (ratParam ^ C.index) ^ n ≠ 1 :=
    pow_index_pow_ne_one C ratParam h.2.1.isFiniteType not_isOfFinOrder_ratFuncX
  unfold kirbyValue IsStrongKirbyColor.value
  rw [braidValue_kink_eq_sum_sq C ratParam ρ hq h.1 h.2.1 b T (kirbyColor C ζ ρ col) fun μ => by
    rw [kirbyColor]
    exact if_congr (hT μ).symm rfl rfl]
  congr 1
  exact Finset.sum_congr rfl fun μ _ => by rw [val_ratParam_zpow]; rfl

end General

section Sl2

variable {ζ : ℂ} {N : ℕ}
  {ρ : Uq (RatFunc ℂ) (ratParam ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {col : Fin N → Fin 1 → ℤ} {w₀ : List (Fin 1)}

/-- A complex number whose order is `2` modulo `4` is not zero. -/
theorem ne_zero_of_orderOf_mod_four (hord : orderOf ζ % 4 = 2) : ζ ≠ 0 := by
  rintro rfl
  have h0 : orderOf (0 : ℂ) = 0 := orderOf_eq_zero (by
    rw [isOfFinOrder_iff_pow_eq_one]
    rintro ⟨n, hn, h⟩
    rw [zero_pow hn.ne'] at h
    exact zero_ne_one h)
  omega

/-- For `sl₂` the invariants of the unknots with framing `±1` coloured by the Kirby colour
vanish at the roots of unity `ζ` whose order is `2` modulo `4` and not `2`, in every colour
module: there the non-degeneracy condition fails. -/
theorem kirbyValue_kink_typeA_one_eq_zero (h : IsColourModule (typeA 1) ζ ρ col w₀)
    (hord : orderOf ζ % 4 = 2) (h2 : orderOf ζ ≠ 2) (b : Bool) :
    kirbyValue (typeA 1) ζ ρ col (braiding (typeA 1) ratParam ρ ρ w₀)
        ([(0, b)] : List (Fin (2 - 1) × Bool)) = 0 := by
  rw [kirbyValue_kink_typeA_one (ne_zero_of_orderOf_mod_four hord) h]
  exact sum_zpow_mul_sq_eq_zero hord h2 _ (by cases b <;> simp)

/-- A root of unity whose order is `2` modulo `4` and not `2` is not a strong Kirby level of
`sl₂`: the invariant of the unknot with framing `1` coloured by `Ω(ζ)` vanishes. -/
theorem not_isStrongKirbyLevel_typeA_one_of_orderOf (hord : orderOf ζ % 4 = 2)
    (h2 : orderOf ζ ≠ 2) : ¬ IsStrongKirbyLevel (typeA 1) ζ := fun hl => by
  obtain ⟨N, ρ, col, hρ⟩ := exists_isColourModule_typeA_one ζ
  exact ((isStrongKirbyLevel_iff.1 hl).2.2.2 N ρ col [0] hρ).1 (kirbyValue_kink_typeA_one_eq_zero hρ hord h2 true)

/-- For `sl₂` at `ζ = -1`, where `v = 1` and the box is `0 ≤ k < 4`: the unknots with framing
`1` and `-1` coloured by the Kirby colour have the invariant `1 - 4 + 9 - 16 = -10`. -/
theorem kirbyValue_kink_typeA_one_neg_one (h : IsColourModule (typeA 1) (-1) ρ col w₀)
    (b : Bool) :
    kirbyValue (typeA 1) (-1) ρ col (braiding (typeA 1) ratParam ρ ρ w₀)
        ([(0, b)] : List (Fin (2 - 1) × Bool)) = -10 := by
  have ho : orderOf ((-1 : ℂ) ^ 4) = 1 := by norm_num
  have hz : ∀ n : ℤ, (-1 : ℂ) ^ n = if n % 2 = 0 then 1 else -1 := fun n => by
    split_ifs with h
    · exact Even.neg_one_zpow (Int.even_iff.2 h)
    · exact Odd.neg_one_zpow (Int.not_even_iff_odd.1 fun h' => h (Int.even_iff.1 h'))
  rw [kirbyValue_kink_typeA_one (by norm_num) h, ho]
  cases b
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, hz]
    norm_num
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, hz]
    norm_num

/-- **The invariant of `sl₂` on surgery along an unknot.**  At a strong Kirby level `ζ` of
`sl₂`, a manifold obtained from the 3-sphere by surgery along the unknot with the integer
framing `f` has the invariant `G f / (G 1 ^ σ₊ * G (-1) ^ σ₋)`, where
`G f = ∑ k < 4 r, ζ ^ (f k (k + 2)) [k + 1] ^ 2` is the invariant of the unknot with the framing
`f` coloured by `Ω(ζ)`, and `σ₊ = 1` if `f > 0`, `σ₋ = 1` if `f < 0`, and they are `0`
otherwise. -/
theorem IsStrongKirbyLevel.isValue_typeA_one_of_isSurgery_unknot
    (h : IsStrongKirbyLevel (typeA 1) ζ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (f : ℤ)
    (hM : Kirby.IsSurgery
      (⟨Knot.unknot.toSphere, fun _ => f⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) M o) :
    IsValue (typeA 1) ζ M o
      ((∑ k ∈ Finset.range (4 * orderOf (ζ ^ 4)),
        ζ ^ (f * ((k : ℤ) * (k + 2))) *
          (∑ j ∈ Finset.range (k + 1), ζ ^ (2 * (2 * (j : ℤ) - k))) ^ 2) /
      ((∑ k ∈ Finset.range (4 * orderOf (ζ ^ 4)),
          ζ ^ ((k : ℤ) * (k + 2)) *
            (∑ j ∈ Finset.range (k + 1), ζ ^ (2 * (2 * (j : ℤ) - k))) ^ 2) ^
            (if 0 < f then 1 else 0) *
        (∑ k ∈ Finset.range (4 * orderOf (ζ ^ 4)),
          ζ ^ (-((k : ℤ) * (k + 2))) *
            (∑ j ∈ Finset.range (k + 1), ζ ^ (2 * (2 * (j : ℤ) - k))) ^ 2) ^
            (if f < 0 then 1 else 0))) := by
  obtain ⟨N, ρ, col, w₀, hρ⟩ := (isStrongKirbyLevel_iff.1 h).2.2.1
  obtain ⟨n, w, e, hw⟩ := Knot.IntFramedLink.exists_isFramedClosure
    (⟨Knot.unknot.toSphere, fun _ => f⟩ :
      Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
  have hζ : ζ ≠ 0 := by
    rintro rfl
    obtain ⟨k, hk, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 (isStrongKirbyLevel_iff.1 h).2.1
    rw [zero_pow hk.ne'] at h1
    exact zero_ne_one h1
  exact ⟨h, N, ρ, col, w₀, n, w, hρ, ⟨1, _, e, hw, hM⟩,
    (surgeryValue_unknot_typeA_one hζ hρ hw).symm⟩

end Sl2

end Lie

end WRT
