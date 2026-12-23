import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.NormNum.Prime
import Canon.NumberTheory.LegendreSymbol.Elementary.Sanity

open Polynomial
namespace LegendreSymbolElementarySanity

/-- Auxiliary lemma for `nt-con-cipolla-s-algorithm`: where `b ^ 2 = a`, the coordinates `u, v`
of `(1 + zα)^n = u + vα` satisfy `u + vb = (1 + zb)^n` (the source's homomorphism `f`).
See more: Stein, *Elementary Number Theory*, §4.5, unnumbered (prose).
Catalogue: nt-con-cipolla-s-algorithm. -/
theorem cipollaTrial_coord_eval (p : ℕ) [Fact p.Prime] (a b z : ZMod p) (hb : b ^ 2 = a)
    (n : ℕ) :
    (AdjoinRoot.modByMonicHom (monic_X_pow_sub_C a two_ne_zero)
        ((1 + AdjoinRoot.of (X ^ 2 - C a) z * AdjoinRoot.root (X ^ 2 - C a)) ^ n)).coeff 0 +
      (AdjoinRoot.modByMonicHom (monic_X_pow_sub_C a two_ne_zero)
        ((1 + AdjoinRoot.of (X ^ 2 - C a) z * AdjoinRoot.root (X ^ 2 - C a)) ^ n)).coeff 1 * b =
      (1 + z * b) ^ n := by
  have hmon := monic_X_pow_sub_C a two_ne_zero
  have hroot : (X ^ 2 - C a).eval₂ (RingHom.id (ZMod p)) b = 0 := by simp [hb]
  set x : ZMod.AdjoinSqrt p a :=
    (1 + AdjoinRoot.of (X ^ 2 - C a) z * AdjoinRoot.root (X ^ 2 - C a)) ^ n
  set w := AdjoinRoot.modByMonicHom hmon x
  have hdeg : w.degree ≤ 1 := by
    obtain ⟨g, hg⟩ := AdjoinRoot.mk_surjective x
    have hlt : w.degree < 2 := by
      simp only [w, ← hg, AdjoinRoot.modByMonicHom_mk]
      have := degree_modByMonic_lt g hmon
      rwa [degree_X_pow_sub_C two_pos] at this
    exact Order.le_of_lt_succ hlt
  have hx : AdjoinRoot.mk _ w = x := AdjoinRoot.mk_leftInverse hmon x
  have h := congrArg (AdjoinRoot.lift (RingHom.id (ZMod p)) b hroot) hx
  rw [AdjoinRoot.lift_mk, eq_X_add_C_of_degree_le_one hdeg] at h
  simp only [x, map_pow, map_add, map_mul, map_one, AdjoinRoot.lift_of, AdjoinRoot.lift_root,
    eval₂_add, eval₂_mul, eval₂_C, eval₂_X, RingHom.id_apply] at h
  rw [← h]
  ring

/-- In the source's setting the fallback of `nt-con-cipolla-s-algorithm` is never met: for an odd
prime `p` and a square `a`, a trial returns `none` exactly when `v = 0` in
`(1 + zα)^((p − 1)/2) = u + vα`, the case in which the source retries with another `z`. Agrees with
the source where `p` is odd and `a` is a square;
the source also asks `a ≠ 0` and `z` a unit, which are not
needed here (`z = 0` gives `v = 0`). Outside this setting (not proved here):
for `p = 2` the equivalence holds but is idle (`v = 0` always, every trial returns `none`); for
a nonresidue it fails when `v ≠ 0`, since every trial returns `none`; the source runs no trial
there.
See more: Stein, *Elementary Number Theory*, §4.5, unnumbered (prose).
Catalogue: nt-con-cipolla-s-algorithm. -/
theorem cipollaTrial_eq_none_iff (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (a z : ZMod p)
    (ha : IsSquare a) :
    ZMod.cipollaTrial p a z = none ↔
      (AdjoinRoot.modByMonicHom (monic_X_pow_sub_C a two_ne_zero)
        ((1 + AdjoinRoot.of (X ^ 2 - C a) z * AdjoinRoot.root (X ^ 2 - C a)) ^
          ((p - 1) / 2))).coeff 1 = 0 := by
  obtain ⟨b, hab⟩ := ha
  have hb : b ^ 2 = a := by rw [hab, sq]
  have key := cipollaTrial_coord_eval p a b z hb ((p - 1) / 2)
  have hodd : p % 2 = 1 := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two hp)
  have h2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hk : (p - 1) / 2 = p / 2 := by omega
  have hk1 : (p - 1) / 2 ≠ 0 := by omega
  have he : (1 + z * b) ^ ((p - 1) / 2) = 0 ∨ (1 + z * b) ^ ((p - 1) / 2) = 1 ∨
      (1 + z * b) ^ ((p - 1) / 2) = -1 := by
    by_cases h0 : 1 + z * b = 0
    · left
      rw [h0, zero_pow hk1]
    · right
      rw [hk]
      exact ZMod.pow_div_two_eq_neg_one_or_one p h0
  simp only [ZMod.cipollaTrial]
  generalize AdjoinRoot.modByMonicHom (monic_X_pow_sub_C a two_ne_zero)
    ((1 + AdjoinRoot.of (X ^ 2 - C a) z * AdjoinRoot.root (X ^ 2 - C a)) ^ ((p - 1) / 2)) = w
    at key ⊢
  generalize (1 + z * b) ^ ((p - 1) / 2) = e at key he
  split_ifs with hv
  · simp [hv]
  · simp only [hv, iff_false]
    rw [List.find?_eq_none]
    intro h
    have hbv : b = (e - w.coeff 0) / w.coeff 1 := by
      rw [eq_div_iff hv, ← key]
      ring
    apply h b
    · rcases he with rfl | rfl | rfl
      · simp [hbv, neg_div]
      · simp [hbv]
      · simp [hbv, sub_eq_add_neg]
    · simpa using hb

/-- In the source's setting `nt-con-cipolla-s-algorithm` gives a square root back: for an odd
prime `p`, a square `a` and `v ≠ 0` in `(1 + zα)^((p − 1)/2) = u + vα`, the trial returns a
square root of `a`. Agrees with the source where `p` is odd and `a` is a square (the source also
asks `a ≠ 0` and `z` a unit, not needed here); not proved here: where `a` is a nonresidue the trial returns `none`, and the source runs no trial.
See more: Stein, *Elementary Number Theory*, §4.5, unnumbered (prose).
Catalogue: nt-con-cipolla-s-algorithm. -/
theorem cipollaTrial_some_of_regime (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (a z : ZMod p)
    (ha : IsSquare a)
    (hv : (AdjoinRoot.modByMonicHom (monic_X_pow_sub_C a two_ne_zero)
        ((1 + AdjoinRoot.of (X ^ 2 - C a) z * AdjoinRoot.root (X ^ 2 - C a)) ^
          ((p - 1) / 2))).coeff 1 ≠ 0) :
    ∃ b, ZMod.cipollaTrial p a z = some b ∧ b ^ 2 = a := by
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp
    (fun h => hv ((cipollaTrial_eq_none_iff p hp a z ha).mp h))
  exact ⟨b, hb, cipollaTrial_sq p a z b hb⟩

/-- The retry of `nt-con-cipolla-s-algorithm` can end: for an odd prime `p` and a nonzero square
`a` (the source's setting) some unit `z` gives a trial that
returns a square root of `a` (in the proof, `z = −1/b` for a square root `b`; not stated here).
See more: Stein, *Elementary Number Theory*, §4.5, unnumbered (prose).
Catalogue: nt-con-cipolla-s-algorithm. -/
theorem cipollaTrial_exists_unit (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (a : ZMod p) (ha0 : a ≠ 0)
    (ha : IsSquare a) :
    ∃ z : ZMod p, z ≠ 0 ∧ ∃ b, ZMod.cipollaTrial p a z = some b ∧ b ^ 2 = a := by
  obtain ⟨b, hab⟩ := ha
  have hb : b ^ 2 = a := by rw [hab, sq]
  have hb' : (-b) ^ 2 = a := by rw [neg_sq, hb]
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact ha0 (by rw [hab, mul_zero])
  have htwo : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; exact hp)
  have hodd : p % 2 = 1 := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two hp)
  have h2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hk1 : (p - 1) / 2 ≠ 0 := by omega
  refine ⟨-b⁻¹, neg_ne_zero.mpr (inv_ne_zero hb0),
    cipollaTrial_some_of_regime p hp a _ ⟨b, hab⟩ fun hv => ?_⟩
  have k1 := cipollaTrial_coord_eval p a b (-b⁻¹) hb ((p - 1) / 2)
  have k2 := cipollaTrial_coord_eval p a (-b) (-b⁻¹) hb' ((p - 1) / 2)
  have e1 : 1 + -b⁻¹ * b = 0 := by rw [neg_mul, inv_mul_cancel₀ hb0, add_neg_cancel]
  have e2 : 1 + -b⁻¹ * -b = 2 := by rw [neg_mul_neg, inv_mul_cancel₀ hb0, one_add_one_eq_two]
  rw [e1, zero_pow hk1, hv, zero_mul, add_zero] at k1
  rw [e2, hv, zero_mul, add_zero, k1] at k2
  exact pow_ne_zero _ htwo k2.symm

/-- The fallback of `nt-con-cipolla-s-algorithm` is met outside the source's setting: for `p = 5`
and `a = 2` (a nonresidue: the squares modulo `5` are `0, 1, 4`), with `z = 1`,
`(1 + α)² = 3 + 2α` (`u = 3`) has `v = 2 ≠ 0`, yet no candidate squares to `2`
and the trial returns `none`; the source runs no trial for a nonresidue.
See more: Stein, *Elementary Number Theory*, §4.5, unnumbered (prose).
Catalogue: nt-con-cipolla-s-algorithm. -/
theorem cipollaTrial_five_two_one_fallback :
    (AdjoinRoot.modByMonicHom (monic_X_pow_sub_C (2 : ZMod 5) two_ne_zero)
        ((1 + AdjoinRoot.of (X ^ 2 - C (2 : ZMod 5)) 1 *
          AdjoinRoot.root (X ^ 2 - C (2 : ZMod 5))) ^ ((5 - 1) / 2))).coeff 1 = 2 ∧
      ZMod.cipollaTrial 5 2 1 = none := by
  have h5 : (5 : ZMod.AdjoinSqrt 5 2) = 0 := by
    rw [← map_ofNat (AdjoinRoot.of (X ^ 2 - C (2 : ZMod 5))) 5,
      show (5 : ZMod 5) = 0 by decide, map_zero]
  have hα : (AdjoinRoot.root (X ^ 2 - C 2) : ZMod.AdjoinSqrt 5 2) ^ 2 = 2 := by
    rw [adjoinSqrt_root_sq, map_ofNat (AdjoinRoot.of (X ^ 2 - C (2 : ZMod 5))) 2]
  have hpow : (1 + AdjoinRoot.of (X ^ 2 - C (2 : ZMod 5)) 1 * AdjoinRoot.root _ :
      ZMod.AdjoinSqrt 5 2) ^ ((5 - 1) / 2) =
      AdjoinRoot.of _ 2 * AdjoinRoot.root _ + AdjoinRoot.of _ 3 := by
    rw [show (5 - 1) / 2 = 2 from rfl, map_one,
      map_ofNat (AdjoinRoot.of (X ^ 2 - C (2 : ZMod 5))) 2,
      map_ofNat (AdjoinRoot.of (X ^ 2 - C (2 : ZMod 5))) 3]
    linear_combination hα
  refine ⟨?_, ?_⟩
  · rw [hpow, modByMonicHom_linear]
    simp [coeff_add, coeff_C]
  · rw [Option.eq_none_iff_forall_ne_some]
    intro b hb
    have hsq := cipollaTrial_sq 5 2 1 b hb
    clear hb
    revert b
    decide

/-- Auxiliary instance: `389` is prime, so that `ZMod 389` is a field.
See more: Stein, *Elementary Number Theory*, Example 4.5.4.
Catalogue: nt-con-cipolla-s-algorithm. -/
instance factPrime389 : Fact (Nat.Prime 389) := ⟨by norm_num⟩

/-- The source's worked example of `nt-con-cipolla-s-algorithm`, with `p = 389 ≡ 1 (mod 4)` and `a
= 69`: the trial for `z = 24` says retry (`none`)
and the trial for `z = 51` returns the square root `153`. Not stated here: `(1 + 24α)^194 = −1` and `(1 + 51α)^194 = 239α`.
See more: Stein, *Elementary Number Theory*, Example 4.5.4.
Catalogue: nt-con-cipolla-s-algorithm. -/
theorem cipollaTrial_example_389 :
    ZMod.cipollaTrial 389 69 24 = none ∧ ZMod.cipollaTrial 389 69 51 = some 153 := by
  have h389 : (389 : ZMod 389) = 0 := by decide
  have hsq : (153 : ZMod 389) ^ 2 = 69 := by decide
  have hsq' : (-153 : ZMod 389) ^ 2 = 69 := by rw [neg_sq, hsq]
  have e1 : (1 + 24 * 153 : ZMod 389) ^ ((389 - 1) / 2) = -1 := by
    reduce_mod_char
  have e2 : (1 + 24 * -153 : ZMod 389) ^ ((389 - 1) / 2) = -1 := by
    reduce_mod_char
  have e3 : (1 + 51 * 153 : ZMod 389) ^ ((389 - 1) / 2) = 1 := by
    reduce_mod_char
  have e4 : (1 + 51 * -153 : ZMod 389) ^ ((389 - 1) / 2) = -1 := by
    reduce_mod_char
  have k1 := cipollaTrial_coord_eval 389 69 153 24 hsq ((389 - 1) / 2)
  have k2 := cipollaTrial_coord_eval 389 69 (-153) 24 hsq' ((389 - 1) / 2)
  have k3 := cipollaTrial_coord_eval 389 69 153 51 hsq ((389 - 1) / 2)
  have k4 := cipollaTrial_coord_eval 389 69 (-153) 51 hsq' ((389 - 1) / 2)
  rw [e1] at k1
  rw [e2] at k2
  rw [e3] at k3
  rw [e4] at k4
  constructor
  · apply (cipollaTrial_eq_none_iff 389 (by decide) 69 24 ⟨153, by rw [← sq, hsq]⟩).mpr
    generalize AdjoinRoot.modByMonicHom (monic_X_pow_sub_C (69 : ZMod 389) two_ne_zero)
      ((1 + AdjoinRoot.of (X ^ 2 - C (69 : ZMod 389)) 24 *
        AdjoinRoot.root (X ^ 2 - C (69 : ZMod 389))) ^ ((389 - 1) / 2)) = w at k1 k2 ⊢
    linear_combination 314 * (k1 - k2) - 247 * w.coeff 1 * h389
  · simp only [ZMod.cipollaTrial]
    generalize AdjoinRoot.modByMonicHom (monic_X_pow_sub_C (69 : ZMod 389) two_ne_zero)
      ((1 + AdjoinRoot.of (X ^ 2 - C (69 : ZMod 389)) 51 *
        AdjoinRoot.root (X ^ 2 - C (69 : ZMod 389))) ^ ((389 - 1) / 2)) = w at k3 k4 ⊢
    have hw1 : w.coeff 1 = 239 := by
      linear_combination 314 * (k3 - k4) + (1 - 247 * w.coeff 1) * h389
    have hw0 : w.coeff 0 = 0 := by
      linear_combination 195 * (k3 + k4) - w.coeff 0 * h389
    have hinv : (239 : ZMod 389)⁻¹ = 153 := inv_eq_of_mul_eq_one_right (by decide)
    rw [hw0, hw1, if_neg (by decide)]
    simp only [div_eq_mul_inv, hinv]
    decide

end LegendreSymbolElementarySanity
