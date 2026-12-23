import Mathlib.FieldTheory.PerfectClosure
import Mathlib.RingTheory.Valuation.ValuativeRel.Basic
import Mathlib.RingTheory.Perfectoid.Untilt

namespace Canon.Models.TiltPerf

section Extend

variable {K : Type*} [CommRing K] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- A valuative relation is unchanged by raising both sides to a nonzero power. -/
theorem vle_pow_iff (x : ValuativeRel K) {a b : K} {n : ℕ} (hn : n ≠ 0) :
    x.vle (a ^ n) (b ^ n) ↔ x.vle a b := by
  let := x
  refine ⟨fun h => ?_, fun h => ValuativeRel.pow_vle_pow h n⟩
  by_contra h'
  exact ValuativeRel.pow_vlt_pow (a := b) (b := a) h' hn h

/-- Every element of `K^{perf}` has all large enough `p`-power powers in the image of `K`. -/
theorem exists_level (a : PerfectClosure K p) :
    ∃ n, ∀ m, n ≤ m → ∃ a', a ^ p ^ m = PerfectClosure.of K p a' := by
  induction a using PerfectClosure.induction_on with
  | h a =>
    refine ⟨a.1, fun m hm => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    refine ⟨a.2 ^ p ^ k, ?_⟩
    have h := PerfectClosure.iterate_frobenius_mk K p a.1 a.2
    rw [iterate_frobenius] at h
    rw [pow_add, pow_mul, h, map_pow]

/-- Two elements of `K^{perf}` have a common level at which both lie in the image of `K`. -/
theorem exists_level₂ (a b : PerfectClosure K p) :
    ∃ n a' b', a ^ p ^ n = PerfectClosure.of K p a' ∧ b ^ p ^ n = PerfectClosure.of K p b' := by
  obtain ⟨n, hn⟩ := exists_level p a
  obtain ⟨m, hm⟩ := exists_level p b
  obtain ⟨a', ha⟩ := hn (n + m) (Nat.le_add_right _ _)
  obtain ⟨b', hb⟩ := hm (n + m) (Nat.le_add_left _ _)
  exact ⟨n + m, a', b', ha, hb⟩

/-- Three elements of `K^{perf}` have a common level at which all lie in the image of `K`. -/
theorem exists_level₃ (a b c : PerfectClosure K p) :
    ∃ n a' b' c', a ^ p ^ n = PerfectClosure.of K p a' ∧ b ^ p ^ n = PerfectClosure.of K p b' ∧
      c ^ p ^ n = PerfectClosure.of K p c' := by
  obtain ⟨n, hn⟩ := exists_level p a
  obtain ⟨m, hm⟩ := exists_level p b
  obtain ⟨l, hl⟩ := exists_level p c
  obtain ⟨a', ha⟩ := hn (n + m + l) (by omega)
  obtain ⟨b', hb⟩ := hm (n + m + l) (by omega)
  obtain ⟨c', hc⟩ := hl (n + m + l) (by omega)
  exact ⟨n + m + l, a', b', c', ha, hb, hc⟩

variable [IsReduced K]

/-- The map `K → K^{perf}` is injective for `K` reduced. -/
theorem of_injective : Function.Injective (PerfectClosure.of K p) := by
  intro a b h
  rw [PerfectClosure.of_apply, PerfectClosure.of_apply, PerfectClosure.eq_iff] at h
  simpa using h

/-- Representatives at two levels agree after raising to the other level's power. -/
theorem level_compat {a : PerfectClosure K p} {n m : ℕ} {a₁ a₂ : K}
    (h₁ : a ^ p ^ n = PerfectClosure.of K p a₁) (h₂ : a ^ p ^ m = PerfectClosure.of K p a₂) :
    a₁ ^ p ^ m = a₂ ^ p ^ n := by
  apply of_injective p
  rw [map_pow, map_pow, ← h₁, ← h₂, ← pow_mul, ← pow_mul, mul_comm]

/-- The comparison at a level does not depend on the level. -/
theorem vle_level_iff (x : ValuativeRel K) {a b : PerfectClosure K p} {n m : ℕ} {a₁ b₁ a₂ b₂ : K}
    (ha₁ : a ^ p ^ n = PerfectClosure.of K p a₁) (hb₁ : b ^ p ^ n = PerfectClosure.of K p b₁)
    (ha₂ : a ^ p ^ m = PerfectClosure.of K p a₂) (hb₂ : b ^ p ^ m = PerfectClosure.of K p b₂) :
    x.vle a₁ b₁ ↔ x.vle a₂ b₂ := by
  have hp : ∀ k, p ^ k ≠ 0 := fun k => pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  rw [← vle_pow_iff x (hp m), level_compat p ha₁ ha₂, level_compat p hb₁ hb₂,
    vle_pow_iff x (hp n)]

/-- The extension of a valuative relation `x` on `K` to `K^{perf}`: `|a| ≤ |b|` iff
`|a^{p^n}| ≤ |b^{p^n}|` in `K` at some (equivalently every) level `n`. -/
@[instance_reducible]
def extend (x : ValuativeRel K) : ValuativeRel (PerfectClosure K p) where
  vle a b := ∃ n a' b', a ^ p ^ n = PerfectClosure.of K p a' ∧
    b ^ p ^ n = PerfectClosure.of K p b' ∧ x.vle a' b'
  vle_total a b := by
    obtain ⟨n, a', b', ha, hb⟩ := exists_level₂ p a b
    rcases x.vle_total a' b' with h | h
    · exact Or.inl ⟨n, a', b', ha, hb, h⟩
    · exact Or.inr ⟨n, b', a', hb, ha, h⟩
  vle_trans {c b a} hab hbc := by
    obtain ⟨n₁, a₁, b₁, ha₁, hb₁, h₁⟩ := hab
    obtain ⟨n₂, b₂, c₂, hb₂, hc₂, h₂⟩ := hbc
    obtain ⟨n, a', b', c', ha, hb, hc⟩ := exists_level₃ p a b c
    refine ⟨n, a', c', ha, hc, x.vle_trans ((vle_level_iff p x ha₁ hb₁ ha hb).1 h₁)
      ((vle_level_iff p x hb₂ hc₂ hb hc).1 h₂)⟩
  vle_add {a b c} hac hbc := by
    obtain ⟨n₁, a₁, c₁, ha₁, hc₁, h₁⟩ := hac
    obtain ⟨n₂, b₂, c₂, hb₂, hc₂, h₂⟩ := hbc
    obtain ⟨n, a', b', c', ha, hb, hc⟩ := exists_level₃ p a b c
    refine ⟨n, a' + b', c', ?_, hc, x.vle_add ((vle_level_iff p x ha₁ hc₁ ha hc).1 h₁)
      ((vle_level_iff p x hb₂ hc₂ hb hc).1 h₂)⟩
    rw [add_pow_char_pow, ha, hb, map_add]
  mul_vle_mul_left {a b} hab c := by
    obtain ⟨n₁, a₁, b₁, ha₁, hb₁, h₁⟩ := hab
    obtain ⟨n, a', b', c', ha, hb, hc⟩ := exists_level₃ p a b c
    refine ⟨n, a' * c', b' * c', ?_, ?_,
      x.mul_vle_mul_left ((vle_level_iff p x ha₁ hb₁ ha hb).1 h₁) c'⟩
    · rw [mul_pow, ha, hc, map_mul]
    · rw [mul_pow, hb, hc, map_mul]
  vle_mul_cancel {a b c} hc0 h := by
    obtain ⟨n, a', b', c', ha, hb, hc⟩ := exists_level₃ p a b c
    have hac : (a * c) ^ p ^ n = PerfectClosure.of K p (a' * c') := by
      rw [mul_pow, ha, hc, map_mul]
    have hbc : (b * c) ^ p ^ n = PerfectClosure.of K p (b' * c') := by
      rw [mul_pow, hb, hc, map_mul]
    have h0 : (0 : PerfectClosure K p) ^ p ^ n = PerfectClosure.of K p 0 := by
      rw [map_zero, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
    refine ⟨n, a', b', ha, hb, x.vle_mul_cancel (fun h' => hc0 ⟨n, c', 0, hc, h0, h'⟩) ?_⟩
    obtain ⟨m, a₂, b₂, ha₂, hb₂, h₂⟩ := h
    exact (vle_level_iff p x ha₂ hb₂ hac hbc).1 h₂
  not_vle_one_zero := by
    rintro ⟨n, a', b', ha, hb, h⟩
    rw [one_pow, ← map_one (PerfectClosure.of K p)] at ha
    rw [zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), ← map_zero (PerfectClosure.of K p)]
      at hb
    rw [← of_injective p ha, ← of_injective p hb] at h
    exact x.not_vle_one_zero h
  vle_mul_comm {a b} := by
    obtain ⟨n, a', b', ha, hb⟩ := exists_level₂ p a b
    refine ⟨n, a' * b', b' * a', ?_, ?_, x.vle_mul_comm⟩
    · rw [mul_pow, ha, hb, map_mul]
    · rw [mul_pow, ha, hb, map_mul]

/-- On the image of `K` the extension is `x`. -/
theorem extend_vle_of (x : ValuativeRel K) (a b : K) :
    (extend p x).vle (PerfectClosure.of K p a) (PerfectClosure.of K p b) ↔ x.vle a b := by
  constructor
  · rintro ⟨n, a', b', ha, hb, h⟩
    exact (vle_level_iff p x ha hb (by rw [pow_zero, pow_one]) (by rw [pow_zero, pow_one])).1 h
  · intro h
    exact ⟨0, a, b, by rw [pow_zero, pow_one], by rw [pow_zero, pow_one], h⟩

/-- The extension of a relation bounded by `1` is bounded by `1`. -/
theorem extend_vle_one (x : ValuativeRel K) (hx : ∀ a, x.vle a 1) (a : PerfectClosure K p) :
    (extend p x).vle a 1 := by
  obtain ⟨n, a', b', ha, hb⟩ := exists_level₂ p a 1
  refine ⟨n, a', b', ha, hb, ?_⟩
  rw [one_pow, ← map_one (PerfectClosure.of K p)] at hb
  rw [← of_injective p hb]
  exact hx a'

end Extend

section Tilt

variable (K : Type*) [CommRing K] [IsReduced K] [Nontrivial K] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- `p = 0` is not a unit of `K^{perf}`. -/
theorem not_isUnit_natCast : ¬ IsUnit (p : PerfectClosure K p) := by
  rw [CharP.cast_eq_zero]
  exact not_isUnit_zero

omit [IsReduced K] [Nontrivial K] in
/-- `K^{perf}` is `p`-adically complete: its ideal `(p) = 0`. -/
theorem isAdicComplete_natCast :
    IsAdicComplete (Ideal.span {(p : PerfectClosure K p)}) (PerfectClosure K p) := by
  rw [CharP.cast_eq_zero, Ideal.span_singleton_eq_bot.2 rfl]
  infer_instance

variable [Fact ¬ IsUnit (p : PerfectClosure K p)]

/-- The ring map `K → (K^{perf})♭`: `a` goes to the compatible system of `p`-power roots of `a`
in `K^{perf} = K^{perf}/p`. -/
noncomputable def toTilt : K →+* PreTilt (PerfectClosure K p) p :=
  (Perfection.lift p (PerfectClosure K p) (ModP (PerfectClosure K p) p)
    (Ideal.Quotient.mk _)).comp (PerfectClosure.of K p)

omit [IsReduced K] [Nontrivial K] in
/-- The untilt of `toTilt a` is `a` itself in `K^{perf}`. -/
theorem untilt_toTilt [IsAdicComplete (Ideal.span {(p : PerfectClosure K p)}) (PerfectClosure K p)]
    (a : K) : PreTilt.untilt (toTilt K p a) = PerfectClosure.of K p a := by
  have h := PreTilt.mk_untilt_eq_coeff_zero (toTilt K p a)
  rw [show PreTilt.coeff 0 (toTilt K p a) =
    Ideal.Quotient.mk _ (PerfectClosure.of K p a) from rfl,
    Ideal.Quotient.mk_eq_mk_iff_sub_mem, CharP.cast_eq_zero,
    Ideal.mem_span_singleton, zero_dvd_iff, sub_eq_zero] at h
  exact h

end Tilt

end Canon.Models.TiltPerf
