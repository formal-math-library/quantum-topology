import Canon.Lemmas.Subfactor.TowerExpectation
import Canon.Lemmas.Subfactor.JonesTowerRestart

/-!
# The vertical conditional expectations of a Jones tower

In a Jones tower `T 0 ⊆ T 1 ⊆ ⋯` with Jones projections `e` and trace `tr`, the relative
commutants `(T i)' ∩ T j` form a lattice. The trace-preserving expectation of `T (j + 1)` onto
`T j` (`Subfactor.Tower.cexp`) restricts to the horizontal maps
`(T i)' ∩ T (j + 1) → (T i)' ∩ T j`. This file studies the vertical maps
`(T i)' ∩ T j → (T (i + 1))' ∩ T j`: for dual bases `a`, `b` of `T (i + 1)` over `T i`, that is
`∑ k, a k * e (i + 1) * b k = 1`, the map is `x ↦ τ • ∑ k, a k * x * b k` with `τ = tr (e 1)`.
It does not depend on the dual bases, and it is the conditional expectation onto the commutant
of `T (i + 1)` that is implemented by the Jones projection `e i`. It preserves the trace only
when the inclusion is extremal, so the statements here do not mention the trace of its values.

## Main definitions

* `Subfactor.Tower.IsBasisPairAt T e i a b`: `a`, `b` are dual bases of `T (i + 1)` over `T i`.
* `Subfactor.Tower.lexp T e tr i`: the vertical expectation `x ↦ τ • ∑ k, a k * x * b k`, for
  chosen dual bases of `T (i + 1)` over `T i`.

## Main results

* `Subfactor.Tower.lexp_apply`: the value of `lexp` on elements commuting with `T i`, for any
  dual bases.
* `Subfactor.Tower.lexp_mem_relativeCommutant`, `lexp_of_comm`, `lexp_mul_left`,
  `lexp_mul_right`, `lexp_star`: it is a star-preserving projection onto the commutant of
  `T (i + 1)` and a map of bimodules over it.
* `Subfactor.Tower.e_mul_mul_e_eq_lexp`: `e (i + 1) * x * e (i + 1) = lexp (i + 1) x * e (i + 1)`.
* `Subfactor.Tower.cexp_lexp`: the horizontal and the vertical expectations commute.
* `Subfactor.Tower.lexp_e`: the vertical expectation of `e (i + 1)` is `τ`.
-/

namespace Subfactor

namespace Tower

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]

section Defs

variable (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ)

/-- The families `a`, `b` in `T (i + 1)` are dual bases of `T (i + 1)` over `T i`:
`∑ k, a k * e (i + 1) * b k = 1`. -/
def IsBasisPairAt (i : ℕ) {n : ℕ} (a b : Fin n → B) : Prop :=
  (∀ k, a k ∈ T (i + 1)) ∧ (∀ k, b k ∈ T (i + 1)) ∧ ∑ k, a k * e (i + 1) * b k = 1

open Classical in
/-- The vertical expectation of a Jones tower at the level `i`: the linear map
`x ↦ τ • ∑ k, a k * x * b k` for chosen dual bases `a`, `b` of `T (i + 1)` over `T i`, where
`τ = tr (e 1)`; it is `0` if there are no dual bases. On the elements that commute with `T i`
it does not depend on the choice (`Subfactor.Tower.lexp_apply`). -/
noncomputable def lexp (i : ℕ) : B →ₗ[ℂ] B :=
  if h : ∃ (n : ℕ) (a b : Fin n → B), IsBasisPairAt T e i a b then
    tr (e 1) • ∑ k, (LinearMap.mulLeft ℂ (h.choose_spec.choose k)).comp
      (LinearMap.mulRight ℂ (h.choose_spec.choose_spec.choose k))
  else 0

end Defs

variable {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-! ### Dual bases at the bottom of the tower -/

/-- For `z` commuting with `T 0` the element `∑ k, a k * z * b k` does not depend on the dual
bases `a`, `b` of `T 1` over `T 0`. -/
theorem IsBasisPair.sum_mul_mul_eq (h : IsAlgebraicJonesTower T e tr) {n n' : ℕ}
    {a b : Fin n → B} {a' b' : Fin n' → B} (hab : IsBasisPair T e a b)
    (hab' : IsBasisPair T e a' b') {z : B} (hz : ∀ x ∈ T 0, z * x = x * z) :
    ∑ k, a k * z * b k = ∑ l, a' l * z * b' l := by
  have h1 : ∀ k, a k = ∑ l, a' l * cexp T tr 0 (b' l * a k) := fun k =>
    (hab'.sum_mul_cexp h (hab.1 k)).symm
  have h2 : ∀ l, ∑ k, cexp T tr 0 (b' l * a k) * b k = b' l := fun l =>
    hab.sum_cexp_mul h (hab'.2.1 l)
  calc ∑ k, a k * z * b k
      = ∑ k, ∑ l, a' l * cexp T tr 0 (b' l * a k) * z * b k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        conv_lhs => rw [h1 k]
        rw [Finset.sum_mul, Finset.sum_mul]
    _ = ∑ l, ∑ k, a' l * z * (cexp T tr 0 (b' l * a k) * b k) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
        rw [mul_assoc (a' l) (cexp T tr 0 _) z, ← hz _ (cexp_mem T tr 0 _), ← mul_assoc,
          mul_assoc (a' l * z)]
    _ = ∑ l, a' l * z * b' l := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.mul_sum, h2 l]

/-- An element `z` that commutes with `T 0` and satisfies `z * e 1 = z` is recovered from
`∑ k, a k * z * b k` by multiplication with `e 1` on the right. -/
theorem IsBasisPair.sum_mul_mul_mul_e_right (h : IsAlgebraicJonesTower T e tr) {n : ℕ}
    {a b : Fin n → B} (hab : IsBasisPair T e a b) {z : B} (hz : ∀ x ∈ T 0, z * x = x * z)
    (hz2 : z * e 1 = z) : (∑ k, a k * z * b k) * e 1 = z := by
  have ha1 := hab.sum_mul_cexp h (one_mem (T 1))
  simp only [mul_one] at ha1
  have h1 : ∀ k, a k * z * b k * e 1 = a k * cexp T tr 0 (b k) * z := fun k => by
    have h2 : z * b k * e 1 = cexp T tr 0 (b k) * z := by
      calc z * b k * e 1 = z * (e 1 * b k * e 1) := by
            rw [← mul_assoc z, ← mul_assoc z, hz2]
        _ = cexp T tr 0 (b k) * (z * e 1) := by
            rw [e_mul_mul_e_eq_cexp h (hab.2.1 k), ← mul_assoc, hz _ (cexp_mem T tr 0 _),
              mul_assoc]
        _ = cexp T tr 0 (b k) * z := by rw [hz2]
    rw [mul_assoc (a k), mul_assoc (a k), h2, ← mul_assoc]
  rw [Finset.sum_mul, Finset.sum_congr rfl fun k _ => h1 k, ← Finset.sum_mul, ha1, one_mul]

/-! ### Dual bases at a higher level -/

/-- Dual bases of `T (i + 1)` over `T i` are dual bases at the bottom of the tower restarted at
the level `i`. -/
theorem isBasisPairAt_iff {i n : ℕ} {a b : Fin n → B} :
    IsBasisPairAt T e i a b ↔
      IsBasisPair (fun j => T (i + j)) (fun j => if j = 0 then 0 else e (i + j)) a b :=
  Iff.rfl

/-- Dual bases of `T (i + 1)` over `T i` exist. -/
theorem exists_isBasisPairAt (h : IsAlgebraicJonesTower T e tr) (i : ℕ) :
    ∃ (n : ℕ) (a b : Fin n → B), IsBasisPairAt T e i a b := by
  obtain ⟨n, a, b, hab⟩ := exists_isBasisPair (h.restart i)
  exact ⟨n, a, b, isBasisPairAt_iff.2 hab⟩

/-- The adjoints of dual bases, in the other order, are dual bases. -/
theorem IsBasisPairAt.swap_star (h : IsAlgebraicJonesTower T e tr) {i n : ℕ} {a b : Fin n → B}
    (hab : IsBasisPairAt T e i a b) :
    IsBasisPairAt T e i (fun k => star (b k)) fun k => star (a k) := by
  refine ⟨fun k => star_mem (hab.2.1 k), fun k => star_mem (hab.1 k), ?_⟩
  have h1 := congrArg Star.star hab.2.2
  rw [star_sum, star_one] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [star_mul, star_mul, h.star_e i, mul_assoc]

/-- For `z` commuting with `T i` the element `∑ k, a k * z * b k` does not depend on the dual
bases `a`, `b` of `T (i + 1)` over `T i`. -/
theorem IsBasisPairAt.sum_mul_mul_eq (h : IsAlgebraicJonesTower T e tr) {i n n' : ℕ}
    {a b : Fin n → B} {a' b' : Fin n' → B} (hab : IsBasisPairAt T e i a b)
    (hab' : IsBasisPairAt T e i a' b') {z : B} (hz : ∀ s ∈ T i, s * z = z * s) :
    ∑ k, a k * z * b k = ∑ l, a' l * z * b' l :=
  (isBasisPairAt_iff.1 hab).sum_mul_mul_eq (h.restart i) (isBasisPairAt_iff.1 hab')
    fun s hs => (hz s hs).symm

/-- For `z` commuting with `T i` the element `∑ k, a k * z * b k` commutes with `T (i + 1)`. -/
theorem IsBasisPairAt.sum_mul_mul_comm (h : IsAlgebraicJonesTower T e tr) {i n : ℕ}
    {a b : Fin n → B} (hab : IsBasisPairAt T e i a b) {z : B} (hz : ∀ s ∈ T i, s * z = z * s)
    {m : B} (hm : m ∈ T (i + 1)) : m * ∑ k, a k * z * b k = (∑ k, a k * z * b k) * m :=
  ((isBasisPairAt_iff.1 hab).sum_mul_mul_comm (h.restart i) (fun s hs => (hz s hs).symm)
    hm).symm

/-- `τ • ∑ k, a k * b k = 1` for dual bases of `T (i + 1)` over `T i`. -/
theorem IsBasisPairAt.smul_sum_mul (h : IsAlgebraicJonesTower T e tr) {i n : ℕ}
    {a b : Fin n → B} (hab : IsBasisPairAt T e i a b) : tr (e 1) • ∑ k, a k * b k = 1 := by
  have h1 := (isBasisPairAt_iff.1 hab).smul_sum_mul (h.restart i)
  rwa [if_neg Nat.one_ne_zero, h.tr_e i] at h1

/-- Dual bases of `T (i + 1)` over `T i` expand every element of `T (i + 1)` on the left
family. -/
theorem IsBasisPairAt.sum_mul_cexp (h : IsAlgebraicJonesTower T e tr) {i n : ℕ}
    {a b : Fin n → B} (hab : IsBasisPairAt T e i a b) {c : B} (hc : c ∈ T (i + 1)) :
    ∑ k, a k * cexp T tr i (b k * c) = c :=
  (isBasisPairAt_iff.1 hab).sum_mul_cexp (h.restart i) hc

/-- Dual bases of `T (i + 1)` over `T i` expand every element of `T (i + 1)` on the right
family. -/
theorem IsBasisPairAt.sum_cexp_mul (h : IsAlgebraicJonesTower T e tr) {i n : ℕ}
    {a b : Fin n → B} (hab : IsBasisPairAt T e i a b) {c : B} (hc : c ∈ T (i + 1)) :
    ∑ k, cexp T tr i (c * a k) * b k = c :=
  (isBasisPairAt_iff.1 hab).sum_cexp_mul (h.restart i) hc

/-- Dual bases of `T (i + 1)` over `T i` give dual bases of `T (i + 2)` over `T (i + 1)`:
the families `c • (a k * e (i + 1))` and `d • (e (i + 1) * b k)`, for scalars with
`c * d * τ = 1`. -/
theorem IsBasisPairAt.succ (h : IsAlgebraicJonesTower T e tr) {i n : ℕ} {a b : Fin n → B}
    (hab : IsBasisPairAt T e i a b) {c d : ℂ} (hcd : c * d * tr (e 1) = 1) :
    IsBasisPairAt T e (i + 1) (fun k => c • (a k * e (i + 1)))
      fun k => d • (e (i + 1) * b k) := by
  refine ⟨fun k => (T (i + 2)).smul_mem (mul_mem (h.mono (i + 1) (hab.1 k)) (h.e_mem i)) c,
    fun k => (T (i + 2)).smul_mem (mul_mem (h.e_mem i) (h.mono (i + 1) (hab.2.1 k))) d, ?_⟩
  have h1 : ∀ k, c • (a k * e (i + 1)) * e (i + 1 + 1) * d • (e (i + 1) * b k) =
      (c * d * tr (e 1)) • (a k * e (i + 1) * b k) := fun k => by
    have h2 : a k * e (i + 1) * e (i + 1 + 1) * (e (i + 1) * b k) =
        tr (e 1) • (a k * e (i + 1) * b k) := by
      calc a k * e (i + 1) * e (i + 1 + 1) * (e (i + 1) * b k)
          = a k * (e (i + 1) * e (i + 1 + 1) * e (i + 1)) * b k := by simp only [mul_assoc]
        _ = tr (e 1) • (a k * e (i + 1) * b k) := by
            rw [h.e_mul_e_succ_mul_e i, mul_smul_comm, smul_mul_assoc]
    rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, h2, smul_smul]
  rw [Finset.sum_congr rfl fun k _ => h1 k, ← Finset.smul_sum, hab.2.2, hcd, one_smul]

/-! ### The vertical expectation -/

/-- The vertical expectation on an element `x` that commutes with `T i` is
`τ • ∑ k, a k * x * b k`, for any dual bases `a`, `b` of `T (i + 1)` over `T i`. -/
theorem lexp_apply (h : IsAlgebraicJonesTower T e tr) {i n : ℕ} {a b : Fin n → B}
    (hab : IsBasisPairAt T e i a b) {x : B} (hx : ∀ s ∈ T i, s * x = x * s) :
    lexp T e tr i x = tr (e 1) • ∑ k, a k * x * b k := by
  have hex : ∃ (n : ℕ) (a b : Fin n → B), IsBasisPairAt T e i a b := ⟨n, a, b, hab⟩
  unfold lexp
  rw [dif_pos hex, ← hex.choose_spec.choose_spec.choose_spec.sum_mul_mul_eq h hab hx]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, mul_assoc]

/-- The vertical expectation of an element commuting with `T i` commutes with `T (i + 1)`. -/
theorem lexp_mul_comm (h : IsAlgebraicJonesTower T e tr) {i : ℕ} {x : B}
    (hx : ∀ s ∈ T i, s * x = x * s) {m : B} (hm : m ∈ T (i + 1)) :
    m * lexp T e tr i x = lexp T e tr i x * m := by
  obtain ⟨n, a, b, hab⟩ := exists_isBasisPairAt h i
  rw [lexp_apply h hab hx, mul_smul_comm, smul_mul_assoc, hab.sum_mul_mul_comm h hx hm]

/-- The vertical expectation maps `(T i)' ∩ T j` into `(T (i + 1))' ∩ T j`, for `i + 1 ≤ j`. -/
theorem lexp_mem_relativeCommutant (h : IsAlgebraicJonesTower T e tr) {i j : ℕ}
    (hij : i + 1 ≤ j) {x : B} (hx : x ∈ relativeCommutant (T i) (T j)) :
    lexp T e tr i x ∈ relativeCommutant (T (i + 1)) (T j) := by
  rw [mem_relativeCommutant_iff] at hx ⊢
  refine ⟨?_, fun s hs => lexp_mul_comm h hx.2 hs⟩
  obtain ⟨n, a, b, hab⟩ := exists_isBasisPairAt h i
  rw [lexp_apply h hab hx.2]
  exact (T j).smul_mem (sum_mem fun k _ => mul_mem (mul_mem (h.mono_le hij (hab.1 k)) hx.1)
    (h.mono_le hij (hab.2.1 k))) _

/-- The vertical expectation fixes the elements that commute with `T (i + 1)`. -/
theorem lexp_of_comm (h : IsAlgebraicJonesTower T e tr) {i : ℕ} {x : B}
    (hx : ∀ s ∈ T (i + 1), s * x = x * s) : lexp T e tr i x = x := by
  obtain ⟨n, a, b, hab⟩ := exists_isBasisPairAt h i
  have h1 : ∀ k, a k * x * b k = x * (a k * b k) := fun k => by
    rw [hx _ (hab.1 k), mul_assoc]
  rw [lexp_apply h hab fun s hs => hx s (h.mono i hs), Finset.sum_congr rfl fun k _ => h1 k,
    ← Finset.mul_sum, ← mul_smul_comm, hab.smul_sum_mul h, mul_one]

/-- The vertical expectation is a map of left modules over the commutant of `T (i + 1)`. -/
theorem lexp_mul_left (h : IsAlgebraicJonesTower T e tr) {i : ℕ} {m x : B}
    (hm : ∀ s ∈ T (i + 1), s * m = m * s) (hx : ∀ s ∈ T i, s * x = x * s) :
    lexp T e tr i (m * x) = m * lexp T e tr i x := by
  obtain ⟨n, a, b, hab⟩ := exists_isBasisPairAt h i
  have hmx : ∀ s ∈ T i, s * (m * x) = m * x * s := fun s hs => by
    rw [← mul_assoc, hm s (h.mono i hs), mul_assoc, hx s hs, mul_assoc]
  have h1 : ∀ k, a k * (m * x) * b k = m * (a k * x * b k) := fun k => by
    rw [← mul_assoc (a k), hm _ (hab.1 k), mul_assoc m, mul_assoc m]
  rw [lexp_apply h hab hmx, lexp_apply h hab hx, Finset.sum_congr rfl fun k _ => h1 k,
    ← Finset.mul_sum, mul_smul_comm]

/-- The vertical expectation is a map of right modules over the commutant of `T (i + 1)`. -/
theorem lexp_mul_right (h : IsAlgebraicJonesTower T e tr) {i : ℕ} {m x : B}
    (hm : ∀ s ∈ T (i + 1), s * m = m * s) (hx : ∀ s ∈ T i, s * x = x * s) :
    lexp T e tr i (x * m) = lexp T e tr i x * m := by
  obtain ⟨n, a, b, hab⟩ := exists_isBasisPairAt h i
  have hxm : ∀ s ∈ T i, s * (x * m) = x * m * s := fun s hs => by
    rw [← mul_assoc, hx s hs, mul_assoc, hm s (h.mono i hs), mul_assoc]
  have h1 : ∀ k, a k * (x * m) * b k = a k * x * b k * m := fun k => by
    rw [mul_assoc (a k) (x * m), mul_assoc x m, ← hm _ (hab.2.1 k), ← mul_assoc x,
      ← mul_assoc (a k), ← mul_assoc (a k)]
  rw [lexp_apply h hab hxm, lexp_apply h hab hx, Finset.sum_congr rfl fun k _ => h1 k,
    ← Finset.sum_mul, smul_mul_assoc]

/-- The vertical expectation preserves adjoints. -/
theorem lexp_star (h : IsAlgebraicJonesTower T e tr) {i : ℕ} {x : B}
    (hx : ∀ s ∈ T i, s * x = x * s) : lexp T e tr i (star x) = star (lexp T e tr i x) := by
  obtain ⟨n, a, b, hab⟩ := exists_isBasisPairAt h i
  obtain ⟨r, -, hr⟩ := h.exists_tau_pos
  have hsx : ∀ s ∈ T i, s * star x = star x * s := fun s hs => by
    have h1 := congrArg Star.star (hx (star s) (star_mem hs))
    rwa [star_mul, star_mul, star_star, eq_comm] at h1
  rw [lexp_apply h (hab.swap_star h) hsx, lexp_apply h hab hx, star_smul, star_sum, hr,
    Complex.star_def, Complex.conj_ofReal]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [star_mul, star_mul, mul_assoc]

/-- The vertical expectation at the level `i` of the Jones projection `e (i + 1)` is `τ`. -/
theorem lexp_e (h : IsAlgebraicJonesTower T e tr) (i : ℕ) :
    lexp T e tr i (e (i + 1)) = tr (e 1) • (1 : B) := by
  obtain ⟨n, a, b, hab⟩ := exists_isBasisPairAt h i
  rw [lexp_apply h hab fun s hs => (h.e_commute i hs).symm, hab.2.2]

/-- The Jones projection `e (i + 1)` implements the vertical expectation at the level `i + 1`:
`e (i + 1) * x * e (i + 1) = lexp (i + 1) x * e (i + 1)` for `x` commuting with `T (i + 1)`. -/
theorem e_mul_mul_e_eq_lexp (h : IsAlgebraicJonesTower T e tr) {i : ℕ} {x : B}
    (hx : ∀ s ∈ T (i + 1), s * x = x * s) :
    e (i + 1) * x * e (i + 1) = lexp T e tr (i + 1) x * e (i + 1) := by
  obtain ⟨n, a, b, hab⟩ := exists_isBasisPairAt h i
  have hab1 := hab.succ h (c := (tr (e 1))⁻¹) (d := 1)
    (by rw [mul_one, inv_mul_cancel₀ h.tau_ne_zero])
  have hz : ∀ s ∈ T i, e (i + 1) * x * e (i + 1) * s = s * (e (i + 1) * x * e (i + 1)) :=
    fun s hs => by
      calc e (i + 1) * x * e (i + 1) * s = e (i + 1) * (x * s) * e (i + 1) := by
            rw [mul_assoc (e (i + 1) * x), h.e_commute i hs]
            simp only [mul_assoc]
        _ = e (i + 1) * s * x * e (i + 1) := by rw [← hx s (h.mono i hs), ← mul_assoc]
        _ = s * (e (i + 1) * x * e (i + 1)) := by
            rw [h.e_commute i hs]
            simp only [mul_assoc]
  have h1 := ((isBasisPairAt_iff.1 hab).sum_mul_mul_mul_e (h.restart i) hz
    (by rw [if_neg Nat.one_ne_zero, ← mul_assoc, ← mul_assoc, h.e_mul_self i])
    (by rw [if_neg Nat.one_ne_zero, mul_assoc, h.e_mul_self i])).1
  rw [if_neg Nat.one_ne_zero] at h1
  rw [lexp_apply h hab1 hx, ← h1]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [one_smul, smul_mul_assoc, smul_mul_assoc, smul_smul, mul_inv_cancel₀ h.tau_ne_zero,
    one_smul]
  simp only [mul_assoc]

/-- **The commuting squares of a Jones tower.** The horizontal expectation of `T (j + 1)` onto
`T j` and the vertical expectation at the level `i` commute on `(T i)' ∩ T (j + 1)`, for
`i + 1 ≤ j`. -/
theorem cexp_lexp (h : IsAlgebraicJonesTower T e tr) {i j : ℕ} (hij : i + 1 ≤ j) {x : B}
    (hx : x ∈ relativeCommutant (T i) (T (j + 1))) :
    cexp T tr j (lexp T e tr i x) = lexp T e tr i (cexp T tr j x) := by
  obtain ⟨n, a, b, hab⟩ := exists_isBasisPairAt h i
  have hx' := mem_relativeCommutant_iff.1 hx
  have hc := mem_relativeCommutant_iff.1
    (cexp_mem_relativeCommutant h (Nat.le_of_succ_le hij) hx)
  have ha : ∀ k, a k ∈ T j := fun k => h.mono_le hij (hab.1 k)
  have hb : ∀ k, b k ∈ T j := fun k => h.mono_le hij (hab.2.1 k)
  rw [lexp_apply h hab hx'.2, lexp_apply h hab hc.2,
    cexp_smul h _ (sum_mem fun k _ => mul_mem (mul_mem (h.mono j (ha k)) hx'.1)
      (h.mono j (hb k))),
    cexp_sum h _ _ fun k _ => mul_mem (mul_mem (h.mono j (ha k)) hx'.1) (h.mono j (hb k))]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [cexp_mul_right h (hb k) (mul_mem (h.mono j (ha k)) hx'.1), cexp_mul_left h (ha k) hx'.1]

end Tower

end Subfactor
