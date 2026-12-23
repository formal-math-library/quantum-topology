/-
The conditional expectation onto an algebra between two consecutive levels of a Jones tower,
computed from a finite basis of that algebra over the lower level.
-/
import Canon.Lemmas.Subfactor.TowerPositive

/-!
# Expectations onto intermediate algebras of a Jones tower

Let `Q` be a star-subalgebra with `T k ⊆ Q ⊆ T (k + 1)` in a Jones tower, with a finite pair of
families `a`, `b` in `Q` such that `∑ i, a i * cexp (b i * x) = x` for `x` in `Q`
(`Subfactor.Intermediate.IsBasis`). Then every `x` in `T (k + 1)` has a trace-preserving
expectation onto `Q`, and it is `∑ i, a i * cexp (b i * x)`, also `∑ i, cexp (x * a i) * b i`.

## Main definitions

* `Subfactor.Intermediate.expect tr Q x`: the element of `Q` with the traces of `x` against `Q`.
* `Subfactor.Intermediate.IsBasis`: a basis of `Q` over `T k`.

## Main results

* `Subfactor.Intermediate.IsBasis.expect_eq_sum`, `IsBasis.expect_eq_sum'`: the two formulas.
* `Subfactor.Intermediate.IsBasis.expect_mul_left`, `expect_mul_right`, `expect_star`: the
  expectation is a map of `Q`-bimodules and preserves adjoints.
-/

namespace Subfactor

namespace Intermediate

open Tower

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]

open Classical in
/-- The element of `Q` with the same traces against `Q` as `x`, and `0` if there is none. -/
noncomputable def expect (tr : B →ₗ[ℂ] ℂ) (Q : StarSubalgebra ℂ B) (x : B) : B :=
  if hx : ∃ y ∈ Q, ∀ z ∈ Q, tr (y * z) = tr (x * z) then hx.choose else 0

/-- The expectation onto `Q` takes its values in `Q`. -/
theorem expect_mem (tr : B →ₗ[ℂ] ℂ) (Q : StarSubalgebra ℂ B) (x : B) : expect tr Q x ∈ Q := by
  unfold expect
  split_ifs with hx
  · exact hx.choose_spec.1
  · exact zero_mem _

/-- The families `a`, `b` are a basis of `Q` over `T k`, for an algebra `Q` between `T k` and
`T (k + 1)`: `∑ i, a i * cexp (b i * x) = x` for every `x` in `Q`. -/
structure IsBasis (T : ℕ → StarSubalgebra ℂ B) (tr : B →ₗ[ℂ] ℂ) (k : ℕ)
    (Q : StarSubalgebra ℂ B) {n : ℕ} (a b : Fin n → B) : Prop where
  /-- The lower level lies in `Q`. -/
  le_left : T k ≤ Q
  /-- `Q` lies in the upper level. -/
  le_right : Q ≤ T (k + 1)
  /-- The left family lies in `Q`. -/
  left_mem : ∀ i, a i ∈ Q
  /-- The right family lies in `Q`. -/
  right_mem : ∀ i, b i ∈ Q
  /-- The expansion of an element of `Q`. -/
  expand : ∀ x ∈ Q, ∑ i, a i * cexp T tr k (b i * x) = x

namespace IsBasis

variable {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ} {k n : ℕ}
  {Q : StarSubalgebra ℂ B} {a b : Fin n → B}

/-- The left formula has the traces of `x` against `Q`. -/
theorem tr_sum_mul_cexp_mul (h : IsAlgebraicJonesTower T e tr) (hb : IsBasis T tr k Q a b)
    {x w : B} (hx : x ∈ T (k + 1)) (hw : w ∈ Q) :
    tr ((∑ i, a i * cexp T tr k (b i * x)) * w) = tr (x * w) := by
  have hA : ∀ {q : B}, q ∈ Q → q ∈ T (k + 1) := fun hq => hb.le_right hq
  have hC : ∀ y, cexp T tr k y ∈ T (k + 1) := fun y => h.mono k (cexp_mem T tr k y)
  have h1 : ∀ i, tr (a i * cexp T tr k (b i * x) * w) =
      tr (b i * x * cexp T tr k (w * a i)) := fun i => by
    have hwa : w * a i ∈ T (k + 1) := mul_mem (hA hw) (hA (hb.left_mem i))
    have hbx : b i * x ∈ T (k + 1) := mul_mem (hA (hb.right_mem i)) hx
    rw [mul_assoc, h.tr_mul_comm (k + 1) _ (hA (hb.left_mem i)) _ (mul_mem (hC _) (hA hw)),
      mul_assoc, ← tr_mul_cexp h hwa (cexp_mem T tr k _), tr_cexp_mul h hbx (cexp_mem T tr k _)]
  have h2 : ∀ i, tr (b i * x * cexp T tr k (w * a i)) =
      tr (x * (cexp T tr k (w * a i) * b i)) := fun i => by
    rw [mul_assoc, h.tr_mul_comm (k + 1) _ (hA (hb.right_mem i)) _ (mul_mem hx (hC _)), mul_assoc]
  have h3 : ∑ i, cexp T tr k (w * a i) * b i = w := by
    have hd : ∑ i, cexp T tr k (w * a i) * b i - w ∈ Q :=
      sub_mem (sum_mem fun i _ => mul_mem (hb.le_left (cexp_mem T tr k _)) (hb.right_mem i)) hw
    have key : ∀ y ∈ Q, tr ((∑ i, cexp T tr k (w * a i) * b i - w) * y) = 0 := fun y hy => by
      have h4 : ∀ i, tr (cexp T tr k (w * a i) * b i * y) =
          tr (w * (a i * cexp T tr k (b i * y))) := fun i => by
        rw [mul_assoc, ← tr_mul_cexp h (mul_mem (hA (hb.right_mem i)) (hA hy))
          (cexp_mem T tr k (w * a i)),
          tr_cexp_mul h (mul_mem (hA hw) (hA (hb.left_mem i))) (cexp_mem T tr k (b i * y)),
          mul_assoc]
      rw [sub_mul, map_sub, Finset.sum_mul, map_sum, Finset.sum_congr rfl fun i _ => h4 i,
        ← map_sum, ← Finset.mul_sum, hb.expand y hy, sub_self]
    have h5 := key _ (star_mem hd)
    rw [h.tr_mul_comm (k + 1) _ (hA hd) _ (hA (star_mem hd))] at h5
    exact sub_eq_zero.mp (h.eq_zero_of_tr_star_mul_self (hA hd) h5)
  rw [Finset.sum_mul, map_sum, Finset.sum_congr rfl fun i _ => (h1 i).trans (h2 i), ← map_sum,
    ← Finset.mul_sum, h3]

/-- The right formula has the traces of `x` against `Q`. -/
theorem tr_sum_cexp_mul_mul (h : IsAlgebraicJonesTower T e tr) (hb : IsBasis T tr k Q a b)
    {x w : B} (hx : x ∈ T (k + 1)) (hw : w ∈ Q) :
    tr ((∑ i, cexp T tr k (x * a i) * b i) * w) = tr (x * w) := by
  have hA : ∀ {q : B}, q ∈ Q → q ∈ T (k + 1) := fun hq => hb.le_right hq
  have h4 : ∀ i, tr (cexp T tr k (x * a i) * b i * w) =
      tr (x * (a i * cexp T tr k (b i * w))) := fun i => by
    rw [mul_assoc, ← tr_mul_cexp h (mul_mem (hA (hb.right_mem i)) (hA hw))
      (cexp_mem T tr k (x * a i)),
      tr_cexp_mul h (mul_mem hx (hA (hb.left_mem i))) (cexp_mem T tr k (b i * w)), mul_assoc]
  rw [Finset.sum_mul, map_sum, Finset.sum_congr rfl fun i _ => h4 i, ← map_sum, ← Finset.mul_sum,
    hb.expand w hw]

/-- The defining property of the expectation onto `Q`. -/
theorem tr_expect_mul (h : IsAlgebraicJonesTower T e tr) (hb : IsBasis T tr k Q a b)
    {x w : B} (hx : x ∈ T (k + 1)) (hw : w ∈ Q) : tr (expect tr Q x * w) = tr (x * w) := by
  have hex : ∃ y ∈ Q, ∀ z ∈ Q, tr (y * z) = tr (x * z) :=
    ⟨_, sum_mem fun i _ => mul_mem (hb.left_mem i) (hb.le_left (cexp_mem T tr k _)),
      fun z hz => hb.tr_sum_mul_cexp_mul h hx hz⟩
  unfold expect
  rw [dif_pos hex]
  exact hex.choose_spec.2 w hw

/-- The defining property of the expectation, with the factors exchanged. -/
theorem tr_mul_expect (h : IsAlgebraicJonesTower T e tr) (hb : IsBasis T tr k Q a b)
    {x w : B} (hx : x ∈ T (k + 1)) (hw : w ∈ Q) : tr (w * expect tr Q x) = tr (w * x) := by
  rw [h.tr_mul_comm (k + 1) w (hb.le_right hw) _ (hb.le_right (expect_mem tr Q x)),
    hb.tr_expect_mul h hx hw, h.tr_mul_comm (k + 1) x hx w (hb.le_right hw)]

/-- The expectation onto `Q` is the only element of `Q` with the traces of `x` against `Q`. -/
theorem expect_eq (h : IsAlgebraicJonesTower T e tr) (hb : IsBasis T tr k Q a b) {x y : B}
    (hx : x ∈ T (k + 1)) (hy : y ∈ Q) (hyx : ∀ z ∈ Q, tr (y * z) = tr (x * z)) :
    expect tr Q x = y := by
  have hd : expect tr Q x - y ∈ Q := sub_mem (expect_mem tr Q x) hy
  have h0 : tr ((expect tr Q x - y) * star (expect tr Q x - y)) = 0 := by
    rw [sub_mul, map_sub, hb.tr_expect_mul h hx (star_mem hd), hyx _ (star_mem hd), sub_self]
  exact sub_eq_zero.mp (h.eq_zero_of_tr_mul_star_self (hb.le_right hd) h0)

/-- The left formula for the expectation. -/
theorem expect_eq_sum (h : IsAlgebraicJonesTower T e tr) (hb : IsBasis T tr k Q a b) {x : B}
    (hx : x ∈ T (k + 1)) : expect tr Q x = ∑ i, a i * cexp T tr k (b i * x) :=
  hb.expect_eq h hx (sum_mem fun i _ => mul_mem (hb.left_mem i) (hb.le_left (cexp_mem T tr k _)))
    fun _ hz => hb.tr_sum_mul_cexp_mul h hx hz

/-- The right formula for the expectation. -/
theorem expect_eq_sum' (h : IsAlgebraicJonesTower T e tr) (hb : IsBasis T tr k Q a b) {x : B}
    (hx : x ∈ T (k + 1)) : expect tr Q x = ∑ i, cexp T tr k (x * a i) * b i :=
  hb.expect_eq h hx (sum_mem fun i _ => mul_mem (hb.le_left (cexp_mem T tr k _)) (hb.right_mem i))
    fun _ hz => hb.tr_sum_cexp_mul_mul h hx hz

/-- The expectation fixes `Q`. -/
theorem expect_of_mem (h : IsAlgebraicJonesTower T e tr) (hb : IsBasis T tr k Q a b) {x : B}
    (hx : x ∈ Q) : expect tr Q x = x :=
  hb.expect_eq h (hb.le_right hx) hx fun _ _ => rfl

/-- The expectation onto `Q` is a map of left `Q`-modules. -/
theorem expect_mul_left (h : IsAlgebraicJonesTower T e tr) (hb : IsBasis T tr k Q a b) {q x : B}
    (hq : q ∈ Q) (hx : x ∈ T (k + 1)) : expect tr Q (q * x) = q * expect tr Q x := by
  have hA : ∀ {q : B}, q ∈ Q → q ∈ T (k + 1) := fun hq => hb.le_right hq
  refine hb.expect_eq h (mul_mem (hA hq) hx) (mul_mem hq (expect_mem tr Q x)) fun z hz => ?_
  rw [mul_assoc, h.tr_mul_comm (k + 1) q (hA hq) _ (mul_mem (hA (expect_mem tr Q x)) (hA hz)),
    mul_assoc, hb.tr_expect_mul h hx (mul_mem hz hq), ← mul_assoc,
    h.tr_mul_comm (k + 1) _ (mul_mem hx (hA hz)) q (hA hq), ← mul_assoc]

/-- The expectation onto `Q` is a map of right `Q`-modules. -/
theorem expect_mul_right (h : IsAlgebraicJonesTower T e tr) (hb : IsBasis T tr k Q a b) {q x : B}
    (hq : q ∈ Q) (hx : x ∈ T (k + 1)) : expect tr Q (x * q) = expect tr Q x * q :=
  hb.expect_eq h (mul_mem hx (hb.le_right hq)) (mul_mem (expect_mem tr Q x) hq) fun z hz => by
    rw [mul_assoc, mul_assoc, hb.tr_expect_mul h hx (mul_mem hq hz)]

/-- The expectation onto `Q` preserves adjoints. -/
theorem expect_star (h : IsAlgebraicJonesTower T e tr) (hb : IsBasis T tr k Q a b) {x : B}
    (hx : x ∈ T (k + 1)) : expect tr Q (star x) = star (expect tr Q x) := by
  have hA : ∀ {q : B}, q ∈ Q → q ∈ T (k + 1) := fun hq => hb.le_right hq
  refine hb.expect_eq h (star_mem hx) (star_mem (expect_mem tr Q x)) fun z hz => ?_
  rw [show star (expect tr Q x) * z = star (star z * expect tr Q x) by rw [star_mul, star_star],
    show star x * z = star (star z * x) by rw [star_mul, star_star],
    h.tr_star (hA (mul_mem (star_mem hz) (expect_mem tr Q x))),
    h.tr_star (mul_mem (hA (star_mem hz)) hx), hb.tr_mul_expect h hx (star_mem hz)]

end IsBasis

end Intermediate

end Subfactor
