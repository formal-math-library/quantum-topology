/-
Component form of the pentagon system for the Tambara–Yamagami fusion rules.

For F-symbols `F` supported on the fusion rules `TambaraYamagami.fusion` we name the eight
families of (possibly) non-zero entries and write out the pentagon equations that the
classification uses, named after the four labels chosen among the invertible ones (`A`) and
`m` (`M`).
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Algebra.Group.Basic
import Canon.TambaraYamagami.FSymbol

namespace TambaraYamagami

open FSymbol

variable {A : Type*} {k : Type*}

section Components

variable [Group A] [Field k]
variable (F : Option A → Option A → Option A → Option A → Option A → Option A → k)

/-- The entry `F^{abc}_{abc}(ab, bc)`. -/
def cAAA (a b c : A) : k :=
  F (some a) (some b) (some c) (some (a * b * c)) (some (a * b)) (some (b * c))

/-- The entry `F^{abm}_m(ab, m)`. -/
def cAAM (a b : A) : k := F (some a) (some b) none none (some (a * b)) none

/-- The entry `F^{mab}_m(m, ab)`. -/
def cMAA (a b : A) : k := F none (some a) (some b) none none (some (a * b))

/-- The entry `F^{amb}_m(m, m)`. -/
def cAMA (a b : A) : k := F (some a) none (some b) none none none

/-- The entry `F^{amm}_{ay}(m, y)`. -/
def cAMM (a y : A) : k := F (some a) none none (some (a * y)) none (some y)

/-- The entry `F^{mma}_{xa}(x, m)`. -/
def cMMA (x a : A) : k := F none none (some a) (some (x * a)) (some x) none

/-- The entry `F^{mam}_c(m, m)`. -/
def cMAM (a c : A) : k := F none (some a) none (some c) none none

/-- The entry `F^{mmm}_m(a, b)`. -/
def cMMM (a b : A) : k := F none none none none (some a) (some b)

end Components

section Pentagon

variable [Group A] [Fintype A] [Field k]
variable {F : Option A → Option A → Option A → Option A → Option A → Option A → k}

/-- The sum in the pentagon equation has one term when the middle fusion channel is unique. -/
theorem sum_pent_eq_single (hs : Supported fusion F) {t u r₀ : Option A}
    (h₀ : ∀ r, fusion t u r → r = r₀) (s w v x y q p : Option A) :
    ∑ r, F s t u y x r * F s r w v y p * F t u w p r q =
      F s t u y x r₀ * F s r₀ w v y p * F t u w p r₀ q := by
  refine Finset.sum_eq_single r₀ (fun r _ hr => ?_) (fun h => absurd (Finset.mem_univ _) h)
  have h0 : F s t u y x r = 0 := hs.eq_zero (fun h => hr (h₀ r h.2.2.1))
  rw [h0, zero_mul, zero_mul]

/-- The sum in the pentagon equation when the two middle labels are invertible. -/
theorem sum_pent_some_some (hs : Supported fusion F) (b c : A) (s w v x y q p : Option A) :
    ∑ r, F s (some b) (some c) y x r * F s r w v y p * F (some b) (some c) w p r q =
      F s (some b) (some c) y x (some (b * c)) * F s (some (b * c)) w v y p *
        F (some b) (some c) w p (some (b * c)) q :=
  sum_pent_eq_single hs (t := some b) (u := some c) (r₀ := some (b * c)) (fun _ h => h) s w v x y
    q p

/-- The sum in the pentagon equation when the middle labels are an invertible one and `m`. -/
theorem sum_pent_some_none (hs : Supported fusion F) (b : A) (s w v x y q p : Option A) :
    ∑ r, F s (some b) none y x r * F s r w v y p * F (some b) none w p r q =
      F s (some b) none y x none * F s none w v y p * F (some b) none w p none q :=
  sum_pent_eq_single hs (t := some b) (u := none) (r₀ := none) (fun _ h => h) s w v x y q p

/-- The sum in the pentagon equation when the middle labels are `m` and an invertible one. -/
theorem sum_pent_none_some (hs : Supported fusion F) (c : A) (s w v x y q p : Option A) :
    ∑ r, F s none (some c) y x r * F s r w v y p * F none (some c) w p r q =
      F s none (some c) y x none * F s none w v y p * F none (some c) w p none q :=
  sum_pent_eq_single hs (t := none) (u := some c) (r₀ := none) (fun _ h => h) s w v x y q p

/-- The sum in the pentagon equation runs over the invertible labels when the two middle
labels are `m`. -/
theorem sum_pent_none_none (hs : Supported fusion F) (s w v x y q p : Option A) :
    ∑ r, F s none none y x r * F s r w v y p * F none none w p r q =
      ∑ a : A, F s none none y x (some a) * F s (some a) w v y p * F none none w p (some a) q := by
  rw [Fintype.sum_option]
  have h0 : F s none none y x none = 0 := hs.eq_zero (fun h => h.2.2.1 rfl)
  rw [h0, zero_mul, zero_mul, zero_add]

/-- Pentagon equation for the labels `(a, b, c, m)`. -/
theorem pent_AAAM (hs : Supported fusion F) (hp : Pentagon F) (a b c : A) :
    cAAM F (a * b) c * cAAM F a b = cAAA F a b c * cAAM F a (b * c) * cAAM F b c := by
  have h := hp (some a) (some b) (some c) none none (some (a * b)) (some (a * b * c)) none none
  rw [sum_pent_some_some hs] at h
  simpa [cAAA, cAAM, mul_assoc] using h

/-- Pentagon equation for the labels `(a, b, m, c)`. -/
theorem pent_AAMA (hs : Supported fusion F) (hp : Pentagon F) (a b c : A) :
    cAMA F (a * b) c * cAAM F a b = cAAM F a b * cAMA F a c * cAMA F b c := by
  have h := hp (some a) (some b) none (some c) none (some (a * b)) none none none
  rw [sum_pent_some_none hs] at h
  simpa [cAMA, cAAM] using h

/-- Pentagon equation for the labels `(a, m, b, c)`. -/
theorem pent_AMAA (hs : Supported fusion F) (hp : Pentagon F) (a b c : A) :
    cMAA F b c * cAMA F a (b * c) = cAMA F a b * cAMA F a c * cMAA F b c := by
  have h := hp (some a) none (some b) (some c) none none none (some (b * c)) none
  rw [sum_pent_none_some hs] at h
  simpa [cAMA, cMAA] using h

/-- Pentagon equation for the labels `(a, b, m, m)`, on the summand `abq`. -/
theorem pent_AAMM (hs : Supported fusion F) (hp : Pentagon F) (a b q : A) :
    cAMM F (a * b) q * cAAA F a b q = cAAM F a b * cAMM F a (b * q) * cAMM F b q := by
  have h := hp (some a) (some b) none none (some (a * b * q)) (some (a * b)) none (some q)
    (some (b * q))
  rw [sum_pent_some_none hs] at h
  simpa [cAAA, cAAM, cAMM, mul_assoc] using h

/-- Pentagon equation for the labels `(m, m, a, b)`, on the summand `xab`. -/
theorem pent_MMAA (hs : Supported fusion F) (hp : Pentagon F) (x a b : A) :
    cAAA F x a b * cMMA F x (a * b) = cMMA F x a * cMMA F (x * a) b * cMAA F a b := by
  have h := hp none none (some a) (some b) (some (x * a * b)) (some x) (some (x * a))
    (some (a * b)) none
  rw [sum_pent_none_some hs] at h
  simpa [cAAA, cMAA, cMMA, mul_assoc] using h

/-- Pentagon equation for the labels `(a, m, b, m)`, on the summand `ap`. -/
theorem pent_AMAM (hs : Supported fusion F) (hp : Pentagon F) (a b p : A) :
    cMAM F b (a * p) * cAMM F a p = cAMA F a b * cAMM F a p * cMAM F b p := by
  have h := hp (some a) none (some b) none (some (a * p)) none none none (some p)
  rw [sum_pent_none_some hs] at h
  simpa [cAMA, cAMM, cMAM] using h

/-- Pentagon equation for the labels `(m, a, m, b)`, on the summand `yb`. -/
theorem pent_MAMA (hs : Supported fusion F) (hp : Pentagon F) (a y b : A) :
    cMMA F y b * cMAM F a (y * b) = cMAM F a y * cMMA F y b * cAMA F a b := by
  have h := hp none (some a) none (some b) (some (y * b)) none (some y) none none
  rw [sum_pent_some_none hs] at h
  simpa [cAMA, cMMA, cMAM] using h

/-- Pentagon equation for the labels `(m, a, b, m)`, on the summand `c`. -/
theorem pent_MAAM (hs : Supported fusion F) (hp : Pentagon F) (a b c : A) :
    cMAM F b c * cMAM F a c = cMAA F a b * cMAM F (a * b) c * cAAM F a b := by
  have h := hp none (some a) (some b) none (some c) none none none none
  rw [sum_pent_some_some hs] at h
  simpa [cMAA, cAAM, cMAM] using h

/-- Pentagon equation for the labels `(a, m, m, m)`. -/
theorem pent_AMMM (hs : Supported fusion F) (hp : Pentagon F) (a r q : A) :
    cMMM F (a * r) q * cAMA F a q = cAMM F a r * cAAM F a r * cMMM F r q := by
  have h := hp (some a) none none none none none (some (a * r)) (some q) none
  rw [sum_pent_none_none hs, Finset.sum_eq_single r] at h
  · simpa [cAMA, cAMM, cAAM, cMMM] using h
  · intro r' _ hr'
    have h0 : F (some a) none none (some (a * r)) none (some r') = 0 :=
      hs.eq_zero (fun h => hr' (mul_left_cancel (Option.some.inj h.2.2.2)).symm)
    rw [h0, zero_mul, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- Pentagon equation for the labels `(m, a, m, m)`. -/
theorem pent_MAMM (hs : Supported fusion F) (hp : Pentagon F) (a y q : A) :
    cMMM F y q * cMAA F a q = cMAM F a y * cMMM F y (a * q) * cAMM F a q := by
  have h := hp none (some a) none none none none (some y) (some q) (some (a * q))
  rw [sum_pent_some_none hs] at h
  simpa [cMAA, cAMM, cMAM, cMMM] using h

/-- Pentagon equation for the labels `(m, m, a, m)`. -/
theorem pent_MMAM (hs : Supported fusion F) (hp : Pentagon F) (x a p : A) :
    cAAM F x a * cMMM F x p = cMMA F x a * cMMM F (x * a) p * cMAM F a p := by
  have h := hp none none (some a) none none (some x) (some (x * a)) none (some p)
  rw [sum_pent_none_some hs] at h
  simpa [cAAM, cMMA, cMAM, cMMM] using h

/-- Pentagon equation for the labels `(m, m, m, m)`, on the summand `c`. -/
theorem pent_MMMM [DecidableEq A] (hs : Supported fusion F) (hp : Pentagon F) (x q c : A) :
    (if c = x * q then cAMM F x q * cMMA F x q else 0) =
      ∑ r, cMMM F x r * cMAM F r c * cMMM F r q := by
  have h := hp none none none none (some c) (some x) none (some q) none
  rw [sum_pent_none_none hs] at h
  simp only [cAMM, cMMA, cMAM, cMMM]
  rw [← h]
  split_ifs with hc
  · subst hc
    rfl
  · have h0 : F (some x) none none (some c) none (some q) = 0 :=
      hs.eq_zero (fun h => hc (Option.some.inj h.2.2.2))
    rw [h0, zero_mul]

end Pentagon

end TambaraYamagami
