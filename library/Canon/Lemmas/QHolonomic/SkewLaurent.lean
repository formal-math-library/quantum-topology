import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Skew Laurent polynomial rings over a division ring

For a division ring `K` on which the integers (written multiplicatively) act by ring
automorphisms, the skew monoid algebra `SkewMonoidAlgebra K (Multiplicative ℤ)` is the ring of
skew Laurent polynomials `∑ a_k L^k` with `L^k * a = (k • a) * L^k`. This file shows that it has
no zero divisors, that its units are the monomials, and that every left ideal is principal.
-/

open Multiplicative SkewMonoidAlgebra

namespace SkewLaurent

variable {K : Type*} [DivisionRing K]

/-- The coefficient of `L ^ n` in a skew Laurent polynomial. -/
def coeffZ (X : SkewMonoidAlgebra K (Multiplicative ℤ)) (n : ℤ) : K :=
  X.coeff (ofAdd n)

/-- The monomial `a L ^ n`. -/
noncomputable def monomial (n : ℤ) (a : K) : SkewMonoidAlgebra K (Multiplicative ℤ) :=
  single (ofAdd n) a

/-- Two skew Laurent polynomials with the same coefficients are equal. -/
theorem ext_coeffZ {X Y : SkewMonoidAlgebra K (Multiplicative ℤ)}
    (h : ∀ n, coeffZ X n = coeffZ Y n) : X = Y :=
  SkewMonoidAlgebra.ext fun a => h (toAdd a)

/-- The coefficients of `0` vanish. -/
theorem coeffZ_zero (n : ℤ) : coeffZ (0 : SkewMonoidAlgebra K (Multiplicative ℤ)) n = 0 := by
  simp [coeffZ]

/-- Coefficients are additive. -/
theorem coeffZ_add (X Y : SkewMonoidAlgebra K (Multiplicative ℤ)) (n : ℤ) :
    coeffZ (X + Y) n = coeffZ X n + coeffZ Y n := by
  simp [coeffZ]

/-- The coefficients of a difference. -/
theorem coeffZ_sub (X Y : SkewMonoidAlgebra K (Multiplicative ℤ)) (n : ℤ) :
    coeffZ (X - Y) n = coeffZ X n - coeffZ Y n := by
  simp [coeffZ]

/-- The coefficients of the monomial `a L ^ k`. -/
theorem coeffZ_monomial (k : ℤ) (a : K) (n : ℤ) :
    coeffZ (monomial k a) n = if k = n then a else 0 := by
  classical
  simp only [coeffZ, monomial, coeff_single_apply]
  congr 1

/-- `m` is the top degree of `X`: the coefficient of `L ^ m` is not zero and all higher ones
vanish. -/
def IsTop (X : SkewMonoidAlgebra K (Multiplicative ℤ)) (m : ℤ) : Prop :=
  coeffZ X m ≠ 0 ∧ ∀ n, m < n → coeffZ X n = 0

/-- `l` is the bottom degree of `X`: the coefficient of `L ^ l` is not zero and all lower ones
vanish. -/
def IsBot (X : SkewMonoidAlgebra K (Multiplicative ℤ)) (l : ℤ) : Prop :=
  coeffZ X l ≠ 0 ∧ ∀ n, n < l → coeffZ X n = 0

/-- The bottom degree is at most the top degree. -/
theorem IsBot.le_of_isTop {X : SkewMonoidAlgebra K (Multiplicative ℤ)} {l m : ℤ}
    (hl : IsBot X l) (hm : IsTop X m) : l ≤ m := by
  by_contra h
  exact hl.1 (hm.2 l (lt_of_not_ge h))

/-- The top degree is unique. -/
theorem IsTop.unique {X : SkewMonoidAlgebra K (Multiplicative ℤ)} {m m' : ℤ}
    (h : IsTop X m) (h' : IsTop X m') : m = m' := by
  rcases lt_trichotomy m m' with h1 | h1 | h1
  · exact absurd (h.2 m' h1) h'.1
  · exact h1
  · exact absurd (h'.2 m h1) h.1

/-- The bottom degree is unique. -/
theorem IsBot.unique {X : SkewMonoidAlgebra K (Multiplicative ℤ)} {l l' : ℤ}
    (h : IsBot X l) (h' : IsBot X l') : l = l' := by
  rcases lt_trichotomy l l' with h1 | h1 | h1
  · exact absurd (h'.2 l h1) h.1
  · exact h1
  · exact absurd (h.2 l' h1) h'.1

/-- Every nonzero skew Laurent polynomial has a top degree. -/
theorem exists_isTop {X : SkewMonoidAlgebra K (Multiplicative ℤ)} (hX : X ≠ 0) :
    ∃ m, IsTop X m := by
  classical
  have hne : (X.support.image toAdd).Nonempty := by
    rw [Finset.image_nonempty]
    exact Finset.nonempty_iff_ne_empty.mpr (fun h => hX (support_eq_empty.mp h))
  refine ⟨(X.support.image toAdd).max' hne, ?_, ?_⟩
  · obtain ⟨a, ha, hm⟩ := Finset.mem_image.mp (Finset.max'_mem _ hne)
    rw [← hm]
    exact mem_support_iff.mp ha
  · intro n hn
    by_contra h
    have : n ∈ X.support.image toAdd :=
      Finset.mem_image.mpr ⟨ofAdd n, mem_support_iff.mpr h, rfl⟩
    exact absurd (Finset.le_max' _ _ this) (not_le.mpr hn)

/-- Every nonzero skew Laurent polynomial has a bottom degree. -/
theorem exists_isBot {X : SkewMonoidAlgebra K (Multiplicative ℤ)} (hX : X ≠ 0) :
    ∃ l, IsBot X l := by
  classical
  have hne : (X.support.image toAdd).Nonempty := by
    rw [Finset.image_nonempty]
    exact Finset.nonempty_iff_ne_empty.mpr (fun h => hX (support_eq_empty.mp h))
  refine ⟨(X.support.image toAdd).min' hne, ?_, ?_⟩
  · obtain ⟨a, ha, hm⟩ := Finset.mem_image.mp (Finset.min'_mem _ hne)
    rw [← hm]
    exact mem_support_iff.mp ha
  · intro n hn
    by_contra h
    have : n ∈ X.support.image toAdd :=
      Finset.mem_image.mpr ⟨ofAdd n, mem_support_iff.mpr h, rfl⟩
    exact absurd (Finset.min'_le _ _ this) (not_le.mpr hn)

/-- A skew Laurent polynomial with a top degree is not zero. -/
theorem IsTop.ne_zero {X : SkewMonoidAlgebra K (Multiplicative ℤ)} {m : ℤ} (h : IsTop X m) :
    X ≠ 0 := by
  rintro rfl
  exact h.1 (coeffZ_zero m)

/-- A skew Laurent polynomial with a bottom degree is not zero. -/
theorem IsBot.ne_zero {X : SkewMonoidAlgebra K (Multiplicative ℤ)} {l : ℤ} (h : IsBot X l) :
    X ≠ 0 := by
  rintro rfl
  exact h.1 (coeffZ_zero l)

variable [MulSemiringAction (Multiplicative ℤ) K]

/-- The coefficients of `a L ^ k * X`. -/
theorem coeffZ_monomial_mul (k : ℤ) (a : K) (X : SkewMonoidAlgebra K (Multiplicative ℤ))
    (n : ℤ) : coeffZ (monomial k a * X) n = a * ofAdd k • coeffZ X (n - k) := by
  simp only [coeffZ, monomial, coeff_single_mul]
  congr 3
  rw [← ofAdd_neg, ← ofAdd_add]
  congr 1
  ring

/-- The coefficient of a product as a sum over the support of the left factor. -/
theorem coeffZ_mul (X Y : SkewMonoidAlgebra K (Multiplicative ℤ)) (n : ℤ) :
    coeffZ (X * Y) n =
      ∑ a ∈ X.support, X.coeff a * a • coeffZ Y (n - toAdd a) := by
  rw [coeffZ, coeff_mul_left, sum_def']
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [coeffZ]
  congr 3
  show ofAdd (-(toAdd a) + n) = _
  congr 1
  ring

/-- If all pairs `(i, j)` with `i + j = i₀ + j₀` other than `(i₀, j₀)` have `X_i = 0` or
`Y_j = 0`, then the coefficient of `L ^ (i₀ + j₀)` in `X * Y` is `X_{i₀} * (i₀ • Y_{j₀})`. -/
theorem coeffZ_mul_of_unique (X Y : SkewMonoidAlgebra K (Multiplicative ℤ)) (i₀ j₀ : ℤ)
    (h : ∀ i j : ℤ, i + j = i₀ + j₀ → i ≠ i₀ → coeffZ X i = 0 ∨ coeffZ Y j = 0) :
    coeffZ (X * Y) (i₀ + j₀) = coeffZ X i₀ * ofAdd i₀ • coeffZ Y j₀ := by
  rw [coeffZ_mul]
  by_cases h0 : ofAdd i₀ ∈ X.support
  · rw [Finset.sum_eq_single_of_mem (ofAdd i₀) h0]
    · simp [coeffZ]
    · intro b hb hne
      have hb' : coeffZ X (toAdd b) ≠ 0 := mem_support_iff.mp hb
      rcases h (toAdd b) (i₀ + j₀ - toAdd b) (by ring) (fun hh => hne (by rw [← hh]; rfl)) with h1 | h1
      · exact absurd h1 hb'
      · rw [h1, smul_zero, mul_zero]
  · have h1 : coeffZ X i₀ = 0 := by
      simpa [coeffZ, mem_support_iff] using h0
    rw [h1, zero_mul]
    apply Finset.sum_eq_zero
    intro b hb
    have hb' : coeffZ X (toAdd b) ≠ 0 := mem_support_iff.mp hb
    have hne : toAdd b ≠ i₀ := fun hh => hb' (hh ▸ h1)
    rcases h (toAdd b) (i₀ + j₀ - toAdd b) (by ring) hne with h2 | h2
    · exact absurd h2 hb'
    · rw [h2, smul_zero, mul_zero]

/-- If every pair `(i, j)` with `i + j = n` has `X_i = 0` or `Y_j = 0`, then the coefficient of
`L ^ n` in `X * Y` vanishes. -/
theorem coeffZ_mul_eq_zero (X Y : SkewMonoidAlgebra K (Multiplicative ℤ)) (n : ℤ)
    (h : ∀ i j : ℤ, i + j = n → coeffZ X i = 0 ∨ coeffZ Y j = 0) :
    coeffZ (X * Y) n = 0 := by
  rw [coeffZ_mul]
  apply Finset.sum_eq_zero
  intro b hb
  have hb' : coeffZ X (toAdd b) ≠ 0 := mem_support_iff.mp hb
  rcases h (toAdd b) (n - toAdd b) (by ring) with h2 | h2
  · exact absurd h2 hb'
  · rw [h2, smul_zero, mul_zero]

/-- The integers act on `K` by injective maps. -/
theorem smul_ne_zero_of_ne_zero (g : Multiplicative ℤ) {a : K} (ha : a ≠ 0) : g • a ≠ 0 := by
  intro h
  apply ha
  have := congrArg (fun x => g⁻¹ • x) h
  simpa using this

/-- Top degrees add under multiplication. -/
theorem IsTop.mul {X Y : SkewMonoidAlgebra K (Multiplicative ℤ)} {m n : ℤ}
    (hX : IsTop X m) (hY : IsTop Y n) : IsTop (X * Y) (m + n) := by
  constructor
  · rw [coeffZ_mul_of_unique X Y m n]
    · exact mul_ne_zero hX.1 (smul_ne_zero_of_ne_zero _ hY.1)
    · intro i j hij hne
      rcases lt_or_gt_of_ne hne with h1 | h1
      · right
        exact hY.2 j (by linarith)
      · left
        exact hX.2 i h1
  · intro k hk
    apply coeffZ_mul_eq_zero
    intro i j hij
    by_cases hi : m < i
    · exact Or.inl (hX.2 i hi)
    · exact Or.inr (hY.2 j (by linarith [not_lt.mp hi]))

/-- Bottom degrees add under multiplication. -/
theorem IsBot.mul {X Y : SkewMonoidAlgebra K (Multiplicative ℤ)} {l k : ℤ}
    (hX : IsBot X l) (hY : IsBot Y k) : IsBot (X * Y) (l + k) := by
  constructor
  · rw [coeffZ_mul_of_unique X Y l k]
    · exact mul_ne_zero hX.1 (smul_ne_zero_of_ne_zero _ hY.1)
    · intro i j hij hne
      rcases lt_or_gt_of_ne hne with h1 | h1
      · left
        exact hX.2 i h1
      · right
        exact hY.2 j (by linarith)
  · intro n hn
    apply coeffZ_mul_eq_zero
    intro i j hij
    by_cases hi : i < l
    · exact Or.inl (hX.2 i hi)
    · exact Or.inr (hY.2 j (by linarith [not_lt.mp hi]))

/-- A skew Laurent polynomial ring over a division ring has no zero divisors. -/
theorem mul_ne_zero' {X Y : SkewMonoidAlgebra K (Multiplicative ℤ)} (hX : X ≠ 0) (hY : Y ≠ 0) :
    X * Y ≠ 0 := by
  obtain ⟨m, hm⟩ := exists_isTop hX
  obtain ⟨n, hn⟩ := exists_isTop hY
  exact (hm.mul hn).ne_zero

/-- Skew Laurent polynomial rings over division rings have no zero divisors. -/
instance : NoZeroDivisors (SkewMonoidAlgebra K (Multiplicative ℤ)) where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    intro X Y h
    by_contra hne
    rw [not_or] at hne
    exact mul_ne_zero' hne.1 hne.2 h

/-- One step of left division: if the width of `g` is at most that of `Y`, a left multiple of `g`
by a monomial cancels the top coefficient of `Y` without leaving the range of degrees of `Y`. -/
theorem exists_reduce {g Y : SkewMonoidAlgebra K (Multiplicative ℤ)} {lg mg l m : ℤ}
    (hg_bot : IsBot g lg) (hg_top : IsTop g mg) (hY_bot : IsBot Y l) (hY_top : IsTop Y m)
    (hw : mg - lg ≤ m - l) :
    ∃ c : K, ∀ n, coeffZ (Y - monomial (m - mg) c * g) n ≠ 0 → l ≤ n ∧ n < m := by
  have hu : ofAdd (m - mg) • coeffZ g mg ≠ 0 := smul_ne_zero_of_ne_zero _ hg_top.1
  refine ⟨coeffZ Y m * (ofAdd (m - mg) • coeffZ g mg)⁻¹, fun n hn => ?_⟩
  rw [coeffZ_sub, coeffZ_monomial_mul] at hn
  refine ⟨?_, ?_⟩
  · by_contra h
    rw [not_le] at h
    apply hn
    rw [hY_bot.2 n h, hg_bot.2 (n - (m - mg)) (by linarith), smul_zero, mul_zero, sub_zero]
  · by_contra h
    rw [not_lt] at h
    apply hn
    rcases eq_or_lt_of_le h with h1 | h1
    · subst h1
      rw [show m - (m - mg) = mg by ring, inv_mul_cancel_right₀ hu, sub_self]
    · rw [hY_top.2 n h1, hg_top.2 (n - (m - mg)) (by linarith), smul_zero, mul_zero, sub_zero]

/-- Every left ideal of a skew Laurent polynomial ring over a division ring is principal. -/
theorem isPrincipal (J : Ideal (SkewMonoidAlgebra K (Multiplicative ℤ))) : J.IsPrincipal := by
  classical
  by_cases hJ : J = ⊥
  · exact ⟨0, by rw [hJ]; simp⟩
  obtain ⟨Y₀, hY₀, hY₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
  obtain ⟨l₀, hl₀⟩ := exists_isBot hY₀ne
  obtain ⟨m₀, hm₀⟩ := exists_isTop hY₀ne
  have hex : ∃ w : ℕ, ∃ g ∈ J, ∃ l m, IsBot g l ∧ IsTop g m ∧ (m - l).toNat = w :=
    ⟨_, Y₀, hY₀, l₀, m₀, hl₀, hm₀, rfl⟩
  obtain ⟨g, hgJ, lg, mg, hg_bot, hg_top, hgw⟩ := Nat.find_spec hex
  have hmin : ∀ Y ∈ J, ∀ l m, IsBot Y l → IsTop Y m → mg - lg ≤ m - l := by
    intro Y hY l m hl hm
    have h1 := Nat.find_min' hex ⟨Y, hY, l, m, hl, hm, rfl⟩
    rw [← hgw] at h1
    have h2 := hl.le_of_isTop hm
    have h3 := hg_bot.le_of_isTop hg_top
    omega
  have key : ∀ n : ℕ, ∀ Y ∈ J, ∀ l : ℤ, (∀ k, coeffZ Y k ≠ 0 → l ≤ k ∧ k < l + n) →
      Y ∈ Ideal.span {g} := by
    intro n
    induction n with
    | zero =>
      intro Y _ l h
      have : Y = 0 := ext_coeffZ fun k => by
        by_contra hk
        have := h k hk
        rw [coeffZ_zero] at hk
        omega
      rw [this]
      exact Submodule.zero_mem _
    | succ n ih =>
      intro Y hY l h
      by_cases hY0 : Y = 0
      · rw [hY0]
        exact Submodule.zero_mem _
      obtain ⟨l', hl'⟩ := exists_isBot hY0
      obtain ⟨m', hm'⟩ := exists_isTop hY0
      obtain ⟨c, hc⟩ := exists_reduce hg_bot hg_top hl' hm' (hmin Y hY l' m' hl' hm')
      have h1 : Y - monomial (m' - mg) c * g ∈ J := J.sub_mem hY (J.mul_mem_left _ hgJ)
      have h2 := ih _ h1 l' (fun k hk => by
        have := hc k hk
        have h3 := h m' hm'.1
        have h4 := h l' hl'.1
        push_cast at h3
        omega)
      have h5 : Y = (Y - monomial (m' - mg) c * g) + monomial (m' - mg) c * g := by
        rw [sub_add_cancel]
      rw [h5]
      exact Submodule.add_mem _ h2 (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
  refine ⟨g, le_antisymm (fun Y hY => ?_) ((Ideal.span_singleton_le_iff_mem J).mpr hgJ)⟩
  by_cases hY0 : Y = 0
  · rw [hY0]
    exact Submodule.zero_mem _
  obtain ⟨l', hl'⟩ := exists_isBot hY0
  obtain ⟨m', hm'⟩ := exists_isTop hY0
  refine key (m' - l' + 1).toNat Y hY l' (fun k hk => ?_)
  have h1 : l' ≤ k := by
    by_contra h
    exact hk (hl'.2 k (not_le.mp h))
  have h2 : k ≤ m' := by
    by_contra h
    exact hk (hm'.2 k (not_le.mp h))
  omega

/-- Skew Laurent polynomial rings over division rings are principal left ideal rings. -/
instance : IsPrincipalIdealRing (SkewMonoidAlgebra K (Multiplicative ℤ)) :=
  ⟨isPrincipal⟩

omit [MulSemiringAction (Multiplicative ℤ) K] in
/-- The top degree of `1` is `0`. -/
theorem isTop_one : IsTop (1 : SkewMonoidAlgebra K (Multiplicative ℤ)) 0 := by
  have h : (1 : SkewMonoidAlgebra K (Multiplicative ℤ)) = monomial 0 1 := rfl
  constructor
  · rw [h, coeffZ_monomial, if_pos rfl]
    exact one_ne_zero
  · intro n hn
    rw [h, coeffZ_monomial, if_neg (ne_of_lt hn)]

omit [MulSemiringAction (Multiplicative ℤ) K] in
/-- The bottom degree of `1` is `0`. -/
theorem isBot_one : IsBot (1 : SkewMonoidAlgebra K (Multiplicative ℤ)) 0 := by
  have h : (1 : SkewMonoidAlgebra K (Multiplicative ℤ)) = monomial 0 1 := rfl
  constructor
  · rw [h, coeffZ_monomial, if_pos rfl]
    exact one_ne_zero
  · intro n hn
    rw [h, coeffZ_monomial, if_neg (ne_of_gt hn)]

/-- A skew Laurent polynomial with a right inverse has a single degree. -/
theorem isTop_of_mul_eq_one {X Y : SkewMonoidAlgebra K (Multiplicative ℤ)} (h : X * Y = 1)
    {l : ℤ} (hl : IsBot X l) : IsTop X l := by
  have hX : X ≠ 0 := hl.ne_zero
  have hY : Y ≠ 0 := by
    rintro rfl
    rw [mul_zero] at h
    exact zero_ne_one h
  obtain ⟨m, hm⟩ := exists_isTop hX
  obtain ⟨l', hl'⟩ := exists_isBot hY
  obtain ⟨m', hm'⟩ := exists_isTop hY
  have h1 : m + m' = 0 := (h ▸ hm.mul hm').unique isTop_one
  have h2 : l + l' = 0 := (h ▸ hl.mul hl').unique isBot_one
  have h3 := hl.le_of_isTop hm
  have h4 := hl'.le_of_isTop hm'
  have : l = m := by omega
  rw [this]
  exact hm

/-- Two generators of the same left ideal have the same width: if `span {α} = span {β}` then
`top β - bot β = top α - bot α`. -/
theorem width_eq_of_span_eq {α β : SkewMonoidAlgebra K (Multiplicative ℤ)}
    (h : Ideal.span {α} = Ideal.span {β}) {la ma lb mb : ℤ} (hla : IsBot α la)
    (hma : IsTop α ma) (hlb : IsBot β lb) (hmb : IsTop β mb) : mb - lb = ma - la := by
  have h1 : α ∈ Ideal.span {β} := h ▸ Ideal.subset_span rfl
  have h2 : β ∈ Ideal.span {α} := h ▸ Ideal.subset_span rfl
  obtain ⟨X, hX⟩ := Ideal.mem_span_singleton'.mp h1
  obtain ⟨Y, hY⟩ := Ideal.mem_span_singleton'.mp h2
  have hXY : X * Y = 1 := by
    have h3 : (X * Y - 1) * α = 0 := by
      rw [sub_mul, one_mul, mul_assoc, hY, hX, sub_self]
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact sub_eq_zero.mp h4
    · exact absurd h4 hla.ne_zero
  have hX0 : X ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hXY
    exact zero_ne_one hXY
  obtain ⟨k, hk⟩ := exists_isBot hX0
  have hk' := isTop_of_mul_eq_one hXY hk
  have h5 : k + lb = la := (hX ▸ hk.mul hlb).unique hla
  have h6 : k + mb = ma := (hX ▸ hk'.mul hmb).unique hma
  omega

/-- Reducing from the top: a skew Laurent polynomial with coefficients in degrees from `lg - a`
to `mg + b - 1` differs by a left multiple of `g` from one with coefficients in degrees from
`lg - a` to `mg - 1`, where `lg` and `mg` are the bottom and top degrees of `g`. -/
theorem exists_sub_mul_top {g : SkewMonoidAlgebra K (Multiplicative ℤ)} {lg mg : ℤ}
    (hg_bot : IsBot g lg) (hg_top : IsTop g mg) (a b : ℕ)
    (Y : SkewMonoidAlgebra K (Multiplicative ℤ))
    (hY : ∀ n, coeffZ Y n ≠ 0 → lg - a ≤ n ∧ n < mg + b) :
    ∃ Q, ∀ n, coeffZ (Y - Q * g) n ≠ 0 → lg - a ≤ n ∧ n < mg := by
  induction b generalizing Y with
  | zero => exact ⟨0, by simpa using hY⟩
  | succ b ih =>
    have hu : ofAdd (b : ℤ) • coeffZ g mg ≠ 0 := smul_ne_zero_of_ne_zero _ hg_top.1
    set c : K := coeffZ Y (mg + b) * (ofAdd (b : ℤ) • coeffZ g mg)⁻¹ with hc
    have hY' : ∀ n, coeffZ (Y - monomial (b : ℤ) c * g) n ≠ 0 → lg - a ≤ n ∧ n < mg + b := by
      intro n hn
      rw [coeffZ_sub, coeffZ_monomial_mul] at hn
      refine ⟨?_, ?_⟩
      · by_contra hlt
        rw [not_le] at hlt
        apply hn
        have h1 : coeffZ Y n = 0 := by
          by_contra h1
          exact absurd (hY n h1).1 (not_le.mpr hlt)
        have h2 : coeffZ g (n - b) = 0 := hg_bot.2 _ (by omega)
        rw [h1, h2, smul_zero, mul_zero, sub_zero]
      · by_contra hge
        rw [not_lt] at hge
        apply hn
        rcases eq_or_lt_of_le hge with h1 | h1
        · rw [← h1, add_sub_cancel_right, hc, inv_mul_cancel_right₀ hu, sub_self]
        · have h2 : coeffZ Y n = 0 := by
            by_contra h2
            have := (hY n h2).2
            push_cast at this
            omega
          have h3 : coeffZ g (n - b) = 0 := hg_top.2 _ (by omega)
          rw [h2, h3, smul_zero, mul_zero, sub_zero]
    obtain ⟨Q, hQ⟩ := ih _ hY'
    refine ⟨Q + monomial (b : ℤ) c, fun n hn => hQ n ?_⟩
    rwa [add_mul, ← sub_sub, sub_right_comm] at hn

/-- Reducing from the bottom: a skew Laurent polynomial with coefficients in degrees from
`lg - a` to `mg - 1` differs by a left multiple of `g` from one with coefficients in degrees from
`lg` to `mg - 1`, where `lg` and `mg` are the bottom and top degrees of `g`. -/
theorem exists_sub_mul_bot {g : SkewMonoidAlgebra K (Multiplicative ℤ)} {lg mg : ℤ}
    (hg_bot : IsBot g lg) (hg_top : IsTop g mg) (a : ℕ)
    (Y : SkewMonoidAlgebra K (Multiplicative ℤ))
    (hY : ∀ n, coeffZ Y n ≠ 0 → lg - a ≤ n ∧ n < mg) :
    ∃ Q, ∀ n, coeffZ (Y - Q * g) n ≠ 0 → lg ≤ n ∧ n < mg := by
  induction a generalizing Y with
  | zero => exact ⟨0, by simpa using hY⟩
  | succ a ih =>
    have hu : ofAdd (-(a : ℤ) - 1) • coeffZ g lg ≠ 0 := smul_ne_zero_of_ne_zero _ hg_bot.1
    set c : K := coeffZ Y (lg - a - 1) * (ofAdd (-(a : ℤ) - 1) • coeffZ g lg)⁻¹ with hc
    have hY' : ∀ n, coeffZ (Y - monomial (-(a : ℤ) - 1) c * g) n ≠ 0 → lg - a ≤ n ∧ n < mg := by
      intro n hn
      rw [coeffZ_sub, coeffZ_monomial_mul] at hn
      refine ⟨?_, ?_⟩
      · by_contra hlt
        rw [not_le] at hlt
        apply hn
        rcases eq_or_lt_of_le (show n ≤ lg - a - 1 by omega) with h1 | h1
        · have h4 : n - (-(a : ℤ) - 1) = lg := by omega
          rw [h4, h1, hc, inv_mul_cancel_right₀ hu, sub_self]
        · have h2 : coeffZ Y n = 0 := by
            by_contra h2
            have := (hY n h2).1
            push_cast at this
            omega
          have h3 : coeffZ g (n - (-(a : ℤ) - 1)) = 0 := hg_bot.2 _ (by omega)
          rw [h2, h3, smul_zero, mul_zero, sub_zero]
      · by_contra hge
        rw [not_lt] at hge
        apply hn
        have h1 : coeffZ Y n = 0 := by
          by_contra h1
          exact absurd (hY n h1).2 (not_lt.mpr hge)
        have h2 : coeffZ g (n - (-(a : ℤ) - 1)) = 0 := hg_top.2 _ (by omega)
        rw [h1, h2, smul_zero, mul_zero, sub_zero]
    obtain ⟨Q, hQ⟩ := ih _ hY'
    refine ⟨Q + monomial (-(a : ℤ) - 1) c, fun n hn => hQ n ?_⟩
    rwa [add_mul, ← sub_sub, sub_right_comm] at hn

omit [MulSemiringAction (Multiplicative ℤ) K] in
/-- The coefficients of a skew Laurent polynomial vanish outside a bounded range of degrees. -/
theorem exists_bounds (Y : SkewMonoidAlgebra K (Multiplicative ℤ)) (lg mg : ℤ) :
    ∃ a b : ℕ, ∀ n, coeffZ Y n ≠ 0 → lg - a ≤ n ∧ n < mg + b := by
  by_cases hY : Y = 0
  · exact ⟨0, 0, fun n hn => absurd (by rw [hY, coeffZ_zero]) hn⟩
  obtain ⟨l, hl⟩ := exists_isBot hY
  obtain ⟨m, hm⟩ := exists_isTop hY
  refine ⟨(lg - l).toNat, (m + 1 - mg).toNat, fun n hn => ⟨?_, ?_⟩⟩
  · by_contra h
    apply hn
    apply hl.2
    have := Int.self_le_toNat (lg - l)
    omega
  · by_contra h
    apply hn
    apply hm.2
    have := Int.self_le_toNat (m + 1 - mg)
    omega

/-- Left division with remainder in a skew Laurent polynomial ring over a division ring: modulo
the left multiples of `g`, every element is congruent to one with coefficients only in degrees
from the bottom degree `lg` of `g` up to, but not including, its top degree `mg`. -/
theorem exists_div_rem {g : SkewMonoidAlgebra K (Multiplicative ℤ)} {lg mg : ℤ}
    (hg_bot : IsBot g lg) (hg_top : IsTop g mg) (Y : SkewMonoidAlgebra K (Multiplicative ℤ)) :
    ∃ Q Rem, Y = Q * g + Rem ∧ ∀ n, coeffZ Rem n ≠ 0 → lg ≤ n ∧ n < mg := by
  obtain ⟨a, b, hab⟩ := exists_bounds Y lg mg
  obtain ⟨Q₁, hQ₁⟩ := exists_sub_mul_top hg_bot hg_top a b Y hab
  obtain ⟨Q₂, hQ₂⟩ := exists_sub_mul_bot hg_bot hg_top a _ hQ₁
  refine ⟨Q₁ + Q₂, Y - Q₁ * g - Q₂ * g, ?_, hQ₂⟩
  rw [add_mul]
  abel

omit [MulSemiringAction (Multiplicative ℤ) K] in
/-- Coefficients of a finite sum. -/
theorem coeffZ_finset_sum {ι : Type*} (s : Finset ι)
    (X : ι → SkewMonoidAlgebra K (Multiplicative ℤ)) (n : ℤ) :
    coeffZ (∑ i ∈ s, X i) n = ∑ i ∈ s, coeffZ (X i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffZ_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, coeffZ_add, ih]

/-- Left multiplication by a nonzero monomial does not change the left ideal generated. -/
theorem span_singleton_monomial_mul (k : ℤ) {a : K} (ha : a ≠ 0)
    (Y : SkewMonoidAlgebra K (Multiplicative ℤ)) :
    Ideal.span {monomial k a * Y} = Ideal.span {Y} := by
  apply le_antisymm
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    have hu : ofAdd (-k) • a ≠ 0 := smul_ne_zero_of_ne_zero _ ha
    have h1 : monomial (-k) (ofAdd (-k) • a)⁻¹ * (monomial k a * Y) = Y := by
      rw [← mul_assoc, monomial, monomial, single_mul_single, inv_mul_cancel₀ hu, ← ofAdd_add,
        neg_add_cancel]
      exact one_mul Y
    have h2 := Ideal.mul_mem_left (Ideal.span {monomial k a * Y})
      (monomial (-k) (ofAdd (-k) • a)⁻¹) (Ideal.subset_span (Set.mem_singleton _))
    rwa [h1] at h2

/-- Left multiplication by a nonzero monomial `a L ^ k` shifts the bottom degree by `k`. -/
theorem IsBot.monomial_mul {Y : SkewMonoidAlgebra K (Multiplicative ℤ)} {l : ℤ} (hY : IsBot Y l)
    (k : ℤ) {a : K} (ha : a ≠ 0) : IsBot (monomial k a * Y) (k + l) := by
  constructor
  · rw [coeffZ_monomial_mul, add_sub_cancel_left]
    exact mul_ne_zero ha (smul_ne_zero_of_ne_zero _ hY.1)
  · intro n hn
    rw [coeffZ_monomial_mul, hY.2 _ (by omega), smul_zero, mul_zero]

/-- Left multiplication by a nonzero monomial `a L ^ k` shifts the top degree by `k`. -/
theorem IsTop.monomial_mul {Y : SkewMonoidAlgebra K (Multiplicative ℤ)} {m : ℤ} (hY : IsTop Y m)
    (k : ℤ) {a : K} (ha : a ≠ 0) : IsTop (monomial k a * Y) (k + m) := by
  constructor
  · rw [coeffZ_monomial_mul, add_sub_cancel_left]
    exact mul_ne_zero ha (smul_ne_zero_of_ne_zero _ hY.1)
  · intro n hn
    rw [coeffZ_monomial_mul, hY.2 _ (by omega), smul_zero, mul_zero]

omit [MulSemiringAction (Multiplicative ℤ) K] in
/-- A skew Laurent polynomial whose bottom and top degrees agree is a monomial. -/
theorem eq_monomial_of_isBot_of_isTop {X : SkewMonoidAlgebra K (Multiplicative ℤ)} {k : ℤ}
    (hb : IsBot X k) (ht : IsTop X k) : X = monomial k (coeffZ X k) := by
  apply ext_coeffZ
  intro n
  rw [coeffZ_monomial]
  rcases lt_trichotomy n k with h | h | h
  · rw [if_neg (ne_of_gt h), hb.2 n h]
  · rw [if_pos h.symm, h]
  · rw [if_neg (ne_of_lt h), ht.2 n h]

end SkewLaurent
