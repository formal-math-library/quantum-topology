import Mathlib.Algebra.Algebra.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.IntervalCases

/-!
# Interpolation of jets on circles by trigonometric polynomials

Monomials of degree at most `13` in `cos` and `sin` take prescribed derivatives of orders at
most three at up to six points of a family of circles.
-/

noncomputable section

open Real Finset
open scoped ContDiff

namespace Canon

/-- The monomial `cosᵃ sinᵇ` of period one. -/
def trigMonomial (a : ℕ × ℕ) (t : ℝ) : ℝ := cos (2 * π * t) ^ a.1 * sin (2 * π * t) ^ a.2

lemma contDiff_trigMonomial (a : ℕ × ℕ) : ContDiff ℝ ∞ (trigMonomial a) := by
  unfold trigMonomial
  fun_prop

lemma periodic_trigMonomial (a : ℕ × ℕ) : Function.Periodic (trigMonomial a) 1 := fun t => by
  simp [trigMonomial, mul_add]

/-- The index set of the monomials used: both exponents at most `13`. -/
abbrev TrigIndex : Type := Fin 14 × Fin 14

/-- The exponents of an index. -/
def TrigIndex.exponents (a : TrigIndex) : ℕ × ℕ := (a.1, a.2)

/-- The trigonometric polynomials of degree at most `n`. -/
def trigSpan (n : ℕ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ (trigMonomial '' {a | a.1 + a.2 ≤ n})

lemma trigMonomial_mem {a : ℕ × ℕ} {n : ℕ} (h : a.1 + a.2 ≤ n) : trigMonomial a ∈ trigSpan n :=
  Submodule.subset_span ⟨a, h, rfl⟩

lemma mul_mem_trigSpan {f g : ℝ → ℝ} {n k : ℕ} (hf : f ∈ trigSpan n) (hg : g ∈ trigSpan k) :
    f * g ∈ trigSpan (n + k) := by
  have h := Submodule.mul_mem_mul hf hg
  rw [trigSpan, trigSpan, Submodule.span_mul_span] at h
  refine Submodule.span_le.2 ?_ h
  rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨c, hc, rfl⟩, rfl⟩
  have : trigMonomial a * trigMonomial c = trigMonomial (a.1 + c.1, a.2 + c.2) := by
    funext t
    simp only [trigMonomial, Pi.mul_apply, pow_add]
    ring
  show trigMonomial a * trigMonomial c ∈ trigSpan (n + k)
  rw [this]
  refine trigMonomial_mem ?_
  change a.1 + a.2 ≤ n at ha
  change c.1 + c.2 ≤ k at hc
  omega

lemma pow_mem_trigSpan {f : ℝ → ℝ} {n : ℕ} (hf : f ∈ trigSpan n) (r : ℕ) :
    f ^ r ∈ trigSpan (r * n) := by
  induction r with
  | zero =>
    rw [pow_zero, Nat.zero_mul]
    have : (1 : ℝ → ℝ) = trigMonomial (0, 0) := funext fun t => by simp [trigMonomial]
    exact this ▸ trigMonomial_mem le_rfl
  | succ r ih => rw [pow_succ, Nat.succ_mul]; exact mul_mem_trigSpan ih hf

lemma trigSpan_mono {n k : ℕ} (h : n ≤ k) : trigSpan n ≤ trigSpan k :=
  Submodule.span_mono (Set.image_mono fun a (ha : a.1 + a.2 ≤ n) => ha.trans h)

lemma contDiff_of_mem_trigSpan {f : ℝ → ℝ} {n : ℕ} (hf : f ∈ trigSpan n) : ContDiff ℝ ∞ f := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨a, -, rfl⟩ := h
    exact contDiff_trigMonomial a
  | zero => exact contDiff_const
  | add f g _ _ hf hg => exact hf.add hg
  | smul c f _ hf => exact hf.const_smul c

/-- `sin (2π (t - s))`. -/
def sinFrom (s t : ℝ) : ℝ := sin (2 * π * (t - s))

/-- `1 - cos (2π (t - s))`, which vanishes to second order exactly at `s` modulo one. -/
def versineFrom (s t : ℝ) : ℝ := 1 - cos (2 * π * (t - s))

lemma sinFrom_mem (s : ℝ) : sinFrom s ∈ trigSpan 1 := by
  have : sinFrom s = cos (2 * π * s) • trigMonomial (0, 1) +
      (-sin (2 * π * s)) • trigMonomial (1, 0) := funext fun t => by
    simp only [sinFrom, mul_sub, sin_sub, trigMonomial, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      pow_one, pow_zero, mul_one, one_mul]
    ring
  rw [this]
  exact add_mem (Submodule.smul_mem _ _ (trigMonomial_mem le_rfl))
    (Submodule.smul_mem _ _ (trigMonomial_mem le_rfl))

lemma versineFrom_mem (s : ℝ) : versineFrom s ∈ trigSpan 1 := by
  have : versineFrom s = trigMonomial (0, 0) + (-cos (2 * π * s)) • trigMonomial (1, 0) +
      (-sin (2 * π * s)) • trigMonomial (0, 1) := funext fun t => by
    simp only [versineFrom, mul_sub, cos_sub, trigMonomial, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, pow_one, pow_zero, mul_one, one_mul]
    ring
  rw [this]
  exact add_mem (add_mem (trigMonomial_mem (Nat.zero_le _))
    (Submodule.smul_mem _ _ (trigMonomial_mem le_rfl)))
    (Submodule.smul_mem _ _ (trigMonomial_mem le_rfl))

section Flat

variable {f g : ℝ → ℝ} {t : ℝ}

/-- `f` and its first derivatives, `k` in all, vanish at `t`. -/
def IsFlatAt (k : ℕ) (f : ℝ → ℝ) (t : ℝ) : Prop := ∀ j < k, iteratedDeriv j f t = 0

lemma IsFlatAt.derivative {k : ℕ} (h : IsFlatAt (k + 1) f t) : IsFlatAt k (deriv f) t := fun j hj => by
  rw [← iteratedDeriv_succ']
  exact h (j + 1) (by omega)

lemma contDiff_deriv_top (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  (contDiff_infty_iff_deriv.1 hf).2

lemma iteratedDeriv_succ_mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (n : ℕ) :
    iteratedDeriv (n + 1) (f * g) t =
      iteratedDeriv n (deriv f * g) t + iteratedDeriv n (f * deriv g) t := by
  rw [iteratedDeriv_succ', show deriv (f * g) = deriv f * g + f * deriv g from funext fun u =>
    deriv_mul (hf.differentiable (by simp) u) (hg.differentiable (by simp) u)]
  exact iteratedDeriv_add
    (((contDiff_deriv_top hf).mul hg).of_le (mod_cast le_top)).contDiffAt
    ((hf.mul (contDiff_deriv_top hg)).of_le (mod_cast le_top)).contDiffAt

lemma IsFlatAt.mul {a b : ℕ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (ha : IsFlatAt a f t) (hb : IsFlatAt b g t) : IsFlatAt (a + b) (f * g) t := by
  intro n
  induction n generalizing f g a b with
  | zero =>
    intro hn
    rcases Nat.eq_zero_or_pos a with rfl | h
    · have := hb 0 (by omega)
      simp_all
    · have := ha 0 h
      simp_all
  | succ n ih =>
    intro hn
    rw [iteratedDeriv_succ_mul hf hg]
    have h₁ : iteratedDeriv n (deriv f * g) t = 0 := by
      rcases a with _ | a
      · exact ih (contDiff_deriv_top hf) hg (a := 0) (fun j hj => absurd hj (Nat.not_lt_zero j)) hb
          (by omega)
      · exact ih (contDiff_deriv_top hf) hg ha.derivative hb (by omega)
    have h₂ : iteratedDeriv n (f * deriv g) t = 0 := by
      rcases b with _ | b
      · exact ih hf (contDiff_deriv_top hg) ha (b := 0) (fun j hj => absurd hj (Nat.not_lt_zero j))
          (by omega)
      · exact ih hf (contDiff_deriv_top hg) ha hb.derivative (by omega)
    rw [h₁, h₂, add_zero]

lemma IsFlatAt.iteratedDeriv_mul {n : ℕ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : IsFlatAt n g t) : iteratedDeriv n (f * g) t = f t * iteratedDeriv n g t := by
  induction n generalizing g with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ_mul hf hg,
      IsFlatAt.mul (a := 0) (contDiff_deriv_top hf) hg
        (fun j hj => absurd hj (Nat.not_lt_zero j)) h n (by omega),
      ih (contDiff_deriv_top hg) h.derivative, zero_add, iteratedDeriv_succ']

lemma IsFlatAt.iteratedDeriv_mul_of_zero {n : ℕ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hf₀ : f t = 0) (h : IsFlatAt n g t) :
    iteratedDeriv (n + 1) (f * g) t = (n + 1) * deriv f t * iteratedDeriv n g t := by
  induction n generalizing g with
  | zero =>
    rw [iteratedDeriv_succ_mul hf hg]
    simp [hf₀]
  | succ n ih =>
    rw [iteratedDeriv_succ_mul hf hg, h.iteratedDeriv_mul (contDiff_deriv_top hf) hg,
      ih (contDiff_deriv_top hg) h.derivative, ← iteratedDeriv_succ']
    push_cast
    ring

lemma contDiff_sinFrom (s : ℝ) : ContDiff ℝ ∞ (sinFrom s) := contDiff_of_mem_trigSpan (sinFrom_mem s)

lemma deriv_sinFrom_self (s : ℝ) : deriv (sinFrom s) s = 2 * π := by
  have : HasDerivAt (sinFrom s) (cos (2 * π * (s - s)) * (2 * π * 1)) s :=
    (((hasDerivAt_id s).sub_const s).const_mul (2 * π)).sin
  simpa using this.deriv

lemma isFlat_sinFrom_pow (s : ℝ) : ∀ r : ℕ,
    IsFlatAt r (sinFrom s ^ r) s ∧ iteratedDeriv r (sinFrom s ^ r) s ≠ 0
  | 0 => ⟨fun j hj => absurd hj (Nat.not_lt_zero j), by simp⟩
  | r + 1 => by
    obtain ⟨h₁, h₂⟩ := isFlat_sinFrom_pow s r
    have hr : ContDiff ℝ ∞ (sinFrom s ^ r) :=
      contDiff_of_mem_trigSpan (pow_mem_trigSpan (sinFrom_mem s) r)
    have h₀ : sinFrom s s = 0 := by simp [sinFrom]
    rw [pow_succ', h₁.iteratedDeriv_mul_of_zero (contDiff_sinFrom s) hr h₀, deriv_sinFrom_self]
    refine ⟨?_, mul_ne_zero (mul_ne_zero (by positivity) (by positivity)) h₂⟩
    rw [Nat.add_comm r 1]
    exact IsFlatAt.mul (contDiff_sinFrom s) hr (fun j hj => by
      obtain rfl : j = 0 := by omega
      simpa using h₀) h₁

lemma isFlat_versineFrom_sq {s t : ℝ} (h : ∃ k : ℤ, t = s + k) :
    IsFlatAt 4 (versineFrom s * versineFrom s) t := by
  obtain ⟨k, rfl⟩ := h
  have hc := contDiff_of_mem_trigSpan (versineFrom_mem s)
  have hflat : IsFlatAt 2 (versineFrom s) (s + k) := by
    intro j hj
    interval_cases j
    · simp [versineFrom, show 2 * π * (k : ℝ) = (k : ℝ) * (2 * π) by ring, cos_int_mul_two_pi]
    · rw [iteratedDeriv_one]
      have : HasDerivAt (versineFrom s) (-(-sin (2 * π * (s + k - s)) * (2 * π * 1))) (s + k) :=
        ((((hasDerivAt_id _).sub_const s).const_mul (2 * π)).cos).const_sub 1
      rw [this.deriv]
      have : sin (2 * π * (k : ℝ)) = 0 := by
        rw [show 2 * π * (k : ℝ) = ((2 * k : ℤ) : ℝ) * π by push_cast; ring]
        exact sin_int_mul_pi _
      simp [this]
  exact hflat.mul hc hc hflat

lemma versineFrom_ne_zero {s t : ℝ} (h : ¬ ∃ k : ℤ, t = s + k) : versineFrom s t ≠ 0 := by
  intro h0
  obtain ⟨k, hk⟩ := (cos_eq_one_iff _).1 (sub_eq_zero.1 h0).symm
  refine h ⟨k, ?_⟩
  have : (k : ℝ) = t - s := mul_right_cancel₀ (b := 2 * π) (by positivity) (by linarith)
  linarith

end Flat

variable {m k : ℕ}

/-- The `r`th derivative at `t` of the trigonometric polynomials with coefficients `p` on circle
`i`. -/
def trigDeriv {E : Type*} [AddCommGroup E] [Module ℝ E] (r : ℕ) (p : Fin m → TrigIndex → E)
    (i : Fin m) (t : ℝ) : E :=
  ∑ a, iteratedDeriv r (trigMonomial a.exponents) t • p i a

/-- The derivatives of orders at most three at finitely many points, as a linear map of the
coefficients. -/
def trigJets (i : Fin k → Fin m) (t : Fin k → ℝ) :
    (Fin m → TrigIndex → ℝ) →ₗ[ℝ] Fin k → Fin 4 → ℝ where
  toFun p l r := trigDeriv r p (i l) (t l)
  map_add' p q := by ext l r; simp [trigDeriv, mul_add, Finset.sum_add_distrib]
  map_smul' c p := by ext l r; simp [trigDeriv, Finset.mul_sum, mul_left_comm]

/-- Derivatives of orders at most three at six or fewer points can be prescribed. -/
theorem trigJets_surjective (hk : k ≤ 6) (i : Fin k → Fin m) (t : Fin k → ℝ)
    (hne : ∀ l l', l ≠ l' → ¬ (i l = i l' ∧ ∃ n : ℤ, t l' = t l + n)) :
    Function.Surjective (trigJets i t) := by
  classical
  -- the jets of a polynomial on one circle are attained
  have hmem : ∀ j f, f ∈ trigSpan 13 → (fun l (r : Fin 4) =>
      if i l = j then iteratedDeriv r f (t l) else 0) ∈ LinearMap.range (trigJets i t) := by
    intro j f hf
    induction hf using Submodule.span_induction with
    | mem f h =>
      obtain ⟨⟨a, c⟩, hac, rfl⟩ := h
      change a + c ≤ 13 at hac
      refine ⟨Pi.single j (Pi.single (⟨a, by omega⟩, ⟨c, by omega⟩) 1), ?_⟩
      ext l r
      by_cases hl : i l = j
      · simp [trigJets, trigDeriv, TrigIndex.exponents, hl, Pi.single_apply]
      · simp [trigJets, trigDeriv, hl]
    | zero =>
      refine ⟨0, ?_⟩
      ext l r
      simp
    | add f g hf hg h₁ h₂ =>
      convert add_mem h₁ h₂ using 1
      ext l r
      by_cases hl : i l = j <;> simp [hl,
        iteratedDeriv_add ((contDiff_of_mem_trigSpan hf).of_le (mod_cast le_top)).contDiffAt
          ((contDiff_of_mem_trigSpan hg).of_le (mod_cast le_top)).contDiffAt]
    | smul c f hf h =>
      convert Submodule.smul_mem _ c h using 1
      ext l r
      by_cases hl : i l = j <;> simp [hl]
  rw [← LinearMap.range_eq_top, eq_top_iff]
  -- hence, from the highest order down, so is every unit vector
  suffices key : ∀ (n : ℕ) (j : Fin k) (r : Fin 4), 4 ≤ (r : ℕ) + n →
      Pi.single j (Pi.single r (1 : ℝ)) ∈ LinearMap.range (trigJets i t) by
    intro J _
    have : J = ∑ j, ∑ r, J j r • Pi.single j (Pi.single r (1 : ℝ)) := by
      ext l r
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single l (fun c _ hc => by simp [Ne.symm hc]) (by simp),
        Finset.sum_eq_single r (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
      simp
    rw [this]
    exact sum_mem fun j _ => sum_mem fun r _ => Submodule.smul_mem _ _ (key 4 j r (by omega))
  intro n
  induction n with
  | zero => intro j r h; omega
  | succ n ih =>
    intro j r hr
    rcases le_or_gt 4 ((r : ℕ) + n) with h | h
    · exact ih j r h
    let S := univ.filter fun l => l ≠ j ∧ i l = i j
    let w : ℝ → ℝ := ∏ l ∈ S, versineFrom (t l) * versineFrom (t l)
    let f : ℝ → ℝ := w * sinFrom (t j) ^ (r : ℕ)
    have hwdeg : ∀ T : Finset (Fin k),
        (∏ l ∈ T, versineFrom (t l) * versineFrom (t l)) ∈ trigSpan (T.card * 2) := fun T => by
      induction T using Finset.induction_on with
      | empty => simpa using pow_mem_trigSpan (sinFrom_mem 0) 0
      | insert a T ha ihT =>
        rw [prod_insert ha, card_insert_of_notMem ha,
          show (T.card + 1) * 2 = 1 + 1 + T.card * 2 by omega]
        exact mul_mem_trigSpan (mul_mem_trigSpan (versineFrom_mem _) (versineFrom_mem _)) ihT
    have hcard : S.card ≤ 5 := by
      have hsub : S ⊆ univ.erase j := fun l hl =>
        mem_erase.2 ⟨(mem_filter.1 hl).2.1, mem_univ _⟩
      have := card_le_card hsub
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this
      omega
    have hf : f ∈ trigSpan 13 := trigSpan_mono (by omega)
      (mul_mem_trigSpan (hwdeg S) (pow_mem_trigSpan (sinFrom_mem _) _))
    have hw := contDiff_of_mem_trigSpan (hwdeg S)
    have hs := contDiff_of_mem_trigSpan (pow_mem_trigSpan (sinFrom_mem (t j)) (r : ℕ))
    set v : Fin k → Fin 4 → ℝ := fun l r' => if i l = i j then iteratedDeriv r' f (t l) else 0
    have hv₀ : ∀ l ≠ j, ∀ r' : Fin 4, v l r' = 0 := by
      intro l hl r'
      by_cases hi : i l = i j
      · simp only [v, hi, if_true]
        have hflat : IsFlatAt (4 + 0) f (t l) := by
          have hlS : l ∈ S := by simp [S, hl, hi]
          have he : f = versineFrom (t l) * versineFrom (t l) *
              ((∏ l' ∈ S.erase l, versineFrom (t l') * versineFrom (t l')) *
                sinFrom (t j) ^ (r : ℕ)) := by
            rw [← mul_assoc, mul_prod_erase S (fun l' => versineFrom (t l') * versineFrom (t l')) hlS]
          rw [he]
          exact IsFlatAt.mul
            ((contDiff_of_mem_trigSpan (versineFrom_mem _)).mul
              (contDiff_of_mem_trigSpan (versineFrom_mem _)))
            ((contDiff_of_mem_trigSpan (hwdeg _)).mul hs)
            (isFlat_versineFrom_sq ⟨0, by simp⟩) fun q hq => absurd hq (Nat.not_lt_zero q)
        exact hflat r' r'.2
      · simp [v, hi]
    obtain ⟨hlow, hne₀⟩ := isFlat_sinFrom_pow (t j) r
    have hv₁ : ∀ r' < r, v j r' = 0 := fun r' hr' => by
      simp only [v, if_true]
      exact IsFlatAt.mul (a := 0) hw hs (fun q hq => absurd hq (Nat.not_lt_zero q)) hlow _
        (by simpa using hr')
    have hv₂ : v j r ≠ 0 := by
      simp only [v, if_true]
      rw [hlow.iteratedDeriv_mul hw hs]
      refine mul_ne_zero ?_ hne₀
      rw [Finset.prod_apply]
      refine prod_ne_zero_iff.2 fun l hl => ?_
      obtain ⟨-, hlj, hi⟩ := mem_filter.1 hl
      have := versineFrom_ne_zero fun hex => hne l j hlj ⟨hi, hex⟩
      exact mul_ne_zero this this
    have hsplit : v j r • (Pi.single j (Pi.single r 1) : Fin k → Fin 4 → ℝ) =
        v - ∑ r' ∈ univ.filter (r < ·),
          v j r' • (Pi.single j (Pi.single r' 1) : Fin k → Fin 4 → ℝ) := by
      ext l r'
      rcases eq_or_ne l j with rfl | hl
      · rcases lt_trichotomy r' r with h' | rfl | h'
        · simp [Finset.sum_apply, Pi.single_apply, hv₁ r' h', h'.ne, h'.not_gt]
        · simp [Finset.sum_apply, Pi.single_apply]
        · simp [Finset.sum_apply, Pi.single_apply, h'.ne', h']
      · simp [Finset.sum_apply, hl, hv₀ l hl r']
    refine (Submodule.smul_mem_iff _ hv₂).1 (hsplit ▸ sub_mem (hmem (i j) f hf) (sum_mem ?_))
    intro r' hr'
    have : (r : ℕ) < r' := (mem_filter.1 hr').2
    exact Submodule.smul_mem _ _ (ih j r' (by omega))

end Canon
