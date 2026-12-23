/-
The calculus of pointwise jets of functions on the torus.
-/
import Canon.Lemmas.Parabolic.Torus.Quasilinear.System

/-!
# Pointwise jets

`Parabolic.jet k f x` is the sum of `|∂^l f x|` over the partial derivatives up to order `k`. This
file proves how it behaves under sums, products and further derivatives, and in particular the
two estimates for a product with a single factor of high order:

* `Parabolic.jet_mul_le`: for `k ≤ 2 j + 1`, the jet of order `k` of `f * h` is at most a multiple
  of `jet j f * jet k h + jet k f * jet j h`;
* `Parabolic.abs_pdl_mul_sub_le`: for `|l| ≤ k ≤ 2 j + 1`, the commutator `∂^l (f h) - f ∂^l h`
  is at most a multiple of `jet j f * jet (k - 1) h + jet k f * jet j h`.
-/

open scoped ContDiff Topology
open Finset

noncomputable section

namespace Parabolic

variable {d : ℕ}

/-! ### Elementary properties -/

/-- Jets are non-negative. -/
theorem jet_nonneg (k : ℕ) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : 0 ≤ jet k f x := by
  induction k generalizing f with
  | zero => exact abs_nonneg _
  | succ k ih => exact add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun i _ => ih _)

/-- A jet bounds the value. -/
theorem abs_le_jet (k : ℕ) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : |f x| ≤ jet k f x := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => jet_nonneg _ _ _)

/-- Jets increase with the order, one step. -/
theorem jet_le_succ (k : ℕ) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    jet k f x ≤ jet (k + 1) f x := by
  induction k generalizing f with
  | zero => exact abs_le_jet 1 f x
  | succ k ih => exact add_le_add le_rfl (Finset.sum_le_sum fun i _ => ih _)

/-- Jets increase with the order. -/
theorem jet_mono {j k : ℕ} (h : j ≤ k) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    jet j f x ≤ jet k f x := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (jet_le_succ _ _ _)

/-- The jets of the first derivatives add up to less than the jet of one order more. -/
theorem sum_jet_pd_le (k : ℕ) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    ∑ i, jet k (pd i f) x ≤ jet (k + 1) f x :=
  le_add_of_nonneg_left (abs_nonneg _)

/-- The jet of a derivative is at most the jet of one order more. -/
theorem jet_pd_le (k : ℕ) (i : Fin d) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    jet k (pd i f) x ≤ jet (k + 1) f x :=
  (Finset.single_le_sum (f := fun j => jet k (pd j f) x) (fun _ _ => jet_nonneg _ _ _)
    (Finset.mem_univ i)).trans (sum_jet_pd_le k f x)

/-- The jet of an iterated derivative. -/
theorem jet_pdl_le (k : ℕ) (l : List (Fin d)) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    jet k (pdl l f) x ≤ jet (k + l.length) f x := by
  induction l generalizing k with
  | nil => exact le_rfl
  | cons i l ih =>
    refine (jet_pd_le k i _ x).trans ((ih (k + 1)).trans (le_of_eq ?_))
    rw [List.length_cons, Nat.add_right_comm, ← Nat.add_assoc]

/-- A jet bounds every derivative up to its order. -/
theorem abs_pdl_le_jet {k : ℕ} {l : List (Fin d)} (hl : l.length ≤ k) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : |pdl l f x| ≤ jet k f x :=
  (jet_pdl_le 0 l f x).trans (jet_mono (by omega) f x)

/-- The jet of the zero function. -/
@[simp] theorem jet_zero_fun (k : ℕ) (x : Fin d → ℝ) :
    jet k (0 : (Fin d → ℝ) → ℝ) x = 0 := by
  induction k with
  | zero => simp [jet]
  | succ k ih => simp [jet, ih]

/-- The jet of a constant function is the absolute value of the constant. -/
@[simp] theorem jet_const (k : ℕ) (c : ℝ) (x : Fin d → ℝ) :
    jet k (fun _ => c) x = |c| := by
  have h : ∀ i : Fin d, pd i (fun _ => c) = (0 : (Fin d → ℝ) → ℝ) := fun i => by
    funext y
    simp [pd]
  cases k with
  | zero => rfl
  | succ k => simp [jet, h]

/-- Jets are subadditive. -/
theorem jet_add_le (k : ℕ) {f g : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (x : Fin d → ℝ) : jet k (f + g) x ≤ jet k f x + jet k g x := by
  induction k generalizing f g with
  | zero => exact abs_add_le _ _
  | succ k ih =>
    simp only [jet, pd_add hf hg]
    refine le_trans (add_le_add (abs_add_le _ _)
      (Finset.sum_le_sum fun i _ => ih (contDiff_pd hf i) (contDiff_pd hg i))) ?_
    rw [Finset.sum_add_distrib]
    exact (add_add_add_comm _ _ _ _).le

/-- The jet of a constant multiple. -/
theorem jet_smul (k : ℕ) {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) (x : Fin d → ℝ) :
    jet k (c • f) x = |c| * jet k f x := by
  induction k generalizing f with
  | zero => simp [jet, abs_mul]
  | succ k ih =>
    simp only [jet, pd_smul hf, ih (contDiff_pd hf _)]
    simp [abs_mul, mul_add, Finset.mul_sum]

/-- The jet of a negative. -/
theorem jet_neg (k : ℕ) {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (x : Fin d → ℝ) :
    jet k (-f) x = jet k f x := by
  rw [← neg_one_smul ℝ f, jet_smul k hf]
  simp

/-- The jet of a difference. -/
theorem jet_sub_le (k : ℕ) {f g : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (x : Fin d → ℝ) : jet k (f - g) x ≤ jet k f x + jet k g x := by
  rw [sub_eq_add_neg, ← jet_neg k hg x]
  exact jet_add_le k hf hg.neg x

/-- A finite sum of smooth functions is smooth. -/
theorem contDiff_finset_sum {κ : Type*} (S : Finset κ) {f : κ → (Fin d → ℝ) → ℝ}
    (hf : ∀ a ∈ S, ContDiff ℝ ∞ (f a)) : ContDiff ℝ ∞ (∑ a ∈ S, f a) := by
  rw [show (∑ a ∈ S, f a) = fun y => ∑ a ∈ S, f a y from funext fun y => Finset.sum_apply y S f]
  exact ContDiff.sum hf

/-- The jet of a finite sum. -/
theorem jet_sum_le (k : ℕ) {κ : Type*} (S : Finset κ) {f : κ → (Fin d → ℝ) → ℝ}
    (hf : ∀ a ∈ S, ContDiff ℝ ∞ (f a)) (x : Fin d → ℝ) :
    jet k (∑ a ∈ S, f a) x ≤ ∑ a ∈ S, jet k (f a) x := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hS : ∀ b ∈ S, ContDiff ℝ ∞ (f b) := fun b hb => hf b (Finset.mem_insert_of_mem hb)
    exact (jet_add_le k (hf a (Finset.mem_insert_self a S)) (contDiff_finset_sum S hS) x).trans
      (add_le_add le_rfl (ih hS))

/-- The jet of a smooth function is continuous. -/
theorem continuous_jet (k : ℕ) {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) :
    Continuous (jet k f) := by
  induction k generalizing f with
  | zero => exact hf.continuous.abs
  | succ k ih =>
    exact hf.continuous.abs.add (continuous_finsetSum _ fun i _ => ih (contDiff_pd hf i))

/-- The jet of a periodic function is periodic. -/
theorem IsPeriodic.jet {f : (Fin d → ℝ) → ℝ} (hf : IsPeriodic f) (k : ℕ) :
    IsPeriodic (Parabolic.jet k f) := by
  induction k generalizing f with
  | zero => intro x i; simp [Parabolic.jet, hf x i]
  | succ k ih =>
    intro x i
    simp only [Parabolic.jet, hf x i]
    exact congrArg _ (Finset.sum_congr rfl fun p _ => ih (hf.pd p) x i)

/-- The jets of a smooth periodic function are bounded. -/
theorem exists_jet_le {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (hp : IsPeriodic f) (k : ℕ) :
    ∃ C, ∀ x, jet k f x ≤ C := by
  obtain ⟨C, hC⟩ := (hp.jet k).exists_abs_le (continuous_jet k hf)
  exact ⟨C, fun x => (le_abs_self _).trans (hC x)⟩

/-! ### Products -/

/-- A derivative of a product of a smooth pair, as a sum of two products. -/
theorem pdl_add {f g : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (l : List (Fin d)) : pdl l (f + g) = pdl l f + pdl l g := by
  induction l with
  | nil => rfl
  | cons j l ih => simp [ih, pd_add (contDiff_pdl hf l) (contDiff_pdl hg l)]

/-- Partial derivatives respect differences. -/
theorem pd_sub {f g : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin d) :
    pd i (f - g) = pd i f - pd i g := by
  funext x
  simp [pd, fderiv_sub ((hf.differentiable (by simp)) x) ((hg.differentiable (by simp)) x)]

/-- The jet of a product is bounded by the products of jets of complementary orders. -/
theorem jet_mul_le_sum (k : ℕ) {f g : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (x : Fin d → ℝ) :
    jet k (f * g) x ≤ 3 ^ k * ∑ i ∈ range (k + 1), jet i f x * jet (k - i) g x := by
  induction k generalizing f g with
  | zero => simp [jet, abs_mul]
  | succ k ih =>
    set T := ∑ i ∈ range (k + 1 + 1), jet i f x * jet (k + 1 - i) g x with hT
    have hnn : ∀ i : ℕ, 0 ≤ jet i f x * jet (k + 1 - i) g x := fun i =>
      mul_nonneg (jet_nonneg _ _ _) (jet_nonneg _ _ _)
    have h0 : |(f * g) x| ≤ T := by
      rw [Pi.mul_apply, abs_mul]
      calc |f x| * |g x| ≤ jet 0 f x * jet (k + 1 - 0) g x :=
            mul_le_mul le_rfl (abs_le_jet _ _ _) (abs_nonneg _) (jet_nonneg _ _ _)
        _ ≤ T := Finset.single_le_sum (f := fun i => jet i f x * jet (k + 1 - i) g x)
            (fun i _ => hnn i) (by simp)
    have h1 : ∑ p, jet k (f * pd p g) x ≤ 3 ^ k * T := by
      refine (Finset.sum_le_sum fun p _ => ih hf (contDiff_pd hg p)).trans ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ∑ i ∈ range (k + 1), ∑ p, jet i f x * jet (k - i) (pd p g) x
          ≤ ∑ i ∈ range (k + 1), jet i f x * jet (k + 1 - i) g x := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [← Finset.mul_sum, Nat.succ_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
            exact mul_le_mul_of_nonneg_left (sum_jet_pd_le _ g x) (jet_nonneg _ _ _)
        _ ≤ T := Finset.sum_le_sum_of_subset_of_nonneg (by simp) fun i _ _ => hnn i
    have h2 : ∑ p, jet k (pd p f * g) x ≤ 3 ^ k * T := by
      refine (Finset.sum_le_sum fun p _ => ih (contDiff_pd hf p) hg).trans ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ∑ i ∈ range (k + 1), ∑ p, jet i (pd p f) x * jet (k - i) g x
          ≤ ∑ i ∈ range (k + 1), jet (i + 1) f x * jet (k + 1 - (i + 1)) g x := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [← Finset.sum_mul, Nat.add_sub_add_right]
            exact mul_le_mul_of_nonneg_right (sum_jet_pd_le _ f x) (jet_nonneg _ _ _)
        _ ≤ T := by
            rw [hT, Finset.sum_range_succ' _ (k + 1)]
            exact le_add_of_nonneg_right (hnn 0)
    calc jet (k + 1) (f * g) x
        ≤ |(f * g) x| + ∑ p, (jet k (f * pd p g) x + jet k (pd p f * g) x) :=
          add_le_add le_rfl (Finset.sum_le_sum fun p _ => by
            rw [pd_mul hf hg]
            exact jet_add_le k (hf.mul (contDiff_pd hg p)) ((contDiff_pd hf p).mul hg) x)
      _ ≤ T + (3 ^ k * T + 3 ^ k * T) := by
          rw [Finset.sum_add_distrib]; exact add_le_add h0 (add_le_add h1 h2)
      _ ≤ 3 ^ (k + 1) * T := by
          have hT0 : 0 ≤ T := (abs_nonneg _).trans h0
          have h3 : (1 : ℝ) ≤ 3 ^ k := one_le_pow₀ (by norm_num)
          nlinarith [mul_le_mul_of_nonneg_right h3 hT0, pow_succ (3 : ℝ) k]

/-- The jet of a product is at most a multiple of the product of the jets of the same order. -/
theorem jet_mul_le_mul (k : ℕ) {f g : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (x : Fin d → ℝ) :
    jet k (f * g) x ≤ 3 ^ k * (k + 1) * (jet k f x * jet k g x) := by
  refine (jet_mul_le_sum k hf hg x).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Finset.sum_le_card_nsmul _ _ (jet k f x * jet k g x) fun i hi => ?_).trans (le_of_eq ?_)
  · exact mul_le_mul (jet_mono (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) f x)
      (jet_mono (Nat.sub_le _ _) g x) (jet_nonneg _ _ _) (jet_nonneg _ _ _)
  · simp

/-- The jet of a product with one factor of high order only. -/
theorem jet_mul_le {j k : ℕ} (hk : k ≤ 2 * j + 1) {f g : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Fin d → ℝ) :
    jet k (f * g) x ≤
      3 ^ k * (k + 1) * (jet j f x * jet k g x + jet k f x * jet j g x) := by
  refine (jet_mul_le_sum k hf hg x).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Finset.sum_le_card_nsmul _ _ (jet j f x * jet k g x + jet k f x * jet j g x)
    fun i hi => ?_).trans (le_of_eq ?_)
  · rcases le_or_gt i j with h | h
    · exact le_add_of_le_of_nonneg (mul_le_mul (jet_mono h f x) (jet_mono (Nat.sub_le _ _) g x)
        (jet_nonneg _ _ _) (jet_nonneg _ _ _)) (mul_nonneg (jet_nonneg _ _ _) (jet_nonneg _ _ _))
    · exact le_add_of_nonneg_of_le (mul_nonneg (jet_nonneg _ _ _) (jet_nonneg _ _ _))
        (mul_le_mul (jet_mono (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) f x)
          (jet_mono (by omega) g x) (jet_nonneg _ _ _) (jet_nonneg _ _ _))
  · simp [mul_add]

/-- The commutator of an iterated derivative with multiplication is smooth. -/
theorem contDiff_pdl_mul_sub {f g : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (l : List (Fin d)) :
    ContDiff ℝ ∞ (pdl l (f * g) - f * pdl l g) :=
  (contDiff_pdl (hf.mul hg) l).sub (hf.mul (contDiff_pdl hg l))

/-- The jet of the commutator of an iterated derivative with multiplication by `f` has no term
without a derivative of `f`. -/
theorem jet_pdl_mul_sub_le_sum (j : ℕ) (l : List (Fin d)) {f g : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Fin d → ℝ) :
    jet j (pdl l (f * g) - f * pdl l g) x ≤
      l.length * 3 ^ (j + l.length) *
        ∑ i ∈ range (j + l.length), jet (i + 1) f x * jet (j + l.length - (i + 1)) g x := by
  induction l generalizing j with
  | nil => simp
  | cons p l ih =>
    set n := l.length
    set T := ∑ i ∈ range (j + 1 + n), jet (i + 1) f x * jet (j + 1 + n - (i + 1)) g x with hT
    have hnn : ∀ i : ℕ, 0 ≤ jet (i + 1) f x * jet (j + 1 + n - (i + 1)) g x := fun i =>
      mul_nonneg (jet_nonneg _ _ _) (jet_nonneg _ _ _)
    have hT0 : 0 ≤ T := Finset.sum_nonneg fun i _ => hnn i
    have hsplit : pdl (p :: l) (f * g) - f * pdl (p :: l) g =
        pd p (pdl l (f * g) - f * pdl l g) + pd p f * pdl l g := by
      rw [pdl_cons, pdl_cons, pd_sub (f := pdl l (f * g)) (g := f * pdl l g)
        (contDiff_pdl (hf.mul hg) l) (hf.mul (contDiff_pdl hg l)), pd_mul hf (contDiff_pdl hg l)]
      abel
    have h1 : jet j (pd p (pdl l (f * g) - f * pdl l g)) x ≤ n * 3 ^ (j + 1 + n) * T :=
      (jet_pd_le j p _ x).trans (ih (j + 1))
    have h2 : jet j (pd p f * pdl l g) x ≤ 3 ^ j * T := by
      refine (jet_mul_le_sum j (contDiff_pd hf p) (contDiff_pdl hg l) x).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ∑ i ∈ range (j + 1), jet i (pd p f) x * jet (j - i) (pdl l g) x
          ≤ ∑ i ∈ range (j + 1), jet (i + 1) f x * jet (j + 1 + n - (i + 1)) g x := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [Finset.mem_range] at hi
            refine mul_le_mul (jet_pd_le i p f x) ?_ (jet_nonneg _ _ _) (jet_nonneg _ _ _)
            exact (jet_pdl_le (j - i) l g x).trans (jet_mono (by omega) g x)
        _ ≤ T := Finset.sum_le_sum_of_subset_of_nonneg (by simp) fun i _ _ => hnn i
    have e : j + (p :: l).length = j + 1 + n := by simp [n]; omega
    rw [hsplit, e, List.length_cons]
    refine (jet_add_le j (contDiff_pd (contDiff_pdl_mul_sub hf hg l) p)
      ((contDiff_pd hf p).mul (contDiff_pdl hg l)) x).trans ?_
    refine (add_le_add h1 h2).trans ?_
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ hT0
    have h3 : (3 : ℝ) ^ j ≤ 3 ^ (j + 1 + n) := pow_le_pow_right₀ (by norm_num) (by omega)
    push_cast
    linarith

/-- The commutator `∂^l (f g) - f ∂^l g` has one factor of high order only, and the derivatives
of `g` are of lower order. -/
theorem abs_pdl_mul_sub_le {j k : ℕ} (hk : k ≤ 2 * j + 1) {l : List (Fin d)}
    (hl : l.length ≤ k) {f g : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (x : Fin d → ℝ) :
    |pdl l (f * g) x - f x * pdl l g x| ≤
      k ^ 2 * 3 ^ k * (jet j f x * jet (k - 1) g x + jet k f x * jet j g x) := by
  have h := jet_pdl_mul_sub_le_sum 0 l hf hg x
  simp only [Nat.zero_add, jet, Pi.sub_apply, Pi.mul_apply] at h
  set B := jet j f x * jet (k - 1) g x + jet k f x * jet j g x with hB
  have hB0 : 0 ≤ B := add_nonneg (mul_nonneg (jet_nonneg _ _ _) (jet_nonneg _ _ _))
    (mul_nonneg (jet_nonneg _ _ _) (jet_nonneg _ _ _))
  have hs : ∑ i ∈ range l.length, jet (i + 1) f x * jet (l.length - (i + 1)) g x ≤
      l.length * B := by
    refine (Finset.sum_le_card_nsmul _ _ B fun i hi => ?_).trans (le_of_eq (by simp))
    rw [Finset.mem_range] at hi
    rcases le_or_gt (i + 1) j with h | h
    · exact le_add_of_le_of_nonneg (mul_le_mul (jet_mono h f x) (jet_mono (by omega) g x)
        (jet_nonneg _ _ _) (jet_nonneg _ _ _)) (mul_nonneg (jet_nonneg _ _ _) (jet_nonneg _ _ _))
    · exact le_add_of_nonneg_of_le (mul_nonneg (jet_nonneg _ _ _) (jet_nonneg _ _ _))
        (mul_le_mul (jet_mono (by omega) f x) (jet_mono (by omega) g x)
          (jet_nonneg _ _ _) (jet_nonneg _ _ _))
  refine h.trans ((mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_)
  have h1 : (l.length : ℝ) ≤ k := by exact_mod_cast hl
  have h2 : (3 : ℝ) ^ l.length ≤ 3 ^ k := pow_le_pow_right₀ (by norm_num) hl
  calc (l.length : ℝ) * 3 ^ l.length * (l.length * B) = (l.length : ℝ) ^ 2 * 3 ^ l.length * B := by
        ring
    _ ≤ k ^ 2 * 3 ^ k * B := mul_le_mul_of_nonneg_right
        (mul_le_mul (pow_le_pow_left₀ (by positivity) h1 2) h2 (by positivity) (by positivity)) hB0

end Parabolic
