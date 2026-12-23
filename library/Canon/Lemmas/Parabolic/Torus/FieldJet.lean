/-
Jets of derivatives along vector fields on the torus.
-/
import Canon.Lemmas.Parabolic.Torus.Jet

/-!
# Jets of derivatives along vector fields

For periodic smooth vector fields `X a` the derivatives `X_a f` and `X_a (X_b f)` are controlled,
in every order, by `Parabolic.fieldJet` and `Parabolic.jet`:

* `Parabolic.exists_jet_alongField_le`: the jet of order `k` of `X_a f` is at most a multiple of
  `fieldJet X k f + jet k f`;
* `Parabolic.exists_jet_alongFields_le`: that of `X_a X_b f` of the same with order `k + 1`;
* `Parabolic.exists_abs_pdl_alongFields_sub_le`: for `|l| ≤ k` the commutator
  `∂^l (X_a X_b f) - X_a X_b ∂^l f` is at most a multiple of `fieldJet X k f + jet k f`.
-/

open scoped ContDiff Topology
open Finset

noncomputable section

namespace Parabolic

variable {d L : ℕ}

/-! ### The derivative along a field -/

/-- The derivative of a vector field in the `i`-th variable, componentwise. -/
theorem contDiff_pd_field {X : (Fin d → ℝ) → Fin d → ℝ} (hX : ContDiff ℝ ∞ X) (i : Fin d) :
    ContDiff ℝ ∞ (fun y p => pd i (fun z => X z p) y) :=
  contDiff_pi.2 fun p => contDiff_pd (contDiff_pi.1 hX p) i

/-- A component of a periodic vector field is periodic. -/
theorem IsPeriodic.component {X : (Fin d → ℝ) → Fin d → ℝ}
    (hp : ∀ x p, X (x + Pi.single p 1) = X x) (q : Fin d) : IsPeriodic (fun z => X z q) :=
  fun x p => congrFun (hp x p) q

/-- The derivative of a periodic vector field is periodic. -/
theorem periodic_pd_field {X : (Fin d → ℝ) → Fin d → ℝ}
    (hp : ∀ x p, X (x + Pi.single p 1) = X x) (i : Fin d) (x : Fin d → ℝ) (p : Fin d) :
    (fun q => pd i (fun z => X z q) (x + Pi.single p 1)) = fun q => pd i (fun z => X z q) x :=
  funext fun q => ((IsPeriodic.component hp q).pd i) x p

/-- The derivative along a field is the sum of the components times the partial derivatives. -/
theorem alongField_eq_sum (X : (Fin d → ℝ) → Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) :
    alongField X f = ∑ p, (fun z => X z p) * pd p f := by
  funext x
  have e : X x = ∑ p, X x p • (Pi.single p 1 : Fin d → ℝ) := by
    funext q
    simp [Finset.sum_apply, Pi.single_apply]
  change fderiv ℝ f x (X x) = _
  conv_lhs => rw [e, map_sum]
  simp [pd, Finset.sum_apply]

/-- The derivative along a smooth field of a smooth function is smooth. -/
theorem contDiff_alongField {X : (Fin d → ℝ) → Fin d → ℝ} (hX : ContDiff ℝ ∞ X)
    {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (alongField X f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply hX

/-- The derivative along two smooth fields of a smooth function is smooth. -/
theorem contDiff_alongFields {X Y : (Fin d → ℝ) → Fin d → ℝ} (hX : ContDiff ℝ ∞ X)
    (hY : ContDiff ℝ ∞ Y) {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (alongFields X Y f) :=
  contDiff_alongField hX (contDiff_alongField hY hf)

/-- The derivative along a periodic field of a periodic function is periodic. -/
theorem IsPeriodic.alongField {X : (Fin d → ℝ) → Fin d → ℝ}
    (hX : ∀ x p, X (x + Pi.single p 1) = X x) {f : (Fin d → ℝ) → ℝ} (hf : IsPeriodic f) :
    IsPeriodic (Parabolic.alongField X f) := by
  intro x p
  simp only [Parabolic.alongField_eq_sum, Finset.sum_apply, Pi.mul_apply, hX x p,
    fun q => (hf.pd q) x p]

/-- The derivative along a field is additive. -/
theorem alongField_add (X : (Fin d → ℝ) → Fin d → ℝ) {f g : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    alongField X (f + g) = alongField X f + alongField X g := by
  funext x
  simp [alongField, fderiv_add ((hf.differentiable (by simp)) x) ((hg.differentiable (by simp)) x)]

/-- The Leibniz rule along a field. -/
theorem alongField_mul (X : (Fin d → ℝ) → Fin d → ℝ) {f g : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    alongField X (f * g) = f * alongField X g + alongField X f * g := by
  funext x
  simp [alongField, fderiv_mul ((hf.differentiable (by simp)) x) ((hg.differentiable (by simp)) x)]
  ring

/-- A partial derivative and a derivative along a field commute up to the derivative along the
derived field. -/
theorem pd_alongField {X : (Fin d → ℝ) → Fin d → ℝ} (hX : ContDiff ℝ ∞ X)
    {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin d) :
    pd i (alongField X f) =
      alongField X (pd i f) + alongField (fun y p => pd i (fun z => X z p) y) f := by
  rw [alongField_eq_sum, alongField_eq_sum, alongField_eq_sum, ← Finset.sum_add_distrib,
    pd_sum (f := fun p => (fun z => X z p) * pd p f) _
      fun p _ => (contDiff_pi.1 hX p).mul (contDiff_pd hf p)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [pd_mul (contDiff_pi.1 hX p) (contDiff_pd hf p), pd_comm hf i p]

/-! ### The jet of the fields -/

/-- Field jets are non-negative. -/
theorem fieldJet_nonneg (X : Fin L → (Fin d → ℝ) → Fin d → ℝ) (k : ℕ) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : 0 ≤ fieldJet X k f x := by
  induction k generalizing f with
  | zero => exact Finset.sum_nonneg fun a _ => abs_nonneg _
  | succ k ih =>
    exact add_nonneg (Finset.sum_nonneg fun a _ => abs_nonneg _) (Finset.sum_nonneg fun i _ => ih _)

/-- A field jet bounds the sum of the derivatives along the fields. -/
theorem sum_abs_alongField_le_fieldJet (X : Fin L → (Fin d → ℝ) → Fin d → ℝ) (k : ℕ)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    ∑ a, |alongField (X a) f x| ≤ fieldJet X k f x := by
  cases k with
  | zero => exact le_rfl
  | succ k =>
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => fieldJet_nonneg _ _ _ _)

/-- A field jet bounds the derivative along each field. -/
theorem abs_alongField_le_fieldJet (X : Fin L → (Fin d → ℝ) → Fin d → ℝ) (a : Fin L) (k : ℕ)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    |alongField (X a) f x| ≤ fieldJet X k f x :=
  (Finset.single_le_sum (f := fun b => |alongField (X b) f x|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ a)).trans (sum_abs_alongField_le_fieldJet X k f x)

/-- Field jets increase with the order, one step. -/
theorem fieldJet_le_succ (X : Fin L → (Fin d → ℝ) → Fin d → ℝ) (k : ℕ) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : fieldJet X k f x ≤ fieldJet X (k + 1) f x := by
  induction k generalizing f with
  | zero => exact sum_abs_alongField_le_fieldJet X 1 f x
  | succ k ih => exact add_le_add le_rfl (Finset.sum_le_sum fun i _ => ih _)

/-- Field jets increase with the order. -/
theorem fieldJet_mono (X : Fin L → (Fin d → ℝ) → Fin d → ℝ) {j k : ℕ} (h : j ≤ k)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : fieldJet X j f x ≤ fieldJet X k f x := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (fieldJet_le_succ _ _ _ _)

/-- The field jets of the first derivatives add up to less than that of one order more. -/
theorem sum_fieldJet_pd_le (X : Fin L → (Fin d → ℝ) → Fin d → ℝ) (k : ℕ)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    ∑ i, fieldJet X k (pd i f) x ≤ fieldJet X (k + 1) f x :=
  le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- The field jet of a derivative. -/
theorem fieldJet_pd_le (X : Fin L → (Fin d → ℝ) → Fin d → ℝ) (k : ℕ) (i : Fin d)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    fieldJet X k (pd i f) x ≤ fieldJet X (k + 1) f x :=
  (Finset.single_le_sum (f := fun j => fieldJet X k (pd j f) x)
    (fun _ _ => fieldJet_nonneg _ _ _ _) (Finset.mem_univ i)).trans (sum_fieldJet_pd_le X k f x)

/-- The field jet of an iterated derivative. -/
theorem fieldJet_pdl_le (X : Fin L → (Fin d → ℝ) → Fin d → ℝ) (k : ℕ) (l : List (Fin d))
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    fieldJet X k (pdl l f) x ≤ fieldJet X (k + l.length) f x := by
  induction l generalizing k with
  | nil => exact le_rfl
  | cons i l ih =>
    refine (fieldJet_pd_le X k i _ x).trans ((ih (k + 1)).trans (le_of_eq ?_))
    rw [List.length_cons, Nat.add_right_comm, ← Nat.add_assoc]

/-- A field jet bounds `X_a ∂^l f` up to its order. -/
theorem abs_alongField_pdl_le_fieldJet (X : Fin L → (Fin d → ℝ) → Fin d → ℝ) (a : Fin L) {k : ℕ}
    {l : List (Fin d)} (hl : l.length ≤ k) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    |alongField (X a) (pdl l f) x| ≤ fieldJet X k f x :=
  ((abs_alongField_le_fieldJet X a 0 _ x).trans (fieldJet_pdl_le X 0 l f x)).trans
    (fieldJet_mono X (by omega) f x)

/-- Field jets are subadditive. -/
theorem fieldJet_add_le (X : Fin L → (Fin d → ℝ) → Fin d → ℝ) (k : ℕ)
    {f g : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Fin d → ℝ) :
    fieldJet X k (f + g) x ≤ fieldJet X k f x + fieldJet X k g x := by
  have h0 : ∀ {f g : (Fin d → ℝ) → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      ∑ a, |alongField (X a) (f + g) x| ≤
        (∑ a, |alongField (X a) f x|) + ∑ a, |alongField (X a) g x| := by
    intro f g hf hg
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [alongField_add _ hf hg]
    exact abs_add_le _ _
  induction k generalizing f g with
  | zero => exact h0 hf hg
  | succ k ih =>
    simp only [fieldJet, pd_add hf hg]
    refine (add_le_add (h0 hf hg)
      (Finset.sum_le_sum fun i _ => ih (contDiff_pd hf i) (contDiff_pd hg i))).trans ?_
    rw [Finset.sum_add_distrib]
    exact (add_add_add_comm _ _ _ _).le

/-- The field jet of a finite sum. -/
theorem fieldJet_sum_le (X : Fin L → (Fin d → ℝ) → Fin d → ℝ) (k : ℕ) {κ : Type*} (S : Finset κ)
    {f : κ → (Fin d → ℝ) → ℝ} (hf : ∀ a ∈ S, ContDiff ℝ ∞ (f a)) (x : Fin d → ℝ) :
    fieldJet X k (∑ a ∈ S, f a) x ≤ ∑ a ∈ S, fieldJet X k (f a) x := by
  classical
  induction S using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    refine le_of_eq ?_
    induction k with
    | zero => simp [fieldJet, alongField]
    | succ k ih => simp [fieldJet, alongField, ih]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hS : ∀ b ∈ S, ContDiff ℝ ∞ (f b) := fun b hb => hf b (Finset.mem_insert_of_mem hb)
    exact (fieldJet_add_le X k (hf a (Finset.mem_insert_self a S))
      (contDiff_finset_sum S hS) x).trans (add_le_add le_rfl (ih hS))

/-- The field jet of a smooth function is continuous. -/
theorem continuous_fieldJet {X : Fin L → (Fin d → ℝ) → Fin d → ℝ}
    (hX : ∀ a, ContDiff ℝ ∞ (X a)) (k : ℕ) {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) :
    Continuous (fieldJet X k f) := by
  have h0 : ∀ {f : (Fin d → ℝ) → ℝ}, ContDiff ℝ ∞ f →
      Continuous (fun x => ∑ a, |alongField (X a) f x|) := fun hf =>
    continuous_finsetSum _ fun a _ => (contDiff_alongField (hX a) hf).continuous.abs
  induction k generalizing f with
  | zero => exact h0 hf
  | succ k ih => exact (h0 hf).add (continuous_finsetSum _ fun i _ => ih (contDiff_pd hf i))

/-! ### Estimates with periodic fields -/

/-- The derivative along a periodic field costs one order of the jet. -/
theorem exists_jet_alongField_le_succ {X : (Fin d → ℝ) → Fin d → ℝ} (hX : ContDiff ℝ ∞ X)
    (hp : ∀ x p, X (x + Pi.single p 1) = X x) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ f, ContDiff ℝ ∞ f → ∀ x,
      jet k (alongField X f) x ≤ C * jet (k + 1) f x := by
  choose B hB using fun p => exists_jet_le (contDiff_pi.1 hX p) (IsPeriodic.component hp p) k
  refine ⟨∑ p, 3 ^ k * (k + 1) * max (B p) 0, Finset.sum_nonneg fun p _ => by positivity,
    fun f hf x => ?_⟩
  rw [alongField_eq_sum, Finset.sum_mul]
  refine (jet_sum_le k _ (fun p _ => (contDiff_pi.1 hX p).mul (contDiff_pd hf p)) x).trans ?_
  refine Finset.sum_le_sum fun p _ => ?_
  refine (jet_mul_le_mul k (contDiff_pi.1 hX p) (contDiff_pd hf p) x).trans ?_
  rw [mul_assoc (3 ^ k * ((k : ℝ) + 1))]
  exact mul_le_mul_of_nonneg_left (mul_le_mul ((hB p x).trans (le_max_left _ _))
    (jet_pd_le k p f x) (jet_nonneg _ _ _) (le_max_right _ _)) (by positivity)

variable {X : Fin L → (Fin d → ℝ) → Fin d → ℝ}

/-- The jet of `X_a f` is controlled by the field jet of the same order. -/
theorem exists_jet_alongField_le (hX : ∀ a, ContDiff ℝ ∞ (X a))
    (hp : ∀ a x p, X a (x + Pi.single p 1) = X a x) (a : Fin L) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ f, ContDiff ℝ ∞ f → ∀ x,
      jet k (alongField (X a) f) x ≤ C * (fieldJet X k f x + jet k f x) := by
  induction k with
  | zero =>
    refine ⟨1, zero_le_one, fun f _ x => ?_⟩
    rw [one_mul]
    exact le_add_of_le_of_nonneg (abs_alongField_le_fieldJet X a 0 f x) (jet_nonneg _ _ _)
  | succ k ih =>
    obtain ⟨C, hC0, hC⟩ := ih
    choose D hD0 hD using fun i => exists_jet_alongField_le_succ
      (contDiff_pd_field (hX a) i) (periodic_pd_field (hp a) i) k
    refine ⟨1 + C + ∑ i, D i, by have := Finset.sum_nonneg fun i (_ : i ∈ univ) => hD0 i; linarith,
      fun f hf x => ?_⟩
    set Q := fieldJet X (k + 1) f x + jet (k + 1) f x with hQ
    have hj := jet_nonneg (k + 1) f x
    have hfj := fieldJet_nonneg X (k + 1) f x
    have h0 : |alongField (X a) f x| ≤ Q :=
      le_add_of_le_of_nonneg (abs_alongField_le_fieldJet X a _ f x) hj
    calc jet (k + 1) (alongField (X a) f) x
        ≤ |alongField (X a) f x| + ∑ i, (C * (fieldJet X k (pd i f) x + jet k (pd i f) x) +
            D i * Q) := by
          refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
          rw [pd_alongField (hX a) hf i]
          refine (jet_add_le k (contDiff_alongField (hX a) (contDiff_pd hf i))
            (contDiff_alongField (contDiff_pd_field (hX a) i) hf) x).trans ?_
          exact add_le_add (hC _ (contDiff_pd hf i) x) ((hD i f hf x).trans
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hfj) (hD0 i)))
      _ ≤ Q + (C * Q + (∑ i, D i) * Q) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
          refine add_le_add h0 (add_le_add (mul_le_mul_of_nonneg_left ?_ hC0) le_rfl)
          rw [Finset.sum_add_distrib]
          exact add_le_add (sum_fieldJet_pd_le X k f x) (sum_jet_pd_le k f x)
      _ = (1 + C + ∑ i, D i) * Q := by ring

/-- The field jet of a product with a fixed periodic coefficient. -/
theorem exists_fieldJet_mul_le (hX : ∀ a, ContDiff ℝ ∞ (X a))
    (hp : ∀ a x p, X a (x + Pi.single p 1) = X a x) (k : ℕ) :
    ∀ c : (Fin d → ℝ) → ℝ, ContDiff ℝ ∞ c → IsPeriodic c →
      ∃ C, 0 ≤ C ∧ ∀ f, ContDiff ℝ ∞ f → ∀ x,
        fieldJet X k (c * f) x ≤ C * (fieldJet X k f x + jet k f x) := by
  have base : ∀ c : (Fin d → ℝ) → ℝ, ContDiff ℝ ∞ c → IsPeriodic c → ∀ k,
      ∃ C, 0 ≤ C ∧ ∀ f, ContDiff ℝ ∞ f → ∀ x,
        ∑ a, |alongField (X a) (c * f) x| ≤ C * (fieldJet X k f x + jet k f x) := by
    intro c hc hcp k
    obtain ⟨B, hB⟩ := hcp.exists_abs_le hc.continuous
    choose B' hB' using fun a =>
      (IsPeriodic.alongField (hp a) hcp).exists_abs_le (contDiff_alongField (hX a) hc).continuous
    refine ⟨max B 0 + ∑ a, max (B' a) 0, add_nonneg (le_max_right _ _)
      (Finset.sum_nonneg fun a _ => le_max_right _ _), fun f hf x => ?_⟩
    calc ∑ a, |alongField (X a) (c * f) x|
        ≤ ∑ a, (max B 0 * |alongField (X a) f x| + max (B' a) 0 * jet k f x) := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [alongField_mul _ hc hf, Pi.add_apply, Pi.mul_apply, Pi.mul_apply]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
          exact add_le_add
            (mul_le_mul_of_nonneg_right ((hB x).trans (le_max_left _ _)) (abs_nonneg _))
            (mul_le_mul ((hB' a x).trans (le_max_left _ _)) (abs_le_jet k f x) (abs_nonneg _)
              (le_max_right _ _))
      _ ≤ max B 0 * fieldJet X k f x + (∑ a, max (B' a) 0) * jet k f x := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left (sum_abs_alongField_le_fieldJet X k f x)
            (le_max_right _ _)) le_rfl
      _ ≤ _ := by
          have h1 : (0 : ℝ) ≤ ∑ a, max (B' a) 0 := Finset.sum_nonneg fun a _ => le_max_right _ _
          have h2 := mul_nonneg (le_max_right B 0) (jet_nonneg k f x)
          have h3 := mul_nonneg h1 (fieldJet_nonneg X k f x)
          linarith
  induction k with
  | zero => exact fun c hc hcp => base c hc hcp 0
  | succ k ih =>
    intro c hc hcp
    obtain ⟨A, hA0, hA⟩ := base c hc hcp (k + 1)
    obtain ⟨C, hC0, hC⟩ := ih c hc hcp
    choose D hD0 hD using fun i => ih (pd i c) (contDiff_pd hc i) (hcp.pd i)
    refine ⟨A + C + ∑ i, D i, by have := Finset.sum_nonneg fun i (_ : i ∈ univ) => hD0 i; linarith,
      fun f hf x => ?_⟩
    set Q := fieldJet X (k + 1) f x + jet (k + 1) f x with hQ
    calc fieldJet X (k + 1) (c * f) x
        ≤ A * Q + ∑ i, (C * (fieldJet X k (pd i f) x + jet k (pd i f) x) + D i * Q) := by
          refine add_le_add (hA f hf x) (Finset.sum_le_sum fun i _ => ?_)
          rw [pd_mul hc hf]
          refine (fieldJet_add_le X k (hc.mul (contDiff_pd hf i))
            ((contDiff_pd hc i).mul hf) x).trans ?_
          exact add_le_add (hC _ (contDiff_pd hf i) x) ((hD i f hf x).trans
            (mul_le_mul_of_nonneg_left
              (add_le_add (fieldJet_le_succ X k f x) (jet_le_succ k f x)) (hD0 i)))
      _ ≤ A * Q + (C * Q + (∑ i, D i) * Q) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
          refine add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left ?_ hC0) le_rfl)
          rw [Finset.sum_add_distrib]
          exact add_le_add (sum_fieldJet_pd_le X k f x) (sum_jet_pd_le k f x)
      _ = (A + C + ∑ i, D i) * Q := by ring

/-- The field jet of a derivative along another periodic field. -/
theorem exists_fieldJet_alongField_le (hX : ∀ a, ContDiff ℝ ∞ (X a))
    (hp : ∀ a x p, X a (x + Pi.single p 1) = X a x) {Y : (Fin d → ℝ) → Fin d → ℝ}
    (hY : ContDiff ℝ ∞ Y) (hYp : ∀ x p, Y (x + Pi.single p 1) = Y x) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ f, ContDiff ℝ ∞ f → ∀ x,
      fieldJet X k (alongField Y f) x ≤ C * (fieldJet X (k + 1) f x + jet (k + 1) f x) := by
  choose C hC0 hC using fun p => exists_fieldJet_mul_le hX hp k (fun z => Y z p)
    (contDiff_pi.1 hY p) (IsPeriodic.component hYp p)
  refine ⟨∑ p, C p, Finset.sum_nonneg fun p _ => hC0 p, fun f hf x => ?_⟩
  rw [alongField_eq_sum, Finset.sum_mul]
  refine (fieldJet_sum_le X k _
    (fun p _ => (contDiff_pi.1 hY p).mul (contDiff_pd hf p)) x).trans ?_
  exact Finset.sum_le_sum fun p _ => (hC p _ (contDiff_pd hf p) x).trans
    (mul_le_mul_of_nonneg_left
      (add_le_add (fieldJet_pd_le X k p f x) (jet_pd_le k p f x)) (hC0 p))

/-- The jet of `X_a X_b f` costs one order of the field jet. -/
theorem exists_jet_alongFields_le (hX : ∀ a, ContDiff ℝ ∞ (X a))
    (hp : ∀ a x p, X a (x + Pi.single p 1) = X a x) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ a b, ∀ f, ContDiff ℝ ∞ f → ∀ x,
      jet k (alongFields (X a) (X b) f) x ≤ C * (fieldJet X (k + 1) f x + jet (k + 1) f x) := by
  choose A hA0 hA using fun a => exists_jet_alongField_le hX hp a k
  choose B hB0 hB using fun b => exists_fieldJet_alongField_le hX hp (hX b) (hp b) k
  choose B' hB0' hB' using fun b => exists_jet_alongField_le_succ (hX b) (hp b) k
  have hBs : ∀ b, 0 ≤ B b + B' b := fun b => add_nonneg (hB0 b) (hB0' b)
  refine ⟨(∑ a, A a) * ∑ b, (B b + B' b), mul_nonneg (Finset.sum_nonneg fun a _ => hA0 a)
    (Finset.sum_nonneg fun b _ => hBs b), fun a b f hf x => ?_⟩
  set Q := fieldJet X (k + 1) f x + jet (k + 1) f x with hQ
  have hQ0 : 0 ≤ Q := add_nonneg (fieldJet_nonneg _ _ _ _) (jet_nonneg _ _ _)
  calc jet k (alongFields (X a) (X b) f) x
      ≤ A a * (fieldJet X k (alongField (X b) f) x + jet k (alongField (X b) f) x) :=
        hA a _ (contDiff_alongField (hX b) hf) x
    _ ≤ A a * ((B b + B' b) * Q) := by
        refine mul_le_mul_of_nonneg_left ?_ (hA0 a)
        rw [add_mul]
        exact add_le_add (hB b f hf x) ((hB' b f hf x).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (fieldJet_nonneg _ _ _ _)) (hB0' b)))
    _ ≤ (∑ a, A a) * ((∑ b, (B b + B' b)) * Q) :=
        mul_le_mul (Finset.single_le_sum (fun a _ => hA0 a) (Finset.mem_univ a))
          (mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (fun b _ => hBs b) (Finset.mem_univ b)) hQ0)
          (mul_nonneg (hBs b) hQ0) (Finset.sum_nonneg fun a _ => hA0 a)
    _ = _ := (mul_assoc _ _ _).symm

/-- The jet of `X_a X_b f` costs two orders of the jet. -/
theorem exists_jet_alongFields_le_add_two (hX : ∀ a, ContDiff ℝ ∞ (X a))
    (hp : ∀ a x p, X a (x + Pi.single p 1) = X a x) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ a b, ∀ f, ContDiff ℝ ∞ f → ∀ x,
      jet k (alongFields (X a) (X b) f) x ≤ C * jet (k + 2) f x := by
  choose A hA0 hA using fun a => exists_jet_alongField_le_succ (hX a) (hp a) k
  choose B hB0 hB using fun b => exists_jet_alongField_le_succ (hX b) (hp b) (k + 1)
  refine ⟨(∑ a, A a) * ∑ b, B b, mul_nonneg (Finset.sum_nonneg fun a _ => hA0 a)
    (Finset.sum_nonneg fun b _ => hB0 b), fun a b f hf x => ?_⟩
  calc jet k (alongFields (X a) (X b) f) x ≤ A a * (B b * jet (k + 2) f x) :=
        (hA a _ (contDiff_alongField (hX b) hf) x).trans
          (mul_le_mul_of_nonneg_left (hB b f hf x) (hA0 a))
    _ ≤ (∑ a, A a) * ((∑ b, B b) * jet (k + 2) f x) :=
        mul_le_mul (Finset.single_le_sum (fun a _ => hA0 a) (Finset.mem_univ a))
          (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun b _ => hB0 b) (Finset.mem_univ b))
            (jet_nonneg _ _ _))
          (mul_nonneg (hB0 b) (jet_nonneg _ _ _)) (Finset.sum_nonneg fun a _ => hA0 a)
    _ = _ := (mul_assoc _ _ _).symm

/-- The commutator of one partial derivative with two derivatives along fields. -/
theorem pd_alongFields {Y Z : (Fin d → ℝ) → Fin d → ℝ} (hY : ContDiff ℝ ∞ Y)
    (hZ : ContDiff ℝ ∞ Z) {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin d) :
    pd i (alongFields Y Z f) = alongFields Y Z (pd i f) +
      (alongField Y (alongField (fun y p => pd i (fun z => Z z p) y) f) +
        alongField (fun y p => pd i (fun z => Y z p) y) (alongField Z f)) := by
  simp only [alongFields]
  rw [pd_alongField hY (contDiff_alongField hZ hf), pd_alongField hZ hf,
    alongField_add _ (contDiff_alongField hZ (contDiff_pd hf i))
      (contDiff_alongField (contDiff_pd_field hZ i) hf), add_assoc]

/-- The jet of the commutator of one partial derivative with `X_a X_b`. -/
theorem exists_jet_pd_alongFields_le (hX : ∀ a, ContDiff ℝ ∞ (X a))
    (hp : ∀ a x p, X a (x + Pi.single p 1) = X a x) (a b : Fin L) (i : Fin d) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ f, ContDiff ℝ ∞ f → ∀ x,
      jet k (alongField (X a) (alongField (fun y p => pd i (fun z => X b z p) y) f) +
        alongField (fun y p => pd i (fun z => X a z p) y) (alongField (X b) f)) x ≤
        C * (fieldJet X (k + 1) f x + jet (k + 1) f x) := by
  have hY := contDiff_pd_field (hX b) i
  have hYp := periodic_pd_field (hp b) i
  obtain ⟨A, hA0, hA⟩ := exists_jet_alongField_le hX hp a k
  obtain ⟨B, hB0, hB⟩ := exists_fieldJet_alongField_le hX hp hY hYp k
  obtain ⟨B', hB0', hB'⟩ := exists_jet_alongField_le_succ hY hYp k
  obtain ⟨D, hD0, hD⟩ := exists_jet_alongField_le_succ
    (contDiff_pd_field (hX a) i) (periodic_pd_field (hp a) i) k
  obtain ⟨E, hE0, hE⟩ := exists_jet_alongField_le hX hp b (k + 1)
  refine ⟨A * (B + B') + D * E,
    add_nonneg (mul_nonneg hA0 (add_nonneg hB0 hB0')) (mul_nonneg hD0 hE0), fun f hf x => ?_⟩
  set Q := fieldJet X (k + 1) f x + jet (k + 1) f x with hQ
  refine (jet_add_le k (contDiff_alongField (hX a) (contDiff_alongField hY hf))
    (contDiff_alongField (contDiff_pd_field (hX a) i) (contDiff_alongField (hX b) hf)) x).trans ?_
  have h1 : fieldJet X k (alongField (fun y p => pd i (fun z => X b z p) y) f) x +
      jet k (alongField (fun y p => pd i (fun z => X b z p) y) f) x ≤ B * Q + B' * Q :=
    add_le_add (hB f hf x) ((hB' f hf x).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (fieldJet_nonneg _ _ _ _)) hB0'))
  calc _ ≤ A * (B * Q + B' * Q) + D * (E * Q) :=
        add_le_add ((hA _ (contDiff_alongField hY hf) x).trans (mul_le_mul_of_nonneg_left h1 hA0))
          ((hD _ (contDiff_alongField (hX b) hf) x).trans
            (mul_le_mul_of_nonneg_left (hE f hf x) hD0))
    _ = _ := by ring

/-- The jet of the commutator of iterated partial derivatives with `X_a X_b`. -/
theorem exists_jet_pdl_alongFields_sub_le (hX : ∀ a, ContDiff ℝ ∞ (X a))
    (hp : ∀ a x p, X a (x + Pi.single p 1) = X a x) (a b : Fin L) :
    ∀ n j : ℕ, ∃ C, 0 ≤ C ∧ ∀ l : List (Fin d), l.length ≤ n → ∀ f, ContDiff ℝ ∞ f → ∀ x,
      jet j (pdl l (alongFields (X a) (X b) f) - alongFields (X a) (X b) (pdl l f)) x ≤
        C * (fieldJet X (j + n) f x + jet (j + n) f x) := by
  intro n
  induction n with
  | zero =>
    refine fun j => ⟨0, le_rfl, fun l hl f _ x => ?_⟩
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)]
    simp
  | succ n ih =>
    intro j
    obtain ⟨C, hC0, hC⟩ := ih (j + 1)
    choose D hD0 hD using fun i => exists_jet_pd_alongFields_le hX hp a b i j
    have hDs : 0 ≤ ∑ i, D i := Finset.sum_nonneg fun i _ => hD0 i
    refine ⟨C + ∑ i, D i, add_nonneg hC0 hDs, fun l hl f hf x => ?_⟩
    set Q := fieldJet X (j + (n + 1)) f x + jet (j + (n + 1)) f x with hQ
    have hQ0 : 0 ≤ Q := add_nonneg (fieldJet_nonneg _ _ _ _) (jet_nonneg _ _ _)
    have e : j + 1 + n = j + (n + 1) := by omega
    rcases l with _ | ⟨i, l⟩
    · simpa using mul_nonneg (add_nonneg hC0 hDs) hQ0
    have hl' : l.length ≤ n := by simpa using hl
    set W := alongFields (X a) (X b)
    have hW : ∀ {g : (Fin d → ℝ) → ℝ}, ContDiff ℝ ∞ g → ContDiff ℝ ∞ (W g) :=
      fun hg => contDiff_alongFields (hX a) (hX b) hg
    set R := alongField (X a) (alongField (fun y p => pd i (fun z => X b z p) y) (pdl l f)) +
      alongField (fun y p => pd i (fun z => X a z p) y) (alongField (X b) (pdl l f)) with hR
    have hRs : ContDiff ℝ ∞ R :=
      (contDiff_alongField (hX a)
        (contDiff_alongField (contDiff_pd_field (hX b) i) (contDiff_pdl hf l))).add
      (contDiff_alongField (contDiff_pd_field (hX a) i)
        (contDiff_alongField (hX b) (contDiff_pdl hf l)))
    have hsplit : pdl (i :: l) (W f) - W (pdl (i :: l) f) =
        pd i (pdl l (W f) - W (pdl l f)) + R := by
      rw [pdl_cons, pdl_cons,
        pd_sub (f := pdl l (W f)) (g := W (pdl l f)) (contDiff_pdl (hW hf) l)
          (hW (contDiff_pdl hf l)), pd_alongFields (hX a) (hX b) (contDiff_pdl hf l) i, hR]
      simp only [W]
      abel
    rw [hsplit, add_mul]
    refine (jet_add_le j (contDiff_pd ((contDiff_pdl (hW hf) l).sub
      (hW (contDiff_pdl hf l))) i) hRs x).trans (add_le_add ?_ ?_)
    · refine (jet_pd_le j i _ x).trans ((hC l hl' f hf x).trans (le_of_eq ?_))
      rw [hQ, e]
    · refine (hD i _ (contDiff_pdl hf l) x).trans (mul_le_mul
        (Finset.single_le_sum (fun i _ => hD0 i) (Finset.mem_univ i)) ?_
        (add_nonneg (fieldJet_nonneg _ _ _ _) (jet_nonneg _ _ _)) hDs)
      exact add_le_add ((fieldJet_pdl_le X (j + 1) l f x).trans (fieldJet_mono X (by omega) f x))
        ((jet_pdl_le (j + 1) l f x).trans (jet_mono (by omega) f x))

/-- The commutator `∂^l (X_a X_b f) - X_a X_b ∂^l f` is of order `|l|` in the fields. -/
theorem exists_abs_pdl_alongFields_sub_le (hX : ∀ a, ContDiff ℝ ∞ (X a))
    (hp : ∀ a x p, X a (x + Pi.single p 1) = X a x) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ a b, ∀ l : List (Fin d), l.length ≤ k → ∀ f, ContDiff ℝ ∞ f → ∀ x,
      |pdl l (alongFields (X a) (X b) f) x - alongFields (X a) (X b) (pdl l f) x| ≤
        C * (fieldJet X k f x + jet k f x) := by
  choose C hC0 hC using fun a b => exists_jet_pdl_alongFields_sub_le hX hp a b k 0
  refine ⟨∑ a, ∑ b, C a b, Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hC0 a b,
    fun a b l hl f hf x => ?_⟩
  have h := hC a b l hl f hf x
  rw [Nat.zero_add] at h
  refine le_trans h (mul_le_mul_of_nonneg_right ?_
    (add_nonneg (fieldJet_nonneg _ _ _ _) (jet_nonneg _ _ _)))
  exact (Finset.single_le_sum (fun b _ => hC0 a b) (Finset.mem_univ b)).trans
    (Finset.single_le_sum (f := fun a => ∑ b, C a b)
      (fun a _ => Finset.sum_nonneg fun b _ => hC0 a b) (Finset.mem_univ a))

end Parabolic
