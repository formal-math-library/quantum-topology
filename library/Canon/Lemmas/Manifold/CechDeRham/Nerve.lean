/-
The forms of cochains on the index tuples of a partition of unity.
-/
import Canon.Lemmas.Manifold.CechDeRham.Coboundary
import Canon.Lemmas.Manifold.CechDeRham.WedgeDifferential

/-!
# The form of a cochain on the nerve of a partition of unity

For a finite partition of unity `ρ` a cochain `c` on index tuples gives the form
`∑ c (a₀, …, aₙ) ρ_{a₀} dρ_{a₁} ∧ … ∧ dρ_{aₙ}`.  The passage commutes with the two differentials
and is invariant under refinement of the partition.

## Main definitions

* `CechDeRham.tupleForm`: `∑ c (a₁, …, aₙ) dρ_{a₁} ∧ … ∧ dρ_{aₙ}`.
* `CechDeRham.cochainForm`: `∑ c (a₀, …, aₙ) ρ_{a₀} dρ_{a₁} ∧ … ∧ dρ_{aₙ}`.
* `CechDeRham.IsPartition`: a finite smooth family of functions with sum one.

## Main results

* `CechDeRham.extDeriv_cochainForm`: `d (W c) = W (δ c)`.
* `CechDeRham.tupleForm_comp`, `CechDeRham.cochainForm_comp`: refinement.
-/

open Set Finset
open scoped Manifold ContDiff Topology

noncomputable section

namespace CechDeRham

open Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {A : Type*} [Fintype A] {n : ℕ} {ρ : A → M → ℝ}

variable (I) in
/-- The functions `ρ` are smooth and their sum is one. -/
structure IsPartition (ρ : A → M → ℝ) : Prop where
  /-- Every member is smooth. -/
  smooth : ∀ a, ContMDiff I 𝓘(ℝ, ℝ) ∞ (ρ a)
  /-- The sum is one. -/
  sum_eq : ∀ x, ∑ a, ρ a x = 1

variable (I) in
/-- The form `∑ c (a₁, …, aₙ) dρ_{a₁} ∧ … ∧ dρ_{aₙ}`. -/
def tupleForm (ρ : A → M → ℝ) :
    (n : ℕ) → ((Fin n → A) → ℝ) → (x : M) → TangentSpace I x [⋀^Fin n]→L[ℝ] ℝ
  | 0, c => c ![] • functionForm I fun _ => 1
  | n + 1, c => ∑ b, diffWedge I (ρ b) (tupleForm ρ n fun t => c (Fin.cons b t))

variable (I) in
/-- The form `∑ c (a₀, …, aₙ) ρ_{a₀} dρ_{a₁} ∧ … ∧ dρ_{aₙ}`. -/
def cochainForm (ρ : A → M → ℝ) (n : ℕ) (c : (Fin (n + 1) → A) → ℝ) :
    (x : M) → TangentSpace I x [⋀^Fin n]→L[ℝ] ℝ :=
  ∑ b, fun x => ρ b x • tupleForm I ρ n (fun t => c (Fin.cons b t)) x

/-- The recursion of the tuple form. -/
theorem tupleForm_succ (c : (Fin (n + 1) → A) → ℝ) :
    tupleForm I ρ (n + 1) c = ∑ b, diffWedge I (ρ b) (tupleForm I ρ n fun t => c (Fin.cons b t)) :=
  rfl

/-- The tuple form is additive. -/
theorem tupleForm_add (c e : (Fin n → A) → ℝ) :
    tupleForm I ρ n (c + e) = tupleForm I ρ n c + tupleForm I ρ n e := by
  induction n with
  | zero => simp [tupleForm, add_smul]
  | succ n ih =>
    simp only [tupleForm_succ, ← sum_add_distrib, ← diffWedge_add, ← ih]
    rfl

/-- The tuple form commutes with multiples. -/
theorem tupleForm_smul (r : ℝ) (c : (Fin n → A) → ℝ) :
    tupleForm I ρ n (r • c) = r • tupleForm I ρ n c := by
  induction n with
  | zero => simp [tupleForm, smul_smul]
  | succ n ih =>
    simp only [tupleForm_succ, smul_sum, ← diffWedge_smul, ← ih]
    rfl

/-- The tuple form of zero. -/
theorem tupleForm_zero : tupleForm I ρ n 0 = 0 := by
  simpa using tupleForm_smul (I := I) (ρ := ρ) (0 : ℝ) (0 : (Fin n → A) → ℝ)

/-- The tuple form is subtractive. -/
theorem tupleForm_sub (c e : (Fin n → A) → ℝ) :
    tupleForm I ρ n (c - e) = tupleForm I ρ n c - tupleForm I ρ n e := by
  rw [eq_sub_iff_add_eq, ← tupleForm_add, sub_add_cancel]

/-- The cochain form is additive. -/
theorem cochainForm_add (c e : (Fin (n + 1) → A) → ℝ) :
    cochainForm I ρ n (c + e) = cochainForm I ρ n c + cochainForm I ρ n e := by
  rw [cochainForm, cochainForm, cochainForm, ← sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => funext fun x => ?_
  rw [Pi.add_apply, ← smul_add, ← Pi.add_apply, ← tupleForm_add]
  rfl

/-- The cochain form commutes with multiples. -/
theorem cochainForm_smul (r : ℝ) (c : (Fin (n + 1) → A) → ℝ) :
    cochainForm I ρ n (r • c) = r • cochainForm I ρ n c := by
  rw [cochainForm, cochainForm, smul_sum]
  refine Finset.sum_congr rfl fun b _ => funext fun x => ?_
  rw [show (fun t => (r • c) (Fin.cons b t)) = r • fun t => c (Fin.cons b t) from rfl,
    tupleForm_smul, Pi.smul_apply, Pi.smul_apply, smul_comm]

/-- The cochain form of zero. -/
theorem cochainForm_zero : cochainForm I ρ n 0 = 0 := by
  simpa using cochainForm_smul (I := I) (ρ := ρ) (0 : ℝ) (0 : (Fin (n + 1) → A) → ℝ)

/-- The cochain form is subtractive. -/
theorem cochainForm_sub (c e : (Fin (n + 1) → A) → ℝ) :
    cochainForm I ρ n (c - e) = cochainForm I ρ n c - cochainForm I ρ n e := by
  rw [eq_sub_iff_add_eq, ← cochainForm_add, sub_add_cancel]

/-- The tuple form at `x` only sees the indices whose supports contain `x`. -/
theorem tupleForm_congr {x : M} {c e : (Fin n → A) → ℝ}
    (h : ∀ a : Fin n → A, (∀ i, x ∈ tsupport (ρ (a i))) → c a = e a) :
    tupleForm I ρ n c x = tupleForm I ρ n e x := by
  induction n with
  | zero => simp [tupleForm, h ![] fun i => i.elim0]
  | succ n ih =>
    simp only [tupleForm_succ, Finset.sum_apply]
    refine sum_congr rfl fun b _ => ?_
    by_cases hb : x ∈ tsupport (ρ b)
    · exact diffWedge_congr rfl (ih fun a ha => h _ (Fin.cases (by simpa using hb) (by simpa using ha)))
    · rw [diffWedge_eq_zero_of_differential (differential_eq_zero hb),
        diffWedge_eq_zero_of_differential (differential_eq_zero hb)]

/-- The cochain form at `x` only sees the indices whose supports contain `x`. -/
theorem cochainForm_congr {x : M} {c e : (Fin (n + 1) → A) → ℝ}
    (h : ∀ a : Fin (n + 1) → A, (∀ i, x ∈ tsupport (ρ (a i))) → c a = e a) :
    cochainForm I ρ n c x = cochainForm I ρ n e x := by
  simp only [cochainForm, Finset.sum_apply]
  refine sum_congr rfl fun b _ => ?_
  by_cases hb : x ∈ tsupport (ρ b)
  · rw [tupleForm_congr fun a ha => h _ (Fin.cases (by simpa using hb) (by simpa using ha))]
  · rw [image_eq_zero_of_notMem_tsupport hb, zero_smul, zero_smul]

/-- The cochain form at `x` vanishes when the cochain vanishes on the tuples at `x`. -/
theorem cochainForm_eq_zero {x : M} {c : (Fin (n + 1) → A) → ℝ}
    (h : ∀ a : Fin (n + 1) → A, (∀ i, x ∈ tsupport (ρ (a i))) → c a = 0) :
    cochainForm I ρ n c x = 0 := by
  rw [cochainForm_congr (e := 0) h, cochainForm_zero]
  rfl

namespace IsPartition

variable (hρ : IsPartition I ρ)
include hρ

omit [IsManifold I ∞ M] in
/-- A partition has sum one as a function. -/
theorem sum_eq_const : (fun x => ∑ a, ρ a x) = fun _ => (1 : ℝ) := funext hρ.sum_eq

/-- The differentials of a partition add up to zero under the wedge. -/
theorem sum_diffWedge (β : (x : M) → TangentSpace I x [⋀^Fin n]→L[ℝ] ℝ) :
    ∑ b, diffWedge I (ρ b) β = 0 := by
  rw [← diffWedge_sum_left univ fun b _ => hρ.smooth b, hρ.sum_eq_const, diffWedge,
    differential_const, wedgeOne_zero_left]

omit [IsManifold I ∞ M] in
/-- The weighted sum of a constant form is the form. -/
theorem sum_smul (β : (x : M) → TangentSpace I x [⋀^Fin n]→L[ℝ] ℝ) :
    ∑ b, (fun x => ρ b x • β x) = β := by
  funext x
  rw [Finset.sum_apply, ← Finset.sum_smul, hρ.sum_eq, one_smul]

/-- The tuple forms are smooth and closed. -/
theorem tupleForm_smooth_closed (c : (Fin n → A) → ℝ) :
    IsSmoothForm I (tupleForm I ρ n c) ∧ extDeriv I (tupleForm I ρ n c) = 0 := by
  induction n with
  | zero =>
    have h1 : IsSmoothForm I (functionForm I fun _ : M => (1 : ℝ)) :=
      isSmoothForm_functionForm contMDiff_const
    refine ⟨h1.const_smul _, ?_⟩
    rw [tupleForm, Manifold.extDeriv_smul, show extDeriv I (functionForm I fun _ : M => (1 : ℝ)) = 0 from
      differential_const (1 : ℝ), smul_zero]
  | succ n ih =>
    have hs : ∀ b, IsSmoothForm I (diffWedge I (ρ b) (tupleForm I ρ n fun t => c (Fin.cons b t))) :=
      fun b => isSmoothForm_diffWedge (hρ.smooth b) (ih _).1
    refine ⟨isSmoothForm_sum univ fun b _ => hs b, ?_⟩
    rw [tupleForm_succ, extDeriv_sum univ fun b _ => hs b]
    exact sum_eq_zero fun b _ => extDeriv_diffWedge_of_closed (hρ.smooth b) (ih _).1 (ih _).2

/-- The tuple form of a coboundary vanishes. -/
theorem tupleForm_coboundary (c : (Fin n → A) → ℝ) :
    tupleForm I ρ (n + 1) (coboundary c) = 0 := by
  induction n with
  | zero =>
    rw [tupleForm_succ]
    simp only [coboundary_zero]
    exact hρ.sum_diffWedge _
  | succ n ih =>
    rw [tupleForm_succ]
    have h : ∀ b, tupleForm I ρ (n + 1) (fun t => coboundary c (Fin.cons b t)) =
        tupleForm I ρ (n + 1) c := fun b => by
      rw [show (fun t => coboundary c (Fin.cons b t)) =
        c - coboundary (fun t => c (Fin.cons b t)) from funext fun t => coboundary_cons c b t,
        tupleForm_sub, ih, sub_zero]
    simp only [h]
    exact hρ.sum_diffWedge _

/-- The cochain form is smooth. -/
theorem isSmoothForm_cochainForm (c : (Fin (n + 1) → A) → ℝ) :
    IsSmoothForm I (cochainForm I ρ n c) :=
  isSmoothForm_sum univ fun b _ => (hρ.tupleForm_smooth_closed _).1.fun_smul (hρ.smooth b)

/-- The derivative of the cochain form is the tuple form. -/
theorem extDeriv_cochainForm_eq (c : (Fin (n + 1) → A) → ℝ) :
    extDeriv I (cochainForm I ρ n c) = tupleForm I ρ (n + 1) c := by
  rw [cochainForm, extDeriv_sum univ fun b _ =>
    (hρ.tupleForm_smooth_closed _).1.fun_smul (hρ.smooth b), tupleForm_succ]
  refine sum_congr rfl fun b _ => ?_
  rw [extDeriv_fun_smul (hρ.smooth b) (hρ.tupleForm_smooth_closed _).1,
    (hρ.tupleForm_smooth_closed _).2]
  simp [diffWedge]
  rfl

/-- **The passage to forms commutes with the differentials**: `d (W c) = W (δ c)`. -/
theorem extDeriv_cochainForm (c : (Fin (n + 1) → A) → ℝ) :
    extDeriv I (cochainForm I ρ n c) = cochainForm I ρ (n + 1) (coboundary c) := by
  rw [hρ.extDeriv_cochainForm_eq, cochainForm]
  have h : ∀ b, tupleForm I ρ (n + 1) (fun t => coboundary c (Fin.cons b t)) =
      tupleForm I ρ (n + 1) c := fun b => by
    rw [show (fun t => coboundary c (Fin.cons b t)) =
      c - coboundary (fun t => c (Fin.cons b t)) from funext fun t => coboundary_cons c b t,
      tupleForm_sub, hρ.tupleForm_coboundary, sub_zero]
  simp only [h]
  exact (hρ.sum_smul _).symm

/-- The form of a cochain whose coboundary vanishes on the tuples at every point is closed. -/
theorem extDeriv_cochainForm_eq_zero {c : (Fin (n + 1) → A) → ℝ}
    (h : ∀ x, ∀ a : Fin (n + 2) → A, (∀ i, x ∈ tsupport (ρ (a i))) → coboundary c a = 0) :
    extDeriv I (cochainForm I ρ n c) = 0 := by
  rw [hρ.extDeriv_cochainForm]
  exact funext fun x => cochainForm_eq_zero (h x)

end IsPartition

section Refinement

variable {B : Type*} [Fintype B] [DecidableEq A] {σ : B → M → ℝ} {π : B → A}

/-- **Refinement of the tuple form**: if `σ` refines `ρ` along `π`, pulling a cochain back along
`π` does not change its form. -/
theorem tupleForm_comp (hσ : IsPartition I σ)
    (h : ∀ a x, ∑ b ∈ univ.filter (fun b => π b = a), σ b x = ρ a x) (c : (Fin n → A) → ℝ) :
    tupleForm I σ n (fun t => c (π ∘ t)) = tupleForm I ρ n c := by
  induction n with
  | zero => simp [tupleForm, Subsingleton.elim (π ∘ ![]) ![]]
  | succ n ih =>
    rw [tupleForm_succ, tupleForm_succ, ← sum_fiberwise univ π]
    refine sum_congr rfl fun a _ => ?_
    rw [show ρ a = fun x => ∑ b ∈ univ.filter (fun b => π b = a), σ b x from
      funext fun x => (h a x).symm, diffWedge_sum_left _ fun b _ => hσ.smooth b]
    refine sum_congr rfl fun b hb => ?_
    rw [← (mem_filter.1 hb).2, ← ih]
    simp [Fin.comp_cons]

/-- **Refinement of the cochain form.** -/
theorem cochainForm_comp (hσ : IsPartition I σ)
    (h : ∀ a x, ∑ b ∈ univ.filter (fun b => π b = a), σ b x = ρ a x)
    (c : (Fin (n + 1) → A) → ℝ) :
    cochainForm I σ n (fun t => c (π ∘ t)) = cochainForm I ρ n c := by
  funext x
  simp only [cochainForm, Finset.sum_apply]
  rw [← sum_fiberwise univ π]
  refine sum_congr rfl fun a _ => ?_
  rw [← h a x, Finset.sum_smul]
  refine sum_congr rfl fun b hb => ?_
  rw [← (mem_filter.1 hb).2, ← tupleForm_comp hσ h fun t => c (Fin.cons (π b) t)]
  simp [Fin.comp_cons]

end Refinement

end CechDeRham
