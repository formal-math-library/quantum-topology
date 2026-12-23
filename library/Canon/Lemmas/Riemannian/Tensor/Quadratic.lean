/-
Expressions that are linear or quadratic in the covariant derivatives of the curvature tensor.
-/
import Canon.Lemmas.Riemannian.Tensor.Bianchi

/-!
# Linear and quadratic expressions in the curvature

`LeviCivita.curvDeriv k` is the `k`-th covariant derivative of the curvature tensor, on the slots
`Fin (4 + k)`.  `LeviCivita.IsLin k T` says that `T` is built from it by linear combinations,
reorderings and contractions, and `LeviCivita.IsQuad k T` that `T` is built in this way from
products of an `IsLin i` and an `IsLin j` expression with `i + j = k`.

* `LeviCivita.IsLin.nabla`, `LeviCivita.IsQuad.nabla`: the covariant derivative raises the order
  by one.
* `LeviCivita.IsLin.norm_le`, `LeviCivita.IsQuad.norm_le`: at every point where the metric is
  semidefinite the norm is bounded by the norms of the derivatives, resp. by their products.
* `LeviCivita.IsLin.commutator`: a commutator of second derivatives is quadratic.
-/

namespace TensorCalc

open Finset Function

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra ℝ A]

/-- The slots of the curvature tensor as `Fin 4`. -/
def rmEquiv : Fin 2 ⊕ Bool ≃ Fin 4 :=
  (Equiv.sumCongr (Equiv.refl _) finTwoEquiv.symm).trans finSumFinEquiv

/-- The value of a tensor at a point. -/
def evalT {κ : Type*} (φ : A →ₐ[ℝ] ℝ) (T : (κ → ι) → A) : (κ → ι) → ℝ := fun I => φ (T I)

omit [Fintype ι] [DecidableEq ι] in
theorem evalT_zero {κ : Type*} (φ : A →ₐ[ℝ] ℝ) : evalT φ (0 : (κ → ι) → A) = 0 := by
  funext I
  simp [evalT]

omit [Fintype ι] [DecidableEq ι] in
theorem evalT_add {κ : Type*} (φ : A →ₐ[ℝ] ℝ) (T S : (κ → ι) → A) :
    evalT φ (T + S) = evalT φ T + evalT φ S := by
  funext I
  simp [evalT]

omit [Fintype ι] [DecidableEq ι] in
theorem evalT_smul {κ : Type*} (φ : A →ₐ[ℝ] ℝ) (c : ℝ) (T : (κ → ι) → A) :
    evalT φ (c • T) = c • evalT φ T := by
  funext I
  simp [evalT]

omit [Fintype ι] [DecidableEq ι] in
theorem evalT_prod {κ κ' : Type*} (φ : A →ₐ[ℝ] ℝ) (T : (κ → ι) → A) (S : (κ' → ι) → A) :
    evalT φ (prod T S) = prod (evalT φ T) (evalT φ S) := by
  funext I
  simp [evalT, prod]

omit [DecidableEq ι] in
theorem evalT_contr {κ : Type*} (φ : A →ₐ[ℝ] ℝ) (G : ι → ι → A)
    (T : (Option (Option κ) → ι) → A) :
    evalT φ (contr G T) = contr (fun a b => φ (G a b)) (evalT φ T) := by
  funext I
  simp [evalT, contr, map_sum]

namespace LeviCivita

variable (C : LeviCivita ι A)

/-- The iterated covariant derivatives of the curvature tensor. -/
def curvDeriv : (k : ℕ) → (Fin (4 + k) → ι) → A
  | 0 => reindex rmEquiv C.rm
  | k + 1 => reindex (finSuccEquiv (4 + k)).symm (C.nabla (curvDeriv k))

/-- The square of the norm of the `k`-th covariant derivative of the curvature tensor. -/
def curvSq (k : ℕ) : A := inner C.G (C.curvDeriv k) (C.curvDeriv k)

/-- The norm at a point of the `k`-th covariant derivative of the curvature tensor. -/
noncomputable def curvNorm (φ : A →ₐ[ℝ] ℝ) (k : ℕ) : ℝ :=
  tensorNorm (fun a b => φ (C.G a b)) (evalT φ (C.curvDeriv k))

theorem curvNorm_nonneg (φ : A →ₐ[ℝ] ℝ) (k : ℕ) : 0 ≤ C.curvNorm φ k := tensorNorm_nonneg _

theorem curvNorm_eq_sqrt (φ : A →ₐ[ℝ] ℝ) (k : ℕ) : C.curvNorm φ k = √(φ (C.curvSq k)) := by
  rw [curvSq, map_inner φ]
  rfl

/-- The products of norms of derivatives of total order `k`. -/
noncomputable def quadNorm (φ : A →ₐ[ℝ] ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range (k + 1), C.curvNorm φ i * C.curvNorm φ (k - i)

/-- Expressions linear in the `k`-th covariant derivative of the curvature tensor. -/
inductive IsLin : ℕ → {κ : Type} → ((κ → ι) → A) → Prop
  | atom (k : ℕ) : IsLin k (C.curvDeriv k)
  | zero (k : ℕ) (κ : Type) : IsLin k (0 : (κ → ι) → A)
  | add {k : ℕ} {κ : Type} {T S : (κ → ι) → A} : IsLin k T → IsLin k S → IsLin k (T + S)
  | smul {k : ℕ} {κ : Type} (c : ℝ) {T : (κ → ι) → A} : IsLin k T → IsLin k (c • T)
  | reindex {k : ℕ} {κ κ' : Type} (e : κ ≃ κ') {T : (κ → ι) → A} :
      IsLin k T → IsLin k (reindex e T)
  | contr {k : ℕ} {κ : Type} {T : (Option (Option κ) → ι) → A} :
      IsLin k T → IsLin k (contr C.G T)

/-- Expressions quadratic in the curvature with derivatives of total order `k`. -/
inductive IsQuad : ℕ → {κ : Type} → ((κ → ι) → A) → Prop
  | prod {i j : ℕ} {κ κ' : Type} {T : (κ → ι) → A} {S : (κ' → ι) → A} :
      C.IsLin i T → C.IsLin j S → IsQuad (i + j) (prod T S)
  | zero (k : ℕ) (κ : Type) : IsQuad k (0 : (κ → ι) → A)
  | add {k : ℕ} {κ : Type} {T S : (κ → ι) → A} : IsQuad k T → IsQuad k S → IsQuad k (T + S)
  | smul {k : ℕ} {κ : Type} (c : ℝ) {T : (κ → ι) → A} : IsQuad k T → IsQuad k (c • T)
  | reindex {k : ℕ} {κ κ' : Type} (e : κ ≃ κ') {T : (κ → ι) → A} :
      IsQuad k T → IsQuad k (reindex e T)
  | contr {k : ℕ} {κ : Type} {T : (Option (Option κ) → ι) → A} :
      IsQuad k T → IsQuad k (contr C.G T)

variable {C}

theorem IsLin.neg {k : ℕ} {κ : Type} {T : (κ → ι) → A} (h : C.IsLin k T) : C.IsLin k (-T) := by
  simpa using h.smul (-1)

theorem IsLin.sub {k : ℕ} {κ : Type} {T S : (κ → ι) → A} (h : C.IsLin k T) (h' : C.IsLin k S) :
    C.IsLin k (T - S) := sub_eq_add_neg T S ▸ h.add h'.neg

theorem IsQuad.neg {k : ℕ} {κ : Type} {T : (κ → ι) → A} (h : C.IsQuad k T) : C.IsQuad k (-T) := by
  simpa using h.smul (-1)

theorem IsQuad.sub {k : ℕ} {κ : Type} {T S : (κ → ι) → A} (h : C.IsQuad k T)
    (h' : C.IsQuad k S) : C.IsQuad k (T - S) := sub_eq_add_neg T S ▸ h.add h'.neg

theorem IsQuad.sum {k : ℕ} {κ : Type} {σ : Type*} (u : Finset σ) {T : σ → (κ → ι) → A}
    (h : ∀ i ∈ u, C.IsQuad k (T i)) : C.IsQuad k (∑ i ∈ u, T i) :=
  sum_induction T (C.IsQuad k) (fun _ _ => IsQuad.add) (IsQuad.zero k κ) h

theorem isLin_rm : C.IsLin 0 C.rm := by
  have h := (IsLin.atom (C := C) 0).reindex rmEquiv.symm
  have e : TensorCalc.reindex rmEquiv.symm (C.curvDeriv 0) = C.rm := by
    funext I
    simp [curvDeriv, TensorCalc.reindex]
  exact e ▸ h

theorem isLin_ricTensor : C.IsLin 0 C.ricTensor :=
  C.ricTensor_eq_contr ▸ (isLin_rm.reindex _).contr

/-- A product in one slot of linear expressions is quadratic. -/
theorem IsLin.act {i j : ℕ} {π κ : Type} [DecidableEq κ] {P : (π ⊕ Bool → ι) → A}
    {T : (κ → ι) → A} (hP : C.IsLin i P) (hT : C.IsLin j T) (s : κ) :
    C.IsQuad (i + j) (act C.G P s T) := by
  rw [act_eq_contr]
  exact ((IsQuad.prod hP hT).reindex _).contr

omit [DecidableEq ι] in
theorem cov_congr_inst {κ : Type*} {d : ι → Derivation ℝ A A} {Γ : ι → ι → ι → A}
    (f f' : Fintype κ) (g g' : DecidableEq κ) (T : (κ → ι) → A) :
    @cov ι _ A _ _ d Γ κ f g T = @cov ι _ A _ _ d Γ κ f' g' T := by
  rw [Subsingleton.elim f f', Subsingleton.elim g g']

/-- The covariant derivative raises the order of a linear expression by one. -/
theorem IsLin.nabla {k : ℕ} {κ : Type} {T : (κ → ι) → A} (h : C.IsLin k T) [Fintype κ]
    [DecidableEq κ] : C.IsLin (k + 1) (C.nabla T) := by
  revert ‹Fintype κ› ‹DecidableEq κ›
  induction h with
  | atom =>
    intro f g
    have h := (IsLin.atom (C := C) (k + 1)).reindex (finSuccEquiv (4 + k))
    have e : TensorCalc.reindex (finSuccEquiv (4 + k)) (C.curvDeriv (k + 1)) =
        C.nabla (C.curvDeriv k) := by
      funext I
      simp only [curvDeriv, TensorCalc.reindex, Equiv.apply_symm_apply]
      exact congrFun (cov_congr_inst _ _ _ _ _) I
    rw [e] at h
    exact h
  | zero κ =>
    intro f g
    rw [LeviCivita.nabla, cov_zero]
    exact .zero _ _
  | add _ _ ih ih' =>
    intro f g
    rw [LeviCivita.nabla, cov_add]
    exact ih.add ih'
  | smul c _ ih =>
    intro f g
    rw [LeviCivita.nabla, cov_smul]
    exact ih.smul c
  | @reindex κ κ' e T _ ih =>
    intro f g
    classical
    let := Fintype.ofEquiv κ' e.symm
    rw [LeviCivita.nabla, cov_reindex]
    exact ih.reindex _
  | contr _ ih =>
    intro f g
    rw [LeviCivita.nabla, cov_contr C.parallel_G]
    exact (ih.reindex _).contr

/-- The covariant derivative raises the order of a quadratic expression by one. -/
theorem IsQuad.nabla {k : ℕ} {κ : Type} {T : (κ → ι) → A} (h : C.IsQuad k T) [Fintype κ]
    [DecidableEq κ] : C.IsQuad (k + 1) (C.nabla T) := by
  revert ‹Fintype κ› ‹DecidableEq κ›
  induction h with
  | @prod i j κ κ' T S hT hS =>
    intro f g
    classical
    let := Fintype.ofInjective (Sum.inl : κ → κ ⊕ κ') Sum.inl_injective
    let := Fintype.ofInjective (Sum.inr : κ' → κ ⊕ κ') Sum.inr_injective
    rw [LeviCivita.nabla, cov_congr_inst f (instFintypeSum κ κ') g instDecidableEqSum, cov_prod]
    refine .add (.reindex _ ?_) (.reindex _ ?_)
    · rw [Nat.add_right_comm]
      exact .prod hT.nabla hS
    · rw [Nat.add_assoc]
      exact .prod hT hS.nabla
  | zero κ =>
    intro f g
    rw [LeviCivita.nabla, cov_zero]
    exact .zero _ _
  | add _ _ ih ih' =>
    intro f g
    rw [LeviCivita.nabla, cov_add]
    exact ih.add ih'
  | smul c _ ih =>
    intro f g
    rw [LeviCivita.nabla, cov_smul]
    exact ih.smul c
  | @reindex k κ κ' e T _ ih =>
    intro f g
    classical
    let := Fintype.ofEquiv κ' e.symm
    rw [LeviCivita.nabla, cov_reindex]
    exact ih.reindex _
  | contr _ ih =>
    intro f g
    rw [LeviCivita.nabla, cov_contr C.parallel_G]
    exact (ih.reindex _).contr

/-- A commutator of second derivatives of a linear expression is quadratic. -/
theorem IsLin.commutator {k : ℕ} {κ : Type} {T : (κ → ι) → A} (h : C.IsLin k T) [Fintype κ]
    [DecidableEq κ] : C.IsQuad k (C.commutator T) := by
  rw [C.commutator_eq]
  refine (IsQuad.sum _ fun s _ => .reindex _ ?_).neg
  exact Nat.zero_add k ▸ isLin_rm.act h s

/-- The norm of a linear expression is bounded by that of the derivative, at every point where
the metric is semidefinite. -/
theorem IsLin.norm_le {k : ℕ} {κ : Type} {T : (κ → ι) → A} (h : C.IsLin k T) [Fintype κ]
    [DecidableEq κ] : ∃ c, 0 ≤ c ∧ ∀ φ : A →ₐ[ℝ] ℝ, IsGram (fun a b => φ (C.G a b)) →
      tensorNorm (fun a b => φ (C.G a b)) (evalT φ T) ≤ c * C.curvNorm φ k := by
  revert ‹Fintype κ› ‹DecidableEq κ›
  induction h with
  | atom =>
    intro f g
    refine ⟨1, zero_le_one, fun φ _ => ?_⟩
    rw [one_mul, curvNorm, Subsingleton.elim f (Fin.fintype _), Subsingleton.elim g (instDecidableEqFin _)]
  | zero κ =>
    intro f g
    exact ⟨0, le_rfl, fun φ _ => by rw [evalT_zero, tensorNorm_zero, zero_mul]⟩
  | add _ _ ih ih' =>
    intro f g
    obtain ⟨c, hc, hb⟩ := ih
    obtain ⟨c', hc', hb'⟩ := ih'
    refine ⟨c + c', add_nonneg hc hc', fun φ hφ => ?_⟩
    rw [evalT_add, add_mul]
    exact (tensorNorm_add_le hφ _ _).trans (add_le_add (hb φ hφ) (hb' φ hφ))
  | smul a _ ih =>
    intro f g
    obtain ⟨c, hc, hb⟩ := ih
    refine ⟨|a| * c, mul_nonneg (abs_nonneg a) hc, fun φ hφ => ?_⟩
    rw [evalT_smul, tensorNorm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb φ hφ) (abs_nonneg a)
  | @reindex κ κ' e T _ ih =>
    intro f g
    classical
    let := Fintype.ofEquiv κ' e.symm
    obtain ⟨c, hc, hb⟩ := ih
    exact ⟨c, hc, fun φ hφ => (tensorNorm_reindex e (evalT φ T)).le.trans (hb φ hφ)⟩
  | contr _ ih =>
    intro f g
    obtain ⟨c, hc, hb⟩ := ih
    refine ⟨Fintype.card ι * c, by positivity, fun φ hφ => ?_⟩
    rw [evalT_contr, mul_assoc]
    exact (tensorNorm_contr_le hφ _).trans (mul_le_mul_of_nonneg_left (hb φ hφ) (Nat.cast_nonneg _))

/-- The norm of a quadratic expression is bounded by the products of the norms of the derivatives
of total order `k`. -/
theorem IsQuad.norm_le {k : ℕ} {κ : Type} {T : (κ → ι) → A} (h : C.IsQuad k T) [Fintype κ]
    [DecidableEq κ] : ∃ c, 0 ≤ c ∧ ∀ φ : A →ₐ[ℝ] ℝ, IsGram (fun a b => φ (C.G a b)) →
      tensorNorm (fun a b => φ (C.G a b)) (evalT φ T) ≤ c * C.quadNorm φ k := by
  revert ‹Fintype κ› ‹DecidableEq κ›
  induction h with
  | @prod i j κ κ' T S hT hS =>
    intro f g
    classical
    let := Fintype.ofInjective (Sum.inl : κ → κ ⊕ κ') Sum.inl_injective
    let := Fintype.ofInjective (Sum.inr : κ' → κ ⊕ κ') Sum.inr_injective
    rw [Subsingleton.elim f (instFintypeSum κ κ'), Subsingleton.elim g instDecidableEqSum]
    obtain ⟨c, hc, hb⟩ := hT.norm_le
    obtain ⟨c', hc', hb'⟩ := hS.norm_le
    refine ⟨c * c', mul_nonneg hc hc', fun φ hφ => ?_⟩
    rw [evalT_prod, tensorNorm_prod hφ]
    refine (mul_le_mul (hb φ hφ) (hb' φ hφ) (tensorNorm_nonneg _)
      (mul_nonneg hc (C.curvNorm_nonneg φ i))).trans ?_
    rw [mul_mul_mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hc hc')
    have hmem : i ∈ range (i + j + 1) := by simp
    have := single_le_sum (f := fun l => C.curvNorm φ l * C.curvNorm φ (i + j - l))
      (fun l _ => mul_nonneg (C.curvNorm_nonneg φ _) (C.curvNorm_nonneg φ _)) hmem
    simpa [quadNorm] using this
  | zero κ =>
    intro f g
    exact ⟨0, le_rfl, fun φ _ => by rw [evalT_zero, tensorNorm_zero, zero_mul]⟩
  | add _ _ ih ih' =>
    intro f g
    obtain ⟨c, hc, hb⟩ := ih
    obtain ⟨c', hc', hb'⟩ := ih'
    refine ⟨c + c', add_nonneg hc hc', fun φ hφ => ?_⟩
    rw [evalT_add, add_mul]
    exact (tensorNorm_add_le hφ _ _).trans (add_le_add (hb φ hφ) (hb' φ hφ))
  | smul a _ ih =>
    intro f g
    obtain ⟨c, hc, hb⟩ := ih
    refine ⟨|a| * c, mul_nonneg (abs_nonneg a) hc, fun φ hφ => ?_⟩
    rw [evalT_smul, tensorNorm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb φ hφ) (abs_nonneg a)
  | @reindex k κ κ' e T _ ih =>
    intro f g
    classical
    let := Fintype.ofEquiv κ' e.symm
    obtain ⟨c, hc, hb⟩ := ih
    exact ⟨c, hc, fun φ hφ => (tensorNorm_reindex e (evalT φ T)).le.trans (hb φ hφ)⟩
  | contr _ ih =>
    intro f g
    obtain ⟨c, hc, hb⟩ := ih
    refine ⟨Fintype.card ι * c, by positivity, fun φ hφ => ?_⟩
    rw [evalT_contr, mul_assoc]
    exact (tensorNorm_contr_le hφ _).trans (mul_le_mul_of_nonneg_left (hb φ hφ) (Nat.cast_nonneg _))

end LeviCivita

end TensorCalc
