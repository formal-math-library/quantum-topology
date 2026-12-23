/-
Component calculus of covariant tensors over an algebra of functions with derivations.
-/
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Option
import Mathlib.Data.Real.Basic

/-!
# Covariant tensors by their components

A covariant tensor with slots `κ`, in coordinates indexed by `ι`, is the family of its components
`(κ → ι) → A`, for a commutative algebra `A` of functions.  Indexing the slots by a type, and not
by a natural number, makes the covariant derivative a map from the slots `κ` to `Option κ` (the
new slot is `none`), the product a map to `κ ⊕ κ'`, and every reordering a reindexing along an
equivalence.

* `TensorCalc.reindex`, `TensorCalc.prod`, `TensorCalc.contr`: reordering of the slots, product,
  and contraction of the two outermost slots with a matrix `G`.
* `TensorCalc.slotMul`, `TensorCalc.act`: substitution in one slot by an endomorphism, and by the
  endomorphisms that `G` makes out of the last two slots of a tensor.
* `TensorCalc.cov`: the covariant derivative of components for derivations `∂ i` and symbols `Γ`.
* `TensorCalc.cov_reindex`, `TensorCalc.cov_prod`, `TensorCalc.cov_contr`: it commutes with
  reordering, obeys the Leibniz rule and, if `G` is parallel, commutes with contraction.
-/

namespace TensorCalc

open Finset Function

/-- A derivation of a finite product. -/
theorem derivation_prod {A σ : Type*} [CommRing A] [Algebra ℝ A] [DecidableEq σ]
    (D : Derivation ℝ A A) (f : σ → A) (s : Finset σ) :
    D (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * D (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, D.leibniz, ih, sum_insert ha, erase_insert ha, smul_eq_mul, smul_eq_mul,
      add_comm, mul_sum]
    refine congrArg₂ (· + ·) rfl (sum_congr rfl fun i hi => ?_)
    have hia : a ≠ i := fun h => ha (h ▸ hi)
    rw [erase_insert_of_ne hia, prod_insert fun h => ha (mem_of_mem_erase h), mul_assoc]

variable {ι : Type*}

/-- Components with the index `a` in the new slot. -/
def cons {κ : Type*} (a : ι) (I : κ → ι) : Option κ → ι := fun o => o.elim a I

@[simp] theorem cons_none {κ : Type*} (a : ι) (I : κ → ι) : cons a I none = a := rfl

@[simp] theorem cons_some {κ : Type*} (a : ι) (I : κ → ι) (s : κ) : cons a I (some s) = I s := rfl

/-- Every index family on `Option κ` is of the form `cons a I`. -/
theorem cons_eta {κ : Type*} (I : Option κ → ι) : cons (I none) (fun s => I (some s)) = I := by
  funext o; cases o <;> rfl

theorem update_cons_none {κ : Type*} [DecidableEq κ] (a l : ι) (I : κ → ι) :
    update (cons a I) none l = cons l I := by
  funext o; cases o <;> simp [cons]

theorem update_cons_some {κ : Type*} [DecidableEq κ] (a l : ι) (I : κ → ι) (s : κ) :
    update (cons a I) (some s) l = cons a (update I s l) := by
  funext o; cases o with
  | none => simp
  | some t => by_cases h : t = s <;> simp [h, cons, update]

section Ring

variable {A : Type*} [CommRing A]

/-- Reordering of the slots along an equivalence. -/
def reindex {κ κ' : Type*} (e : κ ≃ κ') (T : (κ → ι) → A) : (κ' → ι) → A :=
  fun I => T fun s => I (e s)

/-- The product of two tensors. -/
def prod {κ κ' : Type*} (T : (κ → ι) → A) (S : (κ' → ι) → A) : (κ ⊕ κ' → ι) → A :=
  fun I => T (fun s => I (Sum.inl s)) * S (fun s => I (Sum.inr s))

/-- The contraction of the two outermost slots with `G`. -/
def contr [Fintype ι] {κ : Type*} (G : ι → ι → A) (T : (Option (Option κ) → ι) → A) :
    (κ → ι) → A :=
  fun I => ∑ a, ∑ b, G a b * T (cons a (cons b I))

/-- Substitution by the endomorphism `M` in the slot `s`. -/
def slotMul [Fintype ι] {κ : Type*} [DecidableEq κ] (M : ι → ι → A) (s : κ) (T : (κ → ι) → A) :
    (κ → ι) → A :=
  fun I => ∑ l, M (I s) l * T (update I s l)

/-- The product of `P` and `T`, contracted by `G` in the last slot of `P` and the slot `s` of `T`,
which is replaced by the slot of `P` before the last. -/
def act [Fintype ι] {π κ : Type*} [DecidableEq κ] (G : ι → ι → A)
    (P : (π ⊕ Bool → ι) → A) (s : κ) (T : (κ → ι) → A) : (π ⊕ κ → ι) → A :=
  fun I => ∑ a, ∑ b, G a b *
    (P (Sum.elim (fun p => I (Sum.inl p)) (fun c => cond c a (I (Sum.inr s)))) *
      T (update (fun u => I (Sum.inr u)) s b))

/-- The equivalence of slots that makes `act` a contraction of a product. -/
def actEquiv (π : Type*) {κ : Type*} [DecidableEq κ] (s : κ) :
    (π ⊕ Bool) ⊕ κ ≃ Option (Option (π ⊕ κ)) where
  toFun := fun x => match x with
    | .inl (.inl p) => some (some (.inl p))
    | .inl (.inr true) => none
    | .inl (.inr false) => some (some (.inr s))
    | .inr u => if u = s then some none else some (some (.inr u))
  invFun := fun x => match x with
    | none => .inl (.inr true)
    | some none => .inr s
    | some (some (.inl p)) => .inl (.inl p)
    | some (some (.inr u)) => if u = s then .inl (.inr false) else .inr u
  left_inv := by
    rintro ((p | (_ | _)) | u) <;> simp only
    · simp
    · by_cases h : u = s <;> simp [h]
  right_inv := by
    rintro (_ | _ | (p | u)) <;> simp only
    · simp
    · by_cases h : u = s <;> simp [h]

/-- `act` is the contraction of a reordered product. -/
theorem act_eq_contr [Fintype ι] {π κ : Type*} [DecidableEq κ] (G : ι → ι → A)
    (P : (π ⊕ Bool → ι) → A) (s : κ) (T : (κ → ι) → A) :
    act G P s T = contr G (reindex (actEquiv π s) (prod P T)) := by
  funext I
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => congrArg (G a b * ·) ?_
  refine congrArg₂ (· * ·) (congrArg P ?_) (congrArg T ?_) <;> funext u
  · rcases u with p | (_ | _) <;> simp [actEquiv]
  · by_cases h : u = s
    · subst h; simp [actEquiv]
    · simp [actEquiv, h]

theorem contr_add [Fintype ι] {κ : Type*} (G : ι → ι → A)
    (T S : (Option (Option κ) → ι) → A) : contr G (T + S) = contr G T + contr G S := by
  funext I
  simp only [contr, Pi.add_apply, mul_add, sum_add_distrib]

end Ring

section Derivative

variable [Fintype ι] {A : Type*} [CommRing A] [Algebra ℝ A]
variable (d : ι → Derivation ℝ A A) (Γ : ι → ι → ι → A)

/-- The covariant derivative of components: `Γ i j l` is the component `l` of `∇_i e_j`. -/
def cov {κ : Type*} [Fintype κ] [DecidableEq κ] (T : (κ → ι) → A) : (Option κ → ι) → A :=
  fun I => d (I none) (T fun s => I (some s)) -
    ∑ s, ∑ l, Γ (I none) (I (some s)) l * T (update (fun u => I (some u)) s l)

variable {d Γ} {κ κ' : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']

theorem cov_cons (T : (κ → ι) → A) (i : ι) (I : κ → ι) :
    cov d Γ T (cons i I) = d i (T I) - ∑ s, ∑ l, Γ i (I s) l * T (update I s l) := rfl

theorem cov_add (T S : (κ → ι) → A) : cov d Γ (T + S) = cov d Γ T + cov d Γ S := by
  funext I
  simp only [cov, Pi.add_apply, map_add, mul_add, sum_add_distrib]
  ring

theorem cov_neg (T : (κ → ι) → A) : cov d Γ (-T) = -cov d Γ T := by
  funext I
  simp only [cov, Pi.neg_apply, map_neg, mul_neg, sum_neg_distrib]
  ring

theorem cov_sub (T S : (κ → ι) → A) : cov d Γ (T - S) = cov d Γ T - cov d Γ S := by
  rw [sub_eq_add_neg, cov_add, cov_neg, sub_eq_add_neg]

theorem cov_zero : cov d Γ (0 : (κ → ι) → A) = 0 := by
  funext I
  simp [cov]

theorem cov_smul (c : ℝ) (T : (κ → ι) → A) : cov d Γ (c • T) = c • cov d Γ T := by
  funext I
  simp only [cov, Pi.smul_apply, Derivation.map_smul, mul_smul_comm, ← smul_sum, smul_sub]

/-- The covariant derivative commutes with a reordering of the slots. -/
theorem cov_reindex (e : κ ≃ κ') (T : (κ → ι) → A) :
    cov d Γ (reindex e T) = reindex e.optionCongr (cov d Γ T) := by
  funext I
  simp only [cov, reindex, Equiv.optionCongr_apply, Option.map_none, Option.map_some]
  refine congrArg₂ (· - ·) rfl ?_
  rw [← e.sum_comp]
  refine sum_congr rfl fun s _ => sum_congr rfl fun l _ => congrArg (_ * T ·) ?_
  funext u
  by_cases h : u = s
  · subst h; simp
  · simp [h]

/-- The slots of `(∇T) ⊗ S` inside those of `∇(T ⊗ S)`. -/
def covLeftEquiv (κ κ' : Type*) : Option κ ⊕ κ' ≃ Option (κ ⊕ κ') where
  toFun := Sum.elim (fun o => o.map Sum.inl) (fun u => some (Sum.inr u))
  invFun := fun o => o.elim (Sum.inl none) (Sum.elim (fun s => Sum.inl (some s)) Sum.inr)
  left_inv := by rintro ((_ | s) | u) <;> rfl
  right_inv := by rintro (_ | (s | u)) <;> rfl

/-- The slots of `T ⊗ (∇S)` inside those of `∇(T ⊗ S)`. -/
def covRightEquiv (κ κ' : Type*) : κ ⊕ Option κ' ≃ Option (κ ⊕ κ') where
  toFun := Sum.elim (fun s => some (Sum.inl s)) (fun o => o.map Sum.inr)
  invFun := fun o => o.elim (Sum.inr none) (Sum.elim Sum.inl (fun u => Sum.inr (some u)))
  left_inv := by rintro (s | (_ | u)) <;> rfl
  right_inv := by rintro (_ | (s | u)) <;> rfl

/-- The Leibniz rule. -/
theorem cov_prod (T : (κ → ι) → A) (S : (κ' → ι) → A) :
    cov d Γ (prod T S) = reindex (covLeftEquiv κ κ') (prod (cov d Γ T) S) +
      reindex (covRightEquiv κ κ') (prod T (cov d Γ S)) := by
  funext I
  simp only [Pi.add_apply, cov, reindex, prod, covLeftEquiv, covRightEquiv, Equiv.coe_fn_mk,
    Sum.elim_inl, Sum.elim_inr, Option.map_none, Option.map_some, Derivation.leibniz, smul_eq_mul,
    Fintype.sum_sum_type]
  have h1 : ∀ (s : κ) (l : ι), (fun u => update (fun v => I (some v)) (Sum.inl s) l (Sum.inl u)) =
      update (fun u => I (some (Sum.inl u))) s l := fun s l => by
    funext u; by_cases h : u = s <;> simp [h]
  have h2 : ∀ (s : κ) (l : ι), (fun u => update (fun v => I (some v)) (Sum.inl s) l (Sum.inr u)) =
      fun u : κ' => I (some (Sum.inr u)) := fun s l => by funext u; simp
  have h3 : ∀ (s : κ') (l : ι), (fun u => update (fun v => I (some v)) (Sum.inr s) l (Sum.inl u)) =
      fun u : κ => I (some (Sum.inl u)) := fun s l => by funext u; simp
  have h4 : ∀ (s : κ') (l : ι), (fun u => update (fun v => I (some v)) (Sum.inr s) l (Sum.inr u)) =
      update (fun u => I (some (Sum.inr u))) s l := fun s l => by
    funext u; by_cases h : u = s <;> simp [h]
  simp only [h1, h2, h3, h4, sub_mul, sum_mul, ← mul_assoc, mul_comm
    (T fun u => I (some (Sum.inl u)))]
  ring

/-- The slots that a contraction moves under the covariant derivative: the derivative slot goes
inside the two contracted ones. -/
def covContrEquiv (κ : Type*) :
    Option (Option (Option κ)) ≃ Option (Option (Option κ)) where
  toFun := fun o => o.elim (some (some none)) fun o => o.elim none fun o =>
    o.elim (some none) fun s => some (some (some s))
  invFun := fun o => o.elim (some none) fun o => o.elim (some (some none)) fun o =>
    o.elim none fun s => some (some (some s))
  left_inv := by rintro (_ | _ | _ | s) <;> rfl
  right_inv := by rintro (_ | _ | _ | s) <;> rfl

omit [Fintype ι] [CommRing A] [Algebra ℝ A] [Fintype κ] [DecidableEq κ] in
theorem reindex_covContrEquiv (T : (Option (Option (Option κ)) → ι) → A) (a b i : ι) (I : κ → ι) :
    reindex (covContrEquiv κ) T (cons a (cons b (cons i I))) = T (cons i (cons a (cons b I))) :=
  congrArg T (funext fun o => by rcases o with _ | _ | _ | s <;> rfl)

variable {G : ι → ι → A}

/-- If `G` is parallel, the covariant derivative commutes with contraction. -/
theorem cov_contr
    (hG : ∀ i a b, d i (G a b) + ∑ l, (Γ i l a * G l b + Γ i l b * G a l) = 0)
    (T : (Option (Option κ) → ι) → A) :
    cov d Γ (contr G T) = contr G (reindex (covContrEquiv κ) (cov d Γ T)) := by
  funext J
  rw [← cons_eta J]
  generalize J none = i
  generalize (fun s => J (some s)) = I
  have key : ∑ a, ∑ b, (d i (G a b) * T (cons a (cons b I)) +
      G a b * ∑ l, (Γ i a l * T (cons l (cons b I)) + Γ i b l * T (cons a (cons l I)))) = 0 := by
    have e1 : ∑ a, ∑ b, G a b * ∑ l, Γ i a l * T (cons l (cons b I)) =
        ∑ a, ∑ b, (∑ l, Γ i l a * G l b) * T (cons a (cons b I)) := by
      simp only [mul_sum, sum_mul]
      calc ∑ a, ∑ b, ∑ l, G a b * (Γ i a l * T (cons l (cons b I)))
          = ∑ b, ∑ a, ∑ l, G a b * (Γ i a l * T (cons l (cons b I))) := sum_comm
        _ = ∑ b, ∑ l, ∑ a, G a b * (Γ i a l * T (cons l (cons b I))) :=
          sum_congr rfl fun b _ => sum_comm
        _ = ∑ l, ∑ b, ∑ a, G a b * (Γ i a l * T (cons l (cons b I))) := sum_comm
        _ = _ := sum_congr rfl fun l _ => sum_congr rfl fun b _ => sum_congr rfl fun a _ => by
          ring
    have e2 : ∑ a, ∑ b, G a b * ∑ l, Γ i b l * T (cons a (cons l I)) =
        ∑ a, ∑ b, (∑ l, Γ i l b * G a l) * T (cons a (cons b I)) := by
      simp only [mul_sum, sum_mul]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun b _ => sum_congr rfl fun l _ => by ring
    simp only [sum_add_distrib, mul_add]
    rw [e1, e2, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_eq_zero fun a _ => ?_
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_eq_zero fun b _ => ?_
    rw [← add_mul, ← add_mul, ← sum_add_distrib, hG i a b, zero_mul]
  rw [cov_cons]
  simp only [contr, reindex_covContrEquiv, cov_cons, Fintype.sum_option, cons_none, cons_some,
    update_cons_none, update_cons_some, map_sum, Derivation.leibniz, smul_eq_mul]
  have e3 : ∑ s, ∑ l, Γ i (I s) l * ∑ a, ∑ b, G a b * T (cons a (cons b (update I s l))) =
      ∑ a, ∑ b, G a b * ∑ s, ∑ l, Γ i (I s) l * T (cons a (cons b (update I s l))) := by
    simp only [mul_sum]
    calc ∑ s, ∑ l, ∑ a, ∑ b, Γ i (I s) l * (G a b * T (cons a (cons b (update I s l))))
        = ∑ s, ∑ a, ∑ l, ∑ b, Γ i (I s) l * (G a b * T (cons a (cons b (update I s l)))) :=
          sum_congr rfl fun s _ => sum_comm
      _ = ∑ a, ∑ s, ∑ l, ∑ b, Γ i (I s) l * (G a b * T (cons a (cons b (update I s l)))) :=
          sum_comm
      _ = ∑ a, ∑ s, ∑ b, ∑ l, Γ i (I s) l * (G a b * T (cons a (cons b (update I s l)))) :=
          sum_congr rfl fun a _ => sum_congr rfl fun s _ => sum_comm
      _ = ∑ a, ∑ b, ∑ s, ∑ l, Γ i (I s) l * (G a b * T (cons a (cons b (update I s l)))) :=
          sum_congr rfl fun a _ => sum_comm
      _ = _ := by simp only [mul_left_comm]
  rw [e3, ← sub_eq_zero, ← key, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  simp only [sum_add_distrib]
  ring

end Derivative

end TensorCalc
