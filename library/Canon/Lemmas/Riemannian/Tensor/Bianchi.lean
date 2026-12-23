/-
The symmetries of the curvature of Levi-Civita data and the identities of Bianchi.
-/
import Canon.Lemmas.Riemannian.Tensor.Connection

/-!
# The curvature tensor of Levi-Civita data

`TensorCalc.LeviCivita.rm` is the curvature tensor with all indices down, a tensor on the slots
`Fin 2 ⊕ Bool`: the pair of the endomorphism and the pair of the plane, so that the identity of
Ricci reads `[∇, ∇] T = -∑ act G rm s T`.

* `LeviCivita.rmLow_bianchi`, `LeviCivita.rmLow_pair`, `LeviCivita.ric_symm`: the algebraic
  symmetries.
* `LeviCivita.nablaRm_bianchi`: the second identity of Bianchi.
* `LeviCivita.sum_G_nablaRm`: its contraction.
* `LeviCivita.commutator_eq`: the commutator of second covariant derivatives as a product with
  the curvature tensor.
-/

namespace TensorCalc

open Finset Function

/-- The index family `(i, j, k, l)` on the slots of the curvature tensor. -/
def quad {ι : Type*} (i j k l : ι) : Fin 2 ⊕ Bool → ι :=
  Sum.elim (fun p => if p = 0 then i else j) (fun c => cond c l k)

/-- The two slots of a second derivative, before the slots of the tensor. -/
def pairEquiv (κ : Type*) : Fin 2 ⊕ κ ≃ Option (Option κ) where
  toFun := Sum.elim (fun p => if p = 0 then none else some none) (fun u => some (some u))
  invFun := fun o => o.elim (Sum.inl 0) fun o => o.elim (Sum.inl 1) Sum.inr
  left_inv := by
    rintro (p | u)
    · fin_cases p <;> rfl
    · rfl
  right_inv := by rintro (_ | _ | u) <;> rfl

namespace LeviCivita

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra ℝ A]
  (C : LeviCivita ι A)

/-- The components of the curvature tensor with all indices down. -/
def rmLow (i j k l : ι) : A := ∑ m, C.R i j k m * C.g m l

/-- The curvature tensor. -/
def rm : (Fin 2 ⊕ Bool → ι) → A :=
  fun I => C.rmLow (I (Sum.inl 0)) (I (Sum.inl 1)) (I (Sum.inr false)) (I (Sum.inr true))

@[simp] theorem rm_quad (i j k l : ι) : C.rm (quad i j k l) = C.rmLow i j k l := rfl

/-- The components of the covariant derivative of the curvature tensor. -/
def nablaRm (a i j k l : ι) : A := C.nabla C.rm (cons a (quad i j k l))

/-- The Ricci tensor. -/
def ric (j k : ι) : A := ∑ i, C.R i j k i

theorem R_antisymm (i j k l : ι) : C.R i j k l = -C.R j i k l := by
  simp only [R, sum_sub_distrib]
  ring

theorem rmLow_antisymm (i j k l : ι) : C.rmLow i j k l = -C.rmLow j i k l := by
  rw [rmLow, rmLow, ← sum_neg_distrib]
  exact sum_congr rfl fun m _ => by rw [C.R_antisymm i j, neg_mul]

/-- The first identity of Bianchi. -/
theorem R_bianchi (i j k l : ι) : C.R i j k l + C.R j k i l + C.R k i j l = 0 := by
  simp only [R, sum_sub_distrib, C.Γ_symm k j, C.Γ_symm k i, C.Γ_symm j i]
  ring

theorem rmLow_bianchi (i j k l : ι) :
    C.rmLow i j k l + C.rmLow j k i l + C.rmLow k i j l = 0 := by
  simp only [rmLow, ← sum_add_distrib, ← add_mul, C.R_bianchi, zero_mul, sum_const_zero]

/-- The metric is parallel. -/
theorem nabla_g : C.nabla (fun I : Bool → ι => C.g (I false) (I true)) = 0 := by
  funext J
  rw [← cons_eta J, nabla, cov_cons, Pi.zero_apply, C.compat, Fintype.sum_bool]
  simp only [update_self, ne_eq, Bool.false_eq_true, Bool.true_eq_false, not_false_eq_true,
    update_of_ne, sum_add_distrib]
  rw [sub_eq_zero, add_comm]

/-- The curvature tensor is antisymmetric in its last two indices. -/
theorem rmLow_antisymm_right (i j k l : ι) : C.rmLow i j k l = -C.rmLow i j l k := by
  have h := C.cov_cov_sub (fun I : Bool → ι => C.g (I false) (I true)) i j
    (fun c => cond c l k)
  simp only [nabla] at h
  rw [show cov C.d C.Γ (fun I : Bool → ι => C.g (I false) (I true)) = 0 from C.nabla_g, cov_zero,
    Fintype.sum_bool] at h
  simp only [Pi.zero_apply, sub_zero, cond_true, cond_false, update_self, ne_eq,
    Bool.false_eq_true, Bool.true_eq_false, not_false_eq_true, update_of_ne] at h
  rw [eq_comm, neg_eq_zero] at h
  have e : ∀ x, C.g k x = C.g x k := fun x => C.g_symm k x
  simp only [e] at h
  rw [eq_neg_iff_add_eq_zero, add_comm, rmLow, rmLow]
  exact h

/-- The curvature tensor is symmetric in its two pairs. -/
theorem rmLow_pair (a b c d : ι) : C.rmLow a b c d = C.rmLow c d a b := by
  have h2 : (2 : A) * (C.rmLow a b c d - C.rmLow c d a b) = 0 := by
    linear_combination C.rmLow_bianchi a b c d + C.rmLow_bianchi b c d a
      - C.rmLow_bianchi c d a b - C.rmLow_bianchi d a b c
      - C.rmLow_antisymm_right b c a d - C.rmLow_antisymm c a b d
      + C.rmLow_antisymm_right a c b d - C.rmLow_antisymm_right c d a b
      - C.rmLow_antisymm d b c a + C.rmLow_antisymm_right b d a c
      + C.rmLow_antisymm_right d a b c + C.rmLow_antisymm_right a b c d
  rw [← sub_eq_zero]
  calc C.rmLow a b c d - C.rmLow c d a b
      = (1 / 2 : ℝ) • ((2 : A) * (C.rmLow a b c d - C.rmLow c d a b)) := by
        rw [two_mul, ← two_smul ℝ, smul_smul]
        norm_num
    _ = 0 := by rw [h2, smul_zero]

/-- The curvature with an index up, from the curvature tensor. -/
theorem R_eq_sum (i j k l : ι) : C.R i j k l = ∑ a, C.G a l * C.rmLow i j k a :=
  (C.sum_G_mul_lower (C.R i j k) l).symm

/-- The Ricci tensor as a contraction of the curvature tensor. -/
theorem ric_eq_sum (j k : ι) : C.ric j k = ∑ a, ∑ b, C.G a b * C.rmLow a j k b := by
  simp only [ric, C.R_eq_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [C.G_symm b a]

/-- The Ricci tensor is symmetric. -/
theorem ric_symm (j k : ι) : C.ric j k = C.ric k j := by
  rw [C.ric_eq_sum, C.ric_eq_sum, sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [C.G_symm b a, C.rmLow_pair b j k a, C.rmLow_antisymm k a b j,
    C.rmLow_antisymm_right a k b j, neg_neg]

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [Fintype κ] in
/-- The curvature acting in one slot. -/
theorem act_rm (s : κ) (T : (κ → ι) → A) (I : Fin 2 ⊕ κ → ι) :
    act C.G C.rm s T I = ∑ l, C.R (I (Sum.inl 0)) (I (Sum.inl 1)) (I (Sum.inr s)) l *
      T (update (fun u => I (Sum.inr u)) s l) := by
  rw [act, sum_comm]
  refine sum_congr rfl fun l _ => ?_
  simp only [R_eq_sum, sum_mul, mul_assoc]
  rfl

/-- The commutator of second covariant derivatives is a product with the curvature tensor. -/
theorem commutator_eq (T : (κ → ι) → A) :
    C.commutator T = -∑ s, reindex (pairEquiv κ) (act C.G C.rm s T) := by
  funext J
  rw [← cons_eta J, ← cons_eta (fun s => J (some s))]
  rw [commutator, Pi.sub_apply, reindex_swapEquiv, C.cov_cov_sub, Pi.neg_apply, Finset.sum_apply]
  simp only [reindex, C.act_rm]
  rfl

/-- The derivative of a product with the curvature tensor in one slot. -/
theorem nabla_act_rm (s : κ) (T : (κ → ι) → A) (a i j : ι) (I : κ → ι) :
    C.nabla (reindex (pairEquiv κ) (act C.G C.rm s T)) (cons a (cons i (cons j I))) =
      ∑ c, ∑ e, C.G c e * (C.nablaRm a i j (I s) c * T (update I s e) +
        C.rmLow i j (I s) c * C.nabla T (cons a (update I s e))) := by
  rw [act_eq_contr, nabla, cov_reindex, cov_contr C.parallel_G, cov_reindex, cov_prod]
  refine sum_congr rfl fun c _ => sum_congr rfl fun e _ => congrArg (C.G c e * ·) ?_
  simp only [reindex, Pi.add_apply, prod, nablaRm, nabla]
  refine congrArg₂ (· + ·) (congrArg₂ (· * ·) (congrArg _ ?_) (congrArg T ?_))
    (congrArg₂ (· * ·) ?_ (congrArg _ ?_))
  · funext o
    rcases o with _ | (p | (_ | _))
    · rfl
    · fin_cases p <;> rfl
    · rfl
    · rfl
  · funext u
    by_cases h : u = s
    · subst h; simp [covLeftEquiv, covContrEquiv, actEquiv, pairEquiv]
    · simp [covLeftEquiv, covContrEquiv, actEquiv, pairEquiv, h]
  · rw [← C.rm_quad]
    refine congrArg C.rm (funext ?_)
    rintro (p | (_ | _))
    · fin_cases p <;> rfl
    · rfl
    · rfl
  · funext o
    rcases o with _ | u
    · rfl
    · by_cases h : u = s
      · subst h; simp [covRightEquiv, covContrEquiv, actEquiv, pairEquiv]
      · simp [covRightEquiv, covContrEquiv, actEquiv, pairEquiv, h]

/-- The second identity of Bianchi. -/
theorem nablaRm_bianchi (a i j k l : ι) :
    C.nablaRm a i j k l + C.nablaRm i j a k l + C.nablaRm j a i k l = 0 := by
  let ω : (Unit → ι) → A := fun I => C.g (I ()) l
  let K : Unit → ι := fun _ => k
  let W : ι → ι → ι → A := fun a i j =>
    C.nabla (C.nabla (C.nabla ω)) (cons a (cons i (cons j K)))
  let N : ι → ι → ι → A := fun a i j =>
    ∑ c, ∑ e, C.G c e * (C.nablaRm a i j k c * C.g e l)
  let P : ι → ι → ι → A := fun a i j =>
    ∑ e, C.R i j k e * C.nabla ω (cons a (fun _ : Unit => e))
  have h1 : ∀ a i j, W a i j - W a j i = -(N a i j + P a i j) := fun a i j => by
    have h := congrFun (congrArg (cov C.d C.Γ) (C.commutator_eq ω)) (cons a (cons i (cons j K)))
    rw [commutator, cov_sub, cov_reindex, Fintype.sum_unique, cov_neg, Pi.sub_apply,
      Pi.neg_apply] at h
    have e1 : reindex (swapEquiv Unit).optionCongr (cov C.d C.Γ (C.nabla (C.nabla ω)))
        (cons a (cons i (cons j K))) = W a j i :=
      congrArg (cov C.d C.Γ (C.nabla (C.nabla ω)))
        (funext fun o => by rcases o with _ | _ | _ | u <;> rfl)
    rw [e1] at h
    refine h.trans (congrArg Neg.neg ?_)
    refine (C.nabla_act_rm _ ω a i j K).trans ?_
    have e2 : ∀ c : ι, update K (default : Unit) c = fun _ => c :=
      fun c => funext fun u => by simp
    simp only [e2, mul_add, sum_add_distrib, N, P]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    simp only [C.R_eq_sum, sum_mul, mul_assoc]
    rfl
  have h2 : ∀ a i j, W a i j - W i a j =
      -((∑ e, C.R a i j e * C.nabla ω (cons e K)) + P j a i) := fun a i j => by
    refine (C.cov_cov_sub (C.nabla ω) a i (cons j K)).trans ?_
    rw [Fintype.sum_option]
    simp only [cons_none, cons_some, update_cons_none, update_cons_some, P, Finset.univ_unique,
      Finset.sum_singleton]
    refine congrArg Neg.neg (congrArg₂ (· + ·) rfl (sum_congr rfl fun e _ => ?_))
    rw [show update K (default : Unit) e = fun _ => e from funext fun u => by simp]
  have h3 : ∀ e, C.R a i j e * C.nabla ω (cons e K) + C.R i j a e * C.nabla ω (cons e K) +
      C.R j a i e * C.nabla ω (cons e K) = 0 := fun e => by
    rw [← add_mul, ← add_mul, C.R_bianchi, zero_mul]
  have h4 : (∑ e, C.R a i j e * C.nabla ω (cons e K)) + (∑ e, C.R i j a e * C.nabla ω (cons e K)) +
      (∑ e, C.R j a i e * C.nabla ω (cons e K)) = 0 := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_eq_zero fun e _ => h3 e
  have h5 : N a i j + N i j a + N j a i = 0 := by
    linear_combination (h1 a i j) + (h1 i j a) + (h1 j a i)
      - (h2 a i j) - (h2 i j a) - (h2 j a i) + h4
  simp only [N, C.sum_raise_mul_g] at h5
  exact h5

/-- The symmetries of the curvature tensor pass to its derivative. -/
theorem nablaRm_antisymm_right (a i j k l : ι) : C.nablaRm a i j k l = -C.nablaRm a i j l k := by
  let σ : Fin 2 ⊕ Bool ≃ Fin 2 ⊕ Bool :=
    Equiv.sumCongr (Equiv.refl _) (Equiv.swap false true)
  have h : reindex σ C.rm = -C.rm := by
    funext I
    exact C.rmLow_antisymm_right _ _ _ _
  have h' := congrFun (congrArg (cov C.d C.Γ) h) (cons a (quad i j l k))
  rw [cov_reindex, cov_neg, Pi.neg_apply] at h'
  refine Eq.trans ?_ h'
  refine congrArg (C.nabla C.rm) (funext ?_)
  rintro (_ | (p | (_ | _)))
  · rfl
  · fin_cases p <;> rfl
  · rfl
  · rfl

/-- The pair symmetry of the derivative of the curvature tensor. -/
theorem nablaRm_pair (a i j k l : ι) : C.nablaRm a i j k l = C.nablaRm a k l i j := by
  let σ : Fin 2 ⊕ Bool ≃ Fin 2 ⊕ Bool := (Equiv.sumComm _ _).trans
    (Equiv.sumCongr finTwoEquiv.symm finTwoEquiv)
  have h : reindex σ C.rm = C.rm := by
    funext I
    exact C.rmLow_pair _ _ _ _
  have h' := congrFun (congrArg (cov C.d C.Γ) h) (cons a (quad i j k l))
  rw [cov_reindex] at h'
  refine h'.symm.trans (congrArg (C.nabla C.rm) (funext ?_))
  rintro (_ | (p | (_ | _)))
  · rfl
  · fin_cases p <;> rfl
  · rfl
  · rfl

/-- The Ricci tensor on the slots `Bool`. -/
def ricTensor : (Bool → ι) → A := fun I => C.ric (I false) (I true)

/-- The slots of the curvature tensor, for the contraction to the Ricci tensor. -/
def ricEquiv : Fin 2 ⊕ Bool ≃ Option (Option Bool) where
  toFun := Sum.elim (fun p => if p = 0 then none else some (some false))
    (fun c => cond c (some none) (some (some true)))
  invFun := fun o => o.elim (Sum.inl 0) fun o => o.elim (Sum.inr true) fun c =>
    cond c (Sum.inr false) (Sum.inl 1)
  left_inv := by
    rintro (p | (_ | _))
    · fin_cases p <;> rfl
    · rfl
    · rfl
  right_inv := by rintro (_ | _ | (_ | _)) <;> rfl

/-- The Ricci tensor is a contraction of the curvature tensor. -/
theorem ricTensor_eq_contr : C.ricTensor = contr C.G (reindex ricEquiv C.rm) := by
  funext I
  exact C.ric_eq_sum (I false) (I true)

/-- The derivative of the Ricci tensor is a contraction of that of the curvature tensor. -/
theorem nabla_ricTensor (a j k : ι) :
    C.nabla C.ricTensor (cons a (fun c => cond c k j)) =
      ∑ p, ∑ q, C.G p q * C.nablaRm a p j k q := by
  rw [ricTensor_eq_contr, nabla, cov_contr C.parallel_G, cov_reindex]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => congrArg (C.G p q * ·) ?_
  simp only [reindex, nablaRm, nabla]
  refine congrArg _ (funext ?_)
  rintro (_ | (u | (_ | _)))
  · rfl
  · fin_cases u <;> rfl
  · rfl
  · rfl

/-- The contracted identity of Bianchi. -/
theorem sum_G_nablaRm (j k l : ι) :
    ∑ a, ∑ b, C.G a b * C.nablaRm a j b k l =
      C.nabla C.ricTensor (cons k (fun c => cond c j l)) -
        C.nabla C.ricTensor (cons l (fun c => cond c j k)) := by
  rw [C.nabla_ricTensor, C.nabla_ricTensor, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [← mul_sub]
  refine congrArg (C.G a b * ·) ?_
  linear_combination C.nablaRm_pair a j b k l + C.nablaRm_bianchi a k l j b
    - C.nablaRm_pair k l a j b - C.nablaRm_antisymm_right k j b l a
    + C.nablaRm_pair k j b a l

end LeviCivita

end TensorCalc
