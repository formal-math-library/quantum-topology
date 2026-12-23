/-
The evolution of the curvature and of its covariant derivatives under the flow of Ricci.
-/
import Canon.Lemmas.Riemannian.Tensor.Quadratic

/-!
# Curvature under the flow of Ricci

For Levi-Civita data with a further derivation `D` (the time derivative) that commutes with the
coordinate derivations and satisfies `D g = -2 Ric`, the heat operator `D - Δ` takes every
covariant derivative of the curvature tensor to an expression quadratic in the curvature.

* `IsFlow.derivation_Γ`: the derivative of the symbols.
* `IsFlow.heat_rm`: the evolution equation of the curvature tensor.
* `IsFlow.heat_curvDeriv`: the evolution of its derivatives.
* `IsFlow.heat_curvSq_le`: the inequality of Bernstein for the squares of their norms.
-/

namespace TensorCalc

open Finset Function

namespace LeviCivita

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra ℝ A]

/-- The data evolve by the flow of Ricci in the direction of the derivation `D`. -/
structure IsFlow (C : LeviCivita ι A) (D : Derivation ℝ A A) : Prop where
  comm : ∀ i f, D (C.d i f) = C.d i (D f)
  metric : ∀ a b, D (C.g a b) = -(2 * C.ric a b)

variable (C : LeviCivita ι A) (D : Derivation ℝ A A)

/-- The derivative of the symbols, with the index lowered, on the slots `Unit ⊕ Bool`. -/
def flowTensor : (Unit ⊕ Bool → ι) → A := fun I =>
  -(C.nabla C.ricTensor (cons (I (Sum.inl ()))
      (fun c => cond c (I (Sum.inr true)) (I (Sum.inr false)))) +
    C.nabla C.ricTensor (cons (I (Sum.inr false))
      (fun c => cond c (I (Sum.inr true)) (I (Sum.inl ())))) -
    C.nabla C.ricTensor (cons (I (Sum.inr true))
      (fun c => cond c (I (Sum.inr false)) (I (Sum.inl ())))))

/-- The index family `(j, k, l)` on the slots `Unit ⊕ Bool`. -/
def triple (j k l : ι) : Unit ⊕ Bool → ι := Sum.elim (fun _ => j) (fun c => cond c l k)

/-- A slot of a derivative and those of a tensor, with the derivative slot first. -/
def unitEquiv (κ : Type*) : Unit ⊕ κ ≃ Option κ where
  toFun := Sum.elim (fun _ => none) some
  invFun := fun o => o.elim (Sum.inl ()) Sum.inr
  left_inv := by rintro (_ | u) <;> rfl
  right_inv := by rintro (_ | u) <;> rfl

/-- The slots of a derivative of the Ricci tensor, with the derivative slot first. -/
def ricSlots : Option Bool ≃ Unit ⊕ Bool where
  toFun := fun o => o.elim (Sum.inl ()) Sum.inr
  invFun := Sum.elim (fun _ => none) some
  left_inv := by rintro (_ | c) <;> rfl
  right_inv := by rintro (_ | c) <;> rfl

/-- The exchange of the slots `Unit` and `false`. -/
def swapFirst : Unit ⊕ Bool ≃ Unit ⊕ Bool where
  toFun := Sum.elim (fun _ => Sum.inr false) (fun c => cond c (Sum.inr true) (Sum.inl ()))
  invFun := Sum.elim (fun _ => Sum.inr false) (fun c => cond c (Sum.inr true) (Sum.inl ()))
  left_inv := by rintro (_ | (_ | _)) <;> rfl
  right_inv := by rintro (_ | (_ | _)) <;> rfl

/-- The slot `Unit` to the last, `false` to `Unit`. -/
def rotateTriple : Unit ⊕ Bool ≃ Unit ⊕ Bool where
  toFun := Sum.elim (fun _ => Sum.inr true) (fun c => cond c (Sum.inr false) (Sum.inl ()))
  invFun := Sum.elim (fun _ => Sum.inr false) (fun c => cond c (Sum.inl ()) (Sum.inr true))
  left_inv := by rintro (_ | (_ | _)) <;> rfl
  right_inv := by rintro (_ | (_ | _)) <;> rfl

theorem flowTensor_eq : C.flowTensor = -(reindex ricSlots (C.nabla C.ricTensor) +
    reindex (ricSlots.trans swapFirst) (C.nabla C.ricTensor) -
    reindex (ricSlots.trans rotateTriple) (C.nabla C.ricTensor)) := by
  funext I
  simp only [flowTensor, Pi.neg_apply, Pi.add_apply, Pi.sub_apply, reindex]
  refine congrArg Neg.neg ?_
  refine congrArg₂ (· - ·) (congrArg₂ (· + ·) (congrArg _ ?_) (congrArg _ ?_)) (congrArg _ ?_) <;>
  · funext o
    rcases o with _ | (_ | _) <;> rfl

theorem isLin_flowTensor : C.IsLin 1 C.flowTensor := by
  rw [C.flowTensor_eq]
  exact (((isLin_ricTensor.nabla).reindex _).add ((isLin_ricTensor.nabla).reindex _)
    |>.sub ((isLin_ricTensor.nabla).reindex _)).neg

/-- The covariant derivative of the Ricci tensor in indices. -/
theorem nabla_ricTensor_eq (i a b : ι) :
    C.nabla C.ricTensor (cons i (fun c => cond c b a)) =
      C.d i (C.ric a b) - ∑ l, (C.Γ i a l * C.ric l b + C.Γ i b l * C.ric a l) := by
  rw [nabla, cov_cons, Fintype.sum_bool, sum_add_distrib, add_comm]
  simp [ricTensor]

/-- The heat operator. -/
def heat {κ : Type*} [Fintype κ] [DecidableEq κ] (T : (κ → ι) → A) : (κ → ι) → A :=
  (fun I => D (T I)) - C.lap T

theorem heat_reindex {κ κ' : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
    (e : κ ≃ κ') (T : (κ → ι) → A) : C.heat D (reindex e T) = reindex e (C.heat D T) := by
  have h : C.lap (reindex e T) = reindex e (C.lap T) := by
    funext I
    simp only [lap, nabla, cov_reindex]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    simp only [reindex]
    refine congrArg (C.G a b * ·) (congrArg _ (funext fun o => ?_))
    rcases o with _ | _ | s <;> rfl
  funext I
  simp only [heat, h, Pi.sub_apply, reindex]

variable {C D}

namespace IsFlow

variable (h : C.IsFlow D)
include h

/-- The derivative of the symbols, with the index lowered. -/
theorem derivation_Γ (i j c : ι) :
    ∑ l, D (C.Γ i j l) * C.g l c = C.flowTensor (triple i j c) := by
  let X : ι → ι → ι → A := fun i a b => ∑ l, D (C.Γ i a l) * C.g l b
  have hX : ∀ i a b, X i a b = X a i b := fun i a b =>
    sum_congr rfl fun l _ => by rw [C.Γ_symm]
  have hX2 : ∀ i a b, X i a b + X i b a +
      2 * C.nabla C.ricTensor (cons i (fun c => cond c b a)) = 0 := fun i a b => by
    have h0 := congrArg D (C.compat i a b)
    have two : C.d i (D (C.g a b)) = -(2 * C.d i (C.ric a b)) := by
      rw [h.metric, map_neg, two_mul, two_mul, map_add]
    have e1 : ∀ l, C.g a l = C.g l a := fun l => C.g_symm a l
    rw [h.comm, two, map_sum] at h0
    simp only [map_add, Derivation.leibniz, smul_eq_mul, h.metric, sum_add_distrib] at h0
    rw [C.nabla_ricTensor_eq]
    simp only [X, sum_add_distrib]
    simp only [mul_neg, mul_left_comm _ (2 : A), sum_neg_distrib, ← mul_sum, e1] at h0
    simp only [mul_comm (D _)]
    linear_combination -h0
  have key : X i j c - C.flowTensor (triple i j c) = 0 := by
    have h2 : (2 : A) * (X i j c - C.flowTensor (triple i j c)) = 0 := by
      simp only [flowTensor, triple, Sum.elim_inl, Sum.elim_inr, cond_true, cond_false]
      linear_combination hX2 i j c + hX2 j i c - hX2 c i j + hX i j c - hX i c j - hX j c i
    calc _ = (1 / 2 : ℝ) • ((2 : A) * (X i j c - C.flowTensor (triple i j c))) := by
          rw [two_mul, ← two_smul ℝ, smul_smul]
          norm_num
      _ = 0 := by rw [h2, smul_zero]
  exact sub_eq_zero.1 key

/-- The derivative of a covariant derivative. -/
theorem derivation_nabla {κ : Type} [Fintype κ] [DecidableEq κ] (T : (κ → ι) → A) :
    (fun J => D (C.nabla T J)) = C.nabla (fun J => D (T J)) -
      ∑ s, reindex (unitEquiv κ) (act C.G C.flowTensor s T) := by
  funext J
  rw [← cons_eta J]
  generalize J none = i
  generalize (fun s => J (some s)) = I
  rw [C.derivation_cov D h.comm, Pi.sub_apply, Finset.sum_apply]
  refine congrArg _ (sum_congr rfl fun s _ => ?_)
  refine Eq.trans ?_ (sum_comm (γ := ι))
  refine sum_congr rfl fun l _ => ?_
  rw [← C.sum_G_mul_lower (fun m => D (C.Γ i (I s) m)) l, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [h.derivation_Γ, mul_assoc]
  rfl

/-- The heat operator and the covariant derivative commute up to a quadratic expression. -/
theorem heat_nabla {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {T : (κ → ι) → A}
    (hT : C.IsLin k T) :
    ∃ Q, C.IsQuad (k + 1) Q ∧ C.heat D (C.nabla T) = C.nabla (C.heat D T) + Q := by
  refine ⟨-(∑ s, reindex (unitEquiv κ) (act C.G C.flowTensor s T)) -
      contr C.G (C.nabla (C.commutator T) +
        reindex (swapEquiv κ).optionCongr (C.commutator (C.nabla T))), ?_, ?_⟩
  · refine (IsQuad.sum _ fun s _ => .reindex _ ?_).neg.sub
      (.contr (.add hT.commutator.nabla (.reindex _ hT.nabla.commutator)))
    exact Nat.add_comm 1 k ▸ C.isLin_flowTensor.act hT s
  · rw [heat, heat, h.derivation_nabla, C.lap_cov]
    simp only [nabla, cov_sub]
    abel

omit h in
omit [Fintype ι] [DecidableEq ι] in
theorem triple_update {j k l m : ι} :
    update (triple j k l) (Sum.inl ()) m = triple m k l ∧
      update (triple j k l) (Sum.inr false) m = triple j m l ∧
      update (triple j k l) (Sum.inr true) m = triple j k m := by
  refine ⟨?_, ?_, ?_⟩ <;> funext o <;> rcases o with u | (_ | _) <;> simp [triple]

/-- The derivative of the curvature, with the index lowered. -/
theorem derivation_R (i j k l : ι) :
    ∑ m, D (C.R i j k m) * C.g m l = C.nabla C.flowTensor (cons i (triple j k l)) -
      C.nabla C.flowTensor (cons j (triple i k l)) := by
  let E : ι → ι → A := fun i j => ∑ m, C.d i (D (C.Γ j k m)) * C.g m l
  let W : ι → ι → A := fun i j => ∑ m, ∑ p, D (C.Γ j k p) * C.Γ i p m * C.g m l
  let V : ι → ι → A := fun i j => ∑ m, ∑ p, D (C.Γ i p m) * C.Γ j k p * C.g m l
  let S : ι → ι → A := fun i j => ∑ m, C.Γ i j m * C.flowTensor (triple m k l)
  have hP : ∀ i j, C.nabla C.flowTensor (cons i (triple j k l)) =
      E i j + W i j - S i j - V j i := fun i j => by
    have hd : C.d i (C.flowTensor (triple j k l)) =
        E i j + W i j + ∑ m, C.Γ i l m * C.flowTensor (triple j k m) := by
      rw [← h.derivation_Γ, map_sum]
      simp only [Derivation.leibniz, smul_eq_mul, C.compat, sum_add_distrib, mul_add, mul_sum,
        ← h.derivation_Γ]
      simp only [E, W, mul_comm (C.g _ _)]
      have e1 : ∑ m, ∑ p, D (C.Γ j k m) * (C.g p l * C.Γ i m p) =
          ∑ m, ∑ p, D (C.Γ j k p) * C.Γ i p m * C.g m l := by
        rw [sum_comm]
        exact sum_congr rfl fun m _ => sum_congr rfl fun p _ => by ring
      have e2 : ∑ m, ∑ p, D (C.Γ j k m) * (C.Γ i l p * C.g m p) =
          ∑ m, ∑ p, C.Γ i l m * (D (C.Γ j k p) * C.g p m) := by
        rw [sum_comm]
        exact sum_congr rfl fun m _ => sum_congr rfl fun p _ => by ring
      simp only [mul_comm (C.g _ _)] at e1 e2
      rw [e1, e2]
      abel
    have hV : ∑ m, C.Γ i k m * C.flowTensor (triple j m l) = V j i := by
      simp only [← h.derivation_Γ, mul_sum, V]
      rw [sum_comm]
      exact sum_congr rfl fun m _ => sum_congr rfl fun p _ => by ring
    rw [nabla, cov_cons, Fintype.sum_sum_type, Fintype.sum_bool, hd]
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
      triple_update.1, triple_update.2.1, triple_update.2.2]
    simp only [triple, Sum.elim_inl, Sum.elim_inr, cond_true, cond_false] at hV ⊢
    rw [hV]
    simp only [S, triple]
    ring
  have hS : S i j = S j i := sum_congr rfl fun m _ => by rw [C.Γ_symm]
  have hR : ∑ m, D (C.R i j k m) * C.g m l = E i j - E j i + (W i j + V i j - (W j i + V j i)) := by
    simp only [R, map_add, map_sub, map_sum, Derivation.leibniz, smul_eq_mul, h.comm, add_mul,
      sub_mul, sum_mul, sum_add_distrib, sum_sub_distrib, E, W, V, mul_comm (C.Γ _ _ _) (D _)]
  rw [hP, hP, hR, hS]
  ring

end IsFlow

variable (C)

/-- The second derivative of the Ricci tensor in indices. -/
def ricDeriv2 (i j k l : ι) : A :=
  C.nabla (C.nabla C.ricTensor) (cons i (cons j (fun c => cond c l k)))

/-- The second derivative of the curvature tensor in indices. -/
def rmDeriv2 (a b i j k l : ι) : A := C.nabla (C.nabla C.rm) (cons a (cons b (quad i j k l)))

theorem ricDeriv2_symm (i j k l : ι) : C.ricDeriv2 i j k l = C.ricDeriv2 i j l k := by
  have hsymm : reindex (Equiv.swap false true) C.ricTensor = C.ricTensor := by
    funext I
    exact C.ric_symm _ _
  have h := congrFun (congrArg (fun T => C.nabla (C.nabla T)) hsymm)
    (cons i (cons j (fun c => cond c l k)))
  simp only [nabla, cov_reindex] at h
  refine h.symm.trans (congrArg (cov C.d C.Γ (cov C.d C.Γ C.ricTensor)) (funext ?_))
  rintro (_ | _ | (_ | _)) <;> rfl

theorem nabla_flowTensor (i j k l : ι) : C.nabla C.flowTensor (cons i (triple j k l)) =
    -(C.ricDeriv2 i j k l + C.ricDeriv2 i k j l - C.ricDeriv2 i l j k) := by
  rw [C.flowTensor_eq, nabla, cov_neg, cov_sub, cov_add, cov_reindex, cov_reindex, cov_reindex]
  simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply, reindex, ricDeriv2]
  refine congrArg Neg.neg ?_
  refine congrArg₂ (· - ·) (congrArg₂ (· + ·) (congrArg _ ?_) (congrArg _ ?_)) (congrArg _ ?_) <;>
  · funext o
    rcases o with _ | _ | (_ | _) <;> rfl

/-- The slots `(a, i, j, b, k, l)` among those of two derivatives of the curvature tensor. -/
def traceSlots : Option (Option (Fin 2 ⊕ Bool)) ≃ Option (Option (Fin 2 ⊕ Bool)) where
  toFun := fun o => o.elim none fun o => o.elim (some (some (Sum.inl 0))) (Sum.elim
    (fun p => if p = 0 then some (some (Sum.inl 1)) else some none)
    (fun c => some (some (Sum.inr c))))
  invFun := fun o => o.elim none fun o => o.elim (some (some (Sum.inl 1))) (Sum.elim
    (fun p => if p = 0 then some none else some (some (Sum.inl 0)))
    (fun c => some (some (Sum.inr c))))
  left_inv := by
    rintro (_ | _ | (p | c))
    · rfl
    · rfl
    · fin_cases p <;> rfl
    · rfl
  right_inv := by
    rintro (_ | _ | (p | c))
    · rfl
    · rfl
    · fin_cases p <;> rfl
    · rfl

/-- The slots `(a, j, b, i, k, l)` among those of two derivatives of the curvature tensor. -/
def traceSlots' : Option (Option (Fin 2 ⊕ Bool)) ≃ Option (Option (Fin 2 ⊕ Bool)) where
  toFun := fun o => o.elim none fun o => o.elim (some (some (Sum.inl 1))) (Sum.elim
    (fun p => if p = 0 then some none else some (some (Sum.inl 0)))
    (fun c => some (some (Sum.inr c))))
  invFun := fun o => o.elim none fun o => o.elim (some (some (Sum.inl 0))) (Sum.elim
    (fun p => if p = 0 then some (some (Sum.inl 1)) else some none)
    (fun c => some (some (Sum.inr c))))
  left_inv := by
    rintro (_ | _ | (p | c))
    · rfl
    · rfl
    · fin_cases p <;> rfl
    · rfl
  right_inv := by
    rintro (_ | _ | (p | c))
    · rfl
    · rfl
    · fin_cases p <;> rfl
    · rfl

theorem commutator_rm_apply (a b i j k l : ι) :
    C.commutator C.rm (cons a (cons b (quad i j k l))) =
      C.rmDeriv2 a b i j k l - C.rmDeriv2 b a i j k l := by
  rw [commutator, Pi.sub_apply, reindex_swapEquiv]
  rfl

theorem rmDeriv2_bianchi (a b i j k l : ι) :
    C.rmDeriv2 a b i j k l + C.rmDeriv2 a i j b k l + C.rmDeriv2 a j b i k l = 0 := by
  let σ : Option (Fin 2 ⊕ Bool) ≃ Option (Fin 2 ⊕ Bool) :=
    { toFun := fun o => o.elim (some (Sum.inl 0)) (Sum.elim
        (fun p => if p = 0 then some (Sum.inl 1) else none) (fun c => some (Sum.inr c)))
      invFun := fun o => o.elim (some (Sum.inl 1)) (Sum.elim
        (fun p => if p = 0 then none else some (Sum.inl 0)) (fun c => some (Sum.inr c)))
      left_inv := by
        rintro (_ | (p | c))
        · rfl
        · fin_cases p <;> rfl
        · rfl
      right_inv := by
        rintro (_ | (p | c))
        · rfl
        · fin_cases p <;> rfl
        · rfl }
  have h0 : C.nabla C.rm + reindex σ (C.nabla C.rm) + reindex (σ.trans σ) (C.nabla C.rm) = 0 := by
    funext J
    refine Eq.trans ?_ (C.nablaRm_bianchi (J none) (J (some (Sum.inl 0))) (J (some (Sum.inl 1)))
      (J (some (Sum.inr false))) (J (some (Sum.inr true))))
    simp only [Pi.add_apply, reindex, nablaRm]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg _ ?_) (congrArg _ ?_)) (congrArg _ ?_) <;>
    · funext o
      rcases o with _ | (p | (_ | _))
      · rfl
      · fin_cases p <;> rfl
      · rfl
      · rfl
  have h := congrFun (congrArg (cov C.d C.Γ) h0) (cons a (cons b (quad i j k l)))
  rw [cov_add, cov_add, cov_reindex, cov_reindex, cov_zero] at h
  refine Eq.trans ?_ h
  simp only [Pi.add_apply, reindex, rmDeriv2, nabla]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (congrArg _ ?_)) (congrArg _ ?_) <;>
  · funext o
    rcases o with _ | _ | (p | (_ | _))
    · rfl
    · rfl
    · fin_cases p <;> rfl
    · rfl
    · rfl

theorem rmDeriv2_antisymm (a b i j k l : ι) : C.rmDeriv2 a b i j k l = -C.rmDeriv2 a b j i k l := by
  let σ : Fin 2 ⊕ Bool ≃ Fin 2 ⊕ Bool := Equiv.sumCongr (Equiv.swap 0 1) (Equiv.refl _)
  have h : reindex σ C.rm = -C.rm := by
    funext I
    exact C.rmLow_antisymm _ _ _ _
  have h' := congrFun (congrArg (fun T => C.nabla (C.nabla T)) h) (cons a (cons b (quad j i k l)))
  simp only [nabla, cov_reindex, cov_neg, Pi.neg_apply] at h'
  refine Eq.trans ?_ h'
  refine congrArg (cov C.d C.Γ (cov C.d C.Γ C.rm)) (funext ?_)
  rintro (_ | _ | (p | (_ | _)))
  · rfl
  · rfl
  · fin_cases p <;> rfl
  · rfl
  · rfl

/-- The derivative of the contracted identity of Bianchi. -/
theorem sum_G_rmDeriv2 (i j k l : ι) : ∑ a, ∑ b, C.G a b * C.rmDeriv2 i a j b k l =
    C.ricDeriv2 i k l j - C.ricDeriv2 i l k j := by
  let e : Option (Fin 2 ⊕ Bool) ≃ Option (Option (Unit ⊕ Bool)) :=
    { toFun := fun o => o.elim none (Sum.elim
        (fun p => if p = 0 then some (some (Sum.inl ())) else some none)
        (fun c => some (some (Sum.inr c))))
      invFun := fun o => o.elim none fun o => o.elim (some (Sum.inl 1)) (Sum.elim
        (fun _ => some (Sum.inl 0)) (fun c => some (Sum.inr c)))
      left_inv := by
        rintro (_ | (p | c))
        · rfl
        · fin_cases p <;> rfl
        · rfl
      right_inv := by rintro (_ | _ | (u | c)) <;> rfl }
  let e₁ : Option Bool ≃ Unit ⊕ Bool :=
    { toFun := fun o => o.elim (Sum.inr false) fun c => cond c (Sum.inl ()) (Sum.inr true)
      invFun := Sum.elim (fun _ => some true) (fun c => cond c (some false) none)
      left_inv := by rintro (_ | (_ | _)) <;> rfl
      right_inv := by rintro (u | (_ | _)) <;> rfl }
  let e₂ : Option Bool ≃ Unit ⊕ Bool :=
    { toFun := fun o => o.elim (Sum.inr true) fun c => cond c (Sum.inl ()) (Sum.inr false)
      invFun := Sum.elim (fun _ => some true) (fun c => cond c none (some false))
      left_inv := by rintro (_ | (_ | _)) <;> rfl
      right_inv := by rintro (u | (_ | _)) <;> rfl }
  have h0 : contr C.G (reindex e (C.nabla C.rm)) =
      reindex e₁ (C.nabla C.ricTensor) - reindex e₂ (C.nabla C.ricTensor) := by
    funext J
    refine Eq.trans ?_ ((C.sum_G_nablaRm (J (Sum.inl ())) (J (Sum.inr false))
      (J (Sum.inr true))).trans ?_)
    · refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      simp only [reindex, nablaRm]
      refine congrArg (C.G a b * ·) (congrArg _ (funext fun o => ?_))
      rcases o with _ | (p | (_ | _))
      · rfl
      · fin_cases p <;> rfl
      · rfl
      · rfl
    · simp only [Pi.sub_apply, reindex]
      refine congrArg₂ (· - ·) (congrArg _ ?_) (congrArg _ ?_) <;>
      · funext o
        rcases o with _ | (_ | _) <;> rfl
  have h := congrFun (congrArg (cov C.d C.Γ) h0) (cons i (triple j k l))
  rw [cov_contr C.parallel_G, cov_reindex, cov_sub, cov_reindex, cov_reindex] at h
  refine Eq.trans ?_ (h.trans ?_)
  · refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    simp only [reindex, rmDeriv2, nabla]
    refine congrArg (C.G a b * ·) (congrArg _ (funext fun o => ?_))
    rcases o with _ | _ | (p | (_ | _))
    · rfl
    · rfl
    · fin_cases p <;> rfl
    · rfl
    · rfl
  · simp only [Pi.sub_apply, reindex, ricDeriv2]
    refine congrArg₂ (· - ·) (congrArg _ ?_) (congrArg _ ?_) <;>
    · funext o
      rcases o with _ | _ | (_ | _) <;> rfl

variable {C}

/-- The evolution of the curvature tensor: the heat operator makes it quadratic. -/
theorem IsFlow.heat_rm (h : C.IsFlow D) : C.IsQuad 0 (C.heat D C.rm) := by
  have e : C.heat D C.rm = -reindex (pairEquiv Bool).symm (C.commutator C.ricTensor) +
      (-2 : ℝ) • act C.G C.rm false C.ricTensor +
      contr C.G (reindex traceSlots (C.commutator C.rm) +
        reindex traceSlots' (C.commutator C.rm)) := by
    funext J
    obtain ⟨i, hi⟩ : ∃ i, J (Sum.inl 0) = i := ⟨_, rfl⟩
    obtain ⟨j, hj⟩ : ∃ j, J (Sum.inl 1) = j := ⟨_, rfl⟩
    obtain ⟨k, hk⟩ : ∃ k, J (Sum.inr false) = k := ⟨_, rfl⟩
    obtain ⟨l, hl⟩ : ∃ l, J (Sum.inr true) = l := ⟨_, rfl⟩
    have hJ : J = quad i j k l := by
      funext o
      rcases o with p | (_ | _)
      · fin_cases p
        · exact hi
        · exact hj
      · exact hk
      · exact hl
    subst hJ
    have hlap : C.lap C.rm (quad i j k l) =
        -(C.ricDeriv2 i k l j - C.ricDeriv2 i l k j) +
          (C.ricDeriv2 j k l i - C.ricDeriv2 j l k i) -
          (∑ a, ∑ b, C.G a b * (C.rmDeriv2 a i j b k l - C.rmDeriv2 i a j b k l)) -
          (∑ a, ∑ b, C.G a b * (C.rmDeriv2 a j b i k l - C.rmDeriv2 j a b i k l)) := by
      have e1 : ∀ a b, C.rmDeriv2 a b i j k l = -C.rmDeriv2 i a j b k l + C.rmDeriv2 j a i b k l -
          (C.rmDeriv2 a i j b k l - C.rmDeriv2 i a j b k l) -
          (C.rmDeriv2 a j b i k l - C.rmDeriv2 j a b i k l) := fun a b => by
        linear_combination C.rmDeriv2_bianchi a b i j k l - C.rmDeriv2_antisymm j a b i k l
      rw [← C.sum_G_rmDeriv2, ← C.sum_G_rmDeriv2]
      refine Eq.trans (sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
        congrArg (C.G a b * ·) (e1 a b)) ?_
      simp only [mul_add, mul_sub, mul_neg, sum_add_distrib, sum_sub_distrib, sum_neg_distrib]
    have hD : D (C.rm (quad i j k l)) =
        C.nabla C.flowTensor (cons i (triple j k l)) -
          C.nabla C.flowTensor (cons j (triple i k l)) +
          (-2 : ℝ) • act C.G C.rm false C.ricTensor (quad i j k l) := by
      rw [rm_quad, rmLow, map_sum]
      simp only [Derivation.leibniz, smul_eq_mul, sum_add_distrib, mul_comm (C.g _ _), h.derivation_R]
      rw [add_comm]
      refine congrArg _ ?_
      rw [C.act_rm, smul_sum]
      refine sum_congr rfl fun m _ => ?_
      rw [h.metric, neg_smul, two_smul, ← two_mul]
      simp [quad, ricTensor]
      ring
    have hc : reindex (pairEquiv Bool).symm (C.commutator C.ricTensor) (quad i j k l) =
        C.ricDeriv2 i j k l - C.ricDeriv2 j i k l := by
      have e1 : reindex (pairEquiv Bool).symm (C.commutator C.ricTensor) (quad i j k l) =
          C.commutator C.ricTensor (cons i (cons j (fun c => cond c l k))) := by
        simp only [reindex]
        exact congrArg _ (funext fun o => by rcases o with _ | _ | (_ | _) <;> rfl)
      rw [e1, commutator, Pi.sub_apply, reindex_swapEquiv]
      rfl
    have h1 : ∀ a b, reindex traceSlots (C.commutator C.rm) (cons a (cons b (quad i j k l))) =
        C.rmDeriv2 a i j b k l - C.rmDeriv2 i a j b k l := fun a b => by
      rw [← C.commutator_rm_apply]
      refine congrArg (C.commutator C.rm) (funext fun o => ?_)
      rcases o with _ | _ | (p | (_ | _))
      · rfl
      · rfl
      · fin_cases p <;> rfl
      · rfl
      · rfl
    have h2 : ∀ a b, reindex traceSlots' (C.commutator C.rm) (cons a (cons b (quad i j k l))) =
        C.rmDeriv2 a j b i k l - C.rmDeriv2 j a b i k l := fun a b => by
      rw [← C.commutator_rm_apply]
      refine congrArg (C.commutator C.rm) (funext fun o => ?_)
      rcases o with _ | _ | (p | (_ | _))
      · rfl
      · rfl
      · fin_cases p <;> rfl
      · rfl
      · rfl
    simp only [heat, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, contr_add, hlap, hD,
      hc, C.nabla_flowTensor]
    simp only [contr, h1, h2]
    linear_combination C.ricDeriv2_symm i k l j - C.ricDeriv2_symm i l k j
      - C.ricDeriv2_symm j k l i + C.ricDeriv2_symm j l k i
  rw [e]
  exact ((isLin_ricTensor.commutator.reindex _).neg.add
    ((isLin_rm.act isLin_ricTensor false).smul _)).add
    (((isLin_rm.commutator.reindex _).add (isLin_rm.commutator.reindex _)).contr)

/-- The evolution of the covariant derivatives of the curvature tensor. -/
theorem IsFlow.heat_curvDeriv (h : C.IsFlow D) :
    ∀ k, C.IsQuad k (C.heat D (C.curvDeriv k))
  | 0 => by
    rw [curvDeriv, C.heat_reindex D rmEquiv]
    exact h.heat_rm.reindex _
  | k + 1 => by
    obtain ⟨Q, hQ, e⟩ := h.heat_nabla (IsLin.atom (C := C) k)
    rw [curvDeriv, C.heat_reindex D (finSuccEquiv (4 + k)).symm, e]
    exact ((h.heat_curvDeriv k).nabla.add hQ).reindex _

/-- The inequality of Bernstein: at every point where the metric is semidefinite,
`(D - Δ)|∇ᵏRm|² ≤ -2|∇ᵏ⁺¹Rm|² + c ∑ |∇ⁱRm| |∇ᵏ⁻ⁱRm| |∇ᵏRm|`. -/
theorem IsFlow.heat_curvSq_le (h : C.IsFlow D) (k : ℕ) : ∃ c, 0 ≤ c ∧
    ∀ φ : A →ₐ[ℝ] ℝ, IsGram (fun a b => φ (C.G a b)) →
      φ (D (C.curvSq k)) - φ (C.lapFun (C.curvSq k)) ≤
        -2 * φ (C.curvSq (k + 1)) + c * C.quadNorm φ k * C.curvNorm φ k := by
  let M : ι → ι → A := fun c a => ∑ p, C.G p a * C.ric c p
  have hD : ∀ a b, D (C.G a b) = ∑ c, (M c a * C.G c b + M c b * C.G a c) := fun a b => by
    rw [C.derivation_G, sum_add_distrib]
    simp only [h.metric, M, sum_mul, mul_neg, neg_mul, sum_neg_distrib, neg_neg]
    have e1 : ∑ c, ∑ p, C.G p a * C.ric c p * C.G c b =
        ∑ p, ∑ q, C.G a p * C.ric p q * C.G q b := by
      rw [sum_comm]
      exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by
        rw [C.G_symm p a, C.ric_symm q p]
    have e2 : ∑ c, ∑ p, C.G p b * C.ric c p * C.G a c =
        ∑ p, ∑ q, C.G a p * C.ric p q * C.G q b :=
      sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
    rw [e1, e2]
    simp only [← sum_add_distrib]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
  let R : (Fin (4 + k) → ι) → A := ∑ s, slotMul M s (C.curvDeriv k)
  have hR : C.IsQuad k (C.heat D (C.curvDeriv k) + R) := by
    refine (h.heat_curvDeriv k).add (IsQuad.sum _ fun s _ => ?_)
    let e : Bool ≃ Empty ⊕ Bool := (Equiv.emptySum Empty Bool).symm
    have es : slotMul M s (C.curvDeriv k) = reindex (Equiv.emptySum Empty (Fin (4 + k)))
        (act C.G (reindex e C.ricTensor) s (C.curvDeriv k)) := by
      funext I
      refine Eq.trans ?_ (sum_comm (γ := ι))
      refine sum_congr rfl fun l _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_assoc]
      rfl
    rw [es]
    have h0 := ((isLin_ricTensor (C := C)).reindex e).act (IsLin.atom (C := C) k) s
    rw [Nat.zero_add] at h0
    exact h0.reindex _
  obtain ⟨c, hc, hb⟩ := hR.norm_le
  refine ⟨2 * c, by positivity, fun φ hφ => ?_⟩
  have e1 : D (C.curvSq k) - C.lapFun (C.curvSq k) =
      2 * inner C.G (C.heat D (C.curvDeriv k) + R) (C.curvDeriv k) - 2 * C.curvSq (k + 1) := by
    simp only [curvSq, curvDeriv, inner_reindex]
    rw [C.lapFun_inner, derivation_inner D M hD, inner_comm C.G_symm (C.curvDeriv k)]
    have e2 : inner C.G (C.heat D (C.curvDeriv k) + R) (C.curvDeriv k) =
        inner C.G ((fun I => D (C.curvDeriv k I)) + R) (C.curvDeriv k) -
          inner C.G (C.lap (C.curvDeriv k)) (C.curvDeriv k) := by
      rw [eq_sub_iff_add_eq, ← inner_add_left, heat]
      congr 1
      abel
    rw [e2]
    ring
  have e3 := congrArg φ e1
  simp only [map_sub, map_mul, map_ofNat] at e3
  rw [e3]
  have e4 : φ (inner C.G (C.heat D (C.curvDeriv k) + R) (C.curvDeriv k)) ≤
      c * C.quadNorm φ k * C.curvNorm φ k := by
    rw [map_inner φ]
    refine (le_of_abs_le (abs_inner_le hφ _ _)).trans ?_
    exact mul_le_mul_of_nonneg_right (hb φ hφ) (C.curvNorm_nonneg φ k)
  linarith

end LeviCivita

end TensorCalc
