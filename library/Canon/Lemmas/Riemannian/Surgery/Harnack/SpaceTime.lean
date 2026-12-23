/-
The evolution of the curvature of a space-time connection.
-/
import Canon.Lemmas.Riemannian.Tensor.Bianchi

/-!
# The curvature of a space-time connection

For a Ricci flow the covariant derivative of space and the time derivative make one symmetric
connection on space-time, for which the inverse metric, scaled by the time and degenerate in the
direction of time, is parallel, and whose value on the vector of time is given by its own Ricci
tensor (Chow and Chu; Brendle). `TensorCalc.SpaceTime κ A` is that data, read in an algebra of
functions. The only statement here is that such data satisfy the parabolic equation
`∇_o T = Δ T + T + reaction(T, T)`, by the two identities of Bianchi and the identity of Ricci.
Its components are the expressions in Hamilton's Harnack inequality.

* `TensorCalc.reaction`: the quadratic term `sq + sharp`.
* `TensorCalc.SpaceTime.div_T`: the contracted identity of Bianchi, `div T = T(o, ·)`.
* `TensorCalc.SpaceTime.nablaT_time`: the evolution equation.
-/

namespace TensorCalc

open Finset Function

section Reaction

variable {κ A : Type*} [Fintype κ] [CommRing A]

/-- The square part of the reaction of a four-tensor. -/
def reactionSq (H : κ → κ → A) (T T' : κ → κ → κ → κ → A) (b c p q : κ) : A :=
  -∑ a, ∑ a', H a a' * ∑ n, ∑ m, H n m * (T b c a n * T' a' m p q)

/-- One of the four products of the part of the reaction from the Lie bracket. -/
def reactionCross (H : κ → κ → A) (T T' : κ → κ → κ → κ → A) (b c p q : κ) : A :=
  ∑ a, ∑ a', H a a' * ∑ n, ∑ m, H n m * (T a b p n * T' a' c m q)

/-- The part of the reaction from the Lie bracket: `reactionCross`, antisymmetrised. -/
def reactionSharp (H : κ → κ → A) (T T' : κ → κ → κ → κ → A) (b c p q : κ) : A :=
  reactionCross H T T' b c p q - reactionCross H T T' c b p q -
    reactionCross H T T' b c q p + reactionCross H T T' c b q p

/-- The reaction term of the evolution of a curvature tensor. -/
def reaction (H : κ → κ → A) (T T' : κ → κ → κ → κ → A) (b c p q : κ) : A :=
  reactionSq H T T' b c p q + reactionSharp H T T' b c p q

end Reaction

variable {κ A : Type*} [Fintype κ] [CommRing A] [Algebra ℝ A]

/-- A four-tensor on the slots of the curvature tensor. -/
def quadTensor (T : κ → κ → κ → κ → A) : (Fin 2 ⊕ Bool → κ) → A :=
  fun I => T (I (Sum.inl 0)) (I (Sum.inl 1)) (I (Sum.inr false)) (I (Sum.inr true))

omit [Fintype κ] [CommRing A] [Algebra ℝ A] in
@[simp] theorem quadTensor_quad (T : κ → κ → κ → κ → A) (i j k l : κ) :
    quadTensor T (quad i j k l) = T i j k l := rfl

/-- The Ricci contraction of a four-tensor by `H`. -/
def ricContr (H : κ → κ → A) (T : κ → κ → κ → κ → A) (j k : κ) : A :=
  ∑ a, ∑ a', H a a' * T a j k a'

/-- A symmetric connection on space-time with a degenerate parallel inverse metric `H`, the vector
of time `o` and curvature `T`. -/
structure SpaceTime (κ A : Type*) [Fintype κ] [DecidableEq κ] [CommRing A] [Algebra ℝ A] where
  /-- The derivations. -/
  d : κ → Derivation ℝ A A
  /-- The symbols. -/
  Γ : κ → κ → κ → A
  /-- The degenerate inverse metric. -/
  H : κ → κ → A
  /-- The curvature with all indices down. -/
  T : κ → κ → κ → κ → A
  /-- The index of time. -/
  o : κ
  d_comm : ∀ i j f, d i (d j f) = d j (d i f)
  Γ_symm : ∀ i j l, Γ i j l = Γ j i l
  H_symm : ∀ a b, H a b = H b a
  parallel_H : ∀ i a b, d i (H a b) + ∑ l, (Γ i l a * H l b + Γ i l b * H a l) = 0
  curv_eq : ∀ i j k l, curv d Γ i j k l = ∑ a, H a l * T i j k a
  antisymm : ∀ i j k l, T i j k l = -T j i k l
  antisymm_right : ∀ i j k l, T i j k l = -T i j l k
  pair : ∀ i j k l, T i j k l = T k l i j
  bianchi : ∀ i j k l, T i j k l + T j k i l + T k i j l = 0
  /-- The derivative of the vector of time. -/
  Γ_time : ∀ a m, Γ a o m = -(∑ p, H p m * ricContr H T a p) -
    if a = m then algebraMap ℝ A (1 / 2) else 0
  /-- Away from time, `H` is injective. -/
  eq_zero : ∀ f : κ → A, (∀ l, ∑ a, H a l * f a = 0) → ∀ a, a ≠ o → f a = 0
  /-- The derivative of the Ricci tensor is symmetric on the vector of time. -/
  closed : ∀ i j,
    d i (ricContr H T j o) - ∑ p, Γ i o p * ricContr H T j p =
      d j (ricContr H T i o) - ∑ p, Γ j o p * ricContr H T i p

namespace SpaceTime

variable [DecidableEq κ] (P : SpaceTime κ A)

/-- The covariant derivative of the curvature. -/
def nablaT (a i j k l : κ) : A := cov P.d P.Γ (quadTensor P.T) (cons a (quad i j k l))

/-- The second covariant derivative of the curvature. -/
def nabla2T (a b i j k l : κ) : A :=
  cov P.d P.Γ (cov P.d P.Γ (quadTensor P.T)) (cons a (cons b (quad i j k l)))

/-- The Laplacian of the curvature. -/
def lapT (i j k l : κ) : A := ∑ a, ∑ b, P.H a b * P.nabla2T a b i j k l

omit [Fintype κ] [DecidableEq κ] [CommRing A] [Algebra ℝ A] in
/-- Substitution in one of the four slots. -/
theorem update_quad (i j k l m : κ) :
    update (quad i j k l) (Sum.inl (0 : Fin 2)) m = quad m j k l ∧
      update (quad i j k l) (Sum.inl (1 : Fin 2)) m = quad i m k l ∧
      update (quad i j k l) (Sum.inr false) m = quad i j m l ∧
      update (quad i j k l) (Sum.inr true) m = quad i j k m := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext u <;> rcases u with p | (_ | _) <;>
    first | (fin_cases p <;> simp [quad]) | simp [quad]

/-- The covariant derivative of the curvature in indices. -/
theorem nablaT_eq (a i j k l : κ) : P.nablaT a i j k l = P.d a (P.T i j k l) -
    ∑ m, P.Γ a i m * P.T m j k l - ∑ m, P.Γ a j m * P.T i m k l -
    ∑ m, P.Γ a k m * P.T i j m l - ∑ m, P.Γ a l m * P.T i j k m := by
  rw [nablaT, cov_cons, Fintype.sum_sum_type, Fin.sum_univ_two, Fintype.sum_bool]
  simp only [(update_quad i j k l _).1, (update_quad i j k l _).2.1, (update_quad i j k l _).2.2.1,
    (update_quad i j k l _).2.2.2, quadTensor_quad]
  simp only [quad, Sum.elim_inl, Sum.elim_inr, cond_true, cond_false, Fin.isValue, if_true,
    one_ne_zero, if_false]
  ring

theorem nablaT_antisymm (a i j k l : κ) : P.nablaT a i j k l = -P.nablaT a j i k l := by
  simp only [nablaT_eq, P.antisymm j i, P.antisymm _ i, P.antisymm j _, map_neg, mul_neg,
    sum_neg_distrib]
  ring

theorem nablaT_antisymm_right (a i j k l : κ) : P.nablaT a i j k l = -P.nablaT a i j l k := by
  simp only [nablaT_eq, P.antisymm_right i j l k, P.antisymm_right _ j l k,
    P.antisymm_right i _ l k, P.antisymm_right i j _ k, P.antisymm_right i j l _, map_neg,
    mul_neg, sum_neg_distrib]
  ring

theorem nablaT_pair (a i j k l : κ) : P.nablaT a i j k l = P.nablaT a k l i j := by
  simp only [nablaT_eq, P.pair k l i j, P.pair _ l i j, P.pair k _ i j, P.pair k l _ j,
    P.pair k l i _]
  ring

/-- The derivative of the curvature with an index up. -/
theorem covCurv_eq (a i j k l : κ) :
    covCurv P.d P.Γ a i j k l = ∑ b, P.H b l * P.nablaT a i j k b := by
  have e1 : ∑ m, P.Γ a m l * ∑ b, P.H b m * P.T i j k b =
      ∑ b, (∑ m, P.Γ a m l * P.H b m) * P.T i j k b := by
    simp only [sum_mul, mul_sum, mul_assoc]
    exact sum_comm
  have e2 : ∑ b, (∑ m, P.Γ a m b * P.H m l) * P.T i j k b =
      ∑ b, P.H b l * ∑ m, P.Γ a b m * P.T i j k m := by
    simp only [sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun m _ => by ring
  have e3 : ∀ F : κ → κ → A, ∀ c : κ → A, ∑ m, c m * ∑ b, P.H b l * F m b =
      ∑ b, P.H b l * ∑ m, c m * F m b := fun F c => by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun m _ => by ring
  have e4 : P.d a (∑ b, P.H b l * P.T i j k b) = ∑ b, P.H b l * P.d a (P.T i j k b) -
      (∑ b, (∑ m, P.Γ a m b * P.H m l) * P.T i j k b) -
      ∑ b, (∑ m, P.Γ a m l * P.H b m) * P.T i j k b := by
    rw [map_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun b _ => ?_
    have h := P.parallel_H a b l
    rw [sum_add_distrib] at h
    simp only [Derivation.leibniz, smul_eq_mul]
    linear_combination (P.T i j k b) * h
  simp only [covCurv, P.curv_eq, e1, e4, e2, e3, nablaT_eq, mul_sub, sum_sub_distrib]
  ring

/-- A relation that holds after raising the last index and is antisymmetric in the last two
holds. -/
theorem eq_zero_of_antisymm (X : κ → κ → A) (hX : ∀ k l, X k l = -X l k)
    (h : ∀ k m, ∑ l, P.H l m * X k l = 0) (k l : κ) : X k l = 0 := by
  by_cases hl : l = P.o
  · by_cases hk : k = P.o
    · subst hl hk
      have h2 : X P.o P.o + X P.o P.o = 0 := add_eq_zero_iff_eq_neg.2 (hX _ _)
      calc X P.o P.o = (1 / 2 : ℝ) • (X P.o P.o + X P.o P.o) := by
            rw [← two_smul ℝ, smul_smul]
            norm_num
        _ = 0 := by rw [h2, smul_zero]
    · rw [hX, P.eq_zero (X l) (h l) k hk, neg_zero]
  · exact P.eq_zero (X k) (h k) l hl

/-- The second identity of Bianchi. -/
theorem nablaT_bianchi (a i j k l : κ) :
    P.nablaT a i j k l + P.nablaT i j a k l + P.nablaT j a i k l = 0 :=
  P.eq_zero_of_antisymm (fun k l => P.nablaT a i j k l + P.nablaT i j a k l + P.nablaT j a i k l)
    (fun k l => by
      rw [P.nablaT_antisymm_right a i j k, P.nablaT_antisymm_right i j a k,
        P.nablaT_antisymm_right j a i k]
      ring)
    (fun k m => by
      simp only [mul_add, sum_add_distrib, ← P.covCurv_eq]
      exact covCurv_bianchi P.d_comm P.Γ_symm a i j k m) k l

/-- The trace of the curvature with an index up is the Ricci contraction. -/
theorem sum_curv (j k : κ) : ∑ m, curv P.d P.Γ m j k m = ricContr P.H P.T j k := by
  simp only [P.curv_eq, ricContr]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [P.H_symm b a]

/-- The derivative of the Ricci contraction. -/
def nablaRic (a i k : κ) : A := P.d a (ricContr P.H P.T i k) -
  ∑ p, (P.Γ a i p * ricContr P.H P.T p k + P.Γ a k p * ricContr P.H P.T i p)

/-- The contracted identity of Bianchi, before the vector of time is used. -/
theorem sum_nablaT_eq_nablaRic (i j k : κ) :
    ∑ m, ∑ b, P.H b m * P.nablaT m i j k b = P.nablaRic i j k - P.nablaRic j i k := by
  have h : ∀ m, covCurv P.d P.Γ m i j k m =
      -covCurv P.d P.Γ i j m k m - covCurv P.d P.Γ j m i k m := fun m => by
    linear_combination covCurv_bianchi P.d_comm P.Γ_symm m i j k m
  have hn : ∀ m, covCurv P.d P.Γ i j m k m = -covCurv P.d P.Γ i m j k m := fun m => by
    rw [P.covCurv_eq, P.covCurv_eq, ← sum_neg_distrib]
    exact sum_congr rfl fun b _ => by rw [P.nablaT_antisymm, mul_neg]
  simp only [← P.covCurv_eq, h, hn, neg_neg, sum_sub_distrib]
  simp only [sum_covCurv, sum_curv, nablaRic]

/-- The curvature on the vector of time is the antisymmetrised derivative of the Ricci
contraction. -/
theorem nablaRic_sub (i j r : κ) : P.nablaRic i j r - P.nablaRic j i r = P.T i j r P.o := by
  have hc : ∀ x m n : κ, P.d x (if m = n then algebraMap ℝ A (1 / 2) else 0) = 0 := fun x m n => by
    split <;> simp
  have key : ∀ m, ∑ p, P.H p m * (P.nablaRic i j p - P.nablaRic j i p + P.T i j P.o p) = 0 := by
    intro m
    let R : κ → κ → A := fun x p => ricContr P.H P.T x p
    let W : κ → κ → A := fun x z => P.d x (∑ p, P.H p m * R z p) +
      ∑ l, P.Γ x l m * ∑ p, P.H p l * R z p - ∑ l, P.Γ x z l * ∑ p, P.H p m * R l p
    have hW : ∀ x z, ∑ p, P.H p m * P.nablaRic x z p = W x z := by
      intro x z
      have e1 : ∑ p, P.H p m * ∑ l, P.Γ x p l * R z l =
          ∑ p, (∑ l, P.Γ x l p * P.H l m) * R z p := by
        simp only [sum_mul, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun p _ => sum_congr rfl fun l _ => by ring
      have e2 : ∑ l, P.Γ x l m * ∑ p, P.H p l * R z p =
          ∑ p, (∑ l, P.Γ x l m * P.H p l) * R z p := by
        simp only [sum_mul, mul_sum, mul_assoc]
        exact sum_comm
      have e3 : ∑ p, P.H p m * ∑ l, P.Γ x z l * R l p = ∑ l, P.Γ x z l * ∑ p, P.H p m * R l p := by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun l _ => sum_congr rfl fun p _ => by ring
      have e4 : P.d x (∑ p, P.H p m * R z p) = ∑ p, P.H p m * P.d x (R z p) -
          (∑ p, (∑ l, P.Γ x l p * P.H l m) * R z p) -
          ∑ p, (∑ l, P.Γ x l m * P.H p l) * R z p := by
        rw [map_sum, ← sum_sub_distrib, ← sum_sub_distrib]
        refine sum_congr rfl fun p _ => ?_
        have h := P.parallel_H x p m
        rw [sum_add_distrib] at h
        simp only [Derivation.leibniz, smul_eq_mul]
        linear_combination (R z p) * h
      simp only [nablaRic, mul_sub, sum_sub_distrib, sum_add_distrib, mul_add]
      show ∑ p, P.H p m * P.d x (R z p) - (∑ p, P.H p m * ∑ l, P.Γ x z l * R l p +
        ∑ p, P.H p m * ∑ l, P.Γ x p l * R z l) = W x z
      rw [e1, e3]
      simp only [W, e2, e4]
      ring
    have h0 : curv P.d P.Γ i j P.o m = -(W i j) + W j i := by
      simp only [curv, P.Γ_time, map_sub, map_neg, hc, sub_zero, mul_sub, mul_neg,
        sum_sub_distrib, sum_neg_distrib, W, R]
      simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true]
      have hs : ∀ l, P.Γ i j l = P.Γ j i l := fun l => P.Γ_symm i j l
      simp only [hs]
      ring
    simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, hW, ← P.curv_eq, h0]
    ring
  by_cases hr : r = P.o
  · subst hr
    have h2 : P.T i j P.o P.o = 0 := by
      have h := P.antisymm_right i j P.o P.o
      calc P.T i j P.o P.o = (1 / 2 : ℝ) • (P.T i j P.o P.o + P.T i j P.o P.o) := by
            rw [← two_smul ℝ, smul_smul]
            norm_num
        _ = 0 := by rw [add_eq_zero_iff_eq_neg.2 h, smul_zero]
    have hs : ∑ p, P.Γ i j p * ricContr P.H P.T p P.o =
        ∑ p, P.Γ j i p * ricContr P.H P.T p P.o := sum_congr rfl fun p _ => by rw [P.Γ_symm]
    rw [h2]
    simp only [nablaRic, sum_add_distrib, hs]
    linear_combination P.closed i j
  · have h := P.eq_zero _ key r hr
    rw [P.antisymm_right i j P.o r] at h
    linear_combination h

/-- The contracted identity of Bianchi: the divergence of the curvature is its value on the
vector of time. -/
theorem div_T (j k l : κ) : ∑ a, ∑ b, P.H a b * P.nablaT a b j k l = P.T P.o j k l := by
  have h : ∀ a b, P.H a b * P.nablaT a b j k l = -(P.H b a * P.nablaT a k l j b) := fun a b => by
    rw [P.H_symm a b, P.nablaT_pair, P.nablaT_antisymm_right, mul_neg]
  simp only [h, sum_neg_distrib, P.sum_nablaT_eq_nablaRic, P.nablaRic_sub]
  rw [← P.pair j P.o k l, P.antisymm j P.o, neg_neg]

/-- The slots of a derivative of the curvature for its contraction to three slots. -/
def divSlots : Option (Fin 2 ⊕ Bool) ≃ Option (Option (Option Bool)) where
  toFun := fun u => u.elim none (Sum.elim
    (fun p => if p = 0 then some none else some (some none)) (fun c => some (some (some c))))
  invFun := fun u => u.elim none fun u => u.elim (some (Sum.inl 0)) fun u =>
    u.elim (some (Sum.inl 1)) fun c => some (Sum.inr c)
  left_inv := by
    rintro (_ | (p | c))
    · rfl
    · fin_cases p <;> rfl
    · rfl
  right_inv := by rintro (_ | _ | _ | c) <;> rfl

/-- The derivative of the contracted identity of Bianchi. -/
theorem div_nablaT (b j k l : κ) : ∑ a, ∑ a', P.H a a' * P.nabla2T b a a' j k l =
    P.nablaT b P.o j k l + ∑ m, P.Γ b P.o m * P.T m j k l := by
  let tr : κ → κ → κ → Option Bool → κ := fun j k l => cons j (fun c => cond c l k)
  let X : (Option Bool → κ) → A :=
    contr P.H (reindex divSlots (cov P.d P.Γ (quadTensor P.T)))
  let Y : (Option Bool → κ) → A := fun I => P.T P.o (I none) (I (some false)) (I (some true))
  have hXY : X = Y := by
    funext I
    refine Eq.trans ?_ (P.div_T (I none) (I (some false)) (I (some true)))
    refine sum_congr rfl fun a _ => sum_congr rfl fun a' _ => congrArg (P.H a a' * ·) ?_
    refine congrArg (cov P.d P.Γ (quadTensor P.T)) (funext ?_)
    rintro (_ | (p | (_ | _)))
    · rfl
    · fin_cases p <;> rfl
    · rfl
    · rfl
  have h := congrFun (congrArg (cov P.d P.Γ) hXY) (cons b (tr j k l))
  rw [cov_contr P.parallel_H, cov_reindex] at h
  refine Eq.trans ?_ (h.trans ?_)
  · refine sum_congr rfl fun a _ => sum_congr rfl fun a' _ => congrArg (P.H a a' * ·) ?_
    simp only [reindex, nabla2T]
    refine congrArg (cov P.d P.Γ (cov P.d P.Γ (quadTensor P.T))) (funext ?_)
    rintro (_ | _ | (p | (_ | _)))
    · rfl
    · rfl
    · fin_cases p <;> rfl
    · rfl
    · rfl
  · have u0 : ∀ m, update (tr j k l) none m = tr m k l := fun m => by
      funext u; rcases u with _ | (_ | _) <;> simp [tr]
    have u1 : ∀ m, update (tr j k l) (some false) m = tr j m l := fun m => by
      funext u; rcases u with _ | (_ | _) <;> simp [tr]
    have u2 : ∀ m, update (tr j k l) (some true) m = tr j k m := fun m => by
      funext u; rcases u with _ | (_ | _) <;> simp [tr]
    rw [cov_cons, Fintype.sum_option, Fintype.sum_bool, P.nablaT_eq]
    simp only [u0, u1, u2, Y, tr, cons_none, cons_some, cond_true, cond_false]
    ring

/-- The second identity of Bianchi, differentiated. -/
theorem nabla2T_bianchi (a i j b k l : κ) :
    P.nabla2T a b i j k l + P.nabla2T a i j b k l + P.nabla2T a j b i k l = 0 := by
  let σ : Option (Fin 2 ⊕ Bool) ≃ Option (Fin 2 ⊕ Bool) :=
    { toFun := fun u => u.elim (some (Sum.inl 0)) (Sum.elim
        (fun p => if p = 0 then some (Sum.inl 1) else none) (fun c => some (Sum.inr c)))
      invFun := fun u => u.elim (some (Sum.inl 1)) (Sum.elim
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
  let N := cov P.d P.Γ (quadTensor P.T)
  have h0 : N + reindex σ N + reindex (σ.trans σ) N = 0 := by
    funext J
    refine Eq.trans ?_ (P.nablaT_bianchi (J none) (J (some (Sum.inl 0))) (J (some (Sum.inl 1)))
      (J (some (Sum.inr false))) (J (some (Sum.inr true))))
    simp only [Pi.add_apply, reindex, nablaT]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg _ ?_) (congrArg _ ?_)) (congrArg _ ?_) <;>
    · funext u
      rcases u with _ | (p | (_ | _))
      · rfl
      · fin_cases p <;> rfl
      · rfl
      · rfl
  have h := congrFun (congrArg (cov P.d P.Γ) h0) (cons a (cons b (quad i j k l)))
  rw [cov_add, cov_add, cov_reindex, cov_reindex, cov_zero] at h
  refine Eq.trans ?_ h
  simp only [Pi.add_apply, reindex, nabla2T, N]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (congrArg _ ?_)) (congrArg _ ?_) <;>
  · funext u
    rcases u with _ | _ | (p | (_ | _))
    · rfl
    · rfl
    · fin_cases p <;> rfl
    · rfl
    · rfl

theorem nabla2T_antisymm (a b i j k l : κ) : P.nabla2T a b i j k l = -P.nabla2T a b j i k l := by
  let σ : Fin 2 ⊕ Bool ≃ Fin 2 ⊕ Bool := Equiv.sumCongr (Equiv.swap 0 1) (Equiv.refl _)
  have h : reindex σ (quadTensor P.T) = -quadTensor P.T := by
    funext I
    exact P.antisymm _ _ _ _
  have h' := congrFun (congrArg (fun S => cov P.d P.Γ (cov P.d P.Γ S)) h)
    (cons a (cons b (quad j i k l)))
  simp only [cov_reindex, cov_neg, Pi.neg_apply] at h'
  refine Eq.trans ?_ h'
  refine congrArg (cov P.d P.Γ (cov P.d P.Γ (quadTensor P.T))) (funext ?_)
  rintro (_ | _ | (p | (_ | _)))
  · rfl
  · rfl
  · fin_cases p <;> rfl
  · rfl
  · rfl

/-- The evolution equation of the curvature of space-time. -/
theorem nablaT_time (b c p q : κ) :
    P.nablaT P.o b c p q = P.lapT b c p q + P.T b c p q + reaction P.H P.T P.T b c p q := by
  let H := P.H
  let T := P.T
  -- the identity of Ricci in indices
  have hcomm : ∀ a x e z, P.nabla2T a x e z p q = P.nabla2T x a e z p q -
      (∑ l, curv P.d P.Γ a x e l * T l z p q + ∑ l, curv P.d P.Γ a x z l * T e l p q +
        ∑ l, curv P.d P.Γ a x p l * T e z l q + ∑ l, curv P.d P.Γ a x q l * T e z p l) := by
    intro a x e z
    have h := cov_cov_sub P.d_comm P.Γ_symm (quadTensor P.T) a x (quad e z p q)
    rw [Fintype.sum_sum_type, Fin.sum_univ_two, Fintype.sum_bool] at h
    simp only [(update_quad e z p q _).1, (update_quad e z p q _).2.1,
      (update_quad e z p q _).2.2.1, (update_quad e z p q _).2.2.2, quadTensor_quad] at h
    simp only [quad, Sum.elim_inl, Sum.elim_inr, cond_true, cond_false, Fin.isValue, if_true,
      one_ne_zero, if_false] at h
    simp only [nabla2T, T, quad]
    linear_combination h
  -- the Laplacian through the two identities of Bianchi
  have hlap : ∀ a e, H a e * P.nabla2T a e b c p q =
      H a e * P.nabla2T a b e c p q - H a e * P.nabla2T a c e b p q := fun a e => by
    linear_combination (H a e) * P.nabla2T_bianchi a b c e p q -
      (H a e) * P.nabla2T_antisymm a b c e p q
  -- the traced commutators
  let S : κ → κ → κ → κ → A := fun x z u v =>
    ∑ a, ∑ e, H a e * ∑ l, curv P.d P.Γ a x u l * T e z l v
  have hS : ∀ x z u v, S x z u v = reactionCross H T T x z u v := fun x z u v => by
    simp only [S, reactionCross, P.curv_eq, sum_mul, mul_sum, T, H]
    refine sum_congr rfl fun a _ => sum_congr rfl fun e _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun n _ => sum_congr rfl fun m _ => by ring
  let N : κ → κ → A := fun x m => ∑ a, ∑ e, H a e * curv P.d P.Γ a x e m
  have hN : ∀ x m, N x m = -∑ n, H n m * ricContr H T x n := fun x m => by
    simp only [N, P.curv_eq, ricContr, H, T, mul_sum, ← sum_neg_distrib]
    refine ((sum_congr rfl fun a _ => sum_comm).trans sum_comm).trans ?_
    refine sum_congr rfl fun n _ => sum_congr rfl fun a _ => sum_congr rfl fun e _ => ?_
    rw [P.antisymm_right a x n e]
    ring
  have hfirst : ∀ x z, ∑ a, ∑ e, H a e * ∑ l, curv P.d P.Γ a x e l * T l z p q =
      ∑ m, N x m * T m z p q := fun x z => by
    simp only [N, sum_mul, mul_sum]
    rw [sum_comm (γ := κ) (f := fun m a => ∑ e, H a e * curv P.d P.Γ a x e m * T m z p q)]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun m _ => sum_congr rfl fun e _ => by ring
  have hsq : reactionSq H T T b c p q = ∑ a, ∑ e, H a e * ((∑ l, curv P.d P.Γ a b c l * T e l p q) -
      ∑ l, curv P.d P.Γ a c b l * T e l p q) := by
    simp only [reactionSq, P.curv_eq, sum_mul, mul_sum, ← sum_sub_distrib, ← sum_neg_distrib, T, H]
    refine sum_congr rfl fun a _ => sum_congr rfl fun e _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
    have hb := P.bianchi a b c m
    have ha := P.antisymm c a b m
    linear_combination -(P.H a e * P.H m n * P.T e n p q) * hb +
      (P.H a e * P.H m n * P.T e n p q) * ha
  -- each half
  have half : ∀ x z, ∑ a, ∑ e, H a e * P.nabla2T a x e z p q =
      P.nablaT x P.o z p q + ∑ m, P.Γ x P.o m * T m z p q - (∑ m, N x m * T m z p q +
        ∑ a, ∑ e, H a e * (∑ l, curv P.d P.Γ a x z l * T e l p q) + S x z p q +
        ∑ a, ∑ e, H a e * (∑ l, curv P.d P.Γ a x q l * T e z p l)) := fun x z => by
    rw [← P.div_nablaT, ← hfirst]
    conv_lhs => enter [2, a, 2, e]; rw [hcomm a x e z]
    simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, S, H]
  have hlast : ∀ x z, ∑ a, ∑ e, H a e * (∑ l, curv P.d P.Γ a x q l * T e z p l) = -S x z q p :=
    fun x z => by
      simp only [S, ← sum_neg_distrib, ← mul_neg]
      exact sum_congr rfl fun a _ => sum_congr rfl fun e _ => congrArg _
        (sum_congr rfl fun l _ => by simp only [T]; rw [P.antisymm_right e z p l])
  have hNT : ∀ x z, ∑ m, P.Γ x P.o m * T m z p q - ∑ m, N x m * T m z p q =
      -(algebraMap ℝ A (1 / 2) * T x z p q) := fun x z => by
    simp only [hN, P.Γ_time, sub_mul, neg_mul, sum_sub_distrib, sum_neg_distrib, ite_mul, zero_mul,
      sum_ite_eq, mem_univ, if_true, T, H]
    ring
  have hl : P.lapT b c p q = ∑ a, ∑ e, H a e * P.nabla2T a b e c p q -
      ∑ a, ∑ e, H a e * P.nabla2T a c e b p q := by
    rw [← sum_sub_distrib, lapT]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun e _ => hlap a e
  have hb2 : P.nablaT b P.o c p q - P.nablaT c P.o b p q = P.nablaT P.o b c p q := by
    linear_combination P.nablaT_bianchi P.o c b p q - P.nablaT_antisymm P.o c b p q
      - P.nablaT_antisymm c P.o b p q
  simp only [mul_sub, sum_sub_distrib] at hsq
  have hhalf : algebraMap ℝ A (1 / 2) * T b c p q + algebraMap ℝ A (1 / 2) * T b c p q =
      T b c p q := by
    rw [← add_mul, ← map_add]
    norm_num
  rw [hl, half b c, half c b, hlast, hlast, hS, hS, hS, hS, reaction, hsq, reactionSharp]
  have hTcb : T c b p q = -T b c p q := P.antisymm c b p q
  linear_combination -hb2 - hNT b c + hNT c b + hhalf - (algebraMap ℝ A (1 / 2)) * hTcb

end SpaceTime

end TensorCalc
