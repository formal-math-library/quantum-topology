import Canon.Other.Proofs.DiagramAlgebra.KLR.Grading

/-!
# The reflection antiinvolution of a KLR algebra

Turning diagrams upside down fixes all generators and reverses products.
-/

noncomputable section

namespace Canon.KLR

universe u v

open MulOpposite

variable {I : Type u} {D : CartanDatum I} {k : Type v} [CommRing k] (P : KLRParameters D k)
  {ν : I →₀ ℕ}

lemma swapAt_swapAt (l : List I) (a : ℕ) : swapAt (swapAt l a) a = l := by
  induction l generalizing a with
  | nil => cases a <;> rfl
  | cons i l ih =>
    cases a with
    | zero => cases l <;> rfl
    | succ a => simp [swapAt, ih]

lemma Seq.swap_swap (s : Seq ν) (a : ℕ) : (s.swap a).swap a = s :=
  Seq.ext (swapAt_swapAt s.1 a)

lemma swapAt_getElem?_self (l : List I) (a : ℕ) :
    ((swapAt l a)[a]? = l[a + 1]? ∧ (swapAt l a)[a + 1]? = l[a]?) ∨
      (swapAt l a = l ∧ l[a + 1]? = none) := by
  induction l generalizing a with
  | nil => right; cases a <;> exact ⟨rfl, rfl⟩
  | cons i l ih =>
    cases a with
    | zero => cases l with
      | nil => right; exact ⟨rfl, rfl⟩
      | cons j l => left; exact ⟨rfl, rfl⟩
    | succ a => simpa [swapAt] using ih a

lemma crossingDegree_swap_self (s : Seq ν) (a : ℕ) :
    crossingDegree D (s.swap a).1 a = crossingDegree D s.1 a := by
  rw [crossingDegree, crossingDegree, Seq.swap]
  rcases swapAt_getElem?_self s.1 a with ⟨h, h'⟩ | ⟨h, -⟩
  · rw [h, h']
    rcases s.1[a]? with _ | i <;> rcases s.1[a + 1]? with _ | j <;> simp [D.dot_comm]
  · simp only [h]

lemma e_mul_tau (a : ℕ) (s : Seq ν) : e P s * tau P ν a = tau P ν a * e P (s.swap a) := by
  rw [tau_mul_e, Seq.swap_swap]

lemma e_mul_x' (a : ℕ) (s : Seq ν) (r : KLRAlgebra P ν) :
    e P s * (x P ν a * r) = x P ν a * (e P s * r) := by
  rw [← mul_assoc, ← x_mul_e, mul_assoc]

lemma e_mul_tau' (a : ℕ) (s : Seq ν) (r : KLRAlgebra P ν) :
    e P s * (tau P ν a * r) = tau P ν a * (e P (s.swap a) * r) := by
  rw [← mul_assoc, e_mul_tau, mul_assoc]

lemma commute_x (a b : ℕ) : Commute (x P ν a) (x P ν b) := x_mul_x P a b

lemma e_mul_evalPair (p : MvPolynomial (Fin 2) k) (a b : ℕ) (s : Seq ν) :
    e P s * evalPair p (x P ν a) (x P ν b) = evalPair p (x P ν a) (x P ν b) * e P s := by
  refine (Commute.sum_right _ _ _ fun m _ => Commute.smul_right ?_ _).eq
  exact Commute.mul_right (Commute.pow_right (x_mul_e P a s).symm _)
    (Commute.pow_right (x_mul_e P b s).symm _)

lemma e_mul_dividedDiff (p : MvPolynomial (Fin 2) k) (a b c : ℕ) (s : Seq ν) :
    e P s * dividedDiff p (x P ν a) (x P ν b) (x P ν c) =
      dividedDiff p (x P ν a) (x P ν b) (x P ν c) * e P s := by
  refine (Commute.sum_right _ _ _ fun m _ => Commute.smul_right (Commute.mul_right
    (Commute.sum_right _ _ _ fun n _ => ?_) (Commute.pow_right (x_mul_e P b s).symm _)) _).eq
  exact Commute.mul_right (Commute.pow_right (x_mul_e P a s).symm _)
    (Commute.pow_right (x_mul_e P c s).symm _)

lemma evalPair_op (p : MvPolynomial (Fin 2) k) (a b : ℕ) :
    evalPair p (op (x P ν a)) (op (x P ν b)) = op (evalPair p (x P ν a) (x P ν b)) := by
  rw [evalPair, evalPair, Finset.op_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [op_smul, ← op_pow, ← op_pow, ← op_mul, ((commute_x P b a).pow_pow _ _).eq]

lemma dividedDiff_op (p : MvPolynomial (Fin 2) k) (a b c : ℕ) :
    dividedDiff p (op (x P ν a)) (op (x P ν b)) (op (x P ν c)) =
      op (dividedDiff p (x P ν a) (x P ν b) (x P ν c)) := by
  rw [dividedDiff, dividedDiff, Finset.op_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [op_smul]
  congr 1
  rw [Finset.sum_mul, Finset.sum_mul, Finset.op_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← op_pow, ← op_pow, ← op_pow, ← op_mul, ← op_mul,
    (((commute_x P b c).pow_pow _ _).mul_right ((commute_x P b a).pow_pow _ _)).eq,
    ((commute_x P c a).pow_pow _ _).eq]

variable (ν) in
/-- The values of `KLR.reflection` on the generators. -/
def reflectionGen (g : Gen ν) : (KLRAlgebra P ν)ᵐᵒᵖ := op (mk P ν (FreeAlgebra.ι k g))

lemma reflectionGen_rel {p q : FreeAlgebra k (Gen ν)} (h : Rel P ν p q) :
    FreeAlgebra.lift k (reflectionGen P ν) p = FreeAlgebra.lift k (reflectionGen P ν) q := by
  have ge (s : Seq ν) : reflectionGen P ν (.e s) = op (e P s) := rfl
  have gx (a : ℕ) : reflectionGen P ν (.x a) = op (x P ν a) := rfl
  have gt (a : ℕ) : reflectionGen P ν (.tau a) = op (tau P ν a) := rfl
  cases h with
  | e_mul_e s t =>
    simp only [map_mul, apply_ite, map_zero, FreeAlgebra.lift_ι_apply, ge, ← op_mul]
    rw [e_mul_e]
    split_ifs <;> simp_all
  | sum_e => simp [ge, ← Finset.op_sum, sum_e]
  | x_out a h => simp [gx, x_out P h]
  | tau_out a h => simp [gt, tau_out P h]
  | x_mul_e a s => simp [gx, ge, ← op_mul, x_mul_e]
  | tau_mul_e a s => simp [gt, ge, ← op_mul, tau_mul_e, Seq.swap_swap]
  | x_mul_x a b => simp [gx, ← op_mul, x_mul_x P a b]
  | tau_mul_tau a b h => simp [gt, ← op_mul, tau_mul_tau P h]
  | tau_mul_x a b h h' => simp [gt, gx, ← op_mul, tau_mul_x P h h']
  | tau_mul_x_left s l₁ l₂ i j hs =>
    have hw := Seq.swap_val_append hs rfl
    simp only [map_mul, map_sub, apply_ite, map_zero, FreeAlgebra.lift_ι_apply, gt, gx, ge,
      ← op_mul, ← op_sub]
    simp only [mul_sub, e_mul_x', e_mul_tau', e_mul_tau, ← x_mul_e]
    simp only [← mul_assoc, ← sub_mul]
    rw [x_mul_tau_left P hw rfl]
    rcases eq_or_ne i j with rfl | hij
    · simp [Seq.ext (hw.trans hs.symm)]
    · simp [hij, hij.symm]
  | x_mul_tau_left s l₁ l₂ i j hs =>
    have hw := Seq.swap_val_append hs rfl
    simp only [map_mul, map_sub, apply_ite, map_zero, FreeAlgebra.lift_ι_apply, gt, gx, ge,
      ← op_mul, ← op_sub]
    simp only [mul_sub, e_mul_x', e_mul_tau', e_mul_tau, ← x_mul_e]
    simp only [← mul_assoc, ← sub_mul]
    rw [tau_mul_x_left P hw rfl]
    rcases eq_or_ne i j with rfl | hij
    · simp [Seq.ext (hw.trans hs.symm)]
    · simp [hij, hij.symm]
  | tau_sq s l₁ l₂ i j hs =>
    simp only [map_mul, map_evalPair, FreeAlgebra.lift_ι_apply, gt, gx, ge, evalPair_op,
      ← op_mul]
    congr 1
    rw [e_mul_evalPair, ← tau_sq P hs rfl, ← mul_assoc, e_mul_tau, mul_assoc, e_mul_tau,
      Seq.swap_swap, mul_assoc]
  | braid s l₁ l₂ i j l hs =>
    have hw₁ := Seq.swap_val_append (l₂ := l :: l₂) hs rfl
    have hs' : s.1 = (l₁ ++ [i]) ++ j :: l :: l₂ := by simp [hs]
    have hw₂ := Seq.swap_val_append hs' (a := l₁.length + 1) (by simp)
    have hw₁' : (s.swap l₁.length).1 = (l₁ ++ [j]) ++ i :: l :: l₂ := by simp [hw₁]
    have hw₁₂ := Seq.swap_val_append hw₁' (a := l₁.length + 1) (by simp)
    have hw₂' : (s.swap (l₁.length + 1)).1 = l₁ ++ i :: l :: j :: l₂ := by simp [hw₂]
    have hw₂₁ := Seq.swap_val_append hw₂' rfl
    have hw₁₂' : ((s.swap l₁.length).swap (l₁.length + 1)).1 = l₁ ++ j :: l :: i :: l₂ := by
      simp [hw₁₂]
    have hu := Seq.swap_val_append hw₁₂' rfl
    have hw₂₁' : ((s.swap (l₁.length + 1)).swap l₁.length).1 =
        (l₁ ++ [l]) ++ i :: j :: l₂ := by simp [hw₂₁]
    have hu' := Seq.swap_val_append hw₂₁' (a := l₁.length + 1) (by simp)
    have huu : ((s.swap (l₁.length + 1)).swap l₁.length).swap (l₁.length + 1) =
        ((s.swap l₁.length).swap (l₁.length + 1)).swap l₁.length :=
      Seq.ext (by simp [hu, hu'])
    simp only [map_mul, map_sub, apply_ite, map_zero, map_dividedDiff, FreeAlgebra.lift_ι_apply,
      gt, gx, ge, dividedDiff_op, ← op_mul, ← op_sub]
    have key : e P s * (tau P ν l₁.length * (tau P ν (l₁.length + 1) * tau P ν l₁.length) -
          tau P ν (l₁.length + 1) * (tau P ν l₁.length * tau P ν (l₁.length + 1))) =
        (tau P ν l₁.length * tau P ν (l₁.length + 1) * tau P ν l₁.length -
            tau P ν (l₁.length + 1) * tau P ν l₁.length * tau P ν (l₁.length + 1)) *
          e P (((s.swap l₁.length).swap (l₁.length + 1)).swap l₁.length) := by
      simp only [mul_sub, sub_mul, mul_assoc, e_mul_tau', e_mul_tau]
      rw [huu]
    rw [key, braid P hu rfl]
    rcases eq_or_ne i l with rfl | hil
    · simp [Seq.ext (hu.trans hs.symm), e_mul_dividedDiff]
    · simp [hil, hil.symm]

/-- The reflection of diagrams in a horizontal line: the antiautomorphism of `R(ν)` that fixes
every generator, as an algebra map to the opposite algebra.

-/
def reflection (ν : I →₀ ℕ) : KLRAlgebra P ν →ₐ[k] (KLRAlgebra P ν)ᵐᵒᵖ :=
  lift (reflectionGen P ν) fun _ _ => reflectionGen_rel P

@[simp] lemma reflection_e (s : Seq ν) : reflection P ν (e P s) = op (e P s) := lift_mk _ _ _

@[simp] lemma reflection_x (a : ℕ) : reflection P ν (x P ν a) = op (x P ν a) := lift_mk _ _ _

@[simp] lemma reflection_tau (a : ℕ) : reflection P ν (tau P ν a) = op (tau P ν a) :=
  lift_mk _ _ _

end Canon.KLR
