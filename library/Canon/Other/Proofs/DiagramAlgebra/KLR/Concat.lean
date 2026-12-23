import Canon.Other.Proofs.DiagramAlgebra.KLR.Reflection
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Side-by-side placement of KLR diagrams

Putting a diagram of weight `ν` to the left of one of weight `ν'` gives a multiplicative map
`R(ν) ⊗ R(ν') → R(ν + ν')`, which sends `1` to the idempotent `concatUnit`.
-/

noncomputable section

namespace Canon.KLR

universe u v

open scoped TensorProduct

variable {I : Type u} {D : CartanDatum I} {k : Type v} [CommRing k] (P : KLRParameters D k)
  (ν ν' : I →₀ ℕ)

/-- The idempotent `1_{ν,ν'}`, the sum of the `e (s ++ t)` over `s ∈ Seq(ν)`, `t ∈ Seq(ν')`. -/
def concatUnit : KLRAlgebra P (ν + ν') :=
  ∑ s : Seq ν, ∑ t : Seq ν', e P (s.append t)

lemma e_append_mul_concatUnit (s : Seq ν) (t : Seq ν') :
    e P (s.append t) * concatUnit P ν ν' = e P (s.append t) := by
  rw [concatUnit, Finset.mul_sum, Finset.sum_eq_single s, Finset.mul_sum, Finset.sum_eq_single t]
  · exact e_mul_self P _
  · exact fun t' _ h => e_mul_of_ne P fun he => h (Seq.append_injective he).2.symm
  · simp
  · intro s' _ h
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun t' _ =>
      e_mul_of_ne P fun he => h (Seq.append_injective he).1.symm
  · simp

lemma concatUnit_mul_e_append (s : Seq ν) (t : Seq ν') :
    concatUnit P ν ν' * e P (s.append t) = e P (s.append t) := by
  rw [concatUnit, Finset.sum_mul, Finset.sum_eq_single s, Finset.sum_mul, Finset.sum_eq_single t]
  · exact e_mul_self P _
  · exact fun t' _ h => e_mul_of_ne P fun he => h (Seq.append_injective he).2
  · simp
  · intro s' _ h
    rw [Finset.sum_mul]
    exact Finset.sum_eq_zero fun t' _ => e_mul_of_ne P fun he => h (Seq.append_injective he).1
  · simp

lemma concatUnit_mul_self :
    concatUnit P ν ν' * concatUnit P ν ν' = concatUnit P ν ν' := by
  conv_lhs => enter [1]; rw [concatUnit]
  rw [Finset.sum_mul]
  simp only [Finset.sum_mul, e_append_mul_concatUnit]
  rfl

lemma swapAt_append_left (l l' : List I) {a : ℕ} (h : a + 1 < l.length) :
    swapAt (l ++ l') a = swapAt l a ++ l' := by
  induction l generalizing a with
  | nil => simp at h
  | cons i l ih =>
    cases a with
    | zero => cases l with
      | nil => simp at h
      | cons j l => rfl
    | succ a =>
      have ha : a + 1 < l.length := by simpa using h
      simp [swapAt, ih ha]

lemma swapAt_append_right (l l' : List I) (a : ℕ) :
    swapAt (l ++ l') (l.length + a) = l ++ swapAt l' a := by
  induction l with
  | nil => simp
  | cons i l ih => simp [swapAt, Nat.succ_add, ih]

lemma x_mul_concatUnit (a : ℕ) :
    x P (ν + ν') a * concatUnit P ν ν' = concatUnit P ν ν' * x P (ν + ν') a := by
  simp only [concatUnit, Finset.mul_sum, Finset.sum_mul, x_mul_e]

lemma tau_mul_concatUnit {a : ℕ} (h : a + 1 ≠ size ν) :
    tau P (ν + ν') a * concatUnit P ν ν' = concatUnit P ν ν' * tau P (ν + ν') a := by
  simp only [concatUnit, Finset.mul_sum, Finset.sum_mul, tau_mul_e]
  rcases lt_or_gt_of_ne h with h | h
  · refine Fintype.sum_bijective (fun s : Seq ν => s.swap a)
      (Function.Involutive.bijective fun s : Seq ν => Seq.swap_swap s a) _ _ fun s => ?_
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 2
    exact Seq.ext (swapAt_append_left _ _ (by simpa using h))
  · refine Finset.sum_congr rfl fun s _ => ?_
    refine Fintype.sum_bijective (fun t : Seq ν' => t.swap (a - size ν))
      (Function.Involutive.bijective fun t : Seq ν' => Seq.swap_swap t _) _ _ fun t => ?_
    congr 2
    refine Seq.ext ?_
    show swapAt (s.1 ++ t.1) a = s.1 ++ swapAt t.1 (a - size ν)
    rw [← swapAt_append_right]
    congr 1
    simp
    omega

lemma isIdempotentElem_concatUnit : IsIdempotentElem (concatUnit P ν ν') :=
  concatUnit_mul_self P ν ν'

/-- The corner ring `1_{ν,ν'} R(ν + ν') 1_{ν,ν'}`. -/
def Corner : Type (max u v) :=
  IsIdempotentElem.Corner (e := concatUnit P ν ν') (isIdempotentElem_concatUnit P ν ν')

instance : Ring (Corner P ν ν') := inferInstanceAs (Ring (IsIdempotentElem.Corner (e :=
    concatUnit P ν ν')
  (isIdempotentElem_concatUnit P ν ν')))

variable {P ν ν'}

/-- The element of `R(ν + ν')` underlying an element of the corner. -/
def Corner.val (r : Corner P ν ν') : KLRAlgebra P (ν + ν') := Subtype.val r

lemma Corner.val_injective : Function.Injective (Corner.val (P := P) (ν := ν) (ν' := ν')) :=
  Subtype.val_injective

/-- An element of `R(ν + ν')` that commutes with the idempotent, projected to the corner. -/
def Corner.mk (r : KLRAlgebra P (ν + ν'))
    (h : r * concatUnit P ν ν' = concatUnit P ν ν' * r) : Corner P ν ν' :=
  ⟨r * concatUnit P ν ν', r, by
    show concatUnit P ν ν' * r * concatUnit P ν ν' = _
    rw [← h, mul_assoc, concatUnit_mul_self]⟩

@[simp] lemma Corner.val_mk (r : KLRAlgebra P (ν + ν'))
    (h : r * concatUnit P ν ν' = concatUnit P ν ν' * r) :
    (Corner.mk r h).val = r * concatUnit P ν ν' := rfl

@[simp] lemma Corner.val_zero : (0 : Corner P ν ν').val = 0 := rfl

@[simp] lemma Corner.val_one : (1 : Corner P ν ν').val = concatUnit P ν ν' := rfl

@[simp] lemma Corner.val_add (a b : Corner P ν ν') : (a + b).val = a.val + b.val := rfl

@[simp] lemma Corner.val_sub (a b : Corner P ν ν') : (a - b).val = a.val - b.val := rfl

@[simp] lemma Corner.val_mul (a b : Corner P ν ν') : (a * b).val = a.val * b.val := rfl

@[simp] lemma Corner.val_sum {ι : Type*} (S : Finset ι) (f : ι → Corner P ν ν') :
    (∑ b ∈ S, f b).val = ∑ b ∈ S, (f b).val :=
  map_sum (AddMonoidHom.mk' Corner.val Corner.val_add) f S

lemma Corner.concatUnit_mul_val (a : Corner P ν ν') : concatUnit P ν ν' * a.val = a.val :=
  ((Subsemigroup.mem_corner_iff (concatUnit_mul_self P ν ν')).1 a.2).1

lemma Corner.val_mul_concatUnit (a : Corner P ν ν') : a.val * concatUnit P ν ν' = a.val :=
  ((Subsemigroup.mem_corner_iff (concatUnit_mul_self P ν ν')).1 a.2).2

instance : Module k (Corner P ν ν') :=
      { smul := fun c a => ⟨c • a.val, c • a.val, by
          show concatUnit P ν ν' * (c • a.val) * concatUnit P ν ν' = _
          rw [mul_smul_comm, Corner.concatUnit_mul_val, smul_mul_assoc,
            Corner.val_mul_concatUnit]⟩
        one_smul := fun a => Corner.val_injective (one_smul k a.val)
        mul_smul := fun c c' a => Corner.val_injective (mul_smul c c' a.val)
        smul_zero := fun c => Corner.val_injective (smul_zero (A := KLRAlgebra P (ν + ν')) c)
        smul_add := fun c a b => Corner.val_injective (smul_add c a.val b.val)
        add_smul := fun c c' a => Corner.val_injective (add_smul c c' a.val)
        zero_smul := fun a => Corner.val_injective (zero_smul k a.val) }

instance : Algebra k (Corner P ν ν') :=
  Algebra.ofModule'
    (fun c a => Corner.val_injective <|
      (smul_mul_assoc c (concatUnit P ν ν') a.val).trans
        (congrArg (c • ·) (Corner.concatUnit_mul_val a)))
    (fun c a => Corner.val_injective <|
      (mul_smul_comm c a.val (concatUnit P ν ν')).trans
        (congrArg (c • ·) (Corner.val_mul_concatUnit a)))

@[simp] lemma Corner.val_smul (c : k) (a : Corner P ν ν') : (c • a).val = c • a.val := rfl

lemma Corner.val_pow {A : Corner P ν ν'} {a : KLRAlgebra P (ν + ν')}
    (h : A.val = a * concatUnit P ν ν') (hc : a * concatUnit P ν ν' = concatUnit P ν ν' * a)
    (n : ℕ) : (A ^ n).val = a ^ n * concatUnit P ν ν' := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, Corner.val_mul, ih, h, mul_assoc, ← mul_assoc (concatUnit P ν ν'),
      ← hc, mul_assoc a, concatUnit_mul_self, mul_assoc]

lemma Corner.val_mul_of_eq {A B : Corner P ν ν'} {a b : KLRAlgebra P (ν + ν')}
    (hA : A.val = a * concatUnit P ν ν') (hB : B.val = b * concatUnit P ν ν') :
    (A * B).val = a * b * concatUnit P ν ν' := by
  rw [Corner.val_mul, hA, mul_assoc, hB, ← hB, Corner.concatUnit_mul_val, hB, mul_assoc]

lemma Corner.val_evalPair (p : MvPolynomial (Fin 2) k) {A B : Corner P ν ν'} {a b : ℕ}
    (hA : A.val = x P (ν + ν') a * concatUnit P ν ν')
    (hB : B.val = x P (ν + ν') b * concatUnit P ν ν') :
    (evalPair p A B).val =
      evalPair p (x P (ν + ν') a) (x P (ν + ν') b) * concatUnit P ν ν' := by
  simp only [evalPair, Corner.val_sum, Corner.val_smul, Finset.sum_mul, smul_mul_assoc,
    Corner.val_mul_of_eq (Corner.val_pow hA (x_mul_concatUnit P ν ν' a) _)
      (Corner.val_pow hB (x_mul_concatUnit P ν ν' b) _)]

lemma Corner.val_dividedDiff (p : MvPolynomial (Fin 2) k) {A B C : Corner P ν ν'} {a b c : ℕ}
    (hA : A.val = x P (ν + ν') a * concatUnit P ν ν')
    (hB : B.val = x P (ν + ν') b * concatUnit P ν ν')
    (hC : C.val = x P (ν + ν') c * concatUnit P ν ν') :
    (dividedDiff p A B C).val =
      dividedDiff p (x P (ν + ν') a) (x P (ν + ν') b) (x P (ν + ν') c) *
        concatUnit P ν ν' := by
  simp only [dividedDiff, Corner.val_sum, Corner.val_smul, Finset.sum_mul, smul_mul_assoc,
    Corner.val_mul_of_eq (Corner.val_mul_of_eq (Corner.val_pow hA (x_mul_concatUnit P ν ν' a) _)
      (Corner.val_pow hC (x_mul_concatUnit P ν ν' c) _))
      (Corner.val_pow hB (x_mul_concatUnit P ν ν' b) _)]

lemma sum_e_append_left_mul_concatUnit (s : Seq ν) :
    (∑ t : Seq ν', e P (s.append t)) * concatUnit P ν ν' = ∑ t : Seq ν', e P (s.append t) := by
  simp only [Finset.sum_mul, e_append_mul_concatUnit]

lemma concatUnit_mul_sum_e_append_left (s : Seq ν) :
    concatUnit P ν ν' * ∑ t : Seq ν', e P (s.append t) = ∑ t : Seq ν', e P (s.append t) := by
  simp only [Finset.mul_sum, concatUnit_mul_e_append]

variable (P ν ν')

/-- The values of `KLR.leftPlacement` on the generators. -/
def leftGen : Gen ν → Corner P ν ν'
  | .e s => Corner.mk (∑ t : Seq ν', e P (s.append t))
      ((sum_e_append_left_mul_concatUnit s).trans (concatUnit_mul_sum_e_append_left s).symm)
  | .x a => if a < size ν then Corner.mk (x P (ν + ν') a) (x_mul_concatUnit P ν ν' a) else 0
  | .tau a => if h : a + 1 < size ν then
      Corner.mk (tau P (ν + ν') a) (tau_mul_concatUnit P ν ν' h.ne) else 0

/-- The values of `KLR.rightPlacement` on the generators. -/
def rightGen : Gen ν' → Corner P ν ν'
  | .e t => Corner.mk (∑ s : Seq ν, e P (s.append t)) (by
      simp only [Finset.sum_mul, Finset.mul_sum, e_append_mul_concatUnit, concatUnit_mul_e_append])
  | .x a => Corner.mk (x P (ν + ν') (size ν + a)) (x_mul_concatUnit P ν ν' _)
  | .tau a => Corner.mk (tau P (ν + ν') (size ν + a)) (tau_mul_concatUnit P ν ν' (by omega))

variable {P ν ν'}

lemma val_leftGen_e (s : Seq ν) :
    (leftGen P ν ν' (.e s)).val = ∑ t : Seq ν', e P (s.append t) :=
  sum_e_append_left_mul_concatUnit s

lemma val_leftGen_x {a : ℕ} (h : a < size ν) :
    (leftGen P ν ν' (.x a)).val = x P (ν + ν') a * concatUnit P ν ν' := by
  simp [leftGen, h]

lemma val_leftGen_tau {a : ℕ} (h : a + 1 < size ν) :
    (leftGen P ν ν' (.tau a)).val = tau P (ν + ν') a * concatUnit P ν ν' := by
  simp [leftGen, h]

lemma val_rightGen_e (t : Seq ν') :
    (rightGen P ν ν' (.e t)).val = ∑ s : Seq ν, e P (s.append t) := by
  simp only [rightGen, Corner.val_mk, Finset.sum_mul, e_append_mul_concatUnit]

lemma val_rightGen_x (a : ℕ) :
    (rightGen P ν ν' (.x a)).val = x P (ν + ν') (size ν + a) * concatUnit P ν ν' := rfl

lemma val_rightGen_tau (a : ℕ) :
    (rightGen P ν ν' (.tau a)).val = tau P (ν + ν') (size ν + a) * concatUnit P ν ν' := rfl

lemma val_mul_leftGen_e {A : Corner P ν ν'} {a : KLRAlgebra P (ν + ν')}
    (hA : A.val = a * concatUnit P ν ν') (s : Seq ν) :
    (A * leftGen P ν ν' (.e s)).val = ∑ t : Seq ν', a * e P (s.append t) := by
  rw [Corner.val_mul, hA, val_leftGen_e, mul_assoc, concatUnit_mul_sum_e_append_left,
    Finset.mul_sum]

lemma val_mul_rightGen_e {A : Corner P ν ν'} {a : KLRAlgebra P (ν + ν')}
    (hA : A.val = a * concatUnit P ν ν') (t : Seq ν') :
    (A * rightGen P ν ν' (.e t)).val = ∑ s : Seq ν, a * e P (s.append t) := by
  simp only [Corner.val_mul, hA, val_rightGen_e, mul_assoc, Finset.mul_sum,
    concatUnit_mul_e_append]

lemma Corner.val_sub_of_eq {A B : Corner P ν ν'} {a b : KLRAlgebra P (ν + ν')}
    (hA : A.val = a * concatUnit P ν ν') (hB : B.val = b * concatUnit P ν ν') :
    (A - B).val = (a - b) * concatUnit P ν ν' := by
  rw [Corner.val_sub, hA, hB, sub_mul]

lemma Seq.lt_size {μ : I →₀ ℕ} {s : Seq μ} {l₁ l₂ : List I} {i : I}
    (hs : s.1 = l₁ ++ i :: l₂) : l₁.length + l₂.length < size μ := by
  have h := Seq.length_eq s
  rw [hs] at h
  simp at h
  omega

lemma leftGen_rel {p q : FreeAlgebra k (Gen ν)} (h : Rel P ν p q) :
    FreeAlgebra.lift k (leftGen P ν ν') p = FreeAlgebra.lift k (leftGen P ν ν') q := by
  refine Corner.val_injective ?_
  cases h with
  | e_mul_e s s' =>
    simp only [map_mul, apply_ite, map_zero, FreeAlgebra.lift_ι_apply, Corner.val_zero,
      Corner.val_mul, val_leftGen_e, Finset.sum_mul, Finset.mul_sum]
    split_ifs with hss
    · subst hss
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_eq_single t]
      · exact e_mul_self P _
      · exact fun t' _ h => e_mul_of_ne P fun he => h (Seq.append_injective he).2
      · simp
    · exact Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun t' _ =>
        e_mul_of_ne P fun he => hss (Seq.append_injective he).1
  | sum_e =>
    simp only [map_sum, map_one, FreeAlgebra.lift_ι_apply, Corner.val_sum, Corner.val_one,
      val_leftGen_e]
    rfl
  | x_out a h => simp [leftGen, h.not_gt]
  | tau_out a h => simp [leftGen, h.not_gt]
  | x_mul_e a s =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    rcases lt_or_ge a (size ν) with ha | ha
    · rw [val_mul_leftGen_e (val_leftGen_x ha), Corner.val_mul, val_leftGen_e, val_leftGen_x ha,
        x_mul_concatUnit, ← mul_assoc, sum_e_append_left_mul_concatUnit, Finset.sum_mul]
      simp only [x_mul_e]
    · simp [leftGen, ha.not_gt]
  | tau_mul_e a s =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    rcases lt_or_ge (a + 1) (size ν) with ha | ha
    · rw [val_mul_leftGen_e (val_leftGen_tau ha), Corner.val_mul, val_leftGen_e,
        val_leftGen_tau ha, tau_mul_concatUnit P ν ν' ha.ne, ← mul_assoc,
        sum_e_append_left_mul_concatUnit, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [tau_mul_e]
      congr 2
      exact Seq.ext (swapAt_append_left _ _ (by simpa using ha))
    · simp [leftGen, ha.not_gt]
  | x_mul_x a b =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    by_cases ha : a < size ν <;> by_cases hb : b < size ν
    all_goals first
      | rw [Corner.val_mul_of_eq (val_leftGen_x ha) (val_leftGen_x hb),
          Corner.val_mul_of_eq (val_leftGen_x hb) (val_leftGen_x ha), x_mul_x P a b]
      | simp [leftGen, *]
  | tau_mul_tau a b h =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    by_cases ha : a + 1 < size ν <;> by_cases hb : b + 1 < size ν
    all_goals first
      | rw [Corner.val_mul_of_eq (val_leftGen_tau ha) (val_leftGen_tau hb),
          Corner.val_mul_of_eq (val_leftGen_tau hb) (val_leftGen_tau ha), tau_mul_tau P h]
      | simp [leftGen, *]
  | tau_mul_x a b h h' =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    by_cases ha : a + 1 < size ν <;> by_cases hb : b < size ν
    all_goals first
      | rw [Corner.val_mul_of_eq (val_leftGen_tau ha) (val_leftGen_x hb),
          Corner.val_mul_of_eq (val_leftGen_x hb) (val_leftGen_tau ha), tau_mul_x P h h']
      | simp [leftGen, *]
  | tau_mul_x_left s l₁ l₂ i j hs =>
    have hl : l₁.length + 1 < size ν := by
      have := Seq.lt_size hs
      simp at this
      omega
    have hl' : l₁.length < size ν := by omega
    simp only [map_mul, map_sub, FreeAlgebra.lift_ι_apply, apply_ite, map_zero, Corner.val_zero]
    rw [val_mul_leftGen_e (Corner.val_sub_of_eq
        (Corner.val_mul_of_eq (val_leftGen_tau hl) (val_leftGen_x hl'))
        (Corner.val_mul_of_eq (val_leftGen_x hl) (val_leftGen_tau hl))), val_leftGen_e]
    rw [Finset.sum_congr rfl fun (t : Seq ν') _ => tau_mul_x_left P (s := s.append t)
      (l₁ := l₁) (l₂ := l₂ ++ t.1) (i := i) (j := j) (by simp [hs]) rfl]
    split_ifs <;> simp
  | x_mul_tau_left s l₁ l₂ i j hs =>
    have hl : l₁.length + 1 < size ν := by
      have := Seq.lt_size hs
      simp at this
      omega
    have hl' : l₁.length < size ν := by omega
    simp only [map_mul, map_sub, FreeAlgebra.lift_ι_apply, apply_ite, map_zero, Corner.val_zero]
    rw [val_mul_leftGen_e (Corner.val_sub_of_eq
        (Corner.val_mul_of_eq (val_leftGen_x hl') (val_leftGen_tau hl))
        (Corner.val_mul_of_eq (val_leftGen_tau hl) (val_leftGen_x hl))), val_leftGen_e]
    rw [Finset.sum_congr rfl fun (t : Seq ν') _ => x_mul_tau_left P (s := s.append t)
      (l₁ := l₁) (l₂ := l₂ ++ t.1) (i := i) (j := j) (by simp [hs]) rfl]
    split_ifs <;> simp
  | tau_sq s l₁ l₂ i j hs =>
    have hl : l₁.length + 1 < size ν := by
      have := Seq.lt_size hs
      simp at this
      omega
    have hl' : l₁.length < size ν := by omega
    simp only [map_mul, map_evalPair, FreeAlgebra.lift_ι_apply]
    rw [val_mul_leftGen_e (Corner.val_mul_of_eq (val_leftGen_tau hl) (val_leftGen_tau hl)),
      val_mul_leftGen_e (Corner.val_evalPair _ (val_leftGen_x hl') (val_leftGen_x hl))]
    exact Finset.sum_congr rfl fun t _ =>
      tau_sq P (s := s.append t) (l₂ := l₂ ++ t.1) (by simp [hs]) rfl
  | braid s l₁ l₂ i j l hs =>
    have hl : l₁.length + 1 + 1 < size ν := by
      have := Seq.lt_size hs
      simp at this
      omega
    have hl' : l₁.length + 1 < size ν := by omega
    have hl'' : l₁.length < size ν := by omega
    simp only [map_mul, map_sub, FreeAlgebra.lift_ι_apply, apply_ite, map_zero, Corner.val_zero,
      map_dividedDiff]
    rw [val_mul_leftGen_e (Corner.val_sub_of_eq
      (Corner.val_mul_of_eq (Corner.val_mul_of_eq (val_leftGen_tau hl') (val_leftGen_tau hl))
        (val_leftGen_tau hl'))
      (Corner.val_mul_of_eq (Corner.val_mul_of_eq (val_leftGen_tau hl) (val_leftGen_tau hl'))
        (val_leftGen_tau hl)))]
    rw [Finset.sum_congr rfl fun (t : Seq ν') _ => braid P (s := s.append t)
      (l₁ := l₁) (l₂ := l₂ ++ t.1) (i := i) (j := j) (l := l) (by simp [hs]) rfl]
    split_ifs
    · exact (val_mul_leftGen_e (Corner.val_dividedDiff _ (val_leftGen_x hl'')
        (val_leftGen_x hl') (val_leftGen_x hl)) s).symm
    · simp

lemma rightGen_rel {p q : FreeAlgebra k (Gen ν')} (h : Rel P ν' p q) :
    FreeAlgebra.lift k (rightGen P ν ν') p = FreeAlgebra.lift k (rightGen P ν ν') q := by
  refine Corner.val_injective ?_
  cases h with
  | e_mul_e t t' =>
    simp only [map_mul, apply_ite, map_zero, FreeAlgebra.lift_ι_apply, Corner.val_zero,
      Corner.val_mul, val_rightGen_e, Finset.sum_mul, Finset.mul_sum]
    split_ifs with htt
    · subst htt
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_eq_single s]
      · exact e_mul_self P _
      · exact fun s' _ h => e_mul_of_ne P fun he => h (Seq.append_injective he).1
      · simp
    · exact Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun s' _ =>
        e_mul_of_ne P fun he => htt (Seq.append_injective he).2
  | sum_e =>
    simp only [map_sum, map_one, FreeAlgebra.lift_ι_apply, Corner.val_sum, Corner.val_one,
      val_rightGen_e]
    exact Finset.sum_comm
  | x_out a h =>
    simp only [FreeAlgebra.lift_ι_apply, map_zero, Corner.val_zero, val_rightGen_x]
    rw [x_out P (by rw [size_add]; omega), zero_mul]
  | tau_out a h =>
    simp only [FreeAlgebra.lift_ι_apply, map_zero, Corner.val_zero, val_rightGen_tau]
    rw [tau_out P (by rw [size_add]; omega), zero_mul]
  | x_mul_e a t =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    rw [val_mul_rightGen_e (val_rightGen_x a), Corner.val_mul, val_rightGen_e, val_rightGen_x,
      x_mul_concatUnit, Finset.sum_mul]
    simp only [← mul_assoc, e_append_mul_concatUnit, x_mul_e]
  | tau_mul_e a t =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    rw [val_mul_rightGen_e (val_rightGen_tau a), Corner.val_mul, val_rightGen_e,
      val_rightGen_tau, tau_mul_concatUnit P ν ν' (by omega), Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← mul_assoc, e_append_mul_concatUnit, tau_mul_e]
    congr 2
    refine Seq.ext ?_
    show swapAt (s.1 ++ t.1) (size ν + a) = s.1 ++ swapAt t.1 a
    rw [← Seq.length_eq s, swapAt_append_right]
  | x_mul_x a b =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    rw [Corner.val_mul_of_eq (val_rightGen_x a) (val_rightGen_x b),
      Corner.val_mul_of_eq (val_rightGen_x b) (val_rightGen_x a), x_mul_x]
  | tau_mul_tau a b h =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    rw [Corner.val_mul_of_eq (val_rightGen_tau a) (val_rightGen_tau b),
      Corner.val_mul_of_eq (val_rightGen_tau b) (val_rightGen_tau a),
      tau_mul_tau P (show size ν + a + 1 < size ν + b by omega)]
  | tau_mul_x a b h h' =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    rw [Corner.val_mul_of_eq (val_rightGen_tau a) (val_rightGen_x b),
      Corner.val_mul_of_eq (val_rightGen_x b) (val_rightGen_tau a),
      tau_mul_x P (by omega) (by omega)]
  | tau_mul_x_left t l₁ l₂ i j hs =>
    simp only [map_mul, map_sub, FreeAlgebra.lift_ι_apply, apply_ite, map_zero, Corner.val_zero]
    rw [val_mul_rightGen_e (Corner.val_sub_of_eq
        (Corner.val_mul_of_eq (val_rightGen_tau _) (val_rightGen_x _))
        (Corner.val_mul_of_eq (val_rightGen_x _) (val_rightGen_tau _))), val_rightGen_e]
    simp only [← Nat.add_assoc]
    rw [Finset.sum_congr rfl fun (s : Seq ν) _ => tau_mul_x_left P (s := s.append t)
      (a := size ν + l₁.length) (l₁ := s.1 ++ l₁) (l₂ := l₂) (i := i) (j := j) (by simp [hs])
      (by simp)]
    split_ifs <;> simp
  | x_mul_tau_left t l₁ l₂ i j hs =>
    simp only [map_mul, map_sub, FreeAlgebra.lift_ι_apply, apply_ite, map_zero, Corner.val_zero]
    rw [val_mul_rightGen_e (Corner.val_sub_of_eq
        (Corner.val_mul_of_eq (val_rightGen_x _) (val_rightGen_tau _))
        (Corner.val_mul_of_eq (val_rightGen_tau _) (val_rightGen_x _))), val_rightGen_e]
    simp only [← Nat.add_assoc]
    rw [Finset.sum_congr rfl fun (s : Seq ν) _ => x_mul_tau_left P (s := s.append t)
      (a := size ν + l₁.length) (l₁ := s.1 ++ l₁) (l₂ := l₂) (i := i) (j := j) (by simp [hs])
      (by simp)]
    split_ifs <;> simp
  | tau_sq t l₁ l₂ i j hs =>
    simp only [map_mul, map_evalPair, FreeAlgebra.lift_ι_apply]
    rw [val_mul_rightGen_e (Corner.val_mul_of_eq (val_rightGen_tau _) (val_rightGen_tau _)),
      val_mul_rightGen_e (Corner.val_evalPair _ (val_rightGen_x _) (val_rightGen_x _))]
    simp only [← Nat.add_assoc]
    exact Finset.sum_congr rfl fun s _ =>
      tau_sq P (s := s.append t) (l₁ := s.1 ++ l₁) (l₂ := l₂) (by simp [hs]) (by simp)
  | braid t l₁ l₂ i j l hs =>
    simp only [map_mul, map_sub, FreeAlgebra.lift_ι_apply, apply_ite, map_zero, Corner.val_zero,
      map_dividedDiff]
    rw [val_mul_rightGen_e (Corner.val_sub_of_eq
      (Corner.val_mul_of_eq (Corner.val_mul_of_eq (val_rightGen_tau _) (val_rightGen_tau _))
        (val_rightGen_tau _))
      (Corner.val_mul_of_eq (Corner.val_mul_of_eq (val_rightGen_tau _) (val_rightGen_tau _))
        (val_rightGen_tau _)))]
    simp only [← Nat.add_assoc]
    rw [Finset.sum_congr rfl fun (s : Seq ν) _ => braid P (s := s.append t)
      (a := size ν + l₁.length) (l₁ := s.1 ++ l₁) (l₂ := l₂) (i := i) (j := j) (l := l)
      (by simp [hs]) (by simp)]
    split_ifs
    · have hd := val_mul_rightGen_e (Corner.val_dividedDiff (P.Q i j)
        (val_rightGen_x (P := P) (ν := ν) (ν' := ν') l₁.length)
        (val_rightGen_x (l₁.length + 1)) (val_rightGen_x (l₁.length + 2))) t
      simp only [← Nat.add_assoc] at hd
      exact hd.symm
    · simp

variable (P ν ν')

/-- Placing a diagram of weight `ν` to the left of vertical strands of weight `ν'`. -/
def leftPlacement : KLRAlgebra P ν →ₐ[k] Corner P ν ν' :=
  lift (leftGen P ν ν') fun _ _ => leftGen_rel

/-- Placing a diagram of weight `ν'` to the right of vertical strands of weight `ν`. -/
def rightPlacement : KLRAlgebra P ν' →ₐ[k] Corner P ν ν' :=
  lift (rightGen P ν ν') fun _ _ => rightGen_rel

lemma commute_leftGen_rightGen (g : Gen ν) (g' : Gen ν') :
    Commute (leftGen P ν ν' g) (rightGen P ν ν' g') := by
  refine Corner.val_injective ?_
  match g with
  | .e s =>
    have hE : (leftGen P ν ν' (.e s)).val =
        (∑ t : Seq ν', e P (s.append t)) * concatUnit P ν ν' := by
      rw [val_leftGen_e, sum_e_append_left_mul_concatUnit]
    match g' with
    | .e t =>
      rw [val_mul_rightGen_e hE, val_mul_leftGen_e (a := ∑ s' : Seq ν, e P (s'.append t))
        (by rw [val_rightGen_e]; simp only [Finset.sum_mul, e_append_mul_concatUnit]) s]
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t' _ => Finset.sum_congr rfl fun s' _ => ?_
      rcases eq_or_ne (s.append t') (s'.append t) with h | h
      · obtain ⟨rfl, rfl⟩ := Seq.append_injective h
        rfl
      · rw [e_mul_of_ne P h, e_mul_of_ne P h.symm]
    | .x b =>
      rw [Corner.val_mul_of_eq hE (val_rightGen_x b),
        Corner.val_mul_of_eq (val_rightGen_x b) hE]
      simp only [Finset.sum_mul, Finset.mul_sum, x_mul_e]
    | .tau b =>
      rw [Corner.val_mul_of_eq hE (val_rightGen_tau b),
        Corner.val_mul_of_eq (val_rightGen_tau b) hE]
      simp only [Finset.sum_mul, Finset.mul_sum, tau_mul_e]
      refine (Fintype.sum_bijective (fun t : Seq ν' => t.swap b)
        (Function.Involutive.bijective fun t : Seq ν' => Seq.swap_swap t _) _ _ fun t => ?_).symm
      congr 3
      refine Seq.ext ?_
      show swapAt (s.1 ++ t.1) (size ν + b) = s.1 ++ swapAt t.1 b
      rw [← Seq.length_eq s, swapAt_append_right]
  | .x a =>
    rcases lt_or_ge a (size ν) with ha | ha
    swap
    · simp [leftGen, ha.not_gt]
    match g' with
    | .e t =>
      rw [val_mul_rightGen_e (val_leftGen_x ha), Corner.val_mul, val_rightGen_e, val_leftGen_x ha,
        x_mul_concatUnit, Finset.sum_mul]
      simp only [← mul_assoc, e_append_mul_concatUnit, x_mul_e]
    | .x b =>
      rw [Corner.val_mul_of_eq (val_leftGen_x ha) (val_rightGen_x b),
        Corner.val_mul_of_eq (val_rightGen_x b) (val_leftGen_x ha), x_mul_x]
    | .tau b =>
      rw [Corner.val_mul_of_eq (val_leftGen_x ha) (val_rightGen_tau b),
        Corner.val_mul_of_eq (val_rightGen_tau b) (val_leftGen_x ha),
        tau_mul_x P (by omega) (by omega)]
  | .tau a =>
    rcases lt_or_ge (a + 1) (size ν) with ha | ha
    swap
    · simp [leftGen, ha.not_gt]
    match g' with
    | .e t =>
      rw [val_mul_rightGen_e (val_leftGen_tau ha), Corner.val_mul, val_rightGen_e,
        val_leftGen_tau ha, tau_mul_concatUnit P ν ν' ha.ne, Finset.sum_mul]
      simp only [← mul_assoc, e_append_mul_concatUnit]
      refine Fintype.sum_bijective (fun s : Seq ν => s.swap a)
        (Function.Involutive.bijective fun s : Seq ν => Seq.swap_swap s a) _ _ fun s => ?_
      rw [tau_mul_e]
      congr 2
      exact Seq.ext (swapAt_append_left _ _ (by simpa using ha))
    | .x b =>
      rw [Corner.val_mul_of_eq (val_leftGen_tau ha) (val_rightGen_x b),
        Corner.val_mul_of_eq (val_rightGen_x b) (val_leftGen_tau ha),
        tau_mul_x P (by omega) (by omega)]
    | .tau b =>
      rw [Corner.val_mul_of_eq (val_leftGen_tau ha) (val_rightGen_tau b),
        Corner.val_mul_of_eq (val_rightGen_tau b) (val_leftGen_tau ha),
        tau_mul_tau P (show a + 1 < size ν + b by omega)]

lemma commute_leftPlacement_rightPlacement (a : KLRAlgebra P ν) (b : KLRAlgebra P ν') :
    Commute (leftPlacement P ν ν' a) (rightPlacement P ν ν' b) := by
  induction a using KLR.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commutes r _
  | add a a' ha ha' => rw [map_add]; exact ha.add_left ha'
  | mul a a' ha ha' => rw [map_mul]; exact ha.mul_left ha'
  | _ =>
    induction b using KLR.induction with
    | algebraMap r => rw [AlgHom.commutes]; exact (Algebra.commutes r _).symm
    | add b b' hb hb' => rw [map_add]; exact hb.add_right hb'
    | mul b b' hb hb' => rw [map_mul]; exact hb.mul_right hb'
    | _ =>
      simp only [leftPlacement, rightPlacement, e, x, tau, lift_mk]
      exact commute_leftGen_rightGen P ν ν' _ _

/-- Juxtaposition of diagrams, `R(ν) ⊗ R(ν') → R(ν + ν')`: the multiplicative linear map that
puts the first diagram to the left of the second. It sends `e s ⊗ e t` to `e (s ++ t)` and the
unit to the idempotent `concatUnit P ν ν'`.

-/
def juxtapose : KLRAlgebra P ν ⊗[k] KLRAlgebra P ν' →ₙₐ[k] KLRAlgebra P (ν + ν') :=
  ({ toFun := Corner.val
     map_smul' := fun c a => Corner.val_smul c a
     map_zero' := rfl
     map_add' := Corner.val_add
     map_mul' := Corner.val_mul } : Corner P ν ν' →ₙₐ[k] KLRAlgebra P (ν + ν')).comp
    (Algebra.TensorProduct.lift (leftPlacement P ν ν') (rightPlacement P ν ν')
      (commute_leftPlacement_rightPlacement P ν ν')).toNonUnitalAlgHom

lemma juxtapose_tmul (a : KLRAlgebra P ν) (b : KLRAlgebra P ν') :
    juxtapose P ν ν' (a ⊗ₜ b) =
      (leftPlacement P ν ν' a).val * (rightPlacement P ν ν' b).val :=
  congrArg Corner.val (Algebra.TensorProduct.lift_tmul _ _
    (commute_leftPlacement_rightPlacement P ν ν') a b)

@[simp] lemma juxtapose_one :
    juxtapose P ν ν' (1 ⊗ₜ 1) = concatUnit P ν ν' := by
  simp [juxtapose_tmul, concatUnit_mul_self]

@[simp] lemma juxtapose_e (s : Seq ν) (t : Seq ν') :
    juxtapose P ν ν' (e P s ⊗ₜ e P t) = e P (s.append t) := by
  rw [juxtapose_tmul]
  simp only [leftPlacement, rightPlacement, e, lift_mk]
  rw [← Corner.val_mul, val_mul_rightGen_e (a := ∑ t' : Seq ν', e P (s.append t'))
    (by rw [val_leftGen_e, sum_e_append_left_mul_concatUnit]) t]
  simp only [Finset.sum_mul]
  rw [Finset.sum_eq_single s, Finset.sum_eq_single t]
  · exact e_mul_self P _
  · exact fun t' _ h => e_mul_of_ne P fun he => h (Seq.append_injective he).2
  · simp
  · exact fun s' _ h => Finset.sum_eq_zero fun t' _ =>
      e_mul_of_ne P fun he => h (Seq.append_injective he).1.symm
  · simp

end Canon.KLR
