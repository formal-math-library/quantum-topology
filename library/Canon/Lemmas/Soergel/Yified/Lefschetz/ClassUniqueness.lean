import Canon.Lemmas.Soergel.Yified.Lefschetz.Defs

/-!
# Class data: existence and uniqueness up to homotopy

For a permutation with a labelling of its cycles there is a class datum with linear form twice
the variable of a chosen base point of every cycle, and the operators of two class data differ by
a graded commutator with the differential: the antisymmetrised difference of the matrices has
entries `h (lab b) a - h (lab a) b`, and `∑ c, ∂/∂y c (∑ a, h c a ξ a)` is a homotopy.

## Main results

* `Soergel.exists_classOperator_homotopy`: uniqueness up to homotopy.
* `Soergel.exists_isClassDatum`: existence.
* `Soergel.TwistedAction.yifiedClass_eq_classOperator`: the operator of one cycle.
-/

open TensorProduct

noncomputable section

namespace Soergel

attribute [local instance] polyTensorAddCommGroup

variable {k : Type} [Field k] [CharZero k] {κ ι : Type} [Fintype κ] [DecidableEq κ]
  {σ : Equiv.Perm κ} {lab : κ → ι}

section Form

omit [CharZero k]

/-- A coordinate of a combination of the forms `x a - x (σ a)`. -/
theorem sum_smul_stepForm_apply (w : κ → k) (q : κ) :
    (∑ a, w a • (stepForm σ a : κ → k)) (σ q) = w (σ q) - w q := by
  simp only [Finset.sum_apply, Pi.smul_apply, stepForm, Pi.sub_apply, Pi.single_apply, smul_eq_mul,
    mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, σ.injective.eq_iff]
  simp

/-- The forms `x a - x (σ a)` of the strands of one label add up to zero. -/
theorem sum_mul_stepForm_eq_zero (hlab : ∀ i, lab (σ i) = lab i) (g : ι → k) :
    ∑ a, g (lab a) • (stepForm σ a : κ → k) = 0 := by
  refine funext fun q => ?_
  obtain ⟨q, rfl⟩ := σ.surjective q
  rw [sum_smul_stepForm_apply, hlab, sub_self, Pi.zero_apply]

/-- A combination of the forms `x a - x (σ a)` vanishes only for coefficients constant on the
cycles. -/
theorem eq_of_sum_smul_stepForm_eq_zero {w : κ → k}
    (hw : ∑ a, w a • (stepForm σ a : κ → k) = 0)
    {a b : κ} (h : σ.SameCycle a b) : w a = w b := by
  have h1 : ∀ q, w (σ q) = w q := fun q => by
    rw [← sub_eq_zero, ← sum_smul_stepForm_apply w q, hw, Pi.zero_apply]
  obtain ⟨m, rfl⟩ := h.exists_nat_pow_eq
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [ih (σ.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl σ a)), pow_succ',
      Equiv.Perm.mul_apply, h1]

end Form

variable [Fintype ι] {V : Type} [AddCommGroup V] [Module k V] {x ξ : κ → Module.End k V}
  {d : Module.End k V}

omit [DecidableEq κ] [Fintype ι] in
/-- A quadratic form in anticommuting elements whose antisymmetrised matrix has entries
`h (lab b) a - h (lab a) b`. -/
theorem quadraticPart_eq_of_sub (hξξ : ∀ i j, ξ i * ξ j = -(ξ j * ξ i)) {A : κ → κ → k}
    {h : ι → κ → k} (hA : ∀ a b, A a b - A b a = h (lab b) a - h (lab a) b) :
    quadraticPart ξ A = ∑ b, (∑ a, h (lab b) a • ξ a) * ξ b := by
  have hflip : ∀ f : κ → κ → k,
      ∑ a, ∑ b, f b a • (ξ a * ξ b) = -∑ a, ∑ b, f a b • (ξ a * ξ b) := fun f => by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b _ => by rw [hξξ b a, smul_neg]
  have hrhs : ∑ b, (∑ a, h (lab b) a • ξ a) * ξ b =
      ∑ a, ∑ b, h (lab b) a • (ξ a * ξ b) := by
    simp only [Finset.sum_mul, smul_mul_assoc]
    exact Finset.sum_comm
  have h2 : (2 : k) • quadraticPart ξ A =
      (2 : k) • ∑ b, (∑ a, h (lab b) a • ξ a) * ξ b := by
    have e : ∑ a, ∑ b, (A a b - A b a) • (ξ a * ξ b) =
        ∑ a, ∑ b, (h (lab b) a - h (lab a) b) • (ξ a * ξ b) :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hA]
    simp only [sub_smul, Finset.sum_sub_distrib, hflip A, hflip fun a b => h (lab b) a,
      sub_neg_eq_add] at e
    rw [hrhs, two_smul, two_smul, quadraticPart, e]
  exact smul_right_injective _ (two_ne_zero (α := k)) h2

omit [DecidableEq κ] [Fintype ι] [CharZero k] in
/-- A quadratic form is additive in the matrix. -/
theorem quadraticPart_sub (A A' : κ → κ → k) :
    quadraticPart ξ (A' - A) = quadraticPart ξ A' - quadraticPart ξ A := by
  simp only [quadraticPart, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

/-- **Uniqueness.** The operators of two class data differ by a graded commutator with the
differential. -/
theorem exists_classOperator_homotopy (hsur : Function.Surjective lab)
    (hlab : ∀ i j, lab i = lab j ↔ σ.SameCycle i j)
    (hξξ : ∀ i j, ξ i * ξ j = -(ξ j * ξ i))
    (hdξ : ∀ i, d * ξ i + ξ i * d = x i - x (σ i)) (u : Module.End k V)
    {G G' : ι → κ → k} {A A' : κ → κ → k} (h : IsClassDatum σ lab G A)
    (h' : IsClassDatum σ lab G' A') :
    ∃ H : Module.End k (MvPolynomial ι k ⊗[k] V),
      classOperator x ξ u G' A' - classOperator x ξ u G A =
        extensionDifferential lab d ξ * H + H * extensionDifferential lab d ξ := by
  classical
  have hlabσ : ∀ i, lab (σ i) = lab i := fun i =>
    (hlab _ _).2 (σ.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl σ i))
  obtain ⟨r, hr⟩ := hsur.hasRightInverse
  set D := A' - A with hD
  set B : κ → κ → k := fun a b => D a b - D b a with hB
  have hΓ : ∀ j, G' (lab j) - G (lab j) = ∑ a, B a j • stepForm σ a := fun j => by
    rw [← h' j, ← h j, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← sub_smul]
    exact congrArg (· • stepForm σ a) (by simp only [hB, hD, Pi.sub_apply]; ring)
  -- the part of a column which is constant on the cycles
  have hcol : ∀ a b j, lab a = lab b →
      B a j - B a (r (lab j)) = B b j - B b (r (lab j)) := fun a b j hab => by
    refine eq_of_sum_smul_stepForm_eq_zero (σ := σ)
      (w := fun a => B a j - B a (r (lab j))) ?_ ((hlab a b).1 hab)
    simp only [sub_smul, Finset.sum_sub_distrib, ← hΓ, hr (lab j), sub_self]
  set h₁ : ι → κ → k := fun c a => B a (r c) - 2⁻¹ * B (r (lab a)) (r c) with hh₁
  have hBh : ∀ a b, D a b - D b a = h₁ (lab b) a - h₁ (lab a) b := fun a b => by
    have hs : ∀ p q, B p q = -B q p := fun p q => (neg_sub _ _).symm
    have e := hcol a (r (lab a)) b (hr (lab a)).symm
    simp only [hh₁]
    rw [show D a b - D b a = B a b from rfl, hs b (r (lab a)), hs (r (lab b)) (r (lab a))]
    linear_combination e
  obtain ⟨η, hη⟩ : ∃ η : ι → Module.End k V, η = fun c => ∑ a, h₁ c a • ξ a := ⟨_, rfl⟩
  have hq : quadraticPart ξ A' - quadraticPart ξ A = ∑ b, η (lab b) * ξ b := by
    rw [← quadraticPart_sub, hη]
    exact quadraticPart_eq_of_sub hξξ hBh
  -- the difference of the forms
  have hG : ∀ c, Fintype.linearCombination k x (G' c) - Fintype.linearCombination k x (G c) =
      d * η c + η c * d := fun c => by
    have e : G' c - G c = ∑ a, h₁ c a • stepForm σ a := by
      obtain ⟨j, rfl⟩ := hsur c
      have e1 : ∀ a, B a j = h₁ (lab j) a - h₁ (lab a) j := fun a => hBh a j
      rw [hΓ, ← sub_eq_zero, ← Finset.sum_sub_distrib]
      simp only [← sub_smul, e1, sub_sub_cancel_left, neg_smul, Finset.sum_neg_distrib]
      rw [sum_mul_stepForm_eq_zero hlabσ (fun c => h₁ c j), neg_zero]
    rw [← map_sub, e, map_sum]
    simp only [hη, map_smul, linearCombination_stepForm, Finset.mul_sum, Finset.sum_mul,
      mul_smul_comm, smul_mul_assoc, ← Finset.sum_add_distrib, ← smul_add, hdξ]
  have hηξ : ∀ c i, ξ i * η c + η c * ξ i = 0 := fun c i => by
    simp only [hη, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
      ← Finset.sum_add_distrib, ← smul_add]
    exact Finset.sum_eq_zero fun a _ => by rw [hξξ i a, neg_add_cancel, smul_zero]
  set Dy := extensionDifferential lab d ξ with hDy
  have hη' : ∀ c, Dy * scalarEnd ι (η c) + scalarEnd ι (η c) * Dy =
      scalarEnd ι (d * η c + η c * d) := fun c => by
    have hs : ∀ i, coeffMulX V (lab i) * scalarEnd ι (ξ i) * scalarEnd ι (η c) +
        scalarEnd ι (η c) * (coeffMulX V (lab i) * scalarEnd ι (ξ i)) = 0 := fun i => by
      rw [← mul_assoc (scalarEnd ι (η c)), (show Commute (scalarEnd ι (η c)) (coeffMulX V (lab i))
          from (commute_coeffEnd_scalarEnd _ _).symm).eq, mul_assoc, mul_assoc, ← mul_add,
        ← map_mul, ← map_mul, ← map_add, hηξ, map_zero, mul_zero]
    rw [hDy, extensionDifferential, add_mul, mul_add, add_add_add_comm, ← map_mul, ← map_mul,
      ← map_add, Finset.sum_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_eq_zero fun i _ => hs i, add_zero]
  refine ⟨∑ c, coeffDeriv V c * scalarEnd ι (η c), ?_⟩
  have hterm : ∀ c, Dy * (coeffDeriv V c * scalarEnd ι (η c)) +
      coeffDeriv V c * scalarEnd ι (η c) * Dy =
      coeffDeriv V c * scalarEnd ι (d * η c + η c * d) +
        scalarEnd ι (∑ i, if lab i = c then η c * ξ i else 0) := fun c => by
    have e1 := coeffDeriv_mul_extensionDifferential lab d ξ c
    rw [← hη' c, mul_add, ← mul_assoc (coeffDeriv V c) Dy, e1, add_mul,
      ← mul_assoc (coeffDeriv V c) (scalarEnd ι (η c)), ← mul_assoc Dy,
      show scalarEnd ι (∑ i, if lab i = c then η c * ξ i else 0) =
        -(scalarEnd ι (∑ i, if lab i = c then ξ i else 0) * scalarEnd ι (η c)) by
      rw [← map_mul, ← map_neg, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      split_ifs
      · exact eq_neg_of_add_eq_zero_right (hηξ c i)
      · simp]
    abel
  have hsum : ∑ b, η (lab b) * ξ b = ∑ c, ∑ i, if lab i = c then η c * ξ i else 0 := by
    rw [Finset.sum_comm]
    simp
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl fun c _ => hterm c, Finset.sum_add_distrib, ← map_sum, ← hsum, ← hq]
  simp only [classOperator, extensionClass, id, ← hG, map_sub, map_add, mul_sub,
    Finset.sum_sub_distrib]
  abel

omit [CharZero k] [Fintype ι] [DecidableEq κ] in
/-- The least number of steps from the chosen point of the cycle. -/
theorem exists_cyclePosition (hlab : ∀ i j, lab i = lab j ↔ σ.SameCycle i j) (r : ι → κ)
    (hr : ∀ i, lab (r (lab i)) = lab i) :
    ∃ p : κ → ℕ, ∀ a, (σ ^ p a) (r (lab a)) = a ∧ ∀ m, (σ ^ m) (r (lab a)) = a → p a ≤ m := by
  classical
  have h : ∀ a, ∃ m, (σ ^ m) (r (lab a)) = a := fun a => ((hlab _ _).1 (hr a)).exists_nat_pow_eq
  exact ⟨fun a => Nat.find (h a), fun a =>
    ⟨Nat.find_spec (h a), fun _ hm => Nat.find_min' _ hm⟩⟩

omit [CharZero k] [Fintype ι] in
/-- The order along the cycles from the chosen points gives a class datum. -/
theorem isClassDatum_cycleOrder [DecidableEq ι] (hlab : ∀ i, lab (σ i) = lab i) (r : ι → κ)
    (hr : ∀ i, lab (r (lab i)) = lab i) {p : κ → ℕ}
    (hp : ∀ a, (σ ^ p a) (r (lab a)) = a ∧ ∀ m, (σ ^ m) (r (lab a)) = a → p a ≤ m) :
    IsClassDatum σ lab (fun c => (2 : k) • Pi.single (r c) 1)
      fun a b => if lab a = lab b ∧ p a < p b then (1 : k) else 0 := by
  intro j
  refine funext fun q => ?_
  obtain ⟨a, rfl⟩ := σ.surjective q
  rw [Pi.add_apply, Pi.add_apply, sum_smul_stepForm_apply]
  simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, hlab, σ.injective.eq_iff]
  by_cases hl : lab a = lab j
  · simp only [← hl, true_and]
    have hpj : ∀ b, lab b = lab a → p b = p j → b = j := fun b hb e => by
      rw [← (hp b).1, ← (hp j).1, e, hb, hl]
    have hr0 : p (r (lab a)) = 0 :=
      Nat.le_zero.1 ((hp _).2 0 (by rw [hr, pow_zero, Equiv.Perm.one_apply]))
    by_cases hσa : σ a = r (lab a)
    · have hz : (σ ^ (p a + 1)) (r (lab a)) = r (lab a) := by
        rw [pow_succ', Equiv.Perm.mul_apply, (hp a).1, hσa]
      have hmax : p j ≤ p a := by
        by_contra hlt
        have e := (hp j).2 (p j - (p a + 1)) (by
          conv_rhs => rw [← (hp j).1, show p j = p j - (p a + 1) + (p a + 1) by omega,
            pow_add, Equiv.Perm.mul_apply, ← hl, hz]
          rw [hl])
        omega
      have hs : p (σ a) = 0 := by rw [hσa, hr0]
      have h1 : σ a = j ↔ p j = 0 := ⟨fun e => by rw [← e, hs],
        fun e => hpj _ (hlab a) (by rw [hs, e])⟩
      have h2 : a = j ↔ p j = p a := ⟨fun e => by rw [e], fun e => hpj a rfl e.symm⟩
      rw [hσa] at h1 hs
      simp only [h1, h2, hs, hσa, if_true]
      split_ifs <;> first | (exfalso; omega) | ring
    · have hs : p (σ a) = p a + 1 := by
        refine le_antisymm ((hp _).2 _ (by rw [hlab, pow_succ', Equiv.Perm.mul_apply, (hp a).1])) ?_
        obtain ⟨h1, -⟩ := hp (σ a)
        rw [hlab] at h1
        obtain e | ⟨m, e⟩ : p (σ a) = 0 ∨ ∃ m, p (σ a) = m + 1 := by
          cases p (σ a) <;> simp
        · rw [e, pow_zero, Equiv.Perm.one_apply] at h1
          exact absurd h1.symm hσa
        · rw [e, pow_succ', Equiv.Perm.mul_apply, σ.injective.eq_iff] at h1
          rw [e]
          exact Nat.succ_le_succ ((hp a).2 m h1)
      have h1 : σ a = j ↔ p j = p a + 1 := ⟨fun e => by rw [← e, hs],
        fun e => hpj _ (hlab a) (by rw [hs, e])⟩
      have h2 : a = j ↔ p j = p a := ⟨fun e => by rw [e], fun e => hpj a rfl e.symm⟩
      simp only [h1, h2, hs, hσa, if_false]
      split_ifs <;> first | (exfalso; omega) | ring
  · have h1 : σ a ≠ j := fun e => hl (by rw [← e, hlab])
    have h2 : a ≠ j := fun e => hl (by rw [e])
    have h3 : σ a ≠ r (lab j) := fun e => hl (by rw [← hlab a, e, hr])
    simp [hl, h1, h2, h3, Ne.symm hl]

omit [CharZero k] [Fintype ι] in
/-- **Existence**, with chosen base points. -/
theorem exists_isClassDatum (hlab : ∀ i j, lab i = lab j ↔ σ.SameCycle i j) (r : ι → κ)
    (hr : ∀ c, lab (r c) = c) :
    ∃ A : κ → κ → k, IsClassDatum σ lab (fun c => (2 : k) • Pi.single (r c) 1) A ∧
      (∀ a b, lab a ≠ lab b → A a b = 0) ∧
      (∀ c b, lab b = c → b ≠ r c → A (r c) b = 1 ∧ A b (r c) = 0) ∧
      ∀ a b, lab a = lab b → a ≠ b → A a b + A b a = 1 := by
  classical
  obtain ⟨p, hp⟩ := exists_cyclePosition hlab r (fun i => hr _)
  refine ⟨_, isClassDatum_cycleOrder (fun i => (hlab _ _).2
    (σ.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl σ i))) r (fun i => hr _) hp,
    fun a b h => if_neg fun e => h e.1, ?_, fun a b hab hne => ?_⟩
  · rintro c b rfl hb
    have h0 : p (r (lab b)) = 0 :=
      Nat.le_zero.1 ((hp _).2 0 (by rw [hr, pow_zero, Equiv.Perm.one_apply]))
    have hpb : p b ≠ 0 := fun e => hb (by simpa [e] using (hp b).1.symm)
    simp [hr, h0, Nat.pos_of_ne_zero hpb]
  · have hpne : p a ≠ p b := fun e => hne (by rw [← (hp a).1, ← (hp b).1, e, hab])
    rcases lt_or_gt_of_ne hpne with h | h <;> simp [hab, h, h.not_gt]

omit [CharZero k] in
/-- For one cycle the operator of `Soergel.TwistedAction.yifiedClass` is that of a class
datum. -/
theorem TwistedAction.yifiedClass_eq_classOperator {n : ℕ} {M : BimoduleComplex k n}
    {σ : Equiv.Perm (Fin n)} (T : TwistedAction M σ) {r : Fin n} (hσ : ∀ i, σ.SameCycle r i)
    [Fintype (Quotient (Equiv.Perm.SameCycle.setoid σ))] :
    ∃ A, IsClassDatum σ (Quotient.mk (Equiv.Perm.SameCycle.setoid σ))
        (fun _ => (2 : k) • Pi.single r 1) A ∧
      T.yifiedClass r 2 = T.labelledClass (fun _ => (2 : k) • Pi.single r 1) A := by
  classical
  set lab := Quotient.mk (Equiv.Perm.SameCycle.setoid σ) with hlabdef
  have hall : ∀ c, c = lab r := fun c =>
    Quotient.inductionOn c fun i => Quotient.sound (hσ i).symm
  obtain ⟨p, hp⟩ := exists_cyclePosition (σ := σ) (lab := lab)
    (fun i j => ⟨Quotient.exact, fun h => Quotient.sound h⟩) (fun _ => r)
    (fun i => (hall _).symm)
  have hA := isClassDatum_cycleOrder (k := k) (fun i => (hall _).trans (hall _).symm) (fun _ => r)
    (fun i => (hall _).symm) hp
  rw [show (fun a b => if lab a = lab b ∧ p a < p b then (1 : k) else 0) =
      fun a b => if p a < p b then 1 else 0 from funext fun a => funext fun b => if_congr
        (and_iff_right ((hall _).trans (hall _).symm)) rfl rfl] at hA
  refine ⟨_, hA, ?_⟩
  have hc : σ.IsCycleOn ((Finset.univ : Finset (Fin n)) : Set (Fin n)) :=
    ⟨by simp, fun a _ b _ => (hσ a).symm.trans (hσ b)⟩
  have hpq : ∀ m, m < n → p ((σ ^ m) r) = m := fun m hm => by
    obtain ⟨h1, h2⟩ := hp ((σ ^ m) r)
    have hle := h2 m rfl
    have e := (hc.pow_apply_eq_pow_apply (Finset.mem_univ r)).mp h1
    rw [Finset.card_univ, Fintype.card_fin] at e
    exact e.eq_of_lt_of_lt (hle.trans_lt hm) hm
  have hbij : ∀ g : Fin n → Module.End k (M.HochschildTotal Finset.univ),
      ∑ i, g i = ∑ m ∈ Finset.range n, g ((σ ^ m) r) := fun g => by
    refine (Finset.sum_bij (fun m _ => (σ ^ m) r) (fun _ _ => Finset.mem_univ _) ?_ ?_
      (fun _ _ => rfl)).symm
    · intro a ha b hb hab
      rw [Finset.mem_range] at ha hb
      rw [← hpq a ha, ← hpq b hb, hab]
    · intro b _
      obtain ⟨m, hm, hmb⟩ := hc.exists_pow_eq (Finset.mem_univ r) (Finset.mem_univ b)
      exact ⟨m, Finset.mem_range.mpr (by simpa using hm), hmb⟩
  rw [TwistedAction.yifiedClass, TwistedAction.labelledClass, classOperator, extensionClass,
    TwistedAction.hochschildClass]
  refine congrArg₂ (· + ·) ?_ (congrArg _ (congrArg _ ?_))
  · rw [Finset.sum_eq_single (lab r) (fun c _ hne => absurd (hall c) hne)
      (fun h => absurd (Finset.mem_univ _) h)]
    simp [Fintype.linearCombination_apply, Pi.single_apply, hlabdef, two_mul, two_smul, mul_add,
      add_smul, ite_smul, Finset.sum_add_distrib]
  · obtain _ | m := n
    · exact r.elim0
    simp only [cycleCorrection, hThree_two, one_mul, Fintype.card_fin, Nat.add_sub_cancel,
      quadraticPart, ite_smul, one_smul, zero_smul]
    rw [hbij]
    simp only [fun a : Fin (m + 1) => hbij fun b => if p a < p b then
      T.hochschildXi Finset.univ a * T.hochschildXi Finset.univ b else 0]
    rw [Finset.sum_range_succ, Finset.sum_eq_zero (f := fun l => if p ((σ ^ m) r) < p ((σ ^ l) r)
      then _ else _) fun l hl => ?_, add_zero]
    · refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mem_range] at ha
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr (Finset.ext fun l => ?_) fun _ _ => rfl
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · intro h
        rw [hpq a (by omega), hpq l h.2]
        exact ⟨h.2, by omega⟩
      · intro h
        rw [hpq a (by omega), hpq l h.1] at h
        exact ⟨by omega, h.1⟩
    · rw [Finset.mem_range] at hl
      rw [if_neg (by rw [hpq m (by omega), hpq l hl]; omega)]

end Soergel
