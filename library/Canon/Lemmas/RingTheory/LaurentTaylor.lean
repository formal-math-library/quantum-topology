/-
Vanishing of functions whose derivatives vanish at the identity.
-/
import Canon.Lemmas.RingTheory.LaurentCotangent
import Mathlib.RingTheory.Derivation.Basic

/-!
# Taylor expansion on `K[y][c, c⁻¹][x]` at the identity

Over a field of characteristic zero a set of functions vanishing at the identity point, stable
under derivations whose values at the point span the tangent space, is zero.

## Main definitions

* `LaurentCotangent.partialDeriv`: the derivations `∂/∂y_a`, `c_i ∂/∂c_i`, `∂/∂x_b`.

## Main results

* `LaurentCotangent.eq_zero_of_stable`: the vanishing criterion.
-/

noncomputable section

open AddMonoidAlgebra

namespace LaurentCotangent

variable (K : Type*) [Field K] (α I β : Type*) [DecidableEq α] [DecidableEq β]

/-- The exponent of a monomial in one coordinate. -/
def exponentAt (j : α ⊕ I ⊕ β) : ((α → ℕ) × (I →₀ ℤ) × (β → ℕ)) →+ K where
  toFun s := Sum.elim (fun a => (s.1 a : K))
    (Sum.elim (fun i => (s.2.1 i : K)) fun b => (s.2.2 b : K)) j
  map_zero' := by rcases j with a | i | b <;> simp
  map_add' s t := by rcases j with a | i | b <;> simp

/-- The exponent of the derivative of a monomial in one coordinate. -/
def lowerAt (j : α ⊕ I ⊕ β) (s : (α → ℕ) × (I →₀ ℤ) × (β → ℕ)) :
    (α → ℕ) × (I →₀ ℤ) × (β → ℕ) :=
  Sum.elim (fun a => (s.1 - Pi.single a 1, s.2.1, s.2.2))
    (Sum.elim (fun _ => s) fun b => (s.1, s.2.1, s.2.2 - Pi.single b 1)) j

variable {K α I β}

/-- Lowering commutes with sums where the exponent does not vanish. -/
theorem lowerAt_add {j : α ⊕ I ⊕ β} {s : (α → ℕ) × (I →₀ ℤ) × (β → ℕ)}
    (hs : exponentAt K α I β j s ≠ 0) (t : (α → ℕ) × (I →₀ ℤ) × (β → ℕ)) :
    lowerAt α I β j (s + t) = lowerAt α I β j s + t := by
  rcases j with a | i | b
  · have ha : s.1 a ≠ 0 := fun e => hs (by simp [exponentAt, e])
    refine Prod.ext (funext fun a' => ?_) rfl
    simp only [lowerAt, Sum.elim_inl, Prod.fst_add, Pi.sub_apply, Pi.add_apply]
    rcases eq_or_ne a' a with rfl | hne
    · rw [Pi.single_eq_same]; omega
    · rw [Pi.single_eq_of_ne hne]; omega
  · rfl
  · have hb : s.2.2 b ≠ 0 := fun e => hs (by simp [exponentAt, e])
    refine Prod.ext rfl (Prod.ext rfl (funext fun b' => ?_))
    simp only [lowerAt, Sum.elim_inr, Prod.snd_add, Pi.sub_apply, Pi.add_apply]
    rcases eq_or_ne b' b with rfl | hne
    · rw [Pi.single_eq_same]; omega
    · rw [Pi.single_eq_of_ne hne]; omega

variable (K α I β)

/-- The linear map underlying a partial derivative. -/
def partialLinear (j : α ⊕ I ⊕ β) :
    AddMonoidAlgebra K ((α → ℕ) × (I →₀ ℤ) × (β → ℕ)) →ₗ[K]
      AddMonoidAlgebra K ((α → ℕ) × (I →₀ ℤ) × (β → ℕ)) :=
  Finsupp.linearCombination K
      (fun s => exponentAt K α I β j s • single (lowerAt α I β j s) (1 : K)) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

/-- A partial derivative of a monomial. -/
theorem partialLinear_single (j : α ⊕ I ⊕ β) (s : (α → ℕ) × (I →₀ ℤ) × (β → ℕ)) (r : K) :
    partialLinear K α I β j (single s r) =
      single (lowerAt α I β j s) (exponentAt K α I β j s * r) := by
  simp [partialLinear, mul_comm]

/-- The partial derivatives `∂/∂y_a`, `c_i ∂/∂c_i`, `∂/∂x_b`. -/
def partialDeriv (j : α ⊕ I ⊕ β) :
    Derivation K (AddMonoidAlgebra K ((α → ℕ) × (I →₀ ℤ) × (β → ℕ)))
      (AddMonoidAlgebra K ((α → ℕ) × (I →₀ ℤ) × (β → ℕ))) :=
  Derivation.mk' (partialLinear K α I β j) fun f g => by
    simp only [smul_eq_mul]
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f f' hf hf' => rw [add_mul, map_add, hf, hf', map_add, add_mul, mul_add]; abel
    | single s x =>
      induction g using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add g g' hg hg' => rw [mul_add, map_add, hg, hg', map_add, mul_add, add_mul]; abel
      | single t y =>
        simp only [single_mul_single, partialLinear_single, map_add]
        by_cases hs : exponentAt K α I β j s = 0
        · by_cases ht : exponentAt K α I β j t = 0
          · simp [hs, ht]
          · rw [hs, zero_add, zero_mul, mul_zero, single_zero, add_zero, add_comm s t,
              lowerAt_add ht, add_comm _ s]
            congr 1
            ring
        · by_cases ht : exponentAt K α I β j t = 0
          · rw [ht, add_zero, zero_mul, mul_zero, single_zero, zero_add, lowerAt_add hs,
              add_comm t]
            congr 1
            ring
          · have e₁ := lowerAt_add hs t
            have e₂ := lowerAt_add ht s
            rw [add_comm t s] at e₂
            rw [add_comm s (lowerAt α I β j t), ← e₂, add_comm t (lowerAt α I β j s), ← e₁,
              ← single_add]
            congr 1
            ring

/-- A partial derivative of a monomial. -/
theorem partialDeriv_single (j : α ⊕ I ⊕ β) (s : (α → ℕ) × (I →₀ ℤ) × (β → ℕ)) (r : K) :
    partialDeriv K α I β j (single s r) =
      single (lowerAt α I β j s) (exponentAt K α I β j s * r) :=
  partialLinear_single K α I β j s r

variable {K α I β}

variable [Fintype α] [Fintype β]

/-- All derivatives up to the order `k` vanish at the point. -/
def FlatTo (k : ℕ) (f : AddMonoidAlgebra K ((α → ℕ) × (I →₀ ℤ) × (β → ℕ))) : Prop :=
  ∀ l : List (α ⊕ I ⊕ β), l.length ≤ k →
    aug K α I β (l.foldl (fun g j => partialDeriv K α I β j g) f) = 0

omit [Fintype α] [Fintype β] in
/-- Iterated derivatives are linear. -/
theorem foldl_partialDeriv_add (l : List (α ⊕ I ⊕ β))
    (f g : AddMonoidAlgebra K ((α → ℕ) × (I →₀ ℤ) × (β → ℕ))) :
    l.foldl (fun g j => partialDeriv K α I β j g) (f + g) =
      l.foldl (fun g j => partialDeriv K α I β j g) f +
        l.foldl (fun g j => partialDeriv K α I β j g) g := by
  induction l generalizing f g with
  | nil => rfl
  | cons j l ih => rw [List.foldl_cons, map_add, ih]; rfl

omit [Fintype α] [Fintype β] in
/-- Iterated derivatives of zero vanish. -/
theorem foldl_partialDeriv_zero (l : List (α ⊕ I ⊕ β)) :
    l.foldl (fun g j => partialDeriv K α I β j g)
      (0 : AddMonoidAlgebra K ((α → ℕ) × (I →₀ ℤ) × (β → ℕ))) = 0 := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [List.foldl_cons, map_zero, ih]

omit [Fintype α] [Fintype β] in
/-- Iterated derivatives of a finite sum. -/
theorem foldl_partialDeriv_sum {ι : Type*} (s : Finset ι) (l : List (α ⊕ I ⊕ β))
    (f : ι → AddMonoidAlgebra K ((α → ℕ) × (I →₀ ℤ) × (β → ℕ))) :
    l.foldl (fun g j => partialDeriv K α I β j g) (∑ i ∈ s, f i) =
      ∑ i ∈ s, l.foldl (fun g j => partialDeriv K α I β j g) (f i) :=
  map_sum (⟨⟨fun f => l.foldl (fun g j => partialDeriv K α I β j g) f,
    foldl_partialDeriv_zero l⟩, foldl_partialDeriv_add l⟩ :
      AddMonoidAlgebra K ((α → ℕ) × (I →₀ ℤ) × (β → ℕ)) →+
        AddMonoidAlgebra K ((α → ℕ) × (I →₀ ℤ) × (β → ℕ))) f s

/-- Multiplication preserves flatness. -/
theorem FlatTo.mul_left {k : ℕ} {f : AddMonoidAlgebra K ((α → ℕ) × (I →₀ ℤ) × (β → ℕ))}
    (hf : FlatTo k f) (g : AddMonoidAlgebra K ((α → ℕ) × (I →₀ ℤ) × (β → ℕ))) :
    FlatTo k (g * f) := by
  intro l hl
  induction l generalizing k f g with
  | nil => simpa using mul_eq_zero_of_right _ (hf [] (Nat.zero_le _))
  | cons j l ih =>
    rw [List.length_cons] at hl
    rw [List.foldl_cons, Derivation.leibniz, foldl_partialDeriv_add, map_add, smul_eq_mul,
      smul_eq_mul]
    have h₁ : FlatTo (k - 1) (partialDeriv K α I β j f) := fun l' hl' => by
      simpa using hf (j :: l') (by simp; omega)
    have h₂ : FlatTo (k - 1) f := fun l' hl' => hf l' (by omega)
    rw [ih h₁ g (by omega), mul_comm f, ih h₂ _ (by omega), add_zero]

/-- The leading derivative of a product with a flat factor. -/
theorem FlatTo.aug_foldl_mul {k : ℕ} {f : AddMonoidAlgebra K ((α → ℕ) × (I →₀ ℤ) × (β → ℕ))}
    (g : AddMonoidAlgebra K ((α → ℕ) × (I →₀ ℤ) × (β → ℕ))) (l : List (α ⊕ I ⊕ β))
    (hl : l.length ≤ k + 1) (hf : FlatTo k f) :
    aug K α I β (l.foldl (fun g j => partialDeriv K α I β j g) (g * f)) =
      aug K α I β g * aug K α I β (l.foldl (fun g j => partialDeriv K α I β j g) f) := by
  induction l generalizing k f g with
  | nil => simp
  | cons j l ih =>
    rw [List.length_cons] at hl
    rw [List.foldl_cons, List.foldl_cons, Derivation.leibniz, foldl_partialDeriv_add, map_add,
      smul_eq_mul, smul_eq_mul, mul_comm f, hf.mul_left (partialDeriv K α I β j g) l (by omega),
      add_zero]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · obtain rfl : l = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp
    · exact ih (k := k - 1) g (by omega) fun l' hl' => by
        simpa using hf (j :: l') (by simp; omega)

variable [CharZero K]

/-- A function all of whose derivatives vanish at the point is zero. -/
theorem eq_zero_of_flat {f : AddMonoidAlgebra K ((α → ℕ) × (I →₀ ℤ) × (β → ℕ))}
    (hf : ∀ k, FlatTo k f) : f = 0 := by
  classical
  have hmul : ∀ {f} (g : AddMonoidAlgebra K ((α → ℕ) × (I →₀ ℤ) × (β → ℕ))),
      (∀ k, FlatTo k f) → ∀ k, FlatTo k (g * f) := fun g hf k => (hf k).mul_left g
  have hder : ∀ {f : AddMonoidAlgebra K ((α → ℕ) × (I →₀ ℤ) × (β → ℕ))} j,
      (∀ k, FlatTo k f) → ∀ k, FlatTo k (partialDeriv K α I β j f) := fun j hf k l hl =>
    hf (k + 1) (j :: l) (by simpa using hl)
  have hmono : ∀ (d : ℕ) (s : (α → ℕ) × (I →₀ ℤ) × (β → ℕ)) (r : K),
      (∑ a, s.1 a) + (∑ b, s.2.2 b) = d → (∀ k, FlatTo k (single s r)) → r = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro s r hd hs
      by_cases hz : s.1 = 0 ∧ s.2.2 = 0
      · simpa [FlatTo, aug_single, hz] using hs 0 [] le_rfl
      obtain ⟨j, hj0, hlt⟩ : ∃ j, exponentAt K α I β j s ≠ 0 ∧
          (∑ a, (lowerAt α I β j s).1 a) + (∑ b, (lowerAt α I β j s).2.2 b) < d := by
        rcases not_and_or.1 hz with h | h
        · obtain ⟨a, ha⟩ := Function.ne_iff.1 h
          refine ⟨Sum.inl a, by simpa [exponentAt] using ha, ?_⟩
          have : ∑ x, (s.1 - Pi.single a 1 : α → ℕ) x < ∑ x, s.1 x :=
            Finset.sum_lt_sum (fun x _ => Nat.sub_le _ _)
              ⟨a, Finset.mem_univ _, by
                simp only [Pi.sub_apply, Pi.single_eq_same, Pi.zero_apply] at ha ⊢; omega⟩
          simp only [lowerAt, Sum.elim_inl]
          omega
        · obtain ⟨b, hb⟩ := Function.ne_iff.1 h
          refine ⟨Sum.inr (Sum.inr b), by simpa [exponentAt] using hb, ?_⟩
          have : ∑ x, (s.2.2 - Pi.single b 1 : β → ℕ) x < ∑ x, s.2.2 x :=
            Finset.sum_lt_sum (fun x _ => Nat.sub_le _ _)
              ⟨b, Finset.mem_univ _, by
                simp only [Pi.sub_apply, Pi.single_eq_same, Pi.zero_apply] at hb ⊢; omega⟩
          simp only [lowerAt, Sum.elim_inr]
          omega
      refine (mul_eq_zero.1 (ih _ hlt _ _ rfl fun k => ?_)).resolve_left hj0
      rw [← partialDeriv_single]
      exact hder j hs k
  suffices key : ∀ (N : ℕ) (f : AddMonoidAlgebra K ((α → ℕ) × (I →₀ ℤ) × (β → ℕ))),
      (AddMonoidAlgebra.coeffLinearEquiv K f).support.card = N → (∀ k, FlatTo k f) → f = 0 from
    key _ f rfl hf
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro f hN hf
    set F := AddMonoidAlgebra.coeffLinearEquiv K f with hF
    have hfF : f = (AddMonoidAlgebra.coeffLinearEquiv K).symm F :=
      ((AddMonoidAlgebra.coeffLinearEquiv K).symm_apply_apply f).symm
    by_cases hF0 : F.support = ∅
    · rw [hfF, Finsupp.support_eq_empty.1 hF0, map_zero]
    obtain ⟨s, hs⟩ := Finset.nonempty_of_ne_empty hF0
    by_cases hone : F.support = {s}
    · obtain ⟨-, hFs⟩ := Finsupp.support_eq_singleton.1 hone
      have hf' : f = single s (F s) := by
        apply (AddMonoidAlgebra.coeffLinearEquiv K).injective
        rw [← hF]
        conv_lhs => rw [hFs]
        simp
      rw [hf', hmono _ s (F s) rfl fun k => hf' ▸ hf k, single_zero]
    obtain ⟨t, ht, hts⟩ : ∃ t ∈ F.support, t ≠ s := by
      by_contra! hcon
      exact hone (Finset.eq_singleton_iff_unique_mem.2 ⟨hs, hcon⟩)
    obtain ⟨j, hj⟩ : ∃ j, exponentAt K α I β j t ≠ exponentAt K α I β j s := by
      by_contra! hcon
      refine hts (Prod.ext (funext fun a => ?_) (Prod.ext (Finsupp.ext fun i => ?_)
        (funext fun b => ?_)))
      · simpa [exponentAt] using hcon (Sum.inl a)
      · simpa [exponentAt] using hcon (Sum.inr (Sum.inl i))
      · simpa [exponentAt] using hcon (Sum.inr (Sum.inr b))
    -- the Euler operator of the coordinate `j`, minus its eigenvalue at `s`
    let u : AddMonoidAlgebra K ((α → ℕ) × (I →₀ ℤ) × (β → ℕ)) :=
      Sum.elim (fun a => single (Pi.single a 1, 0, 0) 1)
        (Sum.elim (fun _ => 1) fun b => single (0, 0, Pi.single b 1) 1) j
    let g := u * partialDeriv K α I β j f - algebraMap K _ (exponentAt K α I β j s) * f
    have heig : ∀ v r, u * partialDeriv K α I β j (single v r) =
        single v (exponentAt K α I β j v * r) := fun v r => by
      rw [partialDeriv_single]
      by_cases hv : exponentAt K α I β j v = 0
      · simp [hv]
      rcases j with a | i | b
      · have ha : v.1 a ≠ 0 := fun e => hv (by simp [exponentAt, e])
        simp only [u, Sum.elim_inl, single_mul_single, one_mul]
        congr 1
        refine Prod.ext (funext fun a' => ?_) (Prod.ext (zero_add _) (zero_add _))
        simp only [lowerAt, Sum.elim_inl, Prod.fst_add, Pi.add_apply, Pi.sub_apply]
        rcases eq_or_ne a' a with rfl | hne
        · rw [Pi.single_eq_same]; omega
        · rw [Pi.single_eq_of_ne hne]; omega
      · simp [u, lowerAt]
      · have hb : v.2.2 b ≠ 0 := fun e => hv (by simp [exponentAt, e])
        simp only [u, Sum.elim_inr, single_mul_single, one_mul]
        congr 1
        refine Prod.ext (zero_add _) (Prod.ext (zero_add _) (funext fun b' => ?_))
        simp only [lowerAt, Sum.elim_inr, Prod.snd_add, Pi.add_apply, Pi.sub_apply]
        rcases eq_or_ne b' b with rfl | hne
        · rw [Pi.single_eq_same]; omega
        · rw [Pi.single_eq_of_ne hne]; omega
    have hG : ∀ v, AddMonoidAlgebra.coeffLinearEquiv K g v =
        (exponentAt K α I β j v - exponentAt K α I β j s) * F v := by
      intro v
      have e : ∀ w : AddMonoidAlgebra K ((α → ℕ) × (I →₀ ℤ) × (β → ℕ)),
          AddMonoidAlgebra.coeffLinearEquiv K (u * partialDeriv K α I β j w) v =
            exponentAt K α I β j v * AddMonoidAlgebra.coeffLinearEquiv K w v := fun w => by
        induction w using AddMonoidAlgebra.induction_linear with
        | zero => simp
        | add w w' hw hw' => simp only [map_add, mul_add, Finsupp.add_apply, hw, hw']
        | single v' r =>
          rw [heig]
          rcases eq_or_ne v' v with rfl | hne
          · simp
          · simp [Finsupp.single_eq_of_ne hne.symm]
      rw [map_sub, Finsupp.sub_apply, e, ← Algebra.smul_def, map_smul, Finsupp.smul_apply,
        smul_eq_mul, sub_mul]
    have hgflat : ∀ k, FlatTo k g := fun k l hl => by
      have h₁ := hmul u (hder j hf) k l hl
      have h₂ := hmul (algebraMap K _ (exponentAt K α I β j s)) hf k l hl
      have h₃ : l.foldl (fun g j => partialDeriv K α I β j g) (u * partialDeriv K α I β j f) =
          l.foldl (fun g j => partialDeriv K α I β j g) g +
            l.foldl (fun g j => partialDeriv K α I β j g)
              (algebraMap K _ (exponentAt K α I β j s) * f) := by
        rw [← foldl_partialDeriv_add, sub_add_cancel]
      rw [h₃, map_add, h₂, add_zero] at h₁
      exact h₁
    have hcard : (AddMonoidAlgebra.coeffLinearEquiv K g).support.card < N := by
      refine hN ▸ Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun v hv => ?_) |>.2
        ⟨s, hs, Finsupp.notMem_support_iff.2 (by rw [hG, sub_self, zero_mul])⟩)
      rw [Finsupp.mem_support_iff, hG] at hv
      exact Finsupp.mem_support_iff.2 (right_ne_zero_of_mul hv)
    have hg0 := hG t
    rw [ih _ hcard g rfl hgflat, map_zero, Finsupp.zero_apply] at hg0
    exact absurd hg0.symm (mul_ne_zero (sub_ne_zero.2 hj) (Finsupp.mem_support_iff.1 ht))

variable [Fintype I]

/-- A derivation in the partial derivatives. -/
theorem derivation_eq_sum
    (D : Derivation K (AddMonoidAlgebra K ((α → ℕ) × (I →₀ ℤ) × (β → ℕ)))
      (AddMonoidAlgebra K ((α → ℕ) × (I →₀ ℤ) × (β → ℕ))))
    (f : AddMonoidAlgebra K ((α → ℕ) × (I →₀ ℤ) × (β → ℕ))) :
    D f = ∑ a, D (single (Pi.single a 1, 0, 0) 1) * partialDeriv K α I β (Sum.inl a) f +
      (∑ i, D (single (0, Finsupp.single i 1, 0) 1) * single (0, Finsupp.single i (-1), 0) 1 *
          partialDeriv K α I β (Sum.inr (Sum.inl i)) f +
        ∑ b, D (single (0, 0, Pi.single b 1) 1) *
          partialDeriv K α I β (Sum.inr (Sum.inr b)) f) := by
  set E : Derivation K (AddMonoidAlgebra K ((α → ℕ) × (I →₀ ℤ) × (β → ℕ)))
      (AddMonoidAlgebra K ((α → ℕ) × (I →₀ ℤ) × (β → ℕ))) :=
    ∑ a, D (single (Pi.single a 1, 0, 0) 1) • partialDeriv K α I β (Sum.inl a) +
      (∑ i, (D (single (0, Finsupp.single i 1, 0) 1) * single (0, Finsupp.single i (-1), 0) 1) •
          partialDeriv K α I β (Sum.inr (Sum.inl i)) +
        ∑ b, D (single (0, 0, Pi.single b 1) 1) • partialDeriv K α I β (Sum.inr (Sum.inr b)))
    with hE
  suffices h : D = E by
    conv_lhs => rw [h]
    simp only [hE, ← Derivation.coeFnAddMonoidHom_apply, map_add, map_sum, Pi.add_apply,
      Finset.sum_apply]
    simp only [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, smul_eq_mul]
  have hinv : ∀ i : I, (single ((0 : α → ℕ), Finsupp.single i (1 : ℤ), (0 : β → ℕ)) (1 : K)) *
      single (0, Finsupp.single i (-1), 0) 1 = 1 := fun i => by
    rw [single_mul_single, AddMonoidAlgebra.one_def, mul_one]
    simp
    rfl
  have key : ∀ i, D (single (0, Finsupp.single i 1, 0) 1) =
      E (single (0, Finsupp.single i 1, 0) 1) := fun i => by
    simp only [hE, ← Derivation.coeFnAddMonoidHom_apply, map_add, map_sum, Pi.add_apply,
      Finset.sum_apply]
    simp only [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, smul_eq_mul,
      partialDeriv_single]
    rw [Finset.sum_eq_zero (fun a _ => by simp [exponentAt]), zero_add,
      Finset.sum_eq_single i (fun i' _ hi' => by simp [exponentAt, Finsupp.single_eq_of_ne hi'])
        (by simp),
      Finset.sum_eq_zero (fun b _ => by simp [exponentAt]), add_zero, mul_assoc]
    simp only [lowerAt, Sum.elim_inl, Sum.elim_inr, exponentAt, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, Finsupp.single_eq_same, Int.cast_one, mul_one]
    rw [mul_comm (single ((0 : α → ℕ), Finsupp.single i (-1 : ℤ), (0 : β → ℕ)) (1 : K)), hinv,
      mul_one]
  refine Derivation.ext fun g => sub_eq_zero.1 ?_
  let A : Subalgebra K (AddMonoidAlgebra K ((α → ℕ) × (I →₀ ℤ) × (β → ℕ))) :=
    { carrier := {g | D g = E g}
      mul_mem' := fun {a b} (ha : D a = E a) (hb : D b = E b) => by
        change D (a * b) = E (a * b)
        rw [D.leibniz, E.leibniz, ha, hb]
      add_mem' := fun {a b} (ha : D a = E a) (hb : D b = E b) => by
        change D (a + b) = E (a + b)
        rw [map_add, map_add, ha, hb]
      algebraMap_mem' := fun r => by
        change D _ = E _
        rw [D.map_algebraMap, E.map_algebraMap] }
  refine sub_eq_zero.2 (mem_of_coordinates A (fun a => ?_) key (fun i => ?_) (fun b => ?_) g)
  · change D _ = E _
    simp only [hE, ← Derivation.coeFnAddMonoidHom_apply, map_add, map_sum, Pi.add_apply,
      Finset.sum_apply]
    simp only [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, smul_eq_mul,
      partialDeriv_single]
    rw [Finset.sum_eq_single a (fun a' _ ha' => by simp [exponentAt, Pi.single_eq_of_ne ha'])
        (by simp),
      Finset.sum_eq_zero (fun i _ => by simp [exponentAt]), zero_add,
      Finset.sum_eq_zero (fun b _ => by simp [exponentAt]), add_zero]
    have e : (Pi.single a 1 - Pi.single a 1 : α → ℕ) = 0 := funext fun _ => Nat.sub_self _
    simp only [lowerAt, exponentAt, Sum.elim_inl, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Pi.single_eq_same, Nat.cast_one, one_mul, e]
    exact (mul_one _).symm
  · change D _ = E _
    have h1 := D.leibniz_of_mul_eq_one (a := single (0, Finsupp.single i (-1), 0) 1)
      (b := single (0, Finsupp.single i 1, 0) 1) (by rw [mul_comm, hinv i])
    have h2 := E.leibniz_of_mul_eq_one (a := single (0, Finsupp.single i (-1), 0) 1)
      (b := single (0, Finsupp.single i 1, 0) 1) (by rw [mul_comm, hinv i])
    rw [h1, h2, key i]
  · change D _ = E _
    simp only [hE, ← Derivation.coeFnAddMonoidHom_apply, map_add, map_sum, Pi.add_apply,
      Finset.sum_apply]
    simp only [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, smul_eq_mul,
      partialDeriv_single]
    rw [Finset.sum_eq_zero (fun a _ => by simp [exponentAt]), zero_add,
      Finset.sum_eq_zero (fun i _ => by simp [exponentAt]), zero_add,
      Finset.sum_eq_single b (fun b' _ hb' => by simp [exponentAt, Pi.single_eq_of_ne hb'])
        (by simp)]
    have e : (Pi.single b 1 - Pi.single b 1 : β → ℕ) = 0 := funext fun _ => Nat.sub_self _
    simp only [lowerAt, exponentAt, Sum.elim_inr, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Pi.single_eq_same, Nat.cast_one, one_mul, e]
    exact (mul_one _).symm

/-- **The vanishing criterion**: functions vanishing at the point, stable under derivations whose
values at the point separate the cotangent space, are zero. -/
theorem eq_zero_of_stable {V : Type*}
    (D : V → Derivation K (AddMonoidAlgebra K ((α → ℕ) × (I →₀ ℤ) × (β → ℕ)))
      (AddMonoidAlgebra K ((α → ℕ) × (I →₀ ℤ) × (β → ℕ))))
    (hspan : ∀ x, (∀ v, aug K α I β (D v (lift K α I β x)) = 0) → x = 0)
    {W : Set (AddMonoidAlgebra K ((α → ℕ) × (I →₀ ℤ) × (β → ℕ)))}
    (h0 : ∀ f ∈ W, aug K α I β f = 0) (hD : ∀ v, ∀ f ∈ W, D v f ∈ W) :
    ∀ f ∈ W, f = 0 := by
  suffices key : ∀ k, ∀ f ∈ W, FlatTo k f from fun f hf => eq_zero_of_flat fun k => key k f hf
  intro k
  induction k with
  | zero =>
    intro f hf l hl
    rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hl)]
    exact h0 f hf
  | succ k ih =>
    intro f hf l hl
    rcases l with _ | ⟨j, l⟩
    · exact h0 f hf
    rw [List.length_cons, Nat.add_le_add_iff_right] at hl
    let p : (α ⊕ I ⊕ β) → K := fun j' =>
      aug K α I β (l.foldl (fun g j => partialDeriv K α I β j g) (partialDeriv K α I β j' f))
    suffices hp : ((fun a => p (Sum.inl a)), (fun i => p (Sum.inr (Sum.inl i))),
        fun b => p (Sum.inr (Sum.inr b))) = (0 : (α → K) × (I → K) × (β → K)) by
      change p j = 0
      rcases j with a | i | b
      · exact congrFun (congrArg (fun x => x.1) hp) a
      · exact congrFun (congrArg (fun x => x.2.1) hp) i
      · exact congrFun (congrArg (fun x => x.2.2) hp) b
    refine hspan _ fun v => ?_
    -- the derivatives one order lower vanish, so only the values at the point of the
    -- coefficients of `D v` in the partial derivatives survive
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · obtain rfl : l = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hl)
      have h := h0 _ (hD v f hf)
      rw [derivation_eq_sum (D v) f] at h
      simp only [map_add, map_sum, map_mul, aug_single] at h
      simp only [lift, LinearMap.coprod_apply, Fintype.linearCombination_apply, map_add, map_sum,
        map_smul, map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.map_smul,
        smul_eq_mul]
      rw [← h]
      simp [p, mul_comm]
    · have hflat : ∀ j', FlatTo (k - 1) (partialDeriv K α I β j' f) := fun j' l' hl' => by
        have := ih f hf (j' :: l') (by simp; omega)
        simpa using this
      have hmain : ∀ (g : AddMonoidAlgebra K ((α → ℕ) × (I →₀ ℤ) × (β → ℕ))) j',
          aug K α I β (l.foldl (fun g j => partialDeriv K α I β j g)
            (g * partialDeriv K α I β j' f)) = aug K α I β g * p j' := fun g j' =>
        (hflat j').aug_foldl_mul g l (by omega)
      have h := ih _ (hD v f hf) l hl
      rw [derivation_eq_sum (D v) f] at h
      simp only [foldl_partialDeriv_add, foldl_partialDeriv_sum, map_add, map_sum, hmain, map_mul,
        aug_single] at h
      simp only [lift, LinearMap.coprod_apply, Fintype.linearCombination_apply, map_add, map_sum,
        map_smul, map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.map_smul,
        smul_eq_mul]
      rw [← h]
      simp [mul_comm]

end LaurentCotangent

end
