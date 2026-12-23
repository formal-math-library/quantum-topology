import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

/-!
# Products of values of a class function over the cycles of a permutation

For a function `t` on a monoid and elements `g i`, `cycleProd t g σ` is the product over the cycles
of `σ` of the values of `t` at the products of the `g i` along the cycle. It is defined by removing
`0` and merging `g 0` into the factor that follows it.
-/

open Equiv Equiv.Perm

namespace Canon.CharacterVariety.GroupSkein

variable {M S : Type*} [Monoid M] [CommMonoid S] (t : M → S)

/-- The product over the cycles of `σ` of the values of `t` at the product of `g` along the
cycle. -/
def cycleProd : ∀ {_n : ℕ}, (Fin _n → M) → Perm (Fin _n) → S
  | 0, _, _ => 1
  | _n + 1, g, σ =>
    Fin.cases (t (g 0) * cycleProd (Fin.tail g) (decomposeFin σ).2)
      (fun q => cycleProd (Function.update (Fin.tail g) q (g 0 * g q.succ)) (decomposeFin σ).2)
      (decomposeFin σ).1

variable {n : ℕ}

theorem cycleProd_zero (g : Fin 0 → M) (σ : Perm (Fin 0)) : cycleProd t g σ = 1 :=
  rfl

theorem cycleProd_symm_zero (g : Fin (n + 1) → M) (e : Perm (Fin n)) :
    cycleProd t g (decomposeFin.symm (0, e)) = t (g 0) * cycleProd t (Fin.tail g) e := by
  simp [cycleProd]

theorem cycleProd_symm_succ (g : Fin (n + 1) → M) (q : Fin n) (e : Perm (Fin n)) :
    cycleProd t g (decomposeFin.symm (q.succ, e)) =
      cycleProd t (Function.update (Fin.tail g) q (g 0 * g q.succ)) e := by
  simp [cycleProd]

theorem cycleProd_symm_one (g : Fin (n + 2) → M) (e : Perm (Fin (n + 1))) :
    cycleProd t g (decomposeFin.symm (1, e)) =
      cycleProd t (Fin.cons (g 0 * g 1) (Fin.tail (Fin.tail g))) e := by
  rw [← Fin.succ_zero_eq_one, cycleProd_symm_succ, ← Fin.cons_self_tail (Fin.tail g),
    Fin.update_cons_zero]
  simp

theorem decomposeFin_symm_zero_one :
    decomposeFin.symm ((0 : Fin (n + 1)), (1 : Perm (Fin n))) = 1 := by
  rw [decomposeFin_symm_of_one, swap_self]
  rfl

theorem decomposeFin_symm_zero_mul (e e' : Perm (Fin n)) (p : Fin (n + 1)) :
    decomposeFin.symm (p, e) * decomposeFin.symm (0, e') = decomposeFin.symm (p, e * e') := by
  refine Equiv.ext fun x => ?_
  induction x using Fin.cases <;> simp

theorem decomposeFin_symm_zero_inv (e : Perm (Fin n)) :
    (decomposeFin.symm ((0 : Fin (n + 1)), e))⁻¹ = decomposeFin.symm (0, e⁻¹) := by
  rw [inv_eq_iff_mul_eq_one, decomposeFin_symm_zero_mul, mul_inv_cancel,
    decomposeFin_symm_zero_one]

theorem decomposeFin_symm_conj (p : Fin (n + 1)) (e τ : Perm (Fin n)) :
    (decomposeFin.symm (0, τ))⁻¹ * decomposeFin.symm (p, e) * decomposeFin.symm (0, τ) =
      decomposeFin.symm ((decomposeFin.symm (0, τ⁻¹)) p, τ⁻¹ * e * τ) := by
  rw [mul_assoc, decomposeFin_symm_zero_mul, decomposeFin_symm_zero_inv]
  set T := decomposeFin.symm ((0 : Fin (n + 1)), τ⁻¹) with hT
  have h0 : T 0 = 0 := by simp [hT]
  refine Equiv.ext fun x => ?_
  induction x using Fin.cases with
  | zero => simp
  | succ i =>
    simp only [Perm.coe_mul, Function.comp_apply, decomposeFin_symm_apply_succ]
    rw [T.injective.map_swap, h0]
    simp [hT]

theorem decomposeFin_eq_symm_mul (σ : Perm (Fin (n + 1))) :
    σ = swap 0 (σ 0) * decomposeFin.symm (0, (decomposeFin σ).2) := by
  obtain ⟨⟨p, e⟩, rfl⟩ := decomposeFin.symm.surjective σ
  refine Equiv.ext fun x => ?_
  induction x using Fin.cases <;> simp

theorem cycleProd_one : ∀ {n : ℕ} (g : Fin n → M), cycleProd t g 1 = ∏ i, t (g i)
  | 0, g => by simp [cycleProd_zero]
  | n + 1, g => by
    rw [← decomposeFin_symm_zero_one, cycleProd_symm_zero, cycleProd_one, Fin.prod_univ_succ]
    rfl

theorem map_cycleProd {S' : Type*} [CommMonoid S'] (f : S →* S') :
    ∀ {n : ℕ} (g : Fin n → M) (σ : Perm (Fin n)), f (cycleProd t g σ) = cycleProd (f ∘ t) g σ
  | 0, g, σ => map_one f
  | n + 1, g, σ => by
    obtain ⟨⟨p, e⟩, rfl⟩ := decomposeFin.symm.surjective σ
    induction p using Fin.cases with
    | zero => rw [cycleProd_symm_zero, cycleProd_symm_zero, map_mul, map_cycleProd]; rfl
    | succ q => rw [cycleProd_symm_succ, cycleProd_symm_succ, map_cycleProd]

theorem cycleProd_comp {M' : Type*} [Monoid M'] (t' : M' → S) (h : M →* M') :
    ∀ {n : ℕ} (g : Fin n → M) (σ : Perm (Fin n)),
      cycleProd (t' ∘ h) g σ = cycleProd t' (h ∘ g) σ
  | 0, g, σ => rfl
  | n + 1, g, σ => by
    obtain ⟨⟨p, e⟩, rfl⟩ := decomposeFin.symm.surjective σ
    induction p using Fin.cases with
    | zero => rw [cycleProd_symm_zero, cycleProd_symm_zero, cycleProd_comp]; rfl
    | succ q =>
      rw [cycleProd_symm_succ, cycleProd_symm_succ, cycleProd_comp, Function.comp_update]
      simp only [Function.comp_apply, map_mul]
      rfl

theorem cycleProd_comp_tail_conj (τ : Perm (Fin n))
    (ih : ∀ (g : Fin n → M) (σ : Perm (Fin n)),
      cycleProd t (g ∘ τ) (τ⁻¹ * σ * τ) = cycleProd t g σ)
    (g : Fin (n + 1) → M) (σ : Perm (Fin (n + 1))) :
    cycleProd t (g ∘ decomposeFin.symm (0, τ))
        ((decomposeFin.symm (0, τ))⁻¹ * σ * decomposeFin.symm (0, τ)) =
      cycleProd t g σ := by
  obtain ⟨⟨p, e⟩, rfl⟩ := decomposeFin.symm.surjective σ
  have htail : Fin.tail (g ∘ decomposeFin.symm (0, τ)) = Fin.tail g ∘ τ := by
    funext i
    simp [Fin.tail]
  rw [decomposeFin_symm_conj]
  induction p using Fin.cases with
  | zero =>
    rw [decomposeFin_symm_apply_zero, cycleProd_symm_zero, cycleProd_symm_zero, htail, ih]
    simp
  | succ q =>
    have hq : decomposeFin.symm ((0 : Fin (n + 1)), τ⁻¹) q.succ = (τ⁻¹ q).succ := by simp
    rw [hq, cycleProd_symm_succ, cycleProd_symm_succ, htail,
      ← ih (Function.update (Fin.tail g) q (g 0 * g q.succ)) e]
    congr 1
    rw [Function.update_comp_equiv]
    simp

section Class

variable (ht : ∀ a b, t (a * b) = t (b * a))

private theorem one_ne_succ_succ {m : ℕ} (i : Fin m) : (1 : Fin (m + 2)) ≠ i.succ.succ :=
  (Fin.succ_succ_ne_one i).symm

private theorem zero_ne_succ {m : ℕ} (i : Fin m) : (0 : Fin (m + 1)) ≠ i.succ :=
  (Fin.succ_ne_zero i).symm

attribute [local simp] swap_apply_of_ne_of_ne Fin.succ_ne_zero Fin.succ_succ_ne_one
  Fin.succ_zero_eq_one one_ne_succ_succ zero_ne_succ

/-- The value of `cycleProd` after removing `0` and `1`. -/
private theorem cycleProd_symm_symm (g : Fin (n + 2) → M) (f : Perm (Fin n)) :
    cycleProd t g (decomposeFin.symm (0, decomposeFin.symm (0, f))) =
        t (g 0) * (t (g 1) * cycleProd t (Fin.tail (Fin.tail g)) f) ∧
      (∀ j, cycleProd t g (decomposeFin.symm (0, decomposeFin.symm (j.succ, f))) =
        t (g 0) * cycleProd t
          (Function.update (Fin.tail (Fin.tail g)) j (g 1 * g j.succ.succ)) f) ∧
      cycleProd t g (decomposeFin.symm (1, decomposeFin.symm (0, f))) =
        t (g 0 * g 1) * cycleProd t (Fin.tail (Fin.tail g)) f ∧
      (∀ j, cycleProd t g (decomposeFin.symm (1, decomposeFin.symm (j.succ, f))) =
        cycleProd t
          (Function.update (Fin.tail (Fin.tail g)) j (g 0 * g 1 * g j.succ.succ)) f) ∧
      (∀ i, cycleProd t g (decomposeFin.symm (i.succ.succ, decomposeFin.symm (0, f))) =
        t (g 1) * cycleProd t
          (Function.update (Fin.tail (Fin.tail g)) i (g 0 * g i.succ.succ)) f) ∧
      ∀ i j, cycleProd t g (decomposeFin.symm (i.succ.succ, decomposeFin.symm (j.succ, f))) =
        cycleProd t
          (Function.update (Function.update (Fin.tail (Fin.tail g)) i (g 0 * g i.succ.succ)) j
            (g 1 * Function.update (Fin.tail (Fin.tail g)) i (g 0 * g i.succ.succ) j)) f := by
  have e1 : ∀ x : Fin n, Fin.tail g x.succ = g x.succ.succ := fun _ => rfl
  have h0 : ∀ (i : Fin n) (v : M), Function.update (Fin.tail g) i.succ v 0 = g 1 := fun i v =>
    Function.update_of_ne (Fin.succ_ne_zero i).symm _ _
  have htl : ∀ (i : Fin n) (v : M), Fin.tail (Function.update (Fin.tail g) i.succ v) =
      Function.update (Fin.tail (Fin.tail g)) i v := fun i v => Fin.tail_update_succ ..
  refine ⟨?_, fun j => ?_, ?_, fun j => ?_, fun i => ?_, fun i j => ?_⟩
  · rw [cycleProd_symm_zero, cycleProd_symm_zero]; rfl
  · rw [cycleProd_symm_zero, cycleProd_symm_succ]; rfl
  · rw [cycleProd_symm_one, cycleProd_symm_zero, Fin.cons_zero, Fin.tail_cons]
  · rw [cycleProd_symm_one, cycleProd_symm_succ, Fin.cons_zero, Fin.tail_cons, Fin.cons_succ]; rfl
  · rw [cycleProd_symm_succ, cycleProd_symm_zero, h0, htl]
  · rw [cycleProd_symm_succ, cycleProd_symm_succ, h0, htl]
    congr 2
    rw [← htl]
    rfl

private theorem swap_conj_symm (p p' : Fin (n + 2)) (q q' : Fin (n + 1)) (f : Perm (Fin n))
    (h0 : swap 0 1 (swap 0 p q.succ) = p')
    (h1 : swap 0 1 p = swap 0 p' q'.succ)
    (h : ∀ x : Fin n, swap 0 1 (swap 0 p (swap 0 q x.succ).succ) =
      swap 0 p' (swap 0 q' x.succ).succ) :
    swap 0 1 * decomposeFin.symm (p, decomposeFin.symm (q, f)) * swap 0 1 =
      decomposeFin.symm (p', decomposeFin.symm (q', f)) := by
  refine Equiv.ext fun x => ?_
  induction x using Fin.cases with
  | zero => simp [h0]
  | succ y =>
    induction y using Fin.cases with
    | zero => simp [h1]
    | succ z =>
      have : swap (0 : Fin (n + 2)) 1 z.succ.succ = z.succ.succ :=
        swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (Fin.succ_succ_ne_one _)
      simp [this, h]

include ht

theorem cycleProd_comp_swap_conj (g : Fin (n + 2) → M) (σ : Perm (Fin (n + 2))) :
    cycleProd t (g ∘ swap 0 1) (swap 0 1 * σ * swap 0 1) = cycleProd t g σ := by
  obtain ⟨⟨p, e⟩, rfl⟩ := decomposeFin.symm.surjective σ
  obtain ⟨⟨q, f⟩, rfl⟩ := decomposeFin.symm.surjective e
  have g0 : (g ∘ swap 0 1) 0 = g 1 := by simp
  have g1 : (g ∘ swap 0 1) 1 = g 0 := by simp
  have g2 : ∀ x : Fin n, (g ∘ swap 0 1) x.succ.succ = g x.succ.succ := fun x => by
    simp [swap_apply_of_ne_of_ne, Fin.succ_ne_zero, Fin.succ_succ_ne_one]
  have gt : Fin.tail (Fin.tail (g ∘ swap 0 1)) = Fin.tail (Fin.tail g) := funext g2
  obtain ⟨a₀, a₁, a₂, a₃, a₄, a₅⟩ := cycleProd_symm_symm t g f
  obtain ⟨b₀, b₁, b₂, b₃, b₄, b₅⟩ := cycleProd_symm_symm t (g ∘ swap 0 1) f
  simp only [g0, g1, g2, gt] at b₀ b₁ b₂ b₃ b₄ b₅
  induction p using Fin.cases with
  | zero =>
    induction q using Fin.cases with
    | zero =>
      rw [swap_conj_symm 0 0 0 0 f (by simp) (by simp) (by simp), b₀, a₀]
      exact mul_left_comm ..
    | succ j =>
      rw [swap_conj_symm 0 j.succ.succ j.succ 0 f ?_ ?_ ?_, b₄, a₁]
      all_goals first
          | (simp; done)
          | (intro x; rcases eq_or_ne x j with rfl | hx <;> simp [*])
  | succ p =>
    induction p using Fin.cases with
    | zero =>
      rw [Fin.succ_zero_eq_one]
      induction q using Fin.cases with
      | zero =>
        rw [swap_conj_symm 1 1 0 0 f ?_ ?_ ?_, b₂, a₂, ht]
        all_goals simp
      | succ j =>
        rw [swap_conj_symm 1 j.succ.succ j.succ j.succ f ?_ ?_ ?_, b₅, a₃]
        · congr 1
          simp [mul_assoc]
        all_goals first
          | (simp; done)
          | (intro x; rcases eq_or_ne x j with rfl | hx <;> simp [*])
    | succ i =>
      induction q using Fin.cases with
      | zero =>
        rw [swap_conj_symm i.succ.succ 0 0 i.succ f ?_ ?_ ?_, b₁, a₄]
        all_goals first
          | (simp; done)
          | (intro x; rcases eq_or_ne x i with rfl | hx <;> simp [*])
      | succ j =>
        rcases eq_or_ne i j with rfl | hij
        · rw [swap_conj_symm i.succ.succ 1 i.succ i.succ f ?_ ?_ ?_, b₃, a₅]
          · congr 1
            simp [mul_assoc]
          all_goals first
          | (simp; done)
          | (intro x; rcases eq_or_ne x i with rfl | hx <;> simp [*])
        · rw [swap_conj_symm i.succ.succ j.succ.succ j.succ i.succ f ?_ ?_ ?_, b₅, a₅]
          · rw [Function.update_of_ne hij, Function.update_of_ne hij.symm,
              Function.update_comm hij]
            rfl
          · simp [hij.symm]
          · simp [hij]
          · intro x
            rcases eq_or_ne x i with rfl | hxi
            · simp [hij]
            rcases eq_or_ne x j with rfl | hxj
            · simp [hxi]
            · simp [hxi, hxj]

/-- Renumbering the factors does not change the product over cycles. -/
theorem cycleProd_comp_conj : ∀ {n : ℕ} (τ : Perm (Fin n)) (g : Fin n → M) (σ : Perm (Fin n)),
    cycleProd t (g ∘ τ) (τ⁻¹ * σ * τ) = cycleProd t g σ
  | 0, _, _, _ => rfl
  | 1, τ, g, σ => by
    rw [Subsingleton.elim τ 1, Subsingleton.elim σ 1]
    simp
  | n + 2, τ, g, σ => by
    let H : Subgroup (Perm (Fin (n + 2))) :=
      { carrier := {τ | ∀ g σ, cycleProd t (g ∘ τ) (τ⁻¹ * σ * τ) = cycleProd t g σ}
        one_mem' := fun g σ => by simp
        mul_mem' := fun {a b} ha hb g σ => by
          rw [← ha g σ, ← hb (g ∘ a) (a⁻¹ * σ * a)]
          simp [mul_inv_rev, mul_assoc, Function.comp_assoc]
        inv_mem' := fun {a} ha g σ => by
          rw [inv_inv]
          refine (ha (g ∘ ⇑a⁻¹) (a * σ * a⁻¹)).symm.trans ?_
          congr 1
          · ext i; simp
          · group }
    have hext : ∀ e : Perm (Fin (n + 1)), decomposeFin.symm (0, e) ∈ H := fun e g σ =>
      cycleProd_comp_tail_conj t e (cycleProd_comp_conj e) g σ
    have h01 : swap 0 1 ∈ H := fun g σ => by
      rw [swap_inv]
      exact cycleProd_comp_swap_conj t ht g σ
    have hswap : ∀ p : Fin (n + 2), swap 0 p ∈ H := by
      intro p
      induction p using Fin.cases with
      | zero => rw [swap_self]; exact H.one_mem
      | succ q =>
        set T := decomposeFin.symm ((0 : Fin (n + 2)), swap 0 q) with hT
        have : swap 0 q.succ = T * swap 0 1 * T⁻¹ := by
          rw [eq_mul_inv_iff_mul_eq, ← mul_inv_cancel_right (swap 0 q.succ * T) T]
          rw [mul_inv_cancel_right]
          refine Equiv.ext fun x => ?_
          simp only [Perm.coe_mul, Function.comp_apply]
          rw [T.injective.map_swap]
          simp [hT]
        rw [this]
        exact H.mul_mem (H.mul_mem (hext _) h01) (H.inv_mem (hext _))
    have : τ ∈ H := by
      rw [decomposeFin_eq_symm_mul τ]
      exact H.mul_mem (hswap _) (hext _)
    exact this g σ

end Class

section Matrix

variable {R : Type*} [CommRing R]

/-- For the trace of matrices the product over cycles is a full contraction of their entries. -/
theorem cycleProd_trace {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ {n : ℕ} (u : Fin n → Matrix ι ι R) (σ : Perm (Fin n)),
      cycleProd Matrix.trace u σ = ∑ x : Fin n → ι, ∏ i, u i (x i) (x (σ i))
  | 0, u, σ => by simp [cycleProd_zero]
  | n + 1, u, σ => by
    obtain ⟨⟨p, e⟩, rfl⟩ := decomposeFin.symm.surjective σ
    rw [← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, decomposeFin_symm_apply_zero,
      decomposeFin_symm_apply_succ, Fin.cons_zero, Fin.cons_succ]
    induction p using Fin.cases with
    | zero =>
      rw [cycleProd_symm_zero, cycleProd_trace, Matrix.trace, Finset.sum_mul_sum]
      simp [Fin.tail]
    | succ q =>
      rw [cycleProd_symm_succ, cycleProd_trace]
      let F : ι × (Fin n → ι) ≃ ι × (Fin n → ι) :=
        Function.Involutive.toPerm (fun z => (z.2 q, Function.update z.2 q z.1)) fun z => by simp
      rw [← Fintype.sum_prod_type', ← F.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hval : ∀ (k : ι) (i : Fin n),
          (Fin.cons (y q) (Function.update y q k) : Fin (n + 1) → ι)
            (swap 0 q.succ (e i).succ) = y (e i) := by
        intro k i
        rcases eq_or_ne (e i) q with h | h
        · simp [h]
        · rw [swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by simpa using h)]
          simp [Function.update_of_ne h]
      have hF : ∀ z, F z = (z.2 q, Function.update z.2 q z.1) := fun _ => rfl
      simp only [hF, hval, Fin.cons_succ, Function.update_self]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ q), Function.update_self, Matrix.mul_apply,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_prod_erase Finset.univ
        (fun i => u i.succ (Function.update y q k i) (y (e i))) (Finset.mem_univ q),
        Function.update_self, mul_assoc]
      congr 2
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi),
        Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rfl

end Matrix

section Alternating

variable {G A : Type*} [Monoid G] [CommRing A] (t : G → A)

/-- The alternating sum over the permutations of three letters, as a function of a permutation. -/
def alternatingSum {N : Type*} [AddCommGroup N] (f : Perm (Fin n) → N) (σ : Perm (Fin n))
    (a b c : Fin n) : N :=
  f σ - f (σ * swap a b) - f (σ * swap a c) - f (σ * swap b c) +
      f (σ * (swap a b * swap b c)) + f (σ * (swap b c * swap a b))

theorem alternatingSum_three (ht : ∀ a b, t (a * b) = t (b * a))
    (h₃ : ∀ a b c, t a * t b * t c - t (a * b) * t c - t (a * c) * t b - t a * t (b * c) +
      t (a * b * c) + t (a * c * b) = 0)
    (g : Fin 3 → G) (σ : Perm (Fin 3)) :
    alternatingSum (cycleProd t g) σ 0 1 2 = 0 := by
  set u : Perm (Fin 3) := decomposeFin.symm (0, decomposeFin.symm (1, 1)) with hu
  have v0 : cycleProd t g 1 = t (g 0) * t (g 1) * t (g 2) := by
    rw [cycleProd_one, Fin.prod_univ_three]
  have v1 : cycleProd t g u = t (g 0) * t (g 1 * g 2) := by
    rw [hu, cycleProd_symm_zero, cycleProd_symm_one, cycleProd_one]
    simp [Fin.tail]
  have v2 : cycleProd t g (decomposeFin.symm (1, 1)) = t (g 0 * g 1) * t (g 2) := by
    rw [cycleProd_symm_one, cycleProd_one]
    simp [Fin.tail]
  have v3 : cycleProd t g (decomposeFin.symm (1, decomposeFin.symm (1, 1))) =
      t (g 0 * g 1 * g 2) := by
    rw [cycleProd_symm_one, cycleProd_symm_one, cycleProd_one]
    simp [Fin.tail, mul_assoc]
  have v4 : cycleProd t g (decomposeFin.symm (2, 1)) = t (g 0 * g 2) * t (g 1) := by
    rw [show (2 : Fin 3) = (1 : Fin 2).succ from rfl, cycleProd_symm_succ, cycleProd_one]
    simp only [Fin.prod_univ_two]
    simp [Fin.tail]
    exact mul_comm _ _
  have v5 : cycleProd t g (decomposeFin.symm (2, decomposeFin.symm (1, 1))) =
      t (g 0 * g 2 * g 1) := by
    rw [show (2 : Fin 3) = (1 : Fin 2).succ from rfl, cycleProd_symm_succ, cycleProd_symm_one,
      cycleProd_one]
    simp [Fin.tail, ht (g 1)]
  have huniv : (Finset.univ : Finset (Perm (Fin 3))) =
      {1, swap 0 1, swap 0 2, swap 1 2, swap 0 1 * swap 1 2, swap 1 2 * swap 0 1} := by decide
  have hsum : ∀ π, alternatingSum (cycleProd t g) π 0 1 2 =
      ∑ τ, ((sign τ : ℤˣ) : A) * cycleProd t g (π * τ) := fun π => by
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [alternatingSum]
    ring
  have hone : alternatingSum (cycleProd t g) 1 0 1 2 = 0 := by
    have w₁ : swap (0 : Fin 3) 1 = decomposeFin.symm (1, 1) := by decide
    have w₂ : swap (0 : Fin 3) 2 = decomposeFin.symm (2, 1) := by decide
    have w₃ : swap (1 : Fin 3) 2 = u := by rw [hu]; decide
    have w₄ : swap (0 : Fin 3) 1 * swap 1 2 =
        decomposeFin.symm (1, decomposeFin.symm (1, 1)) := by decide
    have w₅ : swap (1 : Fin 3) 2 * swap 0 1 =
        decomposeFin.symm (2, decomposeFin.symm (1, 1)) := by decide
    simp only [alternatingSum, one_mul]
    rw [w₄, w₅, w₁, w₂, w₃, v0, v1, v2, v3, v4, v5]
    linear_combination h₃ (g 0) (g 1) (g 2)
  rw [hsum] at hone ⊢
  rw [← Equiv.sum_comp (Equiv.mulLeft σ⁻¹)]
  simp only [coe_mulLeft, mul_inv_cancel_left]
  have hsign : ∀ x, ((sign (σ⁻¹ * x) : ℤˣ) : A) = (sign σ⁻¹ : ℤˣ) * (sign x : ℤˣ) := fun x => by
    simp
  simp only [hsign, mul_assoc, ← Finset.mul_sum]
  simp only [one_mul] at hone
  rw [hone, mul_zero]

theorem alternatingSum_cycleProd (ht : ∀ a b, t (a * b) = t (b * a))
    (h₃ : ∀ a b c, t a * t b * t c - t (a * b) * t c - t (a * c) * t b - t a * t (b * c) +
      t (a * b * c) + t (a * c * b) = 0) :
    ∀ {n : ℕ} (g : Fin n → G) (σ : Perm (Fin n)) (a b c : Fin n), a ≠ b → b ≠ c → a ≠ c →
      alternatingSum (cycleProd t g) σ a b c = 0 := by
  have key : ∀ {n : ℕ} (τ : Perm (Fin n)) (g : Fin n → G) (σ : Perm (Fin n)) (a b c : Fin n),
      alternatingSum (cycleProd t g) σ a b c =
        alternatingSum (cycleProd t (g ∘ τ)) (τ⁻¹ * σ * τ) (τ⁻¹ a) (τ⁻¹ b) (τ⁻¹ c) := by
    intro n τ g σ a b c
    have hs : ∀ x y, swap (τ⁻¹ x) (τ⁻¹ y) = τ⁻¹ * swap x y * τ := fun x y => by
      rw [swap_apply_apply, inv_inv]
    simp only [alternatingSum, hs]
    simp only [← cycleProd_comp_conj t ht τ g, mul_assoc, mul_inv_cancel_left]
  intro n
  induction n with
  | zero => exact fun _ _ a => a.elim0
  | succ n ih =>
    intro g σ a b c hab hbc hac
    rcases eq_or_ne n 2 with rfl | hn
    · set f : Fin 3 → Fin 3 := ![a, b, c] with hf
      have hinj : Function.Injective f := by
        intro x y h
        fin_cases x <;> fin_cases y <;> simp_all [eq_comm]
      set τ : Perm (Fin 3) := Equiv.ofBijective f ⟨hinj, Finite.injective_iff_surjective.1 hinj⟩
      have hτ : τ⁻¹ a = 0 ∧ τ⁻¹ b = 1 ∧ τ⁻¹ c = 2 := by
        refine ⟨?_, ?_, ?_⟩ <;> rw [Perm.inv_eq_iff_eq] <;> simp [τ, hf]
      rw [key τ, hτ.1, hτ.2.1, hτ.2.2]
      exact alternatingSum_three t ht h₃ _ _
    · have hsucc : ∀ (h : Fin (n + 1) → G) (π : Perm (Fin (n + 1))) (x y z : Fin n),
          x ≠ y → y ≠ z → x ≠ z →
          alternatingSum (cycleProd t h) π x.succ y.succ z.succ = 0 := by
        intro h π x y z hxy hyz hxz
        obtain ⟨⟨p, e⟩, rfl⟩ := decomposeFin.symm.surjective π
        have hs : ∀ x y : Fin n,
            swap x.succ y.succ = decomposeFin.symm ((0 : Fin (n + 1)), swap x y) := by
          intro x y
          refine Equiv.ext fun w => ?_
          induction w using Fin.cases with
          | zero => simp [swap_apply_of_ne_of_ne, (Fin.succ_ne_zero _).symm]
          | succ w => simp [(Fin.succ_injective n).map_swap]
        simp only [alternatingSum, hs, decomposeFin_symm_zero_mul]
        induction p using Fin.cases with
        | zero =>
          simp only [cycleProd_symm_zero, ← mul_sub, ← mul_add]
          exact mul_eq_zero_of_right _ (ih (Fin.tail h) e x y z hxy hyz hxz)
        | succ q =>
          simp only [cycleProd_symm_succ]
          exact ih _ e x y z hxy hyz hxz
      obtain ⟨d, hd⟩ : ∃ d, d ∉ ({a, b, c} : Finset (Fin (n + 1))) := by
        by_contra! hd
        have h := Finset.card_le_card (fun x _ => hd x : (Finset.univ : Finset (Fin (n + 1))) ⊆ _)
        have := (Finset.card_le_three (a := a) (b := b) (c := c))
        have h3 : 3 ≤ n + 1 := by
          have := Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩
          calc 3 = ({a, b, c} : Finset (Fin (n + 1))).card := this.symm
            _ ≤ _ := by simpa using Finset.card_le_univ ({a, b, c} : Finset (Fin (n + 1)))
        simp at h
        omega
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
      rw [key (swap 0 d)]
      obtain ⟨x, hx⟩ := Fin.exists_succ_eq.2
        (show (swap 0 d)⁻¹ a ≠ 0 by
          rw [swap_inv, Ne, swap_apply_eq_iff]
          simpa using Ne.symm hd.1)
      obtain ⟨y, hy⟩ := Fin.exists_succ_eq.2
        (show (swap 0 d)⁻¹ b ≠ 0 by
          rw [swap_inv, Ne, swap_apply_eq_iff]
          simpa using Ne.symm hd.2.1)
      obtain ⟨z, hz⟩ := Fin.exists_succ_eq.2
        (show (swap 0 d)⁻¹ c ≠ 0 by
          rw [swap_inv, Ne, swap_apply_eq_iff]
          simpa using Ne.symm hd.2.2)
      rw [← hx, ← hy, ← hz]
      refine hsucc _ _ _ _ _ ?_ ?_ ?_ <;> intro h <;> subst h
      · exact hab ((Equiv.injective _) (hx.symm.trans hy))
      · exact hbc ((Equiv.injective _) (hy.symm.trans hz))
      · exact hac ((Equiv.injective _) (hx.symm.trans hz))

end Alternating

end Canon.CharacterVariety.GroupSkein
