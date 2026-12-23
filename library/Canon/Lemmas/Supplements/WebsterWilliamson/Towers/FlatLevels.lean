import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.RingTheory.Valuation.ValuationRing

/-!
# Flat objects of a linear category

A module over the quotient of a principal ideal domain by `c ^ N` is flat, if for every
factorisation `x * y = c ^ N` the elements that `x` kills are the multiples of `y`. This makes sense
for the objects of an abelian category with coefficients. Over a valuation ring it is enough to have
it for the powers of `c`, and the condition passes to quotients by multiples.

## Main definition

* `Supplements.Towers.KillsMultiples a b V`: the elements of `V` that `a` kills are multiples
  of `b`.

## Main results

* `Supplements.Towers.killsMultiples_of_exact`
* `Supplements.Towers.killsMultiples_of_pow`
-/

open CategoryTheory Limits

noncomputable section

namespace Supplements.Towers

theorem natCast_pow_smul_id {R C : Type*} [CommRing R] [Category* C] [Preadditive C] [Linear R C]
    (c m : ℕ) (V : C) : (c : R) ^ m • 𝟙 V = c ^ m • 𝟙 V := by
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

variable {R : Type*} [CommRing R] {C : Type*} [Category* C] [Abelian C] [Linear R C]

/-- The elements of `V` that `a` kills are multiples of `b`, up to refinements. -/
def KillsMultiples (a b : R) (V : C) : Prop :=
  ∀ ⦃X : C⦄ (x : X ⟶ V), a • x = 0 → ∃ (Y : C) (q : Y ⟶ X) (_ : Epi q) (y : Y ⟶ V), q ≫ x = b • y

theorem killsMultiples_iff_exact {a b : R} {V : C} (h : (a * b) • 𝟙 V = 0) :
    KillsMultiples a b V ↔ ∃ h, (ShortComplex.mk (b • 𝟙 V) (a • 𝟙 V) h).Exact := by
  have h₀ : (b • 𝟙 V) ≫ (a • 𝟙 V) = 0 := by
    rw [Linear.comp_smul, Category.comp_id, smul_smul, h]
  rw [exists_prop_of_true h₀, ShortComplex.exact_iff_exact_up_to_refinements]
  refine forall_congr' fun X ↦ forall_congr' fun x ↦ ?_
  simp

/-- Elements that a divisor `x` of `c` kills, in a module over the ring modulo `c ^ N`. -/
theorem killsMultiples_of_mul_eq {c x y : R} {N : ℕ} (hN : 2 ≤ N) {V : C} (h₀ : c ^ N • 𝟙 V = 0)
    (h : KillsMultiples c (c ^ (N - 1)) V) (h' : KillsMultiples (c ^ (N - 1)) c V)
    (hxy : x * y = c) : KillsMultiples x (y * c ^ (N - 1)) V := by
  intro X u hu
  obtain ⟨X₁, q₁, _, s, hs⟩ := h u (by rw [← hxy, mul_comm, mul_smul, hu, smul_zero])
  obtain ⟨X₂, q₂, _, r, hr⟩ := h' (x • s) (by
    rw [smul_comm, ← hs, ← Linear.comp_smul, hu, comp_zero])
  obtain ⟨X₃, q₃, _, q, hq⟩ := h (q₂ ≫ s - y • r) (by
    rw [smul_sub, smul_comm c y r, ← hr, Linear.comp_smul, smul_smul, mul_comm y x, hxy, sub_self])
  refine ⟨X₃, q₃ ≫ q₂ ≫ q₁, inferInstance, q₃ ≫ r, ?_⟩
  have hq' : q₃ ≫ q₂ ≫ s = y • q₃ ≫ r + c ^ (N - 1) • q := by
    rw [← hq, Preadditive.comp_sub, Linear.comp_smul, add_sub_cancel]
  have hq'' : c ^ (N - 1) • c ^ (N - 1) • q = 0 := by
    rw [smul_smul, ← pow_add, show N - 1 + (N - 1) = N - 2 + N by lia, pow_add, mul_smul,
      ← Category.comp_id q, ← Linear.comp_smul, h₀, comp_zero, smul_zero]
  rw [Category.assoc, Category.assoc, hs, Linear.comp_smul, Linear.comp_smul, hq', smul_add, hq'',
    add_zero, smul_smul, mul_comm]

/-- The quotient of a flat module by `a` is flat, as a module over the ring modulo `a`. -/
theorem killsMultiples_of_exact {a c x y : R} (hxy : x * y = a) {V U : C} {p : V ⟶ U} [Epi p]
    {w : (a • 𝟙 V) ≫ p = 0} (hp : (ShortComplex.mk _ _ w).Exact) (h : KillsMultiples x (y * c) V) :
    KillsMultiples x y U := by
  intro X u hu
  obtain ⟨X₁, q₁, _, v, hv⟩ := surjective_up_to_refinements_of_epi p u
  obtain ⟨X₂, q₂, _, (t : X₂ ⟶ V), ht⟩ := hp.exact_up_to_refinements (x • v) (by
    rw [Linear.smul_comp, ← hv, ← Linear.comp_smul, hu, comp_zero])
  obtain ⟨X₃, q₃, _, s, hs⟩ := h (q₂ ≫ v - y • t) (by
    replace ht : q₂ ≫ (x • v) = t ≫ (a • 𝟙 V) := ht
    rw [smul_sub, ← Linear.comp_smul, ht, Linear.comp_smul, Category.comp_id, smul_smul, hxy,
      sub_self])
  refine ⟨X₃, q₃ ≫ q₂ ≫ q₁, inferInstance, (q₃ ≫ t + c • s) ≫ p, ?_⟩
  rw [Preadditive.comp_sub, sub_eq_iff_eq_add, Linear.comp_smul, mul_smul, ← smul_add,
    add_comm] at hs
  rw [Category.assoc, Category.assoc, hv, ← Linear.smul_comp, ← hs, Category.assoc, Category.assoc]

variable [IsDomain R] [ValuationRing R] {c : R} {N : ℕ}

/-- Let `V` be a module over `R / c ^ N` for a valuation ring `R`. If it satisfies the condition for
flatness for the powers of `c`, then it does so for all elements. -/
theorem killsMultiples_of_pow (hc : c ≠ 0) (hN : 2 ≤ N) {V : C} (h₀ : c ^ N • 𝟙 V = 0)
    (h : KillsMultiples c (c ^ (N - 1)) V) (h' : KillsMultiples (c ^ (N - 1)) c V) {x y : R}
    (hxy : x * y = c ^ N) : KillsMultiples x y V := by
  by_cases hu : IsUnit c
  · have : IsZero V := (IsZero.iff_id_eq_zero V).2 ((hu.pow N).smul_eq_zero.1 h₀)
    exact fun X u _ ↦ ⟨X, 𝟙 X, inferInstance, 0, this.eq_of_tgt _ _⟩
  have hcN : c ^ N = c * c ^ (N - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by lia)]
  obtain ⟨i, hi⟩ : ∃ i, ¬ c ^ i ∣ x := ⟨N + 1, fun h ↦ hu (isUnit_of_dvd_one
    ((mul_dvd_mul_iff_left (pow_ne_zero N hc)).1 (by
      rw [mul_one, ← pow_succ]
      exact h.trans ⟨y, hxy.symm⟩)))⟩
  induction i generalizing x y with
  | zero => exact absurd (one_dvd x) (by rwa [pow_zero] at hi)
  | succ i ih =>
    obtain ⟨x', rfl⟩ | ⟨z, hz⟩ := ValuationRing.dvd_total c x
    · have h₁ := ih (x := x') (y := c * y) (by rw [← hxy]; ring) fun hd ↦ hi (by
        rw [pow_succ']
        exact mul_dvd_mul_left c hd)
      intro X u hu
      obtain ⟨X₁, q₁, _, w, hw⟩ := h₁ (c • u) (by rwa [smul_smul, mul_comm])
      obtain ⟨X₂, q₂, _, r, hr⟩ := h (q₁ ≫ u - y • w) (by
        rw [smul_sub, ← Linear.comp_smul, hw, smul_smul, sub_self])
      refine ⟨X₂, q₂ ≫ q₁, inferInstance, q₂ ≫ w + x' • r, ?_⟩
      rw [Preadditive.comp_sub, Linear.comp_smul, sub_eq_iff_eq_add] at hr
      rw [Category.assoc, hr, smul_add, smul_smul, mul_comm y x', add_comm,
        mul_left_cancel₀ hc (((mul_assoc ..).symm.trans hxy).trans hcN)]
    · have : y = z * c ^ (N - 1) := mul_left_cancel₀ (a := x)
        (fun h ↦ pow_ne_zero N hc (by rw [← hxy, h, zero_mul]))
          (by rw [← mul_assoc, ← hz, hxy, hcN])
      rw [this]
      exact killsMultiples_of_mul_eq hN h₀ h h' hz.symm

end Supplements.Towers
