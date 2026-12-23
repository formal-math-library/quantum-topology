import Canon.Other.Proofs.Lemmas.LinearAlgebra.BandedFamily
import Canon.Other.Proofs.Lemmas.QuantumGroup.IdempotentedCommutation
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-!
# Quantum terms in the coordinates of a lattice

An affine form is an integer with an integer linear form in the coordinates. A quantum term is a
product of a power of `A` with an affine exponent and of quantum integers `[f]` at `A ^ 2` of affine
arguments, over a product of the same kind. Sums of quantum terms are the coefficients of banded
operators.

## Main definitions

* `Canon.AffineForm`, `Canon.AffineForm.eval`;
* `Canon.QuantumTerm`, `Canon.QuantumTerm.eval`, `Canon.QuantumTerm.evalList`.

## Main results

* `Canon.QuantumTerm.exists_bandedFamily`
-/

noncomputable section

open MvPolynomial Finset

namespace Canon

/-- An affine form in the lattice coordinates: a constant and the coefficients. -/
abbrev AffineForm (ι : Type*) := ℤ × (ι → ℤ)

namespace AffineForm

variable {ι : Type*} [Fintype ι]

/-- The value of an affine form at a point. -/
def eval (σ : ι → ℤ) : AffineForm ι →+ ℤ where
  toFun f := f.1 + ∑ i, f.2 i * σ i
  map_zero' := by simp
  map_add' f g := by simp [add_mul, sum_add_distrib]; ring

theorem eval_apply (σ : ι → ℤ) (f : AffineForm ι) : eval σ f = f.1 + ∑ i, f.2 i * σ i := rfl

omit [Fintype ι] in
/-- The constant form. -/
def ofInt (c : ℤ) : AffineForm ι := (c, 0)

@[simp] theorem eval_ofInt (σ : ι → ℤ) (c : ℤ) : eval σ (ofInt c) = c := by
  simp [eval_apply, ofInt]

/-- A coordinate as a form. -/
def coord [DecidableEq ι] (i : ι) : AffineForm ι := (0, Pi.single i 1)

@[simp] theorem eval_coord [DecidableEq ι] (σ : ι → ℤ) (i : ι) : eval σ (coord i) = σ i := by
  simp [eval_apply, coord, Pi.single_apply, ite_mul]

end AffineForm

/-- A monomial `c A^e [u₁]⋯[uₖ] / ([d₁]⋯[dₗ])` with affine exponent and arguments. -/
structure QuantumTerm (ι : Type*) where
  /-- The integral factor. -/
  scalar : ℤ
  /-- The exponent of `A`. -/
  exp : AffineForm ι
  /-- The arguments above. -/
  up : List (AffineForm ι)
  /-- The arguments below. -/
  down : List (AffineForm ι)

namespace QuantumTerm

variable {ι : Type*} [Fintype ι] {K : Type*} [Field K]

/-- The product of the quantum integers of a list of forms. -/
def qProduct (A : Kˣ) (σ : ι → ℤ) (l : List (AffineForm ι)) : K :=
  (l.map fun f => qInt (A ^ 2) (AffineForm.eval σ f)).prod

/-- The value of a term at a parameter and a point. -/
def eval (A : Kˣ) (σ : ι → ℤ) (u : QuantumTerm ι) : K :=
  u.scalar * ((A ^ AffineForm.eval σ u.exp : Kˣ) : K) * qProduct A σ u.up / qProduct A σ u.down

/-- The value of a sum of terms. -/
def evalList (A : Kˣ) (σ : ι → ℤ) (l : List (QuantumTerm ι)) : K :=
  (l.map (eval A σ)).sum

/-- The arguments below lie strictly between `0` and `r`. -/
def IsRegularAt (r : ℕ) (σ : ι → ℤ) (u : QuantumTerm ι) : Prop :=
  ∀ f ∈ u.down, 0 < AffineForm.eval σ f ∧ AffineForm.eval σ f < r

instance : Mul (QuantumTerm ι) where
  mul u v := ⟨u.scalar * v.scalar, u.exp + v.exp, u.up ++ v.up, u.down ++ v.down⟩

theorem eval_mul (A : Kˣ) (σ : ι → ℤ) (u v : QuantumTerm ι) :
    eval A σ (u * v) = eval A σ u * eval A σ v := by
  show ((u.scalar * v.scalar : ℤ) : K) * ((A ^ AffineForm.eval σ (u.exp + v.exp) : Kˣ) : K) *
    qProduct A σ (u.up ++ v.up) /
    qProduct A σ (u.down ++ v.down) = _
  simp only [eval, qProduct, List.map_append, List.prod_append, Int.cast_mul, map_add, zpow_add,
    Units.val_mul, div_mul_div_comm]
  congr 1
  ring

theorem IsRegularAt.mul {r : ℕ} {σ : ι → ℤ} {u v : QuantumTerm ι} (hu : IsRegularAt r σ u)
    (hv : IsRegularAt r σ v) : IsRegularAt r σ (u * v) := fun f hf =>
  (List.mem_append.1 hf).elim (hu f) (hv f)

/-! ### Terms as banded coefficients -/

/-- The numerator of a Laurent monomial `A ^ f`. -/
def powNum (f : AffineForm ι) : MvPolynomial (Option ι) ℂ :=
  X none ^ f.1.toNat * ∏ i, X (some i) ^ (f.2 i).toNat

variable [Algebra ℂ K]

theorem aeval_powNum_neg_mul (A : Kˣ) (σ : ι → ℤ) (f : AffineForm ι) :
    aeval (BandedFamily.point (A : K) σ) (powNum (-f)) * ((A ^ AffineForm.eval σ f : Kˣ) : K) =
      aeval (BandedFamily.point (A : K) σ) (powNum f) := by
  have h : ∀ g : AffineForm ι, aeval (BandedFamily.point (A : K) σ) (powNum g) =
      ((A ^ ((g.1.toNat : ℤ) + ∑ i, ((g.2 i).toNat : ℤ) * σ i) : Kˣ) : K) := fun g => by
    have hs : ∀ s : Finset ι, ((A ^ (∑ i ∈ s, ((g.2 i).toNat : ℤ) * σ i) : Kˣ) : K) =
        ∏ i ∈ s, ((A : K) ^ σ i) ^ (g.2 i).toNat := fun s => by
      classical
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [sum_insert ha, prod_insert ha, zpow_add, Units.val_mul, ih, mul_comm _ (σ a), zpow_mul,
          zpow_natCast, Units.val_pow_eq_pow_val, Units.val_zpow_eq_zpow_val]
    rw [powNum, map_mul, map_pow, map_prod, zpow_add, zpow_natCast, Units.val_mul,
      Units.val_pow_eq_pow_val, hs]
    simp [BandedFamily.point]
  rw [h, h, ← Units.val_mul, ← zpow_add]
  congr 2
  simp only [AffineForm.eval_apply, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, add_add_add_comm,
    ← sum_add_distrib, ← add_mul]
  congr 1
  · omega
  · exact sum_congr rfl fun i _ => by congr 1; omega

theorem aeval_powNum_ne_zero (A : Kˣ) (σ : ι → ℤ) (f : AffineForm ι) :
    aeval (BandedFamily.point (A : K) σ) (powNum f) ≠ 0 := by
  simp [powNum, BandedFamily.point, prod_ne_zero_iff, zpow_ne_zero]

/-- A value that is a quotient of two polynomials in `A` and the powers `A ^ σ i`. -/
def IsQuotient (p : MvPolynomial (Option ι) ℂ × MvPolynomial (Option ι) ℂ) (A : Kˣ) (σ : ι → ℤ)
    (x : K) : Prop :=
  aeval (BandedFamily.point (A : K) σ) p.2 ≠ 0 ∧
    x * aeval (BandedFamily.point (A : K) σ) p.2 = aeval (BandedFamily.point (A : K) σ) p.1

/-- The quotient of polynomials of `(A² - A⁻²) [f]`. -/
def bracketQuotient (f : AffineForm ι) :
    MvPolynomial (Option ι) ℂ × MvPolynomial (Option ι) ℂ :=
  (powNum (f + f) * powNum (f + f) - powNum (-(f + f)) * powNum (-(f + f)),
    powNum (f + f) * powNum (-(f + f)))

theorem isQuotient_bracketQuotient (A : Kˣ) (σ : ι → ℤ) (f : AffineForm ι) :
    IsQuotient (bracketQuotient f) A σ
      (((A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) * qInt (A ^ 2) (AffineForm.eval σ f)) := by
  have h₁ := aeval_powNum_neg_mul (K := K) A σ (f + f)
  have h₂ := aeval_powNum_neg_mul (K := K) A σ (-(f + f))
  rw [neg_neg] at h₂
  have e : ((A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) * qInt (A ^ 2) (AffineForm.eval σ f) =
      ((A ^ AffineForm.eval σ (f + f) : Kˣ) : K) -
        ((A ^ AffineForm.eval σ (-(f + f)) : Kˣ) : K) := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, inv_pow, sub_inv_mul_qInt,
      ← zpow_natCast A 2, ← zpow_mul, ← zpow_mul]
    simp only [map_neg, map_add]
    ring_nf
  rw [e]
  refine ⟨?_, ?_⟩
  · simp only [bracketQuotient, map_mul]
    exact mul_ne_zero (aeval_powNum_ne_zero A σ _) (aeval_powNum_ne_zero A σ _)
  · simp only [bracketQuotient, map_mul, map_sub, sub_mul]
    linear_combination (aeval (BandedFamily.point (A : K) σ) (powNum (f + f))) * h₁ -
      (aeval (BandedFamily.point (A : K) σ) (powNum (-(f + f)))) * h₂

/-- The quotient of polynomials of a term. -/
def quotient (u : QuantumTerm ι) : MvPolynomial (Option ι) ℂ × MvPolynomial (Option ι) ℂ :=
  (C (u.scalar : ℂ) * powNum u.exp * (u.up.map fun f => (bracketQuotient f).1).prod *
      (u.down.map fun f => (bracketQuotient f).2).prod *
      (bracketQuotient (AffineForm.ofInt (1 : ℤ) : AffineForm ι)).1 ^ u.down.length *
      (bracketQuotient (AffineForm.ofInt (1 : ℤ) : AffineForm ι)).2 ^ u.up.length,
    powNum (-u.exp) * (u.up.map fun f => (bracketQuotient f).2).prod *
      (u.down.map fun f => (bracketQuotient f).1).prod *
      (bracketQuotient (AffineForm.ofInt (1 : ℤ) : AffineForm ι)).2 ^ u.down.length *
      (bracketQuotient (AffineForm.ofInt (1 : ℤ) : AffineForm ι)).1 ^ u.up.length)

theorem isQuotient_quotient {A : Kˣ} (hA : (A : K) ^ 4 ≠ 1) (σ : ι → ℤ) {u : QuantumTerm ι}
    (h : ∀ f ∈ u.down, qInt (A ^ 2) (AffineForm.eval σ f) ≠ 0) :
    IsQuotient u.quotient A σ (eval A σ u) := by
  set η : K := (A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2 with hη
  have hη0 : η ≠ 0 := fun h0 => hA (by
    have h1 := sub_eq_zero.1 h0
    calc (A : K) ^ 4 = (A : K) ^ 2 * (A : K) ^ 2 := by ring
      _ = (A : K) ^ 2 * ((A⁻¹ : Kˣ) : K) ^ 2 := by rw [← h1]
      _ = 1 := by rw [← mul_pow, Units.mul_inv, one_pow])
  set ev := aeval (R := ℂ) (BandedFamily.point (A : K) σ) with hev
  have b := fun f => isQuotient_bracketQuotient (K := K) A σ f
  have b₁ : η * ev (bracketQuotient (AffineForm.ofInt (1 : ℤ) : AffineForm ι)).2 =
      ev (bracketQuotient (AffineForm.ofInt (1 : ℤ) : AffineForm ι)).1 := by
    have := (b (AffineForm.ofInt 1)).2
    rwa [AffineForm.eval_ofInt, show qInt (A ^ 2) 1 = (1 : K) by simp [qInt, qNat], mul_one] at this
  have hn : ∀ f, ev (bracketQuotient f).2 ≠ 0 := fun f => (b f).1
  have hl : ∀ l : List (AffineForm ι), η ^ l.length * qProduct A σ l *
      ev (l.map fun f => (bracketQuotient f).2).prod =
        ev (l.map fun f => (bracketQuotient f).1).prod := fun l => by
    induction l with
    | nil => simp [qProduct]
    | cons f l ih =>
      simp only [qProduct, List.map_cons, List.prod_cons, List.length_cons, map_mul] at ih ⊢
      rw [← (b f).2, ← ih]
      ring
  have hn' : ∀ l : List (AffineForm ι), ev (l.map fun f => (bracketQuotient f).2).prod ≠ 0 :=
    fun l => by
      induction l with
      | nil => simp
      | cons f l ih =>
        simp only [List.map_cons, List.prod_cons, map_mul]
        exact mul_ne_zero (hn f) ih
  have hd : qProduct A σ u.down ≠ 0 := by
    simpa [qProduct, List.prod_eq_zero_iff] using h
  have hden : ev u.quotient.2 ≠ 0 := by
    simp only [quotient, map_mul, map_pow, ← hl u.down, ← b₁]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ (hn' _)) ?_) ?_) ?_
    · exact aeval_powNum_ne_zero A σ _
    · exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hη0) hd) (hn' _)
    · exact pow_ne_zero _ (hn _)
    · exact pow_ne_zero _ (mul_ne_zero hη0 (hn _))
  refine ⟨hden, ?_⟩
  have he := aeval_powNum_neg_mul (K := K) A σ u.exp
  rw [← hev] at he
  simp only [quotient, map_mul, map_pow, eval, map_intCast]
  rw [← hev]
  simp only [mul_pow, ← hl u.down, ← hl u.up, ← b₁, ← he]
  field_simp

/-- Sums of quantum terms are the coefficients of a banded family: away from `A ^ 4 = 1` and
from the zeros of the denominators. -/
theorem exists_bandedFamily {κ : Type*} [Fintype κ] (shifts : Finset (ι → ℤ))
    (c : (ι → ℤ) → κ → κ → List (QuantumTerm ι)) :
    ∃ T : BandedFamily ι κ, T.shifts = shifts ∧
      ∀ (K : Type) [Field K] [Algebra ℂ K] (A : Kˣ) (σ : ι → ℤ), (A : K) ^ 4 ≠ 1 →
        (∀ s ∈ shifts, ∀ l l', ∀ u ∈ c s l l', ∀ f ∈ u.down,
          qInt (A ^ 2) (AffineForm.eval σ f) ≠ 0) →
        aeval (BandedFamily.point (A : K) σ) T.den ≠ 0 ∧
          ∀ s ∈ shifts, ∀ l l', T.coeff (A : K) σ s l l' = evalList A σ (c s l l') := by
  classical
  let Q : List (QuantumTerm ι) → MvPolynomial (Option ι) ℂ × MvPolynomial (Option ι) ℂ :=
    fun l => l.foldr (fun u p => (u.quotient.1 * p.2 + p.1 * u.quotient.2, u.quotient.2 * p.2))
      (0, 1)
  let D := shifts ×ˢ (univ : Finset κ) ×ˢ (univ : Finset κ)
  refine ⟨⟨shifts, fun s l l' => (Q (c s l l')).1 *
      ∏ d ∈ D.erase (s, l, l'), (Q (c d.1 d.2.1 d.2.2)).2,
      ∏ d ∈ D, (Q (c d.1 d.2.1 d.2.2)).2⟩, rfl, fun K _ _ A σ hA hreg => ?_⟩
  have hQ : ∀ l : List (QuantumTerm ι), (∀ u ∈ l, ∀ f ∈ u.down,
      qInt (A ^ 2) (AffineForm.eval σ f) ≠ 0) → IsQuotient (Q l) A σ (evalList A σ l) := fun l => by
    induction l with
    | nil => exact fun _ => ⟨by simp [Q], by simp [Q, evalList]⟩
    | cons u l ih =>
      intro hl
      obtain ⟨h₁, h₂⟩ := isQuotient_quotient hA σ (hl u (List.mem_cons_self ..))
      obtain ⟨h₃, h₄⟩ := ih fun v hv => hl v (List.mem_cons_of_mem _ hv)
      refine ⟨by simpa [Q] using mul_ne_zero h₁ h₃, ?_⟩
      simp only [Q, List.foldr_cons, evalList, List.map_cons, List.sum_cons, map_mul, map_add]
      simp only [Q, evalList] at h₄
      rw [← h₂, ← h₄]
      ring
  have hd : ∀ d ∈ D, IsQuotient (Q (c d.1 d.2.1 d.2.2)) A σ (evalList A σ (c d.1 d.2.1 d.2.2)) :=
    fun d hd => hQ _ (hreg _ (mem_product.1 hd).1 _ _)
  refine ⟨by simpa [map_prod, prod_ne_zero_iff] using fun d h => (hd d h).1, fun s hs l l' => ?_⟩
  have hm : (s, l, l') ∈ D := by simp [D, hs]
  simp only [BandedFamily.coeff, map_prod, map_mul]
  rw [← mul_prod_erase D _ hm, ← (hd _ hm).2, mul_assoc, mul_div_assoc, div_self, mul_one]
  exact mul_ne_zero (hd _ hm).1 (prod_ne_zero_iff.2 fun d h => (hd d (mem_of_mem_erase h)).1)

end QuantumTerm

end Canon

end
