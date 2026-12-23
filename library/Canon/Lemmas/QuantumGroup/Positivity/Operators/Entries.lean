import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Fintype.Prod

/-!
# The entries of a layout of coloured variables

A layout puts coloured variables at places.  Its entries are the pairs `(x, y)` of colours
`i < k` with `y` placed before `x`; with multiplicities `a i k` they give the products
`∏ (t + X y - X x)` and, at `t = 0`, `∏ (X y - X x)`.  Distinct entries give distinct prime
factors, so divisibility between such products can be cancelled.

* `QuantumGroup.PositivityRoute.entries`: the entries.
* `QuantumGroup.PositivityRoute.lineProduct`: the product in `t`.
* `QuantumGroup.PositivityRoute.rootProduct`: the product of the roots of a set of pairs.
* `QuantumGroup.PositivityRoute.rootProduct_dvd_cancel`: the cancellation.
-/

open MvPolynomial

noncomputable section

namespace QuantumGroup.PositivityRoute

variable {R σ J L : Type*} [CommRing R] [IsDomain R] [Fintype σ] [LinearOrder J] [LinearOrder L]
  (c : σ → J) (a : J → J → ℕ)

/-- The entries of the layout `p`: the pairs `(x, y)` of colours `i < k` with `y` before `x`. -/
def entries (p : σ → L) : Finset (σ × σ) :=
  Finset.univ.filter fun z => c z.1 < c z.2 ∧ p z.2 < p z.1

omit [IsDomain R] in
variable {c} in
theorem mem_entries {p : σ → L} {z : σ × σ} :
    z ∈ entries c p ↔ c z.1 < c z.2 ∧ p z.2 < p z.1 := by
  simp [entries]

/-- The product of the roots `X y - X x` of a set of pairs, with multiplicities. -/
def rootProduct (Z : Finset (σ × σ)) : MvPolynomial σ R :=
  ∏ z ∈ Z, (X z.2 - X z.1) ^ a (c z.1) (c z.2)

/-- The product of the factors `t + X y - X x` of a set of pairs, with multiplicities. -/
def lineProduct (Z : Finset (σ × σ)) : Polynomial (MvPolynomial σ R) :=
  ∏ z ∈ Z, (Polynomial.X + Polynomial.C (X z.2 - X z.1)) ^ a (c z.1) (c z.2)

omit [IsDomain R] [Fintype σ] [LinearOrder J] in
/-- At `t = 0` the product in `t` is the product of the roots. -/
theorem coeff_zero_lineProduct (Z : Finset (σ × σ)) :
    (lineProduct (R := R) c a Z).coeff 0 = rootProduct c a Z := by
  rw [lineProduct, rootProduct, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
  simp

omit [IsDomain R] [Fintype σ] [LinearOrder J] in
/-- Adding the factors of the missing pairs to the product of `Z'` gives a multiple of the product
of `Z`. -/
theorem lineProduct_dvd_mul [DecidableEq σ] (Z Z' : Finset (σ × σ)) :
    lineProduct (R := R) c a Z ∣ lineProduct c a (Z \ Z') * lineProduct c a Z' := by
  rw [lineProduct, lineProduct, lineProduct,
    ← Finset.prod_sdiff (Finset.inter_subset_left (s₁ := Z) (s₂ := Z')),
    Finset.sdiff_inter_self_left]
  exact mul_dvd_mul_left _ (Finset.prod_dvd_prod_of_subset _ _ _ Finset.inter_subset_right)

omit [IsDomain R] [Fintype σ] [LinearOrder J] in
/-- A permutation preserving the colours carries the product of a set of pairs to the product of
its image. -/
theorem map_rename_lineProduct (u : Equiv.Perm σ) (hu : ∀ x, c (u x) = c x)
    (Z : Finset (σ × σ)) :
    (lineProduct (R := R) c a Z).map (rename (R := R) u).toRingHom =
      lineProduct c a (Z.map (u.prodCongr u).toEmbedding) := by
  simp [lineProduct, Polynomial.map_prod, hu]

omit [IsDomain R] [Fintype σ] [LinearOrder J] in
/-- The product of the roots of a set of pairs is homogeneous of degree the number of pairs, with
multiplicities. -/
theorem rootProduct_isHomogeneous (Z : Finset (σ × σ)) :
    (rootProduct (R := R) c a Z).IsHomogeneous (∑ z ∈ Z, a (c z.1) (c z.2)) := by
  refine IsHomogeneous.prod _ _ _ fun z _ => ?_
  simpa using ((isHomogeneous_X R z.2).sub (isHomogeneous_X R z.1)).pow (a (c z.1) (c z.2))

omit [IsDomain R] [LinearOrder J] [Fintype σ] in
/-- A permutation preserving the colours carries the roots of a set of pairs to the roots of
its image. -/
theorem rename_rootProduct [DecidableEq σ] (u : Equiv.Perm σ) (hu : ∀ x, c (u x) = c x)
    (Z : Finset (σ × σ)) :
    rename u (rootProduct (R := R) c a Z) =
      rootProduct c a (Z.map (u.prodCongr u).toEmbedding) := by
  simp [rootProduct, map_prod, hu]

/-- The entries of a layout moved by a colour preserving permutation. -/
theorem map_entries (u : Equiv.Perm σ) (hu : ∀ x, c (u x) = c x) (p : σ → L) :
    (entries c p).map (u.prodCongr u).toEmbedding = entries c (p ∘ u.symm) := by
  ext ⟨x, y⟩
  have h : ∀ x, c (u.symm x) = c x := fun x => by conv_rhs => rw [← u.apply_symm_apply x, hu]
  simp [mem_entries, Finset.mem_map_equiv, h]

variable [DecidableEq σ]

omit [IsDomain R] [Fintype σ] in
/-- The roots of different entries are prime and none divides another. -/
theorem not_sub_dvd_sub [Nontrivial R] {x y z w : σ} (hxy : c x < c y) (hzw : c z < c w)
    (h : (z, w) ≠ (x, y)) : ¬(X y - X x : MvPolynomial σ R) ∣ X w - X z := by
  intro hd
  have hz0 : z ≠ w := fun e => absurd (congrArg c e) hzw.ne
  obtain ⟨v, hv, hv1, hv2⟩ : ∃ v, (v = z ∨ v = w) ∧ v ≠ x ∧ v ≠ y := by
    by_contra hc
    simp only [not_exists, not_and, not_not] at hc
    have hz := hc z (Or.inl rfl)
    have hw := hc w (Or.inr rfl)
    rcases eq_or_ne z x with rfl | hzx
    · exact h (by rw [hw (Ne.symm hz0)])
    · obtain rfl := hz hzx
      by_cases hwx : w = x
      · subst hwx; exact absurd hxy (not_lt.2 hzw.le)
      · exact hz0 (hw hwx).symm
  let f : σ → R := fun u => if u = v then 1 else 0
  have h' := map_dvd (MvPolynomial.eval f) hd
  rw [map_sub, map_sub, eval_X, eval_X, eval_X, eval_X] at h'
  simp only [f, if_neg hv1.symm, if_neg hv2.symm, sub_zero, zero_dvd_iff] at h'
  rcases hv with rfl | rfl
  · simp [Ne.symm hz0] at h'
  · simp [hz0] at h'

omit [Fintype σ] in
/-- A difference of two distinct variables is prime. -/
theorem prime_X_sub_X {x y : σ} (hxy : x ≠ y) : Prime (X y - X x : MvPolynomial σ R) := by
  let f : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
    aeval (fun v => if v = x then X y - X x else X v)
  have hf : f.comp f = AlgHom.id R _ := MvPolynomial.algHom_ext fun v => by
    by_cases hv : v = x
    · subst hv; simp [f, hxy.symm]
    · simp [f, hv]
  let e : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R := AlgEquiv.ofAlgHom f f hf hf
  have h : e (X x) = X y - X x := by simp [e, f]
  rw [← h, MulEquiv.prime_iff]
  exact X_prime

omit [Fintype σ] in
/-- Roots of entries outside `Z'` can be cancelled from a multiple of the roots of `Z'`. -/
theorem rootProduct_dvd_cancel {Z Z' : Finset (σ × σ)} (hZ : ∀ z ∈ Z, c z.1 < c z.2)
    (hZ' : ∀ z ∈ Z', c z.1 < c z.2) {P : MvPolynomial σ R}
    (h : rootProduct c a Z ∣ P * rootProduct c a Z') : rootProduct c a (Z \ Z') ∣ P := by
  rw [rootProduct, ← Finset.prod_sdiff (Finset.inter_subset_left (s₁ := Z) (s₂ := Z')),
    Finset.sdiff_inter_self_left] at h
  rw [rootProduct, ← Finset.prod_sdiff (Finset.inter_subset_right (s₁ := Z) (s₂ := Z')),
    ← mul_assoc] at h
  have hne : ∏ z ∈ Z ∩ Z', (X z.2 - X z.1 : MvPolynomial σ R) ^ a (c z.1) (c z.2) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun z hz => pow_ne_zero _
      (prime_X_sub_X (R := R) fun e => absurd (congrArg c e)
        (hZ z (Finset.mem_inter.1 hz).1).ne).ne_zero
  rw [mul_dvd_mul_iff_right hne] at h
  rw [rootProduct]
  have hprime : ∀ z ∈ Z \ Z', Prime (X z.2 - X z.1 : MvPolynomial σ R) := fun z hz =>
    prime_X_sub_X fun e => absurd (congrArg c e) (hZ z (Finset.mem_sdiff.1 hz).1).ne
  have hnd : ∀ z ∈ Z \ Z', ¬(X z.2 - X z.1 : MvPolynomial σ R) ∣
      ∏ w ∈ Z' \ (Z ∩ Z'), (X w.2 - X w.1) ^ a (c w.1) (c w.2) := fun z hz hd => by
    obtain ⟨w, hw, hd⟩ := (hprime z hz).exists_mem_finset_dvd hd
    refine not_sub_dvd_sub c (hZ z (Finset.mem_sdiff.1 hz).1) (hZ' w (Finset.mem_sdiff.1 hw).1)
      (fun e => (Finset.mem_sdiff.1 hz).2 ?_) ((hprime z hz).dvd_of_dvd_pow hd)
    obtain rfl : w = z := e
    exact (Finset.mem_sdiff.1 hw).1
  generalize ∏ w ∈ Z' \ (Z ∩ Z'), (X w.2 - X w.1 : MvPolynomial σ R) ^ a (c w.1) (c w.2) = Q
    at h hnd
  have key : ∀ T : Finset (σ × σ), T ⊆ Z \ Z' → ∀ P : MvPolynomial σ R,
      (∏ z ∈ T, (X z.2 - X z.1 : MvPolynomial σ R) ^ a (c z.1) (c z.2)) ∣ P * Q →
        (∏ z ∈ T, (X z.2 - X z.1 : MvPolynomial σ R) ^ a (c z.1) (c z.2)) ∣ P := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert z T hz ih =>
      intro hT P hd
      rw [Finset.prod_insert hz] at hd ⊢
      have hzm := hT (Finset.mem_insert_self z T)
      obtain ⟨P', rfl⟩ := (hprime z hzm).pow_dvd_of_dvd_mul_right _ (hnd z hzm)
        (dvd_of_mul_right_dvd hd)
      rw [mul_assoc, mul_dvd_mul_iff_left (pow_ne_zero _ (hprime z hzm).ne_zero)] at hd
      exact mul_dvd_mul_left _ (ih (fun y hy => hT (Finset.mem_insert_of_mem hy)) P' hd)
  exact key _ subset_rfl P h

end QuantumGroup.PositivityRoute

end
