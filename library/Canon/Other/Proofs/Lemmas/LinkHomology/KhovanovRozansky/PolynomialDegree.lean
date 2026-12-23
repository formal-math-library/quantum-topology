import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Koszul
import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.Polynomials
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Finsupp.Weight

/-!
# Degrees of the polynomials of the edge factorizations

Variables have degree two. The entries of the factorizations at a crossing and of `χ₀`, `χ₁` are
homogeneous, and so is the sign of a Koszul complex.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open MvPolynomial

section Polynomial

variable {σ : Type*}

/-- Every monomial has degree `d`, a variable having degree `2`. -/
def HasDegree (p : MvPolynomial σ ℚ) (d : ℤ) : Prop :=
  ∀ m, p.coeff m ≠ 0 → 2 * (m.degree : ℤ) = d

lemma HasDegree.zero (d : ℤ) : HasDegree (0 : MvPolynomial σ ℚ) d :=
  fun m h => absurd (coeff_zero m) h

lemma HasDegree.add {p q : MvPolynomial σ ℚ} {d : ℤ} (hp : HasDegree p d) (hq : HasDegree q d) :
    HasDegree (p + q) d := fun m h => by
  by_cases h' : p.coeff m = 0
  · exact hq m (by simpa [h'] using h)
  · exact hp m h'

lemma HasDegree.neg {p : MvPolynomial σ ℚ} {d : ℤ} (hp : HasDegree p d) : HasDegree (-p) d :=
  fun m h => hp m fun h0 =>
  h (((MvPolynomial.lcoeff ℚ m).map_neg p).trans (by simpa using h0))

lemma HasDegree.sub {p q : MvPolynomial σ ℚ} {d : ℤ} (hp : HasDegree p d) (hq : HasDegree q d) :
    HasDegree (p - q) d := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg

lemma HasDegree.mul {p q : MvPolynomial σ ℚ} {d e : ℤ} (hp : HasDegree p d) (hq : HasDegree q e) :
    HasDegree (p * q) (d + e) := fun m h => by
  classical
  rw [coeff_mul] at h
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [← Finset.mem_antidiagonal.1 hx, map_add, Nat.cast_add, mul_add,
    hp _ (left_ne_zero_of_mul hne), hq _ (right_ne_zero_of_mul hne)]

lemma HasDegree.congr {p : MvPolynomial σ ℚ} {d e : ℤ} (hp : HasDegree p d) (h : d = e) :
    HasDegree p e :=
  h ▸ hp

lemma HasDegree.one : HasDegree (1 : MvPolynomial σ ℚ) 0 := fun m h => by
  classical
  rw [coeff_one] at h
  split at h
  · next hm => simp [← hm]
  · exact absurd rfl h

lemma HasDegree.two : HasDegree (2 : MvPolynomial σ ℚ) 0 := by
  rw [← one_add_one_eq_two]
  exact HasDegree.one.add HasDegree.one

lemma HasDegree.var (i : σ) : HasDegree (X i : MvPolynomial σ ℚ) 2 := fun m h => by
  classical
  rw [coeff_X] at h
  split at h
  · next hm => simp [← hm]
  · exact absurd rfl h

lemma HasDegree.pow {p : MvPolynomial σ ℚ} {d : ℤ} (hp : HasDegree p d) :
    ∀ k : ℕ, HasDegree (p ^ k) (k * d)
  | 0 => by simpa using HasDegree.one
  | k + 1 => by
    rw [pow_succ]
    exact ((hp.pow k).mul hp).congr (by push_cast; ring)

lemma HasDegree.sum {ι : Type*} (t : Finset ι) {f : ι → MvPolynomial σ ℚ} {d : ℤ}
    (h : ∀ i ∈ t, HasDegree (f i) d) : HasDegree (∑ i ∈ t, f i) d :=
  Finset.sum_induction f (HasDegree · d) (fun _ _ => HasDegree.add) (HasDegree.zero d) h

variable {s t p q : MvPolynomial σ ℚ} (hs : HasDegree s 2) (ht : HasDegree t 2)
  (hp : HasDegree p 4) (hq : HasDegree q 4)

include hs hp in
lemma hasDegree_powerSum : ∀ m : ℕ, HasDegree (powerSum s p m) (2 * m)
  | 0 => by simpa [powerSum] using HasDegree.two
  | 1 => by simpa [powerSum] using hs
  | m + 2 => by
    rw [powerSum]
    exact ((hs.mul (hasDegree_powerSum (m + 1))).congr (by push_cast; ring)).sub
      ((hp.mul (hasDegree_powerSum m)).congr (by push_cast; ring))

include hs ht hp in
lemma hasDegree_powerSumDiffSum : ∀ m : ℕ, HasDegree (powerSumDiffSum s t p m) (2 * m - 2)
  | 0 => by simpa [powerSumDiffSum] using HasDegree.zero (-2)
  | 1 => by simpa [powerSumDiffSum] using HasDegree.one
  | m + 2 => by
    rw [powerSumDiffSum]
    exact (((hasDegree_powerSum hs hp (m + 1)).congr (by push_cast; ring)).add
      ((ht.mul (hasDegree_powerSumDiffSum (m + 1))).congr (by push_cast; ring))).sub
      ((hp.mul (hasDegree_powerSumDiffSum m)).congr (by push_cast; ring))

include ht hp hq in
lemma hasDegree_powerSumDiffProd : ∀ m : ℕ, HasDegree (powerSumDiffProd t p q m) (2 * m - 4)
  | 0 => by simpa [powerSumDiffProd] using HasDegree.zero (-4)
  | 1 => by simpa [powerSumDiffProd] using HasDegree.zero (-2)
  | m + 2 => by
    rw [powerSumDiffProd]
    exact (((ht.mul (hasDegree_powerSumDiffProd (m + 1))).congr (by push_cast; ring)).sub
      ((hasDegree_powerSum ht hp m).congr (by push_cast; ring))).sub
      ((hq.mul (hasDegree_powerSumDiffProd m)).congr (by push_cast; ring))

variable {x₁ x₂ x₃ x₄ : MvPolynomial σ ℚ} (h₁ : HasDegree x₁ 2) (h₂ : HasDegree x₂ 2)
  (h₃ : HasDegree x₃ 2) (h₄ : HasDegree x₄ 2)

include h₁ h₂ in
lemma hasDegree_arcPolynomial (n : ℕ) : HasDegree (arcPolynomial n x₁ x₂) (2 * n) :=
  HasDegree.sum _ fun k hk => ((h₁.pow k).mul (h₂.pow (n - k))).congr (by
    have := Finset.mem_range.1 hk
    omega)

include h₁ h₂ h₃ h₄ in
lemma hasDegree_crossCoeff : ∀ m : ℕ, HasDegree (crossCoeff x₁ x₂ x₃ x₄ m) (2 * m - 4)
  | 0 => by simpa [crossCoeff] using HasDegree.zero (-4)
  | 1 => by simpa [crossCoeff] using HasDegree.zero (-2)
  | m + 2 => by
    rw [crossCoeff]
    exact ((((h₃.add h₄).mul (hasDegree_crossCoeff (m + 1))).congr (by push_cast; ring)).sub
        (((h₃.mul h₄).mul (hasDegree_crossCoeff m)).congr (by push_cast; ring))
      |>.sub ((h₂.pow m).congr (by push_cast; ring))).add
      (((h₁.sub h₃).mul (hasDegree_powerSumDiffSum (h₁.add h₂) (h₃.add h₄)
        ((h₁.mul h₂).congr rfl) m)).congr (by push_cast; ring))

end Polynomial

lemma hasDegree_koszulSign {m : ℕ} {σ : Type*} (S : Finset (Fin m)) (i : Fin m) :
    HasDegree (koszulSign S i : MvPolynomial σ ℚ) 0 :=
  (HasDegree.one.neg.pow _).congr (by ring)

end Canon.LinkHomology.KhovanovRozansky
