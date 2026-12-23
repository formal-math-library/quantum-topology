import Canon.Lemmas.Soergel.Rasmussen.Balanced
import Canon.Lemmas.Soergel.RouquierModel

/-!
# The models of Rouquier complexes are balanced

The explicit model `Bfun i j X` of the tensor product of the bimodule `B` of a transposition
with a complex `X` of bimodules is balanced when `X` is: the left multiplications by the two
variables of the transposition differ from the componentwise ones by an operator `E` with
`E² = E (x_j - x_i)`, so that their sum and product, hence their power sums, are the
componentwise ones. Twisted direct sums of balanced complexes are balanced. Hence the model of
the Rouquier complex of every braid word is balanced.

* `Soergel.isBalanced_rouquierModel`: the model of the Rouquier complex of a braid word is
  balanced for every exponent.
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- The power sums of two commuting elements of a ring are determined by their sum and their
product. -/
theorem pow_add_pow_eq_of_add_eq_of_mul_eq {R : Type*} [Ring R] {a b a' b' : R}
    (hab : Commute a b) (hab' : Commute a' b') (h1 : a + b = a' + b') (h2 : a * b = a' * b')
    (j : ℕ) : a ^ j + b ^ j = a' ^ j + b' ^ j := by
  have hrec : ∀ {x y : R}, Commute x y → ∀ j : ℕ, x ^ (j + 1 + 1) + y ^ (j + 1 + 1) =
      (x + y) * (x ^ (j + 1) + y ^ (j + 1)) - x * y * (x ^ j + y ^ j) := by
    intro x y hxy j
    have e1 : y * x ^ (j + 1) = x * y * x ^ j := by rw [pow_succ', ← mul_assoc, hxy.eq]
    have e2 : x * y ^ (j + 1) = x * y * y ^ j := by rw [pow_succ', mul_assoc]
    rw [mul_add, add_mul, add_mul, e1, e2, pow_succ' x (j + 1), pow_succ' y (j + 1), mul_add]
    abel
  have key : ∀ j : ℕ, a ^ j + b ^ j = a' ^ j + b' ^ j ∧
      a ^ (j + 1) + b ^ (j + 1) = a' ^ (j + 1) + b' ^ (j + 1) := by
    intro j
    induction j with
    | zero => exact ⟨by simp, by simpa using h1⟩
    | succ j ih => exact ⟨ih.2, by rw [hrec hab j, hrec hab' j, h1, h2, ih.1, ih.2]⟩
  exact (key j).1

/-- The square of the operator `bfunOp i j X` is its product with the difference of the
componentwise multiplications by `x_j` and `x_i`. -/
theorem bfunOp_mul_self (i j : Fin n) (X : BimoduleComplex k n) :
    bfunOp i j X * bfunOp i j X =
      bfunOp i j X * ((X.xl j).prodMap (X.xl j) - (X.xl i).prodMap (X.xl i)) := by
  ext x <;> simp [bfunOp, X.xl_comm_apply j i] <;> abel

/-- The powers of a componentwise operator on a product act componentwise. -/
theorem prodMap_pow_apply {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] (f : V →ₗ[k] V) (g : W →ₗ[k] W) (j : ℕ) (x : V × W) :
    ((f.prodMap g) ^ j) x = ((f ^ j) x.1, (g ^ j) x.2) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ, Module.End.mul_apply, ih, pow_succ, pow_succ, Module.End.mul_apply,
      Module.End.mul_apply]
    rfl

/-- The power sums of the left multiplications of the explicit model of `B ⊗ X` are the
componentwise ones. -/
theorem sum_bfun_xl_pow (X : BimoduleComplex k n) {i j : Fin n} (hij : i ≠ j) (N : ℕ) :
    ∑ p, ((X.xl p).prodMap (X.xl p) + eps k i j p • bfunOp i j X) ^ N =
      ∑ p, ((X.xl p).prodMap (X.xl p)) ^ N := by
  classical
  -- the componentwise multiplications and the correction, as operators on `X × X`
  set E : Module.End k (X.carrier × X.carrier) := bfunOp i j X with hE
  set D : Fin n → Module.End k (X.carrier × X.carrier) := fun p => (X.xl p).prodMap (X.xl p)
    with hD
  have hDE : ∀ p, Commute (D p) E := fun p => bfunOp_commute i j p X
  have hDD : Commute (D i) (D j) := prodMap_xl_commute i j X
  have hE2 : E * E = E * (D j - D i) := bfunOp_mul_self i j X
  have hi : D i + eps k i j i • E = D i + E := by rw [eps_left hij, one_smul]
  have hj : D j + eps k i j j • E = D j - E := by
    rw [eps_right hij, sub_eq_add_neg]
    congr 1
    exact neg_one_smul k E
  have hcomm : Commute (D i + E) (D j - E) :=
    (hDD.sub_right (hDE i)).add_left ((hDE j).symm.sub_right (Commute.refl E))
  have hsum : D i + E + (D j - E) = D i + D j := by abel
  have hprod : (D i + E) * (D j - E) = D i * D j := by
    rw [add_mul, mul_sub, mul_sub, (hDE i).eq, hE2, mul_sub]
    abel
  have hpair : (D i + E) ^ N + (D j - E) ^ N = D i ^ N + D j ^ N :=
    pow_add_pow_eq_of_add_eq_of_mul_eq hcomm hDD hsum hprod N
  have hrest : ∀ p, p ≠ i → p ≠ j → D p + eps k i j p • E = D p := by
    intro p hpi hpj
    rw [eps_of_ne hpi hpj, zero_smul, add_zero]
  have hjmem : j ∈ (Finset.univ : Finset (Fin n)).erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  change ∑ p, (D p + eps k i j p • E) ^ N = ∑ p, D p ^ N
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ hjmem,
    ← Finset.add_sum_erase (Finset.univ : Finset (Fin n)) (fun p => D p ^ N)
      (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun p => D p ^ N) hjmem, ← add_assoc, ← add_assoc, hi, hj,
    hpair]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [hrest p (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp)) (Finset.ne_of_mem_erase hp)]

/-- The explicit model of `B ⊗ X` is balanced when `X` is. -/
theorem IsBalanced.bfun {X : BimoduleComplex k n} {N : ℕ} (hX : X.IsBalanced N) {i j : Fin n}
    (hij : i ≠ j) : (Bfun i j X).IsBalanced N := by
  rw [isBalanced_iff] at hX ⊢
  have key : ∀ x : X.carrier × X.carrier,
      ∑ p, (((X.xl p).prodMap (X.xl p) + eps k i j p • bfunOp i j X) ^ (N + 1)) x =
        ∑ p, (((X.xr p).prodMap (X.xr p)) ^ (N + 1)) x := by
    intro x
    have h := LinearMap.congr_fun (sum_bfun_xl_pow X hij (N + 1)) x
    rw [LinearMap.sum_apply, LinearMap.sum_apply] at h
    rw [h]
    simp only [prodMap_pow_apply]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum, Prod.fst_sum]
      exact hX _
    · rw [Prod.snd_sum, Prod.snd_sum]
      exact hX _
  exact fun x => key x

/-- A twisted direct sum of balanced complexes is balanced. -/
theorem IsBalanced.twist {A B : BimoduleComplex k n} {N : ℕ} (hA : A.IsBalanced N)
    (hB : B.IsBalanced N) (φ : TwistMap A B) : (BimoduleComplex.twist A B φ).IsBalanced N := by
  rw [isBalanced_iff] at hA hB ⊢
  have key : ∀ x : A.carrier × B.carrier,
      ∑ p, (((A.xl p).prodMap (B.xl p)) ^ (N + 1)) x =
        ∑ p, (((A.xr p).prodMap (B.xr p)) ^ (N + 1)) x := by
    intro x
    simp only [prodMap_pow_apply]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum, Prod.fst_sum]
      exact hA _
    · rw [Prod.snd_sum, Prod.snd_sum]
      exact hB _
  exact fun x => key x

/-- The model of the tensor product with the complex of a positive crossing is balanced. -/
theorem IsBalanced.Fp {X : BimoduleComplex k n} {N : ℕ} (hX : X.IsBalanced N) {i j : Fin n}
    (hij : i ≠ j) : (Fp i j X).IsBalanced N :=
  IsBalanced.twist (hX.bfun hij) (hX.shift (-1) 1) _

/-- The model of the tensor product with the complex of a negative crossing is balanced. -/
theorem IsBalanced.Fm {X : BimoduleComplex k n} {N : ℕ} (hX : X.IsBalanced N) {i j : Fin n}
    (hij : i ≠ j) : (Fm i j X).IsBalanced N :=
  IsBalanced.twist (hX.shift 1 (-1)) (hX.bfun hij) _

/-- The model of the tensor product with the Rouquier complex of a word is balanced. -/
theorem IsBalanced.modelOn {X : BimoduleComplex k n} {N : ℕ} (hX : X.IsBalanced N)
    (w : List (Fin (n - 1) × Bool)) : (modelOn w X).IsBalanced N := by
  induction w with
  | nil => exact hX
  | cons l w ih =>
    obtain ⟨i, e⟩ := l
    have hne : lo n i ≠ hi n i := fun h => by
      have := congrArg Fin.val h
      simp only [lo, hi] at this
      omega
    cases e
    · exact ih.Fm hne
    · exact ih.Fp hne

end BimoduleComplex

/-- The model of the Rouquier complex of a braid word is balanced for every exponent. -/
theorem isBalanced_rouquierModel (k : Type) [CommRing k] (n : ℕ) (w : List (Fin (n - 1) × Bool))
    (N : ℕ) : (rouquierModel k n w).IsBalanced N :=
  (isBalanced_regular k n N).modelOn w

end Soergel
