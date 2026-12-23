/-
Ordered products of functions of one parity on the components of a family of odd lines.
-/
import Canon.Lemmas.Manifold.SuperPoint.OddProduct
import Canon.Supergeometry.OddPath

/-!
# Ordered products of homogeneous elements

The value of a field theory of dimension `0|1` on a family with several components is the ordered
product of its values on the components, which have the parity of the degree.  If the components are
permuted and moved by isometries, the product is multiplied by the twist.

## Main results

* `SuperCommAlgebra.parity_prod_ofFn`: the parity of such a product.
* `SuperCommAlgebra.prod_ofFn_twist`: the effect of a permutation and of signs.
* `SuperCommAlgebra.prod_ofFn_mul`: the ordered product of products.
-/

universe u

namespace SuperCommAlgebra

variable {A : SuperCommAlgebra.{u}} {n : ℤ}

/-- The product of `k` elements of the parity of `n` has the parity of `n * k`. -/
theorem parity_prod_ofFn : ∀ {k : ℕ} (x : Fin k → A),
    (∀ i, A.parity (x i) = ((-1 : ℝ) ^ n) • x i) →
      A.parity (List.ofFn x).prod = ((-1 : ℝ) ^ (n * k)) • (List.ofFn x).prod
  | 0, x, _ => by simp
  | k + 1, x, hx => by
    rw [List.ofFn_succ, List.prod_cons, map_mul, parity_prod_ofFn (fun i => x i.succ)
      fun i => hx i.succ, hx, smul_mul_smul_comm, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    congr 2
    push_cast
    ring

/-- Homogeneous elements commute up to the sign of their degrees. -/
theorem mul_comm_of_parity_zpow {a b : A} {p q : ℤ} (ha : A.parity a = ((-1 : ℝ) ^ p) • a)
    (hb : A.parity b = ((-1 : ℝ) ^ q) • b) : a * b = ((-1 : ℝ) ^ (p * q)) • (b * a) := by
  rcases Int.even_or_odd p with hp | hp
  · rw [hp.neg_one_zpow, one_smul] at ha
    rw [(hp.mul_right q).neg_one_zpow, one_smul, A.even_comm a b ha]
  · rw [hp.neg_one_zpow, neg_one_smul] at ha
    rw [A.odd_comm a b ha, hb, smul_mul_assoc, zpow_mul, hp.neg_one_zpow]

/-- The ordered product of products of elements of the parities of `m` and `n`. -/
theorem prod_ofFn_mul {m : ℤ} : ∀ {k : ℕ} (x y : Fin k → A),
    (∀ i, A.parity (x i) = ((-1 : ℝ) ^ m) • x i) → (∀ i, A.parity (y i) = ((-1 : ℝ) ^ n) • y i) →
      (List.ofFn fun i => x i * y i).prod =
        ((-1 : ℝ) ^ (m * n * (k.choose 2 : ℕ))) • ((List.ofFn x).prod * (List.ofFn y).prod)
  | 0, x, y, _, _ => by simp
  | k + 1, x, y, hx, hy => by
    have h := mul_comm_of_parity_zpow (hy 0)
      (parity_prod_ofFn (fun i => x i.succ) fun i => hx i.succ)
    rw [List.ofFn_succ, List.prod_cons,
      prod_ofFn_mul (fun i => x i.succ) (fun i => y i.succ) (fun i => hx i.succ) fun i => hy i.succ,
      List.ofFn_succ (f := x), List.ofFn_succ (f := y), List.prod_cons, List.prod_cons,
      mul_smul_comm, mul_assoc (x 0), ← mul_assoc (y 0), h, smul_mul_assoc, mul_smul_comm,
      smul_smul, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    refine congrArg₂ (· • ·) (congrArg _ ?_) (by simp only [mul_assoc])
    rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right]
    push_cast
    ring

/-- Central factors can be taken out of an ordered product. -/
theorem prod_ofFn_mul_of_commute {R : Type*} [Ring R] : ∀ {k : ℕ} (c d : Fin k → R),
    (∀ i z, Commute (c i) z) →
      (List.ofFn fun i => c i * d i).prod = (List.ofFn c).prod * (List.ofFn d).prod
  | 0, c, d, _ => by simp
  | k + 1, c, d, hc => by
    rw [List.ofFn_succ, List.prod_cons,
      prod_ofFn_mul_of_commute (fun i => c i.succ) (fun i => d i.succ) fun i => hc i.succ,
      List.ofFn_succ (f := c), List.ofFn_succ (f := d), List.prod_cons, List.prod_cons, mul_assoc,
      ← mul_assoc (d 0), (List.commute_prod_ofFn fun i => (hc i.succ (d 0)).symm).eq]
    simp only [mul_assoc]

/-- Ordered products of powers of central elements. -/
theorem prod_ofFn_pow_of_commute {R : Type*} [Ring R] {k : ℕ} (c : Fin k → R)
    (hc : ∀ i z, Commute (c i) z) : ∀ m : ℕ,
      (List.ofFn fun i => c i ^ m).prod = (List.ofFn c).prod ^ m
  | 0 => by simp
  | m + 1 => by
    simp only [pow_succ]
    rw [prod_ofFn_mul_of_commute _ _ fun i z => (hc i z).pow_left m,
      prod_ofFn_pow_of_commute c hc m]

/-- Permuting the factors of an ordered product of elements of the parity of `n` multiplies it by
the `n`-th power of the sign. -/
theorem prod_ofFn_comp_perm {k : ℕ} (σ : Equiv.Perm (Fin k)) {y : Fin k → A}
    (hy : ∀ j, A.parity (y j) = ((-1 : ℝ) ^ n) • y j) :
    (List.ofFn fun i => y (σ i)).prod =
      ((Equiv.Perm.sign σ : ℤ) : A) ^ n.natAbs * (List.ofFn y).prod := by
  rcases Int.even_or_odd n with hn | hn
  · have h : ((Equiv.Perm.sign σ : ℤ) : A) ^ n.natAbs = 1 := by
      obtain ⟨m, hm⟩ := Int.natAbs_even.2 hn
      rw [hm, ← two_mul, pow_mul, pow_two, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one,
        one_pow]
    rw [h, one_mul]
    refine (Equiv.Perm.ofFn_comp_perm σ y).prod_eq' (List.pairwise_of_forall_mem_list
      fun b hb c _ => ?_)
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hb
    refine A.even_comm _ c ?_
    show A.parity (y (σ i)) = y (σ i)
    rw [hy, hn.neg_one_zpow, one_smul]
  · have h : ((Equiv.Perm.sign σ : ℤ) : A) ^ n.natAbs = ((Equiv.Perm.sign σ : ℤ) : A) := by
      obtain ⟨m, hm⟩ := Int.natAbs_odd.2 hn
      rw [hm, pow_succ, pow_mul, pow_two, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one,
        one_pow, one_mul]
    have hodd : ∀ i j, y i * y j = -(y j * y i) := fun i j => by
      have hi : ∀ i, A.parity (y i) = -y i := fun i => by
        rw [hy, hn.neg_one_zpow, neg_one_smul]
      rw [A.odd_comm _ _ (hi i), hi, neg_mul]
    rw [h]
    exact (List.prod_ofFn_comp_perm y hodd id σ).trans (by rw [Units.smul_def, zsmul_eq_mul]; rfl)

/-- **The twist of an ordered product**: if the factors, of the parity of `n`, are permuted and each
multiplied by the `n`-th power of the sign of an isometry, the product is multiplied by the `n`-th
power of the product of all the signs. -/
theorem prod_ofFn_twist {k : ℕ} (σ : Equiv.Perm (Fin k)) (g : Fin k → OddIsometry A)
    {x y : Fin k → A} (hy : ∀ j, A.parity (y j) = ((-1 : ℝ) ^ n) • y j)
    (hx : ∀ i, x i = (g i).sign ^ n.natAbs * y (σ i)) :
    (List.ofFn x).prod = (((Equiv.Perm.sign σ : ℤ) : A) *
      (List.ofFn fun i => (g i).sign).prod) ^ n.natAbs * (List.ofFn y).prod := by
  have hg : ∀ i z, Commute (g i).sign z := fun i z => A.even_comm _ z (g i).parity_sign
  rw [(Int.cast_commute (Equiv.Perm.sign σ : ℤ) (List.ofFn fun i => (g i).sign).prod).mul_pow,
    show x = fun i => (g i).sign ^ n.natAbs * y (σ i) from funext hx,
    prod_ofFn_mul_of_commute _ _ fun i z => (hg i z).pow_left _, prod_ofFn_comp_perm σ hy,
    prod_ofFn_pow_of_commute _ hg, ← mul_assoc]
  exact congrArg (· * _) ((Int.cast_commute (Equiv.Perm.sign σ : ℤ)
    ((List.ofFn fun i => (g i).sign).prod ^ n.natAbs)).pow_left _).symm

end SuperCommAlgebra
