import Canon.Cluster.SemifieldSeed
import Canon.Lemmas.SharedLemmas.Switch.FiniteClusterType.Polygon
import Canon.Lemmas.Cluster.SemifieldSeed.RankTwoTable
import Mathlib.Algebra.GroupWithZero.WithZero
import Mathlib.Tactic.FieldSimp

/-!
# Rank two periodicity of the clusters of seeds over a semifield

Along the long side of the polygon of two directions of finite type the new cluster variables are
a monomial in the initial cluster times a quotient of the values of the rank two polynomials at
the elements `y x ^ B` of the field and at the coefficients in the semifield. The two sides of
the polygon therefore have the same cluster up to the relabelling.

## Main declarations

* `SharedLemmas.ClusterType.hatY`: the elements `y j * ∏ x i ^ B i j`.
* `SharedLemmas.ClusterType.foldl_mutate_x_polygon`: the two sides have the same clusters.
-/

open Cluster Cluster.RankTwo Cluster.SemifieldSeed ClusterAlgebra Finset

namespace SharedLemmas.ClusterType

/-- The correction term of a matrix mutation by positive parts. -/
private theorem exchangeTerm_eq (a b : ℤ) :
    (|a| * b + a * |b|) / 2 = a * max b 0 + max (-a) 0 * b := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
    simp [abs_of_nonneg, abs_of_nonpos, ha, hb] <;> omega

/-- A semifield of coefficients with a zero adjoined is a semifield. -/
@[reducible]
def semifieldWithZero (P : Type*) [CoefficientSemifield P] : Semifield (WithZero P) where
  __ := semiringWithZero P
  __ := (inferInstance : CommGroupWithZero (WithZero P))
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl

section Coefficients

variable {K : Type*} [Semifield K] {G m : ℕ → K} {a b : K} {p q : ℕ}

/-- The coefficients of the two labels after `n` steps of the long side, `u` at the label to be
mutated next and `v` at the other one, in terms of the table. -/
structure CoeffInv (G m : ℕ → K) (p q n : ℕ) (u v : K) : Prop where
  /-- The coefficient to be mutated. -/
  cur : n < stepCount p q → u * G (n + 1) ^ stepExp p q n = m n
  /-- The other coefficient. -/
  other : n + 1 < stepCount p q →
    v * m n ^ stepExp p q (n + 1) = G n ^ stepExp p q (n + 1) * m (n + 1)
  /-- The two current polynomials do not vanish. -/
  ne_zero : n ≤ stepCount p q → G n ≠ 0 ∧ G (n + 1) ≠ 0

/-- One plus the coefficient to be mutated, in terms of the table. -/
theorem CoeffInv.add_one {n : ℕ} {u v : K} (h : CoeffInv G m p q n u v) (t : Table a b p q G m)
    (hn : n < stepCount p q) : (u + 1) * G (n + 1) ^ stepExp p q n = G (n + 2) * G n := by
  rw [add_mul, one_mul, h.cur hn, t.exchange n hn]

/-- The invariant of the coefficients passes to the next step. -/
theorem CoeffInv.step {n : ℕ} {u v : K} (h : CoeffInv G m p q n u v) (t : Table a b p q G m)
    (hn : n < stepCount p q) (hu : u ≠ 0) (h1 : u + 1 ≠ 0) :
    CoeffInv G m p q (n + 1) (v * u ^ stepExp p q (n + 1) * ((u + 1) ^ stepExp p q (n + 1))⁻¹)
      u⁻¹ := by
  obtain ⟨hG, hG'⟩ := h.ne_zero hn.le
  have hsum := h.add_one t hn
  have hG2 : G (n + 2) ≠ 0 := fun h0 => by
    rw [h0, zero_mul, mul_eq_zero] at hsum
    exact hsum.elim h1 (pow_ne_zero _ hG')
  have hcur := h.cur hn
  refine ⟨fun hn1 => ?_, fun hn2 => ?_, fun _ => ⟨hG', hG2⟩⟩
  · have hoth := h.other hn1
    refine mul_right_cancel₀ (pow_ne_zero (stepExp p q (n + 1)) hG) ?_
    have e : (u + 1) ^ stepExp p q (n + 1) * (G (n + 1) ^ stepExp p q n) ^ stepExp p q (n + 1) =
        G (n + 2) ^ stepExp p q (n + 1) * G n ^ stepExp p q (n + 1) := by
      rw [← mul_pow, hsum, mul_pow]
    calc v * u ^ stepExp p q (n + 1) * ((u + 1) ^ stepExp p q (n + 1))⁻¹ *
          G (n + 1 + 1) ^ stepExp p q (n + 1) * G n ^ stepExp p q (n + 1)
        = v * u ^ stepExp p q (n + 1) * ((u + 1) ^ stepExp p q (n + 1))⁻¹ *
          ((u + 1) ^ stepExp p q (n + 1) *
            (G (n + 1) ^ stepExp p q n) ^ stepExp p q (n + 1)) := by rw [e, mul_assoc]
      _ = v * (u * G (n + 1) ^ stepExp p q n) ^ stepExp p q (n + 1) := by
          rw [mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero _ h1), mul_pow, mul_assoc]
      _ = m (n + 1) * G n ^ stepExp p q (n + 1) := by rw [hcur, hoth, mul_comm]
  · rw [stepExp_add_two, inv_mul_eq_iff_eq_mul₀ hu, ← mul_assoc, hcur,
      ← t.mono n hn2, mul_comm]

/-- The start of the long side. -/
theorem coeffInv_zero (t : Table a b p q G m) : CoeffInv G m p q 0 a b where
  cur _ := by rw [t.one, one_pow, mul_one, t.mono_zero]
  other _ := by
    rw [t.zero, one_pow, one_mul, t.mono_zero, t.mono_one, mul_comm]
    simp [stepExp]
  ne_zero _ := ⟨by simp [t.zero], by simp [t.one]⟩

/-- The exponents of an initial cluster variable in the clusters along the long side, with the two
entries of its row: `(column at the next label, column at the other, exponent in the variable at
the next label, exponent at the other)`. -/
def expSeq (p q : ℕ) (s : ℤ × ℤ × ℤ × ℤ) : ℕ → ℤ × ℤ × ℤ × ℤ
  | 0 => s
  | n + 1 =>
    let s' := expSeq p q s n
    (s'.2.1 + stepExp p q (n + 1) * max s'.1 0, -s'.1, s'.2.2.2,
      stepExp p q n * s'.2.2.2 + max (-s'.1) 0 - s'.2.2.1)

/-- The exponents at the end of the long side are those of the short side. -/
theorem expSeq_stepCount {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hpq : p * q ≤ 3)
    (x y z w : ℤ) :
    (expSeq p q (x, y, z, w) (stepCount p q)).2.2 =
      (max (q * max (-y) 0 - x) 0 - z, max (-y) 0 - w) := by
  have hp3 : p ≤ 3 := le_trans (Nat.le_mul_of_pos_right p hq) hpq
  have hq3 : q ≤ 3 := le_trans (Nat.le_mul_of_pos_left q hp) hpq
  rcases (by interval_cases p <;> interval_cases q <;> omega :
      (p = 1 ∧ q = 1) ∨ (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 1) ∨ (p = 1 ∧ q = 3) ∨ (p = 3 ∧ q = 1)) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · simp only [stepCount, expSeq, stepExp, Nat.even_iff, Nat.reduceMul, Nat.reduceEqDiff,
      Nat.reduceAdd, Nat.reduceMod, if_true, if_false, Nat.cast_ofNat, Nat.cast_one, one_mul]
    refine Prod.ext ?_ ?_ <;> dsimp only <;> omega

end Coefficients

section Seeds

variable {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F]
  [Algebra (MonoidAlgebra ℤ P) F] {ι : Type*}

/-- The image of a coefficient is not zero. -/
theorem coeff_ne_zero (a : P) : (coeff a : F) ≠ 0 :=
  ((Group.isUnit a).map coeff).ne_zero

/-- The cluster variables of a seed are not zero. -/
theorem x_ne_zero (S : SemifieldSeed P F ι) (i : ι) : S.x i ≠ 0 :=
  S.algebraicIndependent.ne_zero i

variable [Fintype ι]

/-- The element `y j * ∏ x i ^ B i j` of the field attached to a label of a seed. -/
noncomputable def hatY (S : SemifieldSeed P F ι) (j : ι) : F :=
  coeff (S.y j) * ∏ i, S.x i ^ S.B i j

/-- The monomial of the negative entries of a column. -/
noncomputable def negMonomial (S : SemifieldSeed P F ι) (k : ι) : F :=
  ∏ i, S.x i ^ max (-S.B i k) 0

/-- The monomial of the negative entries is not zero. -/
theorem negMonomial_ne_zero (S : SemifieldSeed P F ι) (k : ι) : negMonomial S k ≠ 0 :=
  prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (x_ne_zero S i)

/-- The numerator of the exchange relation, with the element of the field at `k`. -/
theorem exchange_eq (S : SemifieldSeed P F ι) (k : ι) :
    coeff (S.y k) * ∏ i, S.x i ^ (S.B i k).toNat + ∏ i, S.x i ^ (-S.B i k).toNat =
      negMonomial S k * (hatY S k + 1) := by
  rw [mul_add, mul_one, hatY, negMonomial, mul_left_comm, ← prod_mul_distrib]
  congr 1
  · congr 1
    refine prod_congr rfl fun i _ => ?_
    rw [← zpow_add₀ (x_ne_zero S i), ← zpow_natCast]
    congr 1
    omega
  · exact prod_congr rfl fun i _ => by rw [← zpow_natCast, Int.toNat_eq_max]

/-- One plus the element of the field at a label is not zero. -/
theorem hatY_add_one_ne_zero (S : SemifieldSeed P F ι) (k : ι) : hatY S k + 1 ≠ 0 :=
  right_ne_zero_of_mul (exchange_eq S k ▸ S.exchange_ne_zero k)

/-- The element of the field at a label is not zero. -/
theorem hatY_ne_zero (S : SemifieldSeed P F ι) (k : ι) : hatY S k ≠ 0 :=
  mul_ne_zero (coeff_ne_zero _) (prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (x_ne_zero S i))

variable [DecidableEq ι]

/-- The new cluster variable of a mutation. -/
theorem mutate_x_self (S : SemifieldSeed P F ι) (k : ι) :
    (S.mutate k).x k = negMonomial S k * (hatY S k + 1) / (coeff (S.y k + 1) * S.x k) := by
  rw [← exchange_eq]
  exact Function.update_self k _ _

/-- The other cluster variables of a mutation. -/
theorem mutate_x_of_ne (S : SemifieldSeed P F ι) {k i : ι} (h : i ≠ k) :
    (S.mutate k).x i = S.x i :=
  Function.update_of_ne h _ _

/-- Mutation acts on the elements `y x ^ B` of the field as on coefficients, with the sum of the
field in place of that of the semifield. -/
theorem mutate_hatY (S : SemifieldSeed P F ι) {k j : ι} (hj : j ≠ k) :
    hatY (S.mutate k) j =
      hatY S j * hatY S k ^ max (S.B k j) 0 * (hatY S k + 1) ^ (-S.B k j) := by
  set c := S.B k j
  have hN := negMonomial_ne_zero S k
  have hsplit : ∏ i, (S.mutate k).x i ^ (S.mutate k).B i j =
      ((S.mutate k).x k) ^ (-c) * S.x k ^ (-c) * ((∏ i, S.x i ^ S.B i j) *
        (∏ i, S.x i ^ S.B i k) ^ max c 0 * negMonomial S k ^ c) := by
    rw [negMonomial, ← prod_zpow, ← prod_zpow, ← prod_mul_distrib, ← prod_mul_distrib,
      ← mul_prod_erase univ _ (mem_univ k),
      ← mul_prod_erase univ (fun i => S.x i ^ S.B i j * (S.x i ^ S.B i k) ^ max c 0 *
        (S.x i ^ max (-S.B i k) 0) ^ c) (mem_univ k),
      ← mul_assoc]
    congr 1
    · have hself : (S.mutate k).B k j = -c := by simp [mutate, matrixMutation, c]
      rw [hself, S.B_self k, neg_zero, max_self, zpow_zero, one_zpow, one_zpow, mul_one, mul_one,
        mul_assoc, ← zpow_add₀ (x_ne_zero S k)]
      simp [c]
    · refine prod_congr rfl fun i hi => ?_
      have hi' := ne_of_mem_erase hi
      rw [mutate_x_of_ne S hi', ← zpow_mul, ← zpow_mul, ← zpow_add₀ (x_ne_zero S i),
        ← zpow_add₀ (x_ne_zero S i)]
      congr 1
      simp [mutate, matrixMutation, hi', hj, exchangeTerm_eq, c]
      ring
  have hy : (coeff ((S.mutate k).y j) : F) =
      coeff (S.y j) * coeff (S.y k) ^ max c 0 * coeff (S.y k + 1) ^ (-c) := by
    have : ∀ (a : P) (t : ℤ), (coeff (a ^ t) : F) = coeff a ^ t := fun a t => map_zpow coeff a t
    simp [mutate, hj, this, c]
  rw [hatY, hsplit, hy, mutate_x_self, hatY, hatY]
  simp only [zpow_neg, div_eq_mul_inv, mul_inv_rev, mul_zpow, inv_zpow, inv_inv]
  field_simp [zpow_ne_zero, coeff_ne_zero, x_ne_zero S k]

/-- The element of the field at the mutated label is inverted. -/
theorem mutate_hatY_self (S : SemifieldSeed P F ι) (k : ι) :
    hatY (S.mutate k) k = (hatY S k)⁻¹ := by
  rw [hatY, hatY, mul_inv, ← prod_inv_distrib]
  congr 1
  · refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul]
    simp [mutate]
  · refine prod_congr rfl fun i _ => ?_
    rw [← zpow_neg]
    rcases eq_or_ne i k with rfl | hi
    · simp [mutate, matrixMutation, S.B_self]
    · rw [mutate_x_of_ne S hi]
      congr 1
      simp [mutate, matrixMutation]

/-- The value in the field of an element of the semifield with a zero adjoined. -/
noncomputable def coeffZero : WithZero P →*₀ F :=
  WithZero.lift' coeff

/-- The value of a coefficient. -/
@[simp]
theorem coeffZero_coe (a : P) : (coeffZero (a : WithZero P) : F) = coeff a :=
  WithZero.lift'_coe _ _

section Polygon

/-- The invariant of the long side after `n` steps from `S₀` at `k` and `l`, the labels being
`c`, to be mutated next, and `o`. -/
structure LongInv (S₀ : SemifieldSeed P F ι) (k l : ι) (p q : ℕ) (Gf mf : ℕ → F)
    (Gp mp : ℕ → WithZero P) (n : ℕ) (S : SemifieldSeed P F ι) (c o : ι) : Prop where
  /-- The two labels. -/
  labels : (c = k ∧ o = l) ∨ (c = l ∧ o = k)
  /-- The parity of the step tells the labels apart. -/
  parity : Even n ↔ c = k
  /-- The entry at `(c, o)`. -/
  entry : S.B c o = stepExp p q (n + 1)
  /-- The entry at `(o, c)`. -/
  entry' : S.B o c = -(stepExp p q n : ℤ)
  /-- The coefficients in the semifield. -/
  coeffs : @CoeffInv _ (semifieldWithZero P) Gp mp p q n (S.y c) (S.y o)
  /-- The elements of the field. -/
  hats : CoeffInv Gf mf p q n (hatY S c) (hatY S o)
  /-- The columns at the other labels. -/
  columns : ∀ i, i ≠ k → i ≠ l →
    S.B i c = (expSeq p q (S₀.B i k, S₀.B i l, 0, 0) n).1 ∧
      S.B i o = (expSeq p q (S₀.B i k, S₀.B i l, 0, 0) n).2.1
  /-- The other cluster variables. -/
  others : ∀ i, i ≠ k → i ≠ l → S.x i = S₀.x i
  /-- The variable to be replaced. -/
  xCur : S.x c = (∏ i, S₀.x i ^ (expSeq p q (if i = k then (0, 0, 1, 0) else
    if i = l then (0, 0, 0, 1) else (S₀.B i k, S₀.B i l, 0, 0)) n).2.2.1) *
      (Gf n / coeffZero (Gp n))
  /-- The other variable. -/
  xOther : S.x o = (∏ i, S₀.x i ^ (expSeq p q (if i = k then (0, 0, 1, 0) else
    if i = l then (0, 0, 0, 1) else (S₀.B i k, S₀.B i l, 0, 0)) n).2.2.2) *
      (Gf (n + 1) / coeffZero (Gp (n + 1)))

variable {S₀ S : SemifieldSeed P F ι} {k l c o : ι} {p q : ℕ} {Gf mf : ℕ → F}
  {Gp mp : ℕ → WithZero P} {af bf : F} {ap bp : WithZero P} {n : ℕ}

omit [Fintype ι] [DecidableEq ι] in
/-- A row without entries stays without entries. -/
theorem expSeq_zero (p q n : ℕ) (z w : ℤ) :
    (expSeq p q (0, 0, z, w) n).1 = 0 ∧ (expSeq p q (0, 0, z, w) n).2.1 = 0 := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih => simp [expSeq, ih.1, ih.2]

/-- The invariant passes to the next step. -/
theorem LongInv.step (h : LongInv S₀ k l p q Gf mf Gp mp n S c o) (hkl : k ≠ l) (hp : 0 < p)
    (hq : 0 < q) (tf : Table af bf p q Gf mf)
    (tp : @Table _ (semiringWithZero P) ap bp p q Gp mp) (hn : n < stepCount p q) :
    LongInv S₀ k l p q Gf mf Gp mp (n + 1) (S.mutate c) o c := by
  let := semifieldWithZero P
  have hco : c ≠ o := by rcases h.labels with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hkl, hkl.symm]
  have hoff : ∀ i, i ≠ k → i ≠ l → i ≠ c ∧ i ≠ o := fun i hk hl => by
    rcases h.labels with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [⟨hk, hl⟩, ⟨hl, hk⟩]
  obtain ⟨hGf, hGf'⟩ := h.hats.ne_zero hn.le
  obtain ⟨hGp, hGp'⟩ := h.coeffs.ne_zero hn.le
  have he : 0 < stepExp p q (n + 1) := by unfold stepExp; split_ifs <;> assumption
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases h.labels with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · rw [Nat.even_add_one, h.parity]
    rcases h.labels with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hkl.symm]
  · simp [mutate, matrixMutation, h.entry']
  · simp [mutate, matrixMutation, h.entry]
  · have hy : ((S.mutate c).y o : WithZero P) = S.y o * (S.y c : WithZero P) ^
        stepExp p q (n + 1) * (((S.y c : WithZero P) + 1) ^ stepExp p q (n + 1))⁻¹ := by
      simp only [mutate, if_neg hco.symm, h.entry, zpow_neg, zpow_natCast, max_eq_left,
        Nat.cast_nonneg, WithZero.coe_mul, WithZero.coe_pow, WithZero.coe_inv, WithZero.coe_add,
        WithZero.coe_one]
    have hy' : ((S.mutate c).y c : WithZero P) = (S.y c : WithZero P)⁻¹ := by
      simp [mutate]
    rw [hy, hy']
    exact h.coeffs.step tp hn WithZero.coe_ne_zero (by
      rw [← WithZero.coe_one, ← WithZero.coe_add]; exact WithZero.coe_ne_zero)
  · rw [mutate_hatY S hco.symm, mutate_hatY_self S, h.entry, max_eq_left (Nat.cast_nonneg _),
      zpow_neg, zpow_natCast, zpow_natCast]
    exact h.hats.step tf hn (hatY_ne_zero S c) (hatY_add_one_ne_zero S c)
  · intro i hk hl
    obtain ⟨hic, hio⟩ := hoff i hk hl
    obtain ⟨h1, h2⟩ := h.columns i hk hl
    refine ⟨?_, ?_⟩
    · simp [mutate, matrixMutation, hic, hco.symm, expSeq, exchangeTerm_eq, h.entry, h1, h2]
      have : ∀ t : ℤ, t + max (-t) 0 = max t 0 := fun t => by omega
      rw [← this (expSeq p q (S₀.B i k, S₀.B i l, 0, 0) n).1]
      ring
    · simp [mutate, matrixMutation, expSeq, h1]
  · intro i hk hl
    rw [mutate_x_of_ne S (hoff i hk hl).1, h.others i hk hl]
  · rw [mutate_x_of_ne S hco.symm, h.xOther]
    simp [expSeq]
  · have hneg : negMonomial S c = S.x o ^ stepExp p q n * ∏ i, S₀.x i ^ max (-(expSeq p q
        (if i = k then (0, 0, 1, 0) else if i = l then (0, 0, 0, 1)
          else (S₀.B i k, S₀.B i l, 0, 0)) n).1) 0 := by
      rw [negMonomial, ← mul_prod_erase univ _ (mem_univ o), h.entry', neg_neg,
        max_eq_left (Nat.cast_nonneg _), zpow_natCast]
      congr 1
      have hz : ∀ i, (i = k ∨ i = l) → max (-(expSeq p q (if i = k then (0, 0, 1, 0) else
          if i = l then (0, 0, 0, 1) else (S₀.B i k, S₀.B i l, 0, 0)) n).1) 0 = 0 := by
        rintro i (rfl | rfl) <;> simp [hkl.symm, (expSeq_zero p q n _ _).1]
      conv_rhs => rw [← mul_prod_erase univ _ (mem_univ o)]
      rw [hz o (by rcases h.labels with ⟨-, e⟩ | ⟨-, e⟩; exacts [Or.inr e, Or.inl e]), zpow_zero,
        one_mul]
      refine prod_congr rfl fun i hi => ?_
      by_cases hic : i = c
      · subst hic
        rw [hz i (by rcases h.labels with ⟨e, -⟩ | ⟨e, -⟩; exacts [Or.inl e, Or.inr e]),
          S.B_self]
        simp
      · have hk : i ≠ k := by
          rcases h.labels with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [hic, ne_of_mem_erase hi]
        have hl : i ≠ l := by
          rcases h.labels with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [ne_of_mem_erase hi, hic]
        rw [h.others i hk hl, if_neg hk, if_neg hl, (h.columns i hk hl).1]
    have hfsum : (hatY S c + 1) * Gf (n + 1) ^ stepExp p q n = Gf (n + 2) * Gf n :=
      h.hats.add_one tf hn
    have hpsum : (coeff (S.y c + 1) : F) * coeffZero (Gp (n + 1)) ^ stepExp p q n =
        coeffZero (Gp (n + 2)) * coeffZero (Gp n) := by
      rw [← coeffZero_coe, WithZero.coe_add, WithZero.coe_one, ← map_pow, ← map_mul, ← map_mul]
      exact congrArg coeffZero (h.coeffs.add_one tp hn)
    have hφ : ∀ {z : WithZero P}, z ≠ 0 → (coeffZero z : F) ≠ 0 := fun {z} hz => by
      obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.1 hz
      rw [coeffZero_coe]; exact coeff_ne_zero u
    have hGp2 : (coeffZero (Gp (n + 2)) : F) ≠ 0 := left_ne_zero_of_mul
      (hpsum ▸ mul_ne_zero (coeff_ne_zero _) (pow_ne_zero _ (hφ hGp')))
    rw [mutate_x_self S, hneg, h.xOther, h.xCur]
    have hexp : ∀ i : ι, ∀ s : ℤ × ℤ × ℤ × ℤ, S₀.x i ^ (expSeq p q s (n + 1)).2.2.2 =
        (S₀.x i ^ (expSeq p q s n).2.2.2) ^ stepExp p q n *
          S₀.x i ^ max (-(expSeq p q s n).1) 0 / S₀.x i ^ (expSeq p q s n).2.2.1 := fun i s => by
      rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ (x_ne_zero S₀ i),
        ← zpow_sub₀ (x_ne_zero S₀ i)]
      simp [expSeq, mul_comm]
    simp only [hexp, prod_div_distrib, prod_mul_distrib, prod_pow, mul_pow, div_pow]
    have hc' := coeff_ne_zero (F := F) (S.y c + 1)
    have hprod : ∀ f : ι → ℤ, (∏ i, S₀.x i ^ f i) ≠ 0 := fun f =>
      prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (x_ne_zero S₀ i)
    field_simp [hφ hGp, hφ hGp', hprod]
    rw [show n + 1 + 1 = n + 2 from rfl]
    linear_combination
      (coeffZero (Gp (n + 2)) * coeffZero (Gp n)) * hfsum - (Gf (n + 2) * Gf n) * hpsum

/-- The end of the long side. -/
theorem LongInv.foldl (hkl : k ≠ l) (hp : 0 < p) (hq : 0 < q) (tf : Table af bf p q Gf mf)
    (tp : @Table _ (semiringWithZero P) ap bp p q Gp mp) (d : ℕ) :
    ∀ {n : ℕ} {S : SemifieldSeed P F ι} {c o : ι}, LongInv S₀ k l p q Gf mf Gp mp n S c o →
      n + d = stepCount p q → ∃ c' o', LongInv S₀ k l p q Gf mf Gp mp (stepCount p q)
        ((polygonWord c o d).foldl SemifieldSeed.mutate S) c' o' := by
  induction d with
  | zero => exact fun {n S c o} h hn => ⟨c, o, by rw [← hn]; exact h⟩
  | succ d ih => exact fun {n S c o} h hn => ih (h.step hkl hp hq tf tp (by omega)) (by omega)

/-- The two sides of the polygon of two directions of finite type have the same clusters, up to
the relabelling. -/
theorem foldl_mutate_x_polygon (S : SemifieldSeed P F ι) (hkl : k ≠ l) (hb : 0 < S.B k l)
    (hc : S.B l k < 0) (hle : -(S.B k l * S.B l k) ≤ 3) :
    ((polygonWord k l (polygonLength S.B k l)).foldl SemifieldSeed.mutate S).x ∘
        polygonPerm S.B k l = ((S.mutate l).mutate k).x := by
  obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le hb.le
  obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -S.B l k by omega)
  have hq' : S.B l k = -(q : ℤ) := by omega
  have hpq : p * q ≤ 3 := by
    rw [hp, hq', mul_neg, neg_neg] at hle
    exact_mod_cast hle
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  obtain ⟨Gf, mf, tf⟩ := exists_table (hatY S k) (hatY S l) hp0 hq0 hpq
  obtain ⟨Gp, mp, tp⟩ := @exists_table _ (semiringWithZero P) (S.y k : WithZero P) (S.y l) p q
    hp0 hq0 hpq
  have hstart : LongInv S k l p q Gf mf Gp mp 0 S k l := by
    let := semifieldWithZero P
    refine ⟨Or.inl ⟨rfl, rfl⟩, by simp, by simp [stepExp, hp], by simp [stepExp, hq'],
      coeffInv_zero tp, coeffInv_zero tf, fun i _ _ => ⟨rfl, rfl⟩, fun i _ _ => rfl, ?_, ?_⟩
    · rw [tf.zero, tp.zero, map_one, div_one, mul_one, prod_eq_single k]
      · simp [expSeq]
      · intro i _ hi; rw [if_neg hi]; split_ifs <;> simp [expSeq]
      · simp
    · rw [tf.one, tp.one, map_one, div_one, mul_one, prod_eq_single l]
      · simp [expSeq, hkl.symm]
      · intro i _ hi; split_ifs <;> simp [expSeq]
      · simp
  have hlen : polygonLength S.B k l = stepCount p q := by
    simp only [polygonLength, stepCount, hp, hq', mul_neg, neg_neg, ← Nat.cast_mul]
    norm_cast
  have hperm : ∀ {c o : ι}, (c = k ∧ o = l ∨ c = l ∧ o = k) → (Even (stepCount p q) ↔ c = k) →
      polygonPerm S.B k l k = c ∧ polygonPerm S.B k l l = o ∧
        ∀ i, i ≠ k → i ≠ l → polygonPerm S.B k l i = i := by
    intro c o hlab hpar
    have e : -(S.B k l * S.B l k) = 1 ↔ ¬ Even (stepCount p q) := by
      rw [hp, hq', mul_neg, neg_neg, stepCount]
      by_cases h1 : p * q = 1
      · simp [h1, ← Nat.cast_mul, Nat.even_iff]
      · have : ¬ ((p : ℤ) * q = 1) := by exact_mod_cast h1
        simp only [this, false_iff, not_not, if_neg h1]
        split_ifs <;> decide
    unfold polygonPerm
    rcases hlab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [if_neg (e.not.2 (not_not.2 (hpar.2 rfl)))]
      simp
    · rw [if_pos (e.2 fun h => hkl (hpar.1 h).symm)]
      exact ⟨Equiv.swap_apply_left _ _, Equiv.swap_apply_right _ _,
        fun i hk hl => Equiv.swap_apply_of_ne_of_ne hk hl⟩
  rw [hlen]
  obtain ⟨c, o, hend⟩ := LongInv.foldl hkl hp0 hq0 tf tp (stepCount p q) hstart (Nat.zero_add _)
  obtain ⟨hck, hol, hfix⟩ := hperm hend.labels hend.parity
  have hl2 : (S.mutate l).x l = (∏ i, S.x i ^ (max (-S.B i l) 0 - if i = l then 1 else 0)) *
      ((hatY S l + 1) / coeff (S.y l + 1)) := by
    simp only [zpow_sub₀ (x_ne_zero S _), prod_div_distrib]
    rw [prod_eq_single (f := fun i => S.x i ^ (if i = l then (1 : ℤ) else 0)) l
      (fun i _ hi => by simp [hi]) (by simp), if_pos rfl, zpow_one, mutate_x_self, negMonomial]
    field_simp [coeff_ne_zero, x_ne_zero S l]
  have hk2 : ((S.mutate l).mutate k).x k =
      (∏ i, S.x i ^ (max (q * max (-S.B i l) 0 - S.B i k) 0 * (if i = k ∨ i = l then 0 else 1) -
        if i = k then 1 else 0)) *
        ((hatY S k * (hatY S l + 1) ^ q + 1) / coeff (S.y k * (S.y l + 1) ^ q + 1)) := by
    rw [mutate_x_self, mutate_hatY S hkl, mutate_x_of_ne S hkl]
    have hy : (S.mutate l).y k = S.y k * (S.y l + 1) ^ q := by
      simp [mutate, hkl, hq']
    rw [hy, hq', max_eq_right (by omega), zpow_zero, mul_one, neg_neg, zpow_natCast]
    simp only [zpow_sub₀ (x_ne_zero S _), prod_div_distrib]
    rw [prod_eq_single (f := fun i => S.x i ^ (if i = k then (1 : ℤ) else 0)) k
      (fun i _ hi => by simp [hi]) (by simp), if_pos rfl, zpow_one]
    have hneg : negMonomial (S.mutate l) k = ∏ i, S.x i ^ (max (q * max (-S.B i l) 0 - S.B i k) 0 *
        (if i = k ∨ i = l then 0 else 1)) := by
      refine prod_congr rfl fun i _ => ?_
      rcases eq_or_ne i l with rfl | hil
      · have : max (-(S.mutate i).B i k) 0 = 0 := by
          simp [mutate, matrixMutation, hq']
        simp [this]
      rw [mutate_x_of_ne S hil]
      congr 1
      rcases eq_or_ne i k with rfl | hik
      · simp [(S.mutate l).B_self]
      · simp only [mutate, matrixMutation, Matrix.of_apply, id_eq, exchangeTerm_eq, hil, hkl,
          or_self, if_false, hik, mul_one, hq']
        rw [max_eq_right (show -(q : ℤ) ≤ 0 by omega)]
        congr 1
        ring
    rw [hneg]
    field_simp [coeff_ne_zero, x_ne_zero S k]
  funext j
  rw [Function.comp_apply]
  rcases eq_or_ne j k with rfl | hjk
  · rw [hck, hend.xCur, hk2, tf.last_fst, @Table.last_fst _ (semiringWithZero P) _ _ _ _ _ _ tp]
    congr 1
    · refine prod_congr rfl fun i _ => ?_
      congr 1
      split_ifs with h1 h2 <;> rw [expSeq_stepCount hp0 hq0 hpq] <;>
        simp_all [S.B_self]
    · rw [add_comm 1, add_comm 1, add_comm (1 : WithZero P), add_comm (1 : WithZero P),
        ← WithZero.coe_one, ← WithZero.coe_add, ← WithZero.coe_pow, ← WithZero.coe_mul,
        ← WithZero.coe_add, coeffZero_coe]
  rcases eq_or_ne j l with rfl | hjl
  · rw [hol, hend.xOther, mutate_x_of_ne (S.mutate j) hjk, hl2, tf.last_snd,
      @Table.last_snd _ (semiringWithZero P) _ _ _ _ _ _ tp]
    congr 1
    · refine prod_congr rfl fun i _ => ?_
      congr 1
      split_ifs with h1 h2 <;> rw [expSeq_stepCount hp0 hq0 hpq] <;>
        simp_all [S.B_self]
    · rw [add_comm 1, add_comm (1 : WithZero P), ← WithZero.coe_one, ← WithZero.coe_add,
        coeffZero_coe]
  · rw [hfix j hjk hjl, hend.others j hjk hjl, mutate_x_of_ne (S.mutate l) hjk,
      mutate_x_of_ne S hjl]

end Polygon

end Seeds

end SharedLemmas.ClusterType
