/-
A property of the slopes of the handles of a Heegaard splitting holds when it holds for homology
spheres and passes from two corners of a triangle of slopes to the third.
-/
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Induction over the slopes of the handles

Let `α_j`, `β_j` be the classes in the first homology of one handlebody of the standard generators
of its boundary surface.  Gluing in a second handlebody that kills the class `p_j β_j + q_j α_j` for
every `j` gives a closed manifold whose first homology has the order of the determinant of the
matrix with these columns.  Suppose that a property of the tuple of slopes `(p_j, q_j)` holds when
the determinant is `± 1`, and that in each place it holds at all three of `a`, `b` and `a + b` as
soon as it holds at `b` and at one other, where `a`, `b` is a basis of `ℤ²` with positive
determinants.  Then it holds whenever the determinant is not zero.

The matrices satisfy two conditions, which hold for the boundary of a handlebody: the classes span,
and `α βᵀ` is symmetric.

## Main definition

* `ComparisonTheorems.Walker.slopeMatrix α β s`: the matrix with the columns `p_j β_j + q_j α_j`.

## Main result

* `ComparisonTheorems.Walker.forall_of_triangle`
-/

open Function Matrix

namespace ComparisonTheorems.Walker

variable {ι : Type*} [DecidableEq ι]

/-- The matrix whose column `j` is `p β_j + q α_j`, where `(p, q) = s j`. -/
def slopeMatrix (α β : Matrix ι ι ℤ) (s : ι → ℤ × ℤ) : Matrix ι ι ℤ :=
  Matrix.of fun i j => (s j).1 * β i j + (s j).2 * α i j

variable {α β : Matrix ι ι ℤ} {s : ι → ℤ × ℤ}

/-- A new slope in one place replaces one column. -/
theorem slopeMatrix_update (j : ι) (c : ℤ × ℤ) :
    slopeMatrix α β (update s j c) =
      (slopeMatrix α β s).updateCol j (c.1 • β.col j + c.2 • α.col j) := by
  ext i k
  rcases eq_or_ne k j with rfl | hk
  · simp [slopeMatrix]
  · simp [slopeMatrix, hk]

/-- Taking the slope of another tuple in one place takes over its column. -/
theorem slopeMatrix_update_apply (t : ι → ℤ × ℤ) (j : ι) :
    slopeMatrix α β (update s j (t j)) =
      (slopeMatrix α β s).updateCol j ((slopeMatrix α β t).col j) := by
  rw [slopeMatrix_update]
  congr 1

variable [Fintype ι]

/-- The determinant is linear in the slope of one place. -/
theorem det_slopeMatrix_update (j : ι) (x y : ℤ) (a b : ℤ × ℤ) :
    (slopeMatrix α β (update s j (x • a + y • b))).det =
      x * (slopeMatrix α β (update s j a)).det + y * (slopeMatrix α β (update s j b)).det := by
  have h : ((x • a + y • b).1 • β.col j + (x • a + y • b).2 • α.col j) =
      x • (a.1 • β.col j + a.2 • α.col j) + y • (b.1 • β.col j + b.2 • α.col j) := by
    ext i
    simp
    ring
  simp only [slopeMatrix_update]
  rw [h, det_updateCol_add, det_updateCol_smul, det_updateCol_smul]

/-! ### Determinants with replaced columns -/

/-- The determinant of the unit matrix with two columns replaced. -/
theorem det_updateCol_updateCol_one {i j : ι} (hij : i ≠ j) (u w : ι → ℤ) :
    (((1 : Matrix ι ι ℤ).updateCol i u).updateCol j w).det = u i * w j - w i * u j := by
  have h : ((1 : Matrix ι ι ℤ).updateCol i u).updateCol j w =
      1 + (Matrix.of fun k (e : Fin 2) =>
          if e = 0 then u k - (1 : Matrix ι ι ℤ) k i else w k - (1 : Matrix ι ι ℤ) k j) *
        (Matrix.of fun (e : Fin 2) k =>
          if e = 0 then (1 : Matrix ι ι ℤ) i k else (1 : Matrix ι ι ℤ) j k) := by
    ext k l
    rcases eq_or_ne l j with rfl | hlj
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hij]
    · rcases eq_or_ne l i with rfl | hli
      · simp [Matrix.mul_apply, hlj, hlj.symm]
      · simp [Matrix.mul_apply, hlj, hlj.symm, hli, hli.symm]
  rw [h, det_one_add_mul_comm, det_fin_two]
  simp [Matrix.mul_apply, Matrix.one_apply, hij, hij.symm]

/-- The determinant with two columns replaced, through the entries of `adj B * A`. -/
theorem det_mul_det_updateCol_updateCol {B A : Matrix ι ι ℤ} (hB : B.det ≠ 0) {i j : ι}
    (hij : i ≠ j) :
    B.det * ((B.updateCol i (A.col i)).updateCol j (A.col j)).det =
      (B.adjugate * A) i i * (B.adjugate * A) j j -
        (B.adjugate * A) i j * (B.adjugate * A) j i := by
  set N := B.adjugate * A with hN
  have hBN : B * N = B.det • A := by
    rw [hN, ← Matrix.mul_assoc, mul_adjugate, smul_mul, Matrix.one_mul]
  have hcol : ∀ k, B *ᵥ N.col k = B.det • A.col k := fun k => by
    ext l
    exact congrFun (congrFun hBN l) k
  have h : B * ((1 : Matrix ι ι ℤ).updateCol i (N.col i)).updateCol j (N.col j) =
      (B.updateCol i (B.det • A.col i)).updateCol j (B.det • A.col j) := by
    rw [← hcol, ← hcol]
    ext k l
    rcases eq_or_ne l j with rfl | hlj
    · simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    · rcases eq_or_ne l i with rfl | hli
      · simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, hlj]
      · simp [Matrix.mul_apply, hlj, hli, Matrix.one_apply]
  have h' := congrArg Matrix.det h
  rw [det_mul, det_updateCol_updateCol_one hij, det_updateCol_smul, updateCol_comm _ hij,
    det_updateCol_smul, ← updateCol_comm _ hij] at h'
  have := mul_left_cancel₀ hB h'
  simp only [Matrix.col_apply] at this
  rw [← this]

/-- The determinant with one column replaced is an entry of `adj B * A`. -/
theorem det_updateCol_eq (B A : Matrix ι ι ℤ) (i j : ι) :
    (B.updateCol i (A.col j)).det = (B.adjugate * A) i j := by
  rw [← cramer_apply, cramer_eq_adjugate_mulVec]
  rfl

/-- If `A Bᵀ` is symmetric and `det B ≠ 0`, then `adj B * A` is symmetric. -/
theorem isSymm_adjugate_mul {B A : Matrix ι ι ℤ} (hB : B.det ≠ 0) (h : A * Bᵀ = B * Aᵀ) :
    (B.adjugate * A).IsSymm := by
  have h1 : (Aᵀ * (Bᵀ).adjugate) * Bᵀ = B.det • Aᵀ := by
    rw [Matrix.mul_assoc, adjugate_mul, det_transpose, Matrix.mul_smul, Matrix.mul_one]
  have h2 : (B.adjugate * A) * Bᵀ = B.det • Aᵀ := by
    rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, adjugate_mul, smul_mul, Matrix.one_mul]
  have h3 := congrArg (· * (Bᵀ).adjugate) (h1.trans h2.symm)
  simp only [Matrix.mul_assoc, mul_adjugate, det_transpose, Matrix.mul_smul, Matrix.mul_one] at h3
  rw [Matrix.IsSymm, transpose_mul, adjugate_transpose]
  exact smul_right_injective _ hB h3

/-! ### One place -/

variable {P : (ι → ℤ × ℤ) → Prop}

/-- If a property of slopes passes, in one place, from `a` and `b` to `a + b` and holds where the
determinant is smallest, then it holds wherever the determinant is not zero. -/
theorem forall_of_forall_det_eq {j : ι}
    (hneg : ∀ c : ℤ × ℤ, IsCoprime c.1 c.2 → P (update s j c) → P (update s j (-c)))
    (hadd : ∀ a b : ℤ × ℤ, a.1 * b.2 - a.2 * b.1 = 1 →
      0 < (slopeMatrix α β (update s j a)).det → 0 < (slopeMatrix α β (update s j b)).det →
      P (update s j a) → P (update s j b) → P (update s j (a + b)))
    {x y t : ℤ} (hxy : IsCoprime x y) (ht : 0 < t)
    (hE : ∀ c : ℤ × ℤ, (slopeMatrix α β (update s j c)).det = t * (c.1 * x + c.2 * y))
    (h0 : ∀ c : ℤ × ℤ, IsCoprime c.1 c.2 → (slopeMatrix α β (update s j c)).det = t →
      P (update s j c))
    {c : ℤ × ℤ} (hc : IsCoprime c.1 c.2) (hcE : (slopeMatrix α β (update s j c)).det ≠ 0) :
    P (update s j c) := by
  have hval : ∀ c : ℤ × ℤ, 0 < (slopeMatrix α β (update s j c)).det ↔ 0 < c.1 * x + c.2 * y :=
    fun c => by rw [hE, mul_pos_iff_of_pos_left ht]
  have key : ∀ (m : ℕ) (c : ℤ × ℤ), IsCoprime c.1 c.2 → c.1 * x + c.2 * y = (m : ℤ) → 0 < m →
      P (update s j c) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m IH =>
      intro c hc hm hm0
      rcases (show m = 1 ∨ 2 ≤ m by omega) with rfl | hm2
      · exact h0 c hc (by rw [hE, hm]; simp)
      · obtain ⟨u, v, huv⟩ := hc
        -- `(-v, u)` completes `c` to a basis
        set e : ℤ := -v * x + u * y with he
        have hcop : IsCoprime (m : ℤ) e := by
          obtain ⟨z, w, hzw⟩ := hxy
          refine ⟨z * u + w * v, -z * c.2 + w * c.1, ?_⟩
          rw [← hm, he]
          linear_combination (z * x + w * y) * huv + hzw
        have hm' : (0 : ℤ) < m := by exact_mod_cast hm0
        have hr0 : 0 ≤ e % m := Int.emod_nonneg _ hm'.ne'
        have hrm : e % m < m := Int.emod_lt_of_pos _ hm'
        have hrne : e % m ≠ 0 := fun h => by
          have := hcop.isUnit_of_dvd' dvd_rfl (Int.dvd_of_emod_eq_zero h)
          rw [Int.isUnit_iff] at this
          omega
        have hek : e = m * (e / m) + e % m := (Int.mul_ediv_add_emod e m).symm
        set a : ℤ × ℤ := (-v - e / m * c.1, u - e / m * c.2) with ha
        set b : ℤ × ℤ := c - a with hb
        have hba : b.1 * a.2 - b.2 * a.1 = 1 := by
          simp only [hb, ha, Prod.fst_sub, Prod.snd_sub]
          linear_combination huv
        have hva : a.1 * x + a.2 * y = e % m := by
          simp only [ha]
          linear_combination -(e / m) * hm - he + hek
        have hvb : b.1 * x + b.2 * y = m - e % m := by
          simp only [hb, Prod.fst_sub, Prod.snd_sub]
          linear_combination hm - hva
        have hca : IsCoprime a.1 a.2 := ⟨-b.2, b.1, by linear_combination hba⟩
        have hcb : IsCoprime b.1 b.2 := ⟨a.2, -a.1, by linear_combination hba⟩
        have hsum := hadd b a hba ((hval b).2 (by omega)) ((hval a).2 (by omega))
          (IH (m - e % m).toNat (by omega) b hcb (by rw [hvb]; omega) (by omega))
          (IH (e % m).toNat (by omega) a hca (by rw [hva]; omega) (by omega))
        rwa [hb, sub_add_cancel] at hsum
  have hne : c.1 * x + c.2 * y ≠ 0 := fun h => hcE (by rw [hE, h, mul_zero])
  rcases lt_or_gt_of_ne hne with h | h
  · rw [← neg_neg c]
    exact hneg _ hc.neg_neg (key (-(c.1 * x + c.2 * y)).toNat (-c) hc.neg_neg
      (by simp only [Prod.fst_neg, Prod.snd_neg]; rw [Int.toNat_of_nonneg (by omega)]; ring)
      (by omega))
  · exact key (c.1 * x + c.2 * y).toNat c hc (by omega) (by omega)

/-! ### All places -/

/-- **Induction over slopes.**  Let `P` be a property of tuples of primitive classes in `ℤ²` which
does not see the signs of the classes and holds where the determinant is `± 1`.  Suppose that, in
each place, for a basis `a`, `b` of `ℤ²` with positive determinants, it passes from `a` and `b` to
`a + b` and from `b` and `a + b` to `a`.  Then it holds wherever the determinant is not zero. -/
theorem forall_of_triangle (hsymm : α * βᵀ = β * αᵀ)
    (hspan : ∀ v : ι → ℤ, ∃ x y, β *ᵥ x + α *ᵥ y = v)
    (hneg : ∀ (s : ι → ℤ × ℤ) j, (∀ k, IsCoprime (s k).1 (s k).2) → P s → P (update s j (-s j)))
    (hadd : ∀ (s : ι → ℤ × ℤ) j (a b : ℤ × ℤ), (∀ k, IsCoprime (s k).1 (s k).2) →
      a.1 * b.2 - a.2 * b.1 = 1 → 0 < (slopeMatrix α β (update s j a)).det →
      0 < (slopeMatrix α β (update s j b)).det →
      P (update s j a) → P (update s j b) → P (update s j (a + b)))
    (hsub : ∀ (s : ι → ℤ × ℤ) j (a b : ℤ × ℤ), (∀ k, IsCoprime (s k).1 (s k).2) →
      a.1 * b.2 - a.2 * b.1 = 1 → 0 < (slopeMatrix α β (update s j a)).det →
      0 < (slopeMatrix α β (update s j b)).det →
      P (update s j b) → P (update s j (a + b)) → P (update s j a))
    (hone : ∀ s : ι → ℤ × ℤ, (∀ k, IsCoprime (s k).1 (s k).2) →
      IsUnit (slopeMatrix α β s).det → P s)
    (s : ι → ℤ × ℤ) (hs : ∀ k, IsCoprime (s k).1 (s k).2) (h0 : (slopeMatrix α β s).det ≠ 0) :
    P s := by
  induction hn : (slopeMatrix α β s).det.natAbs using Nat.strong_induction_on generalizing s with
  | _ n IH =>
  subst hn
  -- one place whose determinants have a small common divisor is enough
  have hupd : ∀ (s : ι → ℤ × ℤ) j (c : ℤ × ℤ), (∀ k, IsCoprime (s k).1 (s k).2) →
      IsCoprime c.1 c.2 → ∀ k, IsCoprime (update s j c k).1 (update s j c k).2 :=
    fun s j c hs hc k => by
      rcases eq_or_ne k j with rfl | hk
      · simpa using hc
      · simpa [hk] using hs k
  have hred : ∀ (s' : ι → ℤ × ℤ) (j : ι) (c : ℤ × ℤ), (∀ k, IsCoprime (s' k).1 (s' k).2) →
      (slopeMatrix α β s').det ≠ 0 →
      Int.gcd (slopeMatrix α β s').det (slopeMatrix α β (update s' j c)).det <
        (slopeMatrix α β s).det.natAbs → P s' := by
    intro s' j c hs' hd' hlt
    set X := (slopeMatrix α β (update s' j (1, 0))).det with hX
    set Y := (slopeMatrix α β (update s' j (0, 1))).det with hY
    have hlin (c : ℤ × ℤ) : (slopeMatrix α β (update s' j c)).det = c.1 * X + c.2 * Y := by
      conv_lhs => rw [show c = c.1 • ((1, 0) : ℤ × ℤ) + c.2 • ((0, 1) : ℤ × ℤ) by ext <;> simp]
      exact det_slopeMatrix_update j c.1 c.2 (1, 0) (0, 1)
    have hself : (slopeMatrix α β s').det = (s' j).1 * X + (s' j).2 * Y := by
      rw [← hlin, update_eq_self]
    have hXY : Int.gcd X Y ≠ 0 := fun h => by
      obtain ⟨hx, hy⟩ := Int.gcd_eq_zero_iff.1 h
      exact hd' (by rw [hself, hx, hy]; ring)
    obtain ⟨x, y, hxy, hx, hy⟩ : ∃ x y : ℤ, IsCoprime x y ∧ X = Int.gcd X Y * x ∧
        Y = Int.gcd X Y * y := by
      obtain ⟨x, y, h, hx, hy⟩ := Int.exists_gcd_one (Nat.pos_of_ne_zero hXY)
      exact ⟨x, y, Int.isCoprime_iff_gcd_eq_one.2 h, by rw [mul_comm]; exact hx,
        by rw [mul_comm]; exact hy⟩
    have ht : Int.gcd X Y < (slopeMatrix α β s).det.natAbs := by
      refine lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero fun h => hd' ?_) ?_) hlt
      · exact (Int.gcd_eq_zero_iff.1 h).1
      · refine Int.natCast_dvd_natCast.1 (Int.dvd_coe_gcd ?_ ?_)
        · rw [hself]
          exact dvd_add ((Int.gcd_dvd_left _ _).mul_left _) ((Int.gcd_dvd_right _ _).mul_left _)
        · rw [hlin]
          exact dvd_add ((Int.gcd_dvd_left _ _).mul_left _) ((Int.gcd_dvd_right _ _).mul_left _)
    have hmain := forall_of_forall_det_eq (α := α) (β := β) (s := s') (P := P) (j := j)
      (t := Int.gcd X Y) (fun c hc => by simpa using hneg (update s' j c) j (hupd s' j c hs' hc))
      (fun a b => hadd s' j a b hs') hxy (by exact_mod_cast Nat.pos_of_ne_zero hXY)
      (fun c => by rw [hlin]; linear_combination c.1 * hx + c.2 * hy)
      (fun c hc hct => IH _ (by rw [hct]; simpa using ht) _ (hupd s' j c hs' hc)
        (by rw [hct]; exact_mod_cast hXY) rfl) (hs' j) (by rwa [update_eq_self])
    rwa [update_eq_self] at hmain
  -- the signs of the determinants do not matter
  have hsub' : ∀ (j : ι) (a b : ℤ × ℤ), a.1 * b.2 - a.2 * b.1 = 1 →
      0 < (slopeMatrix α β (update s j a)).det * (slopeMatrix α β (update s j b)).det →
      P (update s j b) → P (update s j (a + b)) → P (update s j a) := fun j a b hab hpos hb hc => by
    have hn : ∀ c : ℤ × ℤ, (slopeMatrix α β (update s j (-c))).det =
        -(slopeMatrix α β (update s j c)).det := fun c => by
      simpa using det_slopeMatrix_update (α := α) (β := β) (s := s) j (-1) 0 c c
    have hP : ∀ c : ℤ × ℤ, IsCoprime c.1 c.2 → P (update s j c) → P (update s j (-c)) :=
      fun c hc => by simpa using hneg (update s j c) j (hupd s j c hs hc)
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hsub s j a b hs hab h1 h2 hb hc
    · have h := hP _ ⟨-b.2, b.1, by simp only [Prod.fst_neg, Prod.snd_neg]; linear_combination hab⟩
        (hsub s j (-a) (-b) hs (by simpa using hab) (by rw [hn]; omega) (by rw [hn]; omega)
          (hP b ⟨-a.2, a.1, by linear_combination hab⟩ hb) (by
            rw [← neg_add]
            exact hP _ ⟨b.2, -b.1, by
              simp only [Prod.fst_add, Prod.snd_add]; linear_combination hab⟩ hc))
      rwa [neg_neg] at h
  -- complete each slope to a basis
  choose t ht using fun k => show ∃ c : ℤ × ℤ, (s k).1 * c.2 - (s k).2 * c.1 = 1 by
    obtain ⟨u, v, h⟩ := hs k
    exact ⟨(-v, u), by linear_combination h⟩
  set B := slopeMatrix α β s with hB
  set A := slopeMatrix α β t with hA
  set N := B.adjugate * A with hN
  have hAB : A * Bᵀ = B * Aᵀ := by
    ext i k
    have h := congrFun (congrFun hsymm i) k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hA, hB, slopeMatrix,
      Matrix.of_apply] at h ⊢
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h ⊢
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    linear_combination (α i j * β k j - β i j * α k j) * ht j
  have hNs : N.IsSymm := isSymm_adjugate_mul h0 hAB
  have hent : ∀ k, (slopeMatrix α β (update s k (t k))).det = N k k := fun k => by
    rw [slopeMatrix_update_apply, ← hB, ← hA, det_updateCol_eq]
  by_cases hall : ∀ i j, B.det ∣ N i j
  · -- the columns of `B` span
    refine hone s hs ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_surjective_iff_isUnit.1
      fun v => ?_))
    choose S hS using hall
    have hBS : A = B * Matrix.of S := by
      refine smul_right_injective _ h0 (?_ : B.det • A = B.det • (B * Matrix.of S))
      have h1 : N = B.det • Matrix.of S := Matrix.ext hS
      rw [← Matrix.mul_smul, ← h1, hN, ← Matrix.mul_assoc, mul_adjugate, Matrix.smul_mul,
        Matrix.one_mul]
    obtain ⟨x, y, hxy⟩ := hspan v
    refine ⟨(fun k => (t k).2 * x k - (t k).1 * y k) +
      Matrix.of S *ᵥ (fun k => -(s k).2 * x k + (s k).1 * y k), ?_⟩
    rw [← hxy, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← hBS]
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, hA, slopeMatrix, Matrix.of_apply,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    linear_combination (β i k * x k + α i k * y k) * ht k
  push Not at hall
  obtain ⟨i, j, hij⟩ := hall
  have hlt : ∀ {k : ι}, ¬B.det ∣ N k k → P s := fun {k} hk =>
    hred s k (t k) hs h0 (by
      rw [hent, ← hB]
      refine lt_of_le_of_ne (Nat.le_of_dvd (Int.natAbs_pos.2 h0) ?_) fun h => hk ?_
      · exact Int.natCast_dvd.1 (Int.gcd_dvd_left _ _)
      · rw [← Int.natAbs_dvd, ← h]
        exact Int.gcd_dvd_right _ _)
  by_cases hii : B.det ∣ N i i
  swap
  · exact hlt hii
  by_cases hjj : B.det ∣ N j j
  swap
  · exact hlt hjj
  have hne : i ≠ j := fun h => hij (h ▸ hii)
  obtain ⟨m, hm⟩ := hii
  -- a slope in the place `i` with the same determinant, and the sum with twice the determinant
  set b : ℤ × ℤ := (1 - m) • s i + (1 : ℤ) • t i with hb
  have hbdet : (slopeMatrix α β (update s i b)).det = B.det := by
    rw [hb, det_slopeMatrix_update, update_eq_self, ← hB, hent, hm]
    ring
  have hsum : (slopeMatrix α β (update s i (s i + b))).det = 2 * B.det := by
    have h := det_slopeMatrix_update (α := α) (β := β) (s := s) i 1 1 (s i) b
    rw [one_smul, one_smul, update_eq_self, ← hB, hbdet] at h
    rw [h]
    ring
  have hbr : (s i).1 * b.2 - (s i).2 * b.1 = 1 := by
    simp only [hb, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination ht i
  -- the determinants in the place `j` have become smaller
  set F := (slopeMatrix α β (update (update s i b) j (t j))).det with hF
  have hFd : B.det * F = B.det * N j j - N i j ^ 2 := by
    have h2 := det_mul_det_updateCol_updateCol (A := A) h0 hne
    rw [← hN, hNs.apply i j, ← slopeMatrix_update_apply, ← slopeMatrix_update_apply] at h2
    have h3 := det_slopeMatrix_update (α := α) (β := β) (s := update s j (t j)) i (1 - m) 1
      (s i) (t i)
    rw [← hb, update_comm hne.symm, update_comm hne.symm, update_eq_self, hent,
      update_comm hne.symm] at h3
    rw [hF, h3, mul_add, one_mul, h2, hm]
    ring
  have hFn : ¬B.det ∣ F := fun ⟨c, hc⟩ => hij (by
    obtain ⟨l, hl⟩ := hjj
    refine (Int.pow_dvd_pow_iff two_ne_zero).1 ⟨l - c, ?_⟩
    rw [hc, hl] at hFd
    linear_combination hFd)
  have hcb : IsCoprime b.1 b.2 := ⟨-(s i).2, (s i).1, by linear_combination hbr⟩
  have hcs : IsCoprime (s i + b).1 (s i + b).2 := ⟨b.2, -b.1, by
    simp only [Prod.fst_add, Prod.snd_add]
    linear_combination hbr⟩
  have h1 : P (update s i b) := hred _ j (t j) (hupd s i b hs hcb) (hbdet ▸ h0) (by
    rw [hbdet, ← hF]
    refine lt_of_le_of_ne (Nat.le_of_dvd (Int.natAbs_pos.2 h0)
      (Int.natCast_dvd.1 (Int.gcd_dvd_left _ _))) fun h => hFn ?_
    rw [← Int.natAbs_dvd, ← h]
    exact Int.gcd_dvd_right _ _)
  have hG : (slopeMatrix α β (update (update s i (s i + b)) j (t j))).det = N j j + F := by
    have h := det_slopeMatrix_update (α := α) (β := β) (s := update s j (t j)) i 1 1 (s i) b
    rw [one_smul, one_smul, update_comm hne.symm, update_comm hne.symm, update_eq_self, hent,
      update_comm hne.symm, ← hF] at h
    rw [h]
    ring
  have h2 : P (update s i (s i + b)) := hred _ j (t j) (hupd s i _ hs hcs)
    (by rw [hsum]; exact mul_ne_zero two_ne_zero h0) (by
    rw [hsum, hG]
    set u := Int.gcd (2 * B.det) (N j j + F) with hu
    obtain ⟨v, hv⟩ : (u : ℤ) ∣ 2 * B.det := Int.gcd_dvd_left _ _
    have hnd : ¬B.det.natAbs ∣ u := fun h => hFn ((Int.dvd_add_right hjj).1
      ((Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 h)).trans (Int.gcd_dvd_right _ _)))
    have hv' : 2 * B.det.natAbs = u * v.natAbs := by
      have h := congrArg Int.natAbs hv
      simpa [Int.natAbs_mul] using h
    by_contra hle
    push Not at hle
    have hd0 : 0 < B.det.natAbs := Int.natAbs_pos.2 h0
    rcases (show v.natAbs = 0 ∨ v.natAbs = 1 ∨ v.natAbs = 2 ∨ 3 ≤ v.natAbs by omega) with
      h | h | h | h
    · rw [h] at hv'
      omega
    · exact hnd ⟨2, by rw [h] at hv'; omega⟩
    · exact hnd ⟨1, by rw [h] at hv'; omega⟩
    · nlinarith)
  have h := hsub' i (s i) b hbr (by rw [update_eq_self, hbdet, ← hB]; exact mul_self_pos.2 h0) h1 h2
  rwa [update_eq_self] at h

end ComparisonTheorems.Walker
