import Canon.Algebra.Vertex.Rational

open VertexOperator

noncomputable section

namespace CommutativeChiralModel

/-- The binomial coefficient of `ℂ` at a negative integer,
`C(-k-1, j) = (-1)^j C(k+j, j)`.
See more: Dijkgraaf, A geometrical approach to two-dimensional conformal field theory, §4.2,
pdf p. 54.
-/
theorem choose_neg_natCast_sub_one (k j : ℕ) :
    Ring.choose (-(k : ℂ) - 1) j = (-1) ^ j * ((k + j).choose j : ℂ) := by
  rw [show -(k : ℂ) - 1 = -((k + 1 : ℕ) : ℂ) by push_cast; ring, Ring.choose_neg,
    show ((k + 1 : ℕ) : ℂ) + j - 1 = ((k + j : ℕ) : ℂ) by push_cast; ring, Ring.choose_natCast,
    Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, Int.cast_negOnePow_natCast, smul_eq_mul]

/-- A sum over `j : ℕ` of terms supported at `(j : ℤ) = k`.
See more: Dijkgraaf, A geometrical approach to two-dimensional conformal field theory, §4.2,
pdf p. 54.
-/
theorem finsum_ite_natCast_eq {M : Type*} [AddCommMonoid M] (k : ℤ) (f : ℕ → M) :
    ∑ᶠ j : ℕ, (if (j : ℤ) = k then f j else 0) = if 0 ≤ k then f k.toNat else 0 := by
  split_ifs with hk
  · rw [finsum_eq_single _ k.toNat fun j hj => if_neg (by omega), if_pos (by omega)]
  · exact finsum_eq_zero_of_forall_eq_zero fun j => if_neg (by omega)

/-- A function on `ℕ` supported at `(j : ℤ) = k` has finite support.
See more: Dijkgraaf, A geometrical approach to two-dimensional conformal field theory, §4.2,
pdf p. 54.
-/
theorem finite_support_ite_natCast_eq {M : Type*} [AddCommMonoid M] (k : ℤ) (f : ℕ → M) :
    (Function.support fun j : ℕ => if (j : ℤ) = k then f j else 0).Finite :=
  (Set.finite_singleton k.toNat).subset fun j hj => by
    by_contra h
    exact hj (if_neg (by rw [Set.mem_singleton_iff] at h; omega))

/-- The Borcherds identity of a commutative chiral algebra with `Y(a, z) = a`,
`C(m, -1-r)` against `(-1)^q C(r, q)` at `m + n + r = -2`.
See more: Dijkgraaf, A geometrical approach to two-dimensional conformal field theory, §4.2,
pdf p. 54.
-/
theorem choose_borcherds (m n r : ℤ) (h : m + n + r = -2) :
    (if 0 ≤ -1 - r then Ring.choose (m : ℂ) (-1 - r).toNat else 0) =
      (if 0 ≤ -1 - n then (-1) ^ (-1 - n).toNat * Ring.choose (r : ℂ) (-1 - n).toNat else 0) -
        (-1 : ℂ) ^ r *
          (if 0 ≤ -1 - m then (-1) ^ (-1 - m).toNat * Ring.choose (r : ℂ) (-1 - m).toNat
            else 0) := by
  rcases le_or_gt 0 r with hr | hr
  · obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le hr
    rw [if_neg (show ¬0 ≤ -1 - (r : ℤ) by omega), Int.cast_natCast, zpow_natCast]
    rcases le_or_gt 0 m with hm | hm
    · rw [if_neg (show ¬0 ≤ -1 - m by omega), mul_zero, sub_zero,
        if_pos (show 0 ≤ -1 - n by omega), Ring.choose_natCast,
        Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
    · rcases le_or_gt 0 n with hn | hn
      · rw [if_neg (show ¬0 ≤ -1 - n by omega), zero_sub, if_pos (show 0 ≤ -1 - m by omega),
          Ring.choose_natCast,
          Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, mul_zero, neg_zero]
      · obtain ⟨p, hp⟩ : ∃ p : ℕ, -1 - m = p := ⟨(-1 - m).toNat, by omega⟩
        obtain ⟨q, hq⟩ : ∃ q : ℕ, -1 - n = q := ⟨(-1 - n).toNat, by omega⟩
        obtain rfl : r = p + q := by omega
        rw [if_pos (show 0 ≤ -1 - m by omega), if_pos (show 0 ≤ -1 - n by omega), hp, hq,
          Int.toNat_natCast, Int.toNat_natCast,
          Ring.choose_natCast, Ring.choose_natCast, Nat.choose_symm_add]
        have h2 : (-1 : ℂ) ^ (p + q) * (-1) ^ p = (-1) ^ q := by
          rw [pow_add, mul_right_comm, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
            one_mul]
        linear_combination ((p + q).choose q : ℂ) * h2
  · obtain ⟨s, hs⟩ : ∃ s : ℕ, -1 - r = s := ⟨(-1 - r).toNat, by omega⟩
    have hr' : r = -(s : ℤ) - 1 := by omega
    have hz : (-1 : ℂ) ^ r = -(-1) ^ s := by
      rw [hr', zpow_sub₀ (neg_ne_zero.mpr one_ne_zero), zpow_neg, zpow_natCast, zpow_one,
        ← inv_pow, inv_neg_one, div_neg, div_one]
    have hc (j : ℕ) : Ring.choose (r : ℂ) j = (-1) ^ j * ((s + j).choose j : ℂ) := by
      rw [hr', Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one,
        choose_neg_natCast_sub_one]
    rw [if_pos (show 0 ≤ -1 - r by omega), hs, Int.toNat_natCast, hz, hc, hc]
    rcases le_or_gt 0 m with hm | hm
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hm
      rw [Int.cast_natCast, Ring.choose_natCast, if_neg (show ¬0 ≤ -1 - (m : ℤ) by omega),
        mul_zero, sub_zero]
      rcases le_or_gt 0 n with hn | hn
      · rw [if_neg (show ¬0 ≤ -1 - n by omega), Nat.choose_eq_zero_of_lt (by omega),
          Nat.cast_zero]
      · obtain ⟨q, hq⟩ : ∃ q : ℕ, -1 - n = q := ⟨(-1 - n).toNat, by omega⟩
        obtain rfl : m = q + s := by omega
        rw [if_pos (show 0 ≤ -1 - n by omega), hq, Int.toNat_natCast, ← mul_assoc, ← pow_add,
          ← two_mul, pow_mul,
          neg_one_sq, one_pow, one_mul, Nat.add_comm s q, Nat.choose_symm_add]
    · obtain ⟨p, hp⟩ : ∃ p : ℕ, -1 - m = p := ⟨(-1 - m).toNat, by omega⟩
      have hm' : m = -(p : ℤ) - 1 := by omega
      rw [if_pos (show 0 ≤ -1 - m by omega), if_neg (show ¬0 ≤ -1 - n by omega), hp,
        Int.toNat_natCast, hm', Int.cast_sub,
        Int.cast_neg, Int.cast_natCast, Int.cast_one, choose_neg_natCast_sub_one,
        Nat.add_comm s p, Nat.choose_symm_add]
      have h2 : (-1 : ℂ) ^ p * (-1) ^ p = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      linear_combination (-(-1) ^ s * ((p + s).choose s : ℂ)) * h2

variable (R : Type*) [CommRing R] [Algebra ℂ R]

/-- A vertex operator on `R` is determined by its modes.
See more: Dijkgraaf, A geometrical approach to two-dimensional conformal field theory, §4.2,
pdf p. 54.
-/
theorem ext_ncoeff {X Y : VertexOperator ℂ R} (h : ∀ n : ℤ, ncoeff X n = ncoeff Y n) : X = Y := by
  apply HVertexOperator.coeff_inj
  funext k
  have hk := h (-k - 1)
  simp only [VertexOperator.ncoeff, LinearMap.coe_mk, AddHom.coe_mk, neg_sub,
    sub_neg_eq_add] at hk
  rwa [show (1 : ℤ) + k - 1 = k by ring] at hk

variable {R} in
/-- The coefficients of the constant field of multiplication by `a` are bounded below.
See more: Dijkgraaf, A geometrical approach to two-dimensional conformal field theory, §4.2,
pdf p. 54.
-/
theorem bddBelow_mulCoeff (a x : R) :
    BddBelow (Function.support fun y : ℤ =>
      (if y = 0 then LinearMap.mulLeft ℂ a else 0) x) :=
  ⟨0, fun k hk => by
    by_contra h
    exact hk (show (if k = 0 then LinearMap.mulLeft ℂ a else 0) x = 0 by
      rw [if_neg (by omega)]; rfl)⟩

/-- The state-field map `a ↦ Y(a, z) = a` (multiplication by `a`, the mode `a_(-1)`).
See more: Dijkgraaf, A geometrical approach to two-dimensional conformal field theory, §4.2,
pdf p. 54.
-/
def field : R →ₗ[ℂ] VertexOperator ℂ R where
  toFun a := VertexOperator.of_coeff _ (bddBelow_mulCoeff a)
  map_add' a b := ext_ncoeff R fun n => by
    rw [map_add, Pi.add_apply, ncoeff_of_coeff, ncoeff_of_coeff, ncoeff_of_coeff]
    split_ifs
    · ext x
      simp only [LinearMap.add_apply, LinearMap.mulLeft_apply, add_mul]
    · rw [add_zero]
  map_smul' c a := ext_ncoeff R fun n => by
    rw [map_smul, Pi.smul_apply, ncoeff_of_coeff, ncoeff_of_coeff, RingHom.id_apply]
    split_ifs
    · ext x
      simp only [LinearMap.smul_apply, LinearMap.mulLeft_apply, smul_mul_assoc]
    · rw [smul_zero]

/-- The modes of `Y(a, z) = a` on a vector.
See more: Dijkgraaf, A geometrical approach to two-dimensional conformal field theory, §4.2,
pdf p. 54.
-/
theorem ncoeff_field_apply (a : R) (n : ℤ) (v : R) :
    ncoeff (field R a) n v = if n = -1 then a * v else 0 := by
  simp only [field, LinearMap.coe_mk, AddHom.coe_mk, ncoeff_of_coeff]
  by_cases h : n = -1
  · rw [if_pos (by omega), if_pos h, LinearMap.mulLeft_apply]
  · rw [if_neg (by omega), if_neg h, LinearMap.zero_apply]

variable [Nontrivial R]

/-- The commutative chiral algebra of a nonzero commutative `ℂ`-algebra `R`: `|0⟩ = 1`,
`Y(a, z) = a`, `ω = 0`, `c = 0`. Degenerate: the Virasoro algebra acts by zero.
See more: Dijkgraaf, A geometrical approach to two-dimensional conformal field theory, §4.2,
pdf p. 54.
-/
def chiralAlgebra : ChiralAlgebra R where
  vacuum := 1
  field := field R
  conformalVector := 0
  centralCharge := 0
  vacuum_ne_zero := one_ne_zero
  ncoeff_field_vacuum n := by
    ext v
    rw [ncoeff_field_apply, one_mul]
    split_ifs <;> rfl
  ncoeff_neg_one_vacuum a := by rw [ncoeff_field_apply, if_pos rfl, mul_one]
  ncoeff_vacuum_of_nonneg a n hn := by rw [ncoeff_field_apply, if_neg (by omega)]
  borcherds a b v m n r := by
    have hL (j : ℕ) : Ring.choose (m : ℂ) j •
        ncoeff (field R (ncoeff (field R a) (r + j) b)) (m + n - j) v =
          if (j : ℤ) = -1 - r then
            (if m + n + r = -2 then Ring.choose (m : ℂ) j • (a * b * v) else 0) else 0 := by
      simp only [ncoeff_field_apply]
      split_ifs <;> first | omega | simp only [smul_zero, zero_mul, mul_assoc]
    have hR (j : ℕ) : ((-1) ^ j * Ring.choose (r : ℂ) j) •
        (ncoeff (field R a) (m + r - j) (ncoeff (field R b) (n + j) v) -
          (-1 : ℂ) ^ r • ncoeff (field R b) (n + r - j) (ncoeff (field R a) (m + j) v)) =
          (if (j : ℤ) = -1 - n then (if m + n + r = -2 then
            ((-1) ^ j * Ring.choose (r : ℂ) j) • (a * b * v) else 0) else 0) +
          (if (j : ℤ) = -1 - m then (if m + n + r = -2 then
            (-((-1 : ℂ) ^ r * ((-1) ^ j * Ring.choose (r : ℂ) j))) • (a * b * v) else 0)
            else 0) := by
      simp only [ncoeff_field_apply]
      split_ifs <;> first | omega | (simp only [mul_zero, smul_zero, sub_zero, zero_sub,
        add_zero, zero_add, mul_assoc] <;> (rw [mul_left_comm b a v]; module))
    rw [finsum_congr hL, finsum_congr hR, finsum_add_distrib (finite_support_ite_natCast_eq _ _)
      (finite_support_ite_natCast_eq _ _), finsum_ite_natCast_eq, finsum_ite_natCast_eq,
      finsum_ite_natCast_eq]
    have hc := choose_borcherds m n r
    by_cases hs : m + n + r = -2
    · have hc := hc hs
      simp only [if_pos hs] at hc ⊢
      split_ifs at hc ⊢ <;> linear_combination (norm := module) hc • (a * b * v)
    · simp only [if_neg hs, ite_self, add_zero]
  ncoeff_one_conformalVector := by
    simp only [map_zero, Pi.zero_apply, smul_zero]
  ncoeff_two_conformalVector := by simp only [map_zero, Pi.zero_apply]
  ncoeff_three_conformalVector := by
    simp only [map_zero, Pi.zero_apply, zero_div, zero_smul]
  ncoeff_conformalVector_of_four_le j _ := by simp only [map_zero, Pi.zero_apply]
  translation a n := by
    refine LinearMap.ext fun v => ?_
    simp only [ncoeff_field_apply, LinearMap.smul_apply, zero_mul, ite_self, smul_ite,
      smul_zero]
    split_ifs with h
    · rw [show n = 0 by omega, Int.cast_zero, neg_zero, zero_smul]
    · rfl
  iSup_eigenspace := by
    refine eq_top_iff.mpr fun x _ => Submodule.mem_iSup_of_mem 0 ?_
    simp only [map_zero, Pi.zero_apply, CharP.cast_eq_zero, Module.End.eigenspace_zero,
      LinearMap.ker_zero, Submodule.mem_top]

/-- The modes of the commutative chiral algebra: `a_(n) v = a v` at `n = -1`, else `0`.
See more: Dijkgraaf, A geometrical approach to two-dimensional conformal field theory, §4.2,
pdf p. 54.
-/
theorem ncoeff_chiralAlgebra_field (a : R) (n : ℤ) (v : R) :
    ncoeff ((chiralAlgebra R).field a) n v = if n = -1 then a * v else 0 :=
  ncoeff_field_apply R a n v

end CommutativeChiralModel
