/-
The weights of the torus on the cohomology of line bundles on covers of the projective line.
-/
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The weights of an edge in torus localisation

A torus acts on the projective line with the fixed points `0` and `∞`, with weight `t` on the
tangent line at `0`.  Let `f` be the cover `z ↦ z ^ d`, and `L` an equivariant line bundle of degree
`l` on the target, with weight `a` on the fibre at `0`.  The source then turns with weight
`u = t / d` at `0`, and `f^* L` has degree `n = l * d`.

We compute the action of the torus on the cohomology of `f^* L` from the two affine lines that cover
the source.  The sections over their common part are the Laurent polynomials in `z`, the multiples
of the frame at `0`, and `z ^ k` has the weight `a - k * u`.  A section is regular at `0` if no
exponent is negative, and at `∞` if no exponent exceeds `n`.  So `H⁰` is the intersection of two
spaces of Laurent polynomials, and `H¹` is the quotient by their sum.

## Main results

* `FurtherNotions.EdgeWeights.det_globalAction`: the product of the weights on `H⁰`.
* `FurtherNotions.EdgeWeights.det_obstructionAction`: the product of the weights on `H¹`.
* `FurtherNotions.EdgeWeights.movingDet_tangent`: that of the nonzero weights on `H⁰(f^* T)`.
* `FurtherNotions.EdgeWeights.det_tautological`: the product of the weights on `H¹(f^* O(-1))`.
-/

noncomputable section

open Finset LaurentPolynomial

namespace FurtherNotions.EdgeWeights

variable {K : Type*} [Field K]

/-! ### The cohomology of a line bundle -/

/-- The action of the torus on the sections over the common part of the two affine lines: `z ^ k`
has the weight `a - k * u`, if `u` is the weight on the tangent line at `0` and `a` the one on the
fibre there. -/
def sectionAction (u a : K) : Module.End K K[T;T⁻¹] :=
  (AddMonoidAlgebra.basis ℤ K).constr K fun k => (a - k * u) • T k

/-- The sections that are regular at `0`. -/
def nearZero (K : Type*) [Field K] : Submodule K K[T;T⁻¹] :=
  AddMonoidAlgebra.supported K K (Set.Ici 0)

/-- The sections of a line bundle of degree `n` that are regular at `∞`. -/
def nearInfinity (K : Type*) [Field K] (n : ℤ) : Submodule K K[T;T⁻¹] :=
  AddMonoidAlgebra.supported K K (Set.Iic n)

/-- The monomial `z ^ k` has the weight `a - k * u`. -/
lemma sectionAction_T (u a : K) (k : ℤ) : sectionAction u a (T k) = (a - k * u) • T k :=
  (AddMonoidAlgebra.basis ℤ K).constr_basis K _ k

/-- The frame at `∞` of the pull back of a line bundle of degree `l` has the weight `a - l * t`, as
the fibre at `∞` of the bundle itself. -/
lemma sectionAction_frameInfinity (t a : K) (l : ℤ) {d : ℕ} (hd : (d : K) ≠ 0) :
    sectionAction (t / d) a (T (l * d)) = (a - l * t) • T (l * d) := by
  rw [sectionAction_T, Int.cast_mul, Int.cast_natCast, mul_assoc, mul_div_cancel₀ _ hd]

/-- The torus multiplies the coefficient of `z ^ k` by `a - k * u`. -/
lemma coeff_sectionAction (u a : K) (s : K[T;T⁻¹]) (k : ℤ) :
    (sectionAction u a s).coeff k = (a - k * u) * s.coeff k := by
  induction s using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, mul_add]
  | C_mul_T n c =>
    rw [← smul_eq_C_mul, map_smul, sectionAction_T]
    by_cases h : n = k <;> simp [h, mul_comm]

/-- The torus preserves the sections that are regular at `0`. -/
lemma sectionAction_mem_nearZero (u a : K) {s : K[T;T⁻¹]} (hs : s ∈ nearZero K) :
    sectionAction u a s ∈ nearZero K :=
  AddMonoidAlgebra.mem_supported'.2 fun k hk => by
    rw [coeff_sectionAction, AddMonoidAlgebra.mem_supported'.1 hs k hk, mul_zero]

/-- The torus preserves the sections that are regular at `∞`. -/
lemma sectionAction_mem_nearInfinity (u a : K) {n : ℤ} {s : K[T;T⁻¹]}
    (hs : s ∈ nearInfinity K n) : sectionAction u a s ∈ nearInfinity K n :=
  AddMonoidAlgebra.mem_supported'.2 fun k hk => by
    rw [coeff_sectionAction, AddMonoidAlgebra.mem_supported'.1 hs k hk, mul_zero]

/-- The action of the torus on `H⁰` of a line bundle of degree `n`: on the sections that are regular
at both fixed points. -/
def globalAction (u a : K) (n : ℤ) : Module.End K ↥(nearZero K ⊓ nearInfinity K n) :=
  (sectionAction u a).restrict fun _ hs =>
    ⟨sectionAction_mem_nearZero u a hs.1, sectionAction_mem_nearInfinity u a hs.2⟩

/-- The action of the torus on `H¹` of a line bundle of degree `n`: on the quotient by the sums of a
section that is regular at `0` and one that is regular at `∞`. -/
def obstructionAction (u a : K) (n : ℤ) :
    Module.End K (K[T;T⁻¹] ⧸ (nearZero K ⊔ nearInfinity K n)) :=
  Submodule.mapQ _ _ (sectionAction u a) <| sup_le
    (fun _ hs => Submodule.mem_sup_left (sectionAction_mem_nearZero u a hs))
    (fun _ hs => Submodule.mem_sup_right (sectionAction_mem_nearInfinity u a hs))

/-- A linear combination of finitely many monomials has the given coefficients. -/
lemma coeff_sum_T {s : Finset ℤ} (c : s → K) (k : s) :
    (∑ i, c i • (T i : K[T;T⁻¹])).coeff k = c k := by
  simp [AddMonoidAlgebra.coeff_sum]

/-- The sections that are regular at both fixed points are those without exponents outside the
interval from `0` to `n`. -/
lemma mem_nearZero_inf_nearInfinity {n : ℤ} {s : K[T;T⁻¹]} :
    s ∈ nearZero K ⊓ nearInfinity K n ↔ ∀ k ∉ Icc 0 n, s.coeff k = 0 := by
  simp only [nearZero, nearInfinity, Submodule.mem_inf, AddMonoidAlgebra.mem_supported', mem_Icc,
    not_and_or, or_imp, forall_and, Set.mem_Ici, Set.mem_Iic]

/-- The monomials `z ^ k` with `0 ≤ k ≤ n` are a basis of `H⁰`. -/
lemma exists_globalBasis (n : ℤ) :
    ∃ b : Module.Basis (Icc 0 n) K ↥(nearZero K ⊓ nearInfinity K n),
      ∀ k, (b k : K[T;T⁻¹]) = T k := by
  have hT (k : Icc 0 n) : (T k : K[T;T⁻¹]) ∈ nearZero K ⊓ nearInfinity K n :=
    mem_nearZero_inf_nearInfinity.2 fun j hj => by
      rw [T_apply, if_neg fun h : (k : ℤ) = j => hj (h ▸ k.2)]
  have hli : LinearIndependent K fun k : Icc 0 n =>
      (⟨T k, hT k⟩ : ↥(nearZero K ⊓ nearInfinity K n)) :=
    .of_comp (Submodule.subtype _)
      ((AddMonoidAlgebra.basis ℤ K).linearIndependent.comp _ Subtype.val_injective)
  refine ⟨.mk hli ?_, fun k => by rw [Module.Basis.mk_apply]⟩
  intro s _
  have h : s = ∑ k : Icc 0 n, (s : K[T;T⁻¹]).coeff k • ⟨T k, hT k⟩ := by
    refine Subtype.ext (LaurentPolynomial.ext fun j => ?_)
    by_cases hj : j ∈ Icc 0 n
    · rw [Submodule.coe_sum]
      exact (coeff_sum_T (fun k => (s : K[T;T⁻¹]).coeff k) ⟨j, hj⟩).symm
    · rw [mem_nearZero_inf_nearInfinity.1 s.2 j hj,
        mem_nearZero_inf_nearInfinity.1 (Subtype.property _) j hj]
  rw [h]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- A section is a sum of one that is regular at `0` and one that is regular at `∞` if and only if
it has no exponent `k` with `n < k < 0`. -/
lemma mem_nearZero_sup_nearInfinity {n : ℤ} {s : K[T;T⁻¹]} :
    s ∈ nearZero K ⊔ nearInfinity K n ↔ ∀ k ∈ Ioo n 0, s.coeff k = 0 := by
  constructor
  · intro hs k hk
    obtain ⟨hk, hk0⟩ := mem_Ioo.1 hk
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hs
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      AddMonoidAlgebra.mem_supported'.1 hp k (by simpa using hk0),
      AddMonoidAlgebra.mem_supported'.1 hq k (by simpa using hk), add_zero]
  · intro h
    refine Submodule.mem_sup.2 ⟨.ofCoeff (s.coeff.filter (0 ≤ ·)), ?_,
      .ofCoeff (s.coeff.filter fun k => ¬ 0 ≤ k), ?_, ?_⟩
    · exact AddMonoidAlgebra.mem_supported'.2 fun k hk => Finsupp.filter_apply_neg (0 ≤ ·) _ hk
    · refine AddMonoidAlgebra.mem_supported'.2 fun k hk => ?_
      by_cases hk0 : 0 ≤ k
      · exact Finsupp.filter_apply_neg (fun k => ¬ 0 ≤ k) _ (not_not.2 hk0)
      · exact (Finsupp.filter_apply_pos (fun k => ¬ 0 ≤ k) _ hk0).trans
          (h k (mem_Ioo.2 ⟨not_le.1 hk, not_le.1 hk0⟩))
    · exact LaurentPolynomial.ext fun k => congr($(Finsupp.filter_add_filter_not s.coeff _) k)

/-- The classes of the monomials `z ^ k` with `n < k < 0` are a basis of `H¹`. -/
lemma exists_obstructionBasis (n : ℤ) :
    ∃ b : Module.Basis (Ioo n 0) K (K[T;T⁻¹] ⧸ (nearZero K ⊔ nearInfinity K n)),
      ∀ k, b k = Submodule.mkQ _ (T k) := by
  have hli : LinearIndependent K fun k : Ioo n 0 =>
      Submodule.mkQ (nearZero K ⊔ nearInfinity K n) (T k) := by
    refine Fintype.linearIndependent_iff.2 fun c h k => ?_
    rw [← coeff_sum_T c k]
    refine mem_nearZero_sup_nearInfinity.1 ((Submodule.Quotient.mk_eq_zero _).1 ?_) k k.2
    exact (map_sum (Submodule.mkQ _) (fun i => c i • T i) _).trans h
  refine ⟨.mk hli ?_, fun k => by rw [Module.Basis.mk_apply]⟩
  rintro x -
  obtain ⟨s, rfl⟩ := Submodule.mkQ_surjective _ x
  have h : Submodule.mkQ (nearZero K ⊔ nearInfinity K n) s =
      ∑ k : Ioo n 0, s.coeff k • Submodule.mkQ _ (T k) := by
    refine ((Submodule.Quotient.eq _).2 (mem_nearZero_sup_nearInfinity.2 fun k hk => ?_)).trans
      (map_sum (Submodule.mkQ _) (fun k : Ioo n 0 => s.coeff k • T k) _)
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_sum_T (fun k => s.coeff k) ⟨k, hk⟩,
      sub_self]
  rw [h]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-! ### The products of the weights -/

section Determinant

variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module K V]

/-- The determinant of an operator is the product of its eigenvalues on a basis of eigenvectors. -/
lemma det_eq_prod (b : Module.Basis ι K V) (f : Module.End K V) (w : ι → K)
    (h : ∀ i, f (b i) = w i • b i) : LinearMap.det f = ∏ i, w i := by
  classical
  rw [← LinearMap.det_toMatrix b, ← Matrix.det_diagonal]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply, h, map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
    Matrix.diagonal_apply, Finsupp.single_apply]
  split_ifs with h1 h2 h2 <;> simp_all

/-- The determinant of the moving part of an operator, its restriction to its range. -/
def movingDet (f : Module.End K V) : K :=
  LinearMap.det (f.restrict (p := LinearMap.range f) (q := LinearMap.range f) fun x _ => ⟨x, rfl⟩)

/-- The determinant of the moving part of an operator is the product of its nonzero eigenvalues on a
basis of eigenvectors. -/
lemma movingDet_eq_prod [DecidableEq K] (b : Module.Basis ι K V) (f : Module.End K V) (w : ι → K)
    (h : ∀ i, f (b i) = w i • b i) : movingDet f = ∏ i with w i ≠ 0, w i := by
  have hb (i : {i // w i ≠ 0}) : b i ∈ LinearMap.range f :=
    ⟨(w i)⁻¹ • b i, by rw [map_smul, h, smul_smul, inv_mul_cancel₀ i.2, one_smul]⟩
  have hli : LinearIndependent K fun i : {i // w i ≠ 0} => (⟨b i, hb i⟩ : LinearMap.range f) :=
    .of_comp (Submodule.subtype _) (b.linearIndependent.comp _ Subtype.val_injective)
  have hsp : ⊤ ≤ (Submodule.span K (Set.range fun i : {i // w i ≠ 0} =>
      (⟨b i, hb i⟩ : LinearMap.range f))).comap f.rangeRestrict := by
    rw [← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    by_cases hi : w i = 0
    · rw [SetLike.mem_coe, Submodule.mem_comap,
        show f.rangeRestrict (b i) = 0 from Subtype.ext ((h i).trans (by simp [hi]))]
      exact Submodule.zero_mem _
    · rw [SetLike.mem_coe, Submodule.mem_comap,
        show f.rangeRestrict (b i) = w i • ⟨b i, hb ⟨i, hi⟩⟩ from Subtype.ext (h i)]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
  rw [movingDet, det_eq_prod (.mk hli (by rintro ⟨_, x, rfl⟩ -; exact hsp trivial)) _ (fun i => w i)
    fun i => by rw [Module.Basis.mk_apply]; exact Subtype.ext (h i)]
  exact (Finset.prod_subtype _ (by simp) w).symm

end Determinant

/-- The monomials `z ^ k` are eigenvectors of the action on `H⁰`. -/
lemma globalAction_apply (u a : K) {n k : ℤ} (s : ↥(nearZero K ⊓ nearInfinity K n))
    (h : (s : K[T;T⁻¹]) = T k) : globalAction u a n s = (a - k * u) • s :=
  Subtype.ext <| (congrArg (sectionAction u a) h).trans <| (sectionAction_T u a k).trans <| by
    rw [Submodule.coe_smul, h]

/-- The product of the weights of the torus on `H⁰` of a line bundle of degree `n`. -/
theorem det_globalAction (u a : K) (n : ℤ) :
    LinearMap.det (globalAction u a n) = ∏ k ∈ Icc 0 n, (a - k * u) := by
  obtain ⟨b, hb⟩ := exists_globalBasis (K := K) n
  rw [det_eq_prod b _ (fun k => a - k * u) fun k => globalAction_apply u a _ (hb k)]
  exact prod_coe_sort (Icc 0 n) fun k : ℤ => a - k * u

/-- The product of the nonzero weights of the torus on `H⁰` of a line bundle of degree `n`. -/
theorem movingDet_globalAction [DecidableEq K] (u a : K) (n : ℤ) :
    movingDet (globalAction u a n) = ∏ k ∈ Icc 0 n with a - (k : ℤ) * u ≠ 0, (a - k * u) := by
  obtain ⟨b, hb⟩ := exists_globalBasis (K := K) n
  rw [movingDet_eq_prod b _ (fun k => a - k * u) fun k => globalAction_apply u a _ (hb k),
    prod_filter, prod_filter]
  exact prod_coe_sort (Icc 0 n) fun k : ℤ => if a - k * u ≠ 0 then a - k * u else 1

/-- The product of the weights of the torus on `H¹` of a line bundle of degree `n`. -/
theorem det_obstructionAction (u a : K) (n : ℤ) :
    LinearMap.det (obstructionAction u a n) = ∏ k ∈ Ioo n 0, (a - k * u) := by
  obtain ⟨b, hb⟩ := exists_obstructionBasis (K := K) n
  rw [det_eq_prod b _ (fun k => a - k * u) fun k => ?_]
  · exact prod_coe_sort (Ioo n 0) fun k : ℤ => a - k * u
  · rw [hb]
    exact (congrArg (Submodule.mkQ _) (sectionAction_T u a k)).trans (map_smul _ _ _)

/-! ### Covers of the line -/

/-- A product over the integers from `0` to `n` is one over natural numbers. -/
lemma prod_Icc_int (n : ℕ) (g : ℤ → K) : ∏ k ∈ Icc 0 (n : ℤ), g k = ∏ k ∈ range (n + 1), g k :=
  prod_nbij' Int.toNat (fun k => k) (by simp) (by simp) (by simp +contextual)
    (by simp) fun k hk => by rw [Int.toNat_of_nonneg (mem_Icc.1 hk).1]

/-- A product over the integers between `-m` and `0` is one over natural numbers. -/
lemma prod_Ioo_int (m : ℕ) (g : ℤ → K) : ∏ k ∈ Ioo (-m : ℤ) 0, g k = ∏ j ∈ Ico 1 m, g (-j) :=
  prod_nbij' Int.natAbs (fun k => -k) (by simp only [mem_Ioo, mem_Ico]; omega)
    (by simp only [mem_Ioo, mem_Ico]; omega) (by simp only [mem_Ioo]; omega)
    (by simp) fun k hk => by rw [Int.ofNat_natAbs_of_nonpos (mem_Ioo.1 hk).2.le, neg_neg]

/-- The product of the nonzero weights of the torus on `H⁰(f^* T)`, for the tangent bundle `T` of
the line and the cover `f` of degree `d`. -/
theorem movingDet_tangent [CharZero K] {t : K} (ht : t ≠ 0) {d : ℕ} (hd : d ≠ 0) :
    movingDet (globalAction (t / d) t (2 * d)) =
      (-1) ^ d * (d.factorial : K) ^ 2 * t ^ (2 * d) / (d : K) ^ (2 * d) := by
  classical
  have hd' : (d : K) ≠ 0 := Nat.cast_ne_zero.2 hd
  have hP : ∏ j ∈ range d, ((j + 1 : ℕ) : K) * (t / d) = d.factorial * (t / d) ^ d := by
    rw [prod_mul_distrib, prod_const, card_range, ← Nat.cast_prod, prod_range_add_one_eq_factorial]
  have hne (j : ℕ) : ((j + 1 : ℕ) : K) * (t / d) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 j.succ_ne_zero) (div_ne_zero ht hd')
  have h1 (j : ℕ) (hj : j ∈ range d) :
      t - (((d - 1 - j : ℕ) : ℤ) : K) * (t / d) = ((j + 1 : ℕ) : K) * (t / d) := by
    rw [Nat.sub_sub, add_comm 1, Nat.cast_sub (mem_range.1 hj)]
    push_cast
    field_simp
    ring
  have h2 (j : ℕ) :
      t - (((d + (j + 1) : ℕ) : ℤ) : K) * (t / d) = -1 * (((j + 1 : ℕ) : K) * (t / d)) := by
    push_cast
    field_simp
    ring
  rw [movingDet_globalAction, prod_filter, show (2 * d : ℤ) = (2 * d : ℕ) by push_cast; rfl,
    prod_Icc_int, show 2 * d + 1 = d + (d + 1) by ring, prod_range_add, prod_range_succ',
    ← prod_range_reflect, prod_congr rfl fun j hj => by rw [h1 j hj, if_pos (hne j)], hP,
    prod_congr rfl fun j _ => by
      rw [h2 j, if_pos (mul_ne_zero (neg_ne_zero.2 one_ne_zero) (hne j))],
    prod_mul_distrib, hP, prod_const, card_range, if_neg (by simp [mul_div_cancel₀, hd'])]
  ring

/-- The product of the weights of the torus on `H¹(f^* O(-1))`, for the cover `f` of degree `d`. -/
theorem det_tautological (t a : K) (d : ℕ) :
    LinearMap.det (obstructionAction (t / d) a (-d)) =
      ∏ j ∈ Ico 1 d, (a + (j : K) * t / (d : K)) := by
  rw [det_obstructionAction, prod_Ioo_int]
  refine prod_congr rfl fun j _ => ?_
  push_cast
  ring

end FurtherNotions.EdgeWeights
