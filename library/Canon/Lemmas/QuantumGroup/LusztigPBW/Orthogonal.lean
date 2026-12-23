/-
Orthogonality, norms and spanning of the PBW monomials of Lusztig's algebra `f`.
-/
import Canon.Lemmas.Crystal.Global.Star
import Canon.Lemmas.QuantumGroup.KBinomial
import Canon.Lemmas.QuantumGroup.LusztigBridge.Braid
import Canon.Lemmas.QuantumGroup.LusztigPBW.BraidSubstInv
import Canon.Lemmas.QuantumGroup.LusztigPositive
import Canon.Lemmas.QuantumGroup.PBW.DividedBasis
import Canon.Lemmas.QuantumGroup.PBW.MonomialForm
import Canon.Lemmas.QuantumGroup.PBW.Theorem

/-!
# The PBW monomials of `f` are orthogonal

Let `C` be a Cartan datum of finite type and `f` Lusztig's algebra over `ℚ(q)`, identified with
the positive part of the quantum group `U` at the parameter `v = q⁻¹` by
`LusztigAlgebraB.toUq`.  The PBW monomials `LusztigAlgebraB.pbwMonomials C u` of a word `u` are
ordered products, in increasing order, of divided powers of the root vectors of the operators
`T'_{i,-1}`.  The anti-involution `σ` of `U`, which is the anti-involution `*` of `f`, carries
them to the ordered monomials `pbwDividedE`, in decreasing order, in the divided powers of the
root vectors of the operators `T_i` (`LusztigAlgebraB.mem_pbwMonomials_iff_toUq_star`), for
which the form of `U⁺` is known (`Uq.posForm_prod_rootVectorE_pow`).  Since `*` preserves
Lusztig's form, and Lusztig's form on the weight space `f_ν` is `v ^ (∑ d_i ν_i)` times the form
of `U⁺`, this gives:

* `LusztigAlgebraB.form_eq_zero_of_mem_pbwMonomials`: for a reduced word the PBW monomials are
  pairwise orthogonal;
* `LusztigAlgebraB.exists_form_self_of_mem_pbwMonomials`: the norm of the monomial with exponents
  `c` is `∏_r ∏_(s = 1)^(c r) (1 - q_(i_r) ^ (2 s))⁻¹`;
* `LusztigAlgebraB.span_pbwMonomials`: for a longest word the PBW monomials span `f`.
-/

namespace QuantumGroup

section scalars

variable {k : Type*} [Field k] {v : kˣ}

/-- The scalar in the norm of a divided power: for `v` not a root of unity,
`([c]_v!)⁻² (v / (v - v⁻¹)) ^ c ∏_(t < c) ∑_(s ≤ t) v ^ (2 s) = ∏_(s = 1)^c (1 - v ^ (-2 s))⁻¹`. -/
theorem inverse_qFactorial_sq_mul_eq_prod (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) (c : ℕ) :
    Ring.inverse (qFactorial v c) ^ 2 * (((v : k) - ((v⁻¹ : kˣ) : k))⁻¹ * (v : k)) ^ c *
        ∏ t ∈ Finset.range c, ∑ s ∈ Finset.range (t + 1), (v : k) ^ (2 * s) =
      ∏ s ∈ Finset.range c, (1 - ((v⁻¹ : kˣ) : k) ^ (2 * (s + 1)))⁻¹ := by
  have key : ∀ A B : k, A ≠ 0 → B ≠ 0 → A ^ 2 - 1 ≠ 0 → B ^ 2 - 1 ≠ 0 →
      ((A - A⁻¹) / (B - B⁻¹))⁻¹ ^ 2 * ((B - B⁻¹)⁻¹ * B) * ((A ^ 2 - 1) / (B ^ 2 - 1)) =
        (1 - A⁻¹ ^ 2)⁻¹ := by
    intro A B hA hB hA2 hB2
    have e1 : A - A⁻¹ = (A ^ 2 - 1) / A := by
      field_simp
    have e2 : B - B⁻¹ = (B ^ 2 - 1) / B := by
      field_simp
    have e3 : 1 - A⁻¹ ^ 2 = (A ^ 2 - 1) / A ^ 2 := by
      field_simp
    rw [e1, e2, e3]
    field_simp
  induction c with
  | zero => simp
  | succ c ih =>
    have hv0 : (v : k) ≠ 0 := v.ne_zero
    have h1 : (v : k) - (v : k)⁻¹ ≠ 0 := KBinomial.sub_inv_ne_zero hv
    have hne : ∀ n : ℕ, n ≠ 0 → (v : k) ^ n - 1 ≠ 0 := by
      intro n hn h
      apply hv n hn
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_one]
      linear_combination h
    have hq : qInt v ((c : ℤ) + 1) =
        ((v : k) ^ (c + 1) - ((v : k) ^ (c + 1))⁻¹) / ((v : k) - (v : k)⁻¹) := by
      rw [qInt_eq_div v h1]
      congr 1
      rw [zpow_neg, ← Nat.cast_succ, zpow_natCast]
    have hg : ∑ s ∈ Finset.range (c + 1), (v : k) ^ (2 * s) =
        (((v : k) ^ (c + 1)) ^ 2 - 1) / ((v : k) ^ 2 - 1) := by
      rw [eq_div_iff (hne 2 (by omega)), ← pow_mul, mul_comm (c + 1) 2]
      simp only [pow_mul]
      exact geom_sum_mul _ _
    have h3 : ((v : k) ^ (c + 1)) ^ 2 - 1 ≠ 0 := by
      rw [← pow_mul]
      exact hne _ (by omega)
    rw [Finset.prod_range_succ, Finset.prod_range_succ, ← ih, qFactorial_succ,
      Ring.inverse_eq_inv', mul_inv, hg, pow_succ (_ * (v : k)) c, hq,
      Units.val_inv_eq_inv_val, pow_mul' _ 2 (c + 1), inv_pow (v : k) (c + 1),
      ← key _ _ (pow_ne_zero (c + 1) hv0) hv0 h3 (hne 2 (by omega))]
    ring

end scalars

namespace Uq

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k]
  {q : kˣ}

/-- In finite type and for `q` not a root of unity, the ordered monomial in the divided powers
of the root vectors of a word, with exponents `c`, is homogeneous of degree `∑ r, c r • γ_r`,
where `γ_r` is the root of the position `r`. -/
theorem pbwDividedE_mem_gradedPart_of_isFiniteType (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (w : List I) (c : Fin w.length → ℕ) :
    pbwDividedE q C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
        (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
        (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w c ∈
      gradedPart k q (RootDatum.rootLattice C) (∑ r, c r • C.wordRoot w r) := by
  have hlift := fun (i : I) (x : FreeAlgebra k (I ⊕ I ⊕ I ⊕ I)) =>
    lift_braidSubst (C := C) hq i (braid k q hC hq i : _ →ₐ[k] _) (braid_E hC hq i)
      (braid_F hC hq i) (braid_K hC hq i) x
  rw [pbwDividedE_eq_smul]
  refine Submodule.smul_mem _ _ (prod_reverse_ofFn_mem_gradedPart _ _ fun r =>
    SetLike.pow_mem_graded (c r) ?_)
  rw [rootVectorE_eq_iterVec q C _ _ _ _ (fun i => (braid k q hC hq i : _ →ₐ[k] _)) hlift]
  exact OrderedMonomial.iterVec_mem_graded C _ _ (gradedPart k q (RootDatum.rootLattice C))
    (E_mem_gradedPart k q (RootDatum.rootLattice C))
    (fun j => (isBraidOp_braid hC hq j).map_gradedPart) w r

/-- **The form on the ordered monomials in divided powers.**  In finite type, for `q` not a
root of unity and a reduced word `w`, the ordered monomials in the divided powers of the root
vectors of `w` are pairwise orthogonal for the form on `U⁺`, and the norm of the monomial with
exponents `c`, multiplied by `q ^ (∑ d_j ν_j)` for its degree `ν = ∑ r, c r • γ_r`, is the
product over the positions `r`, with letter `i`, of `∏_(s = 1)^(c r) (1 - q_i ^ (-2 s))⁻¹`. -/
theorem zpow_dHeight_mul_posForm_pbwDividedE (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {w : List I} (hw : C.IsReducedWord w)
    (c c' : Fin w.length → ℕ) :
    ((q ^ C.dHeight (∑ r, c r • C.wordRoot w r) : kˣ) : k) *
        posForm q (RootDatum.rootLattice C)
          (pbwDividedE q C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
            (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
            (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w c)
          (pbwDividedE q C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
            (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
            (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w c') =
      if c = c' then ∏ r : Fin w.length, ∏ s ∈ Finset.range (c r),
        (1 - (((q ^ C.d (w.get r))⁻¹ : kˣ) : k) ^ (2 * (s + 1)))⁻¹
      else 0 := by
  rw [pbwDividedE_eq_smul, pbwDividedE_eq_smul, map_smul, map_smul, LinearMap.smul_apply,
    smul_eq_mul, smul_eq_mul, posForm_prod_rootVectorE_pow hC hq hw]
  by_cases h : c = c'
  · subst h
    rw [if_pos rfl, if_pos rfl, map_sum, val_zpow_sum, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ => ?_
    have hv : ∀ n : ℕ, n ≠ 0 → (q ^ C.d (w.get r)) ^ n ≠ 1 := fun n hn => by
      rw [← pow_mul]
      exact hq _ (Nat.mul_ne_zero (C.d_pos _).ne' hn)
    rw [← inverse_qFactorial_sq_mul_eq_prod hv (c r)]
    have h1 : ((q ^ C.dHeight (c r • C.wordRoot w r) : kˣ) : k) *
        (Words.cst q C (w.get r) *
          ((q ^ ((C.d (w.get r) : ℤ) - C.dHeight (C.wordRoot w r)) : kˣ) : k)) ^ c r =
        ((((q ^ C.d (w.get r) : kˣ) : k) - (((q ^ C.d (w.get r))⁻¹ : kˣ) : k))⁻¹ *
          ((q ^ C.d (w.get r) : kˣ) : k)) ^ c r := by
      rw [map_nsmul, nsmul_eq_mul, mul_comm (c r : ℤ), zpow_mul, zpow_natCast,
        Units.val_pow_eq_pow_val, ← mul_pow, mul_left_comm, ← Units.val_mul, ← zpow_add,
        add_sub_cancel, zpow_natCast]
      rfl
    have h2 : ∀ s : ℕ, ((q ^ (C.pairing (w.get r) (w.get r) * (s : ℤ)) : kˣ) : k) =
        ((q ^ C.d (w.get r) : kˣ) : k) ^ (2 * s) := fun s => by
      rw [CartanDatum.pairing, C.cartan_diag, ← Units.val_pow_eq_pow_val, ← zpow_natCast,
        ← zpow_natCast, ← zpow_mul]
      congr 2
      push_cast
      ring
    simp only [h2]
    rw [← h1]
    ring
  · rw [if_neg h, if_neg h, mul_zero, mul_zero, mul_zero]

end Uq

namespace LusztigAlgebraB

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- The PBW monomials of a word are the elements of `f` whose image under the anti-involution
`*` is, in `U⁺`, an ordered monomial, in decreasing order, in the divided powers of the root
vectors of the operators `T_i`. -/
theorem mem_pbwMonomials_iff_toUq_star (hC : C.IsFiniteType) (u : List I)
    (p : LusztigAlgebraB C) :
    p ∈ pbwMonomials C u ↔ ∃ c : Fin u.length → ℕ, toUq hC (star C p) =
      pbwDividedE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ C
        (Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
          (RootDatum.rootLattice C))
        (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
          (RootDatum.rootLattice C))
        (fun i => Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
          (RootDatum.rootLattice C) (Finsupp.single i 1))
        (fun i => Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
          (RootDatum.rootLattice C) (Finsupp.single i (-1))) u c := by
  have key := fun c : Fin u.length → ℕ => Uq.prod_dividedPower_rootVectorInv_eq_sigma
    (k := RatFunc ℚ) (q := (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹) (C := C)
    inv_mk0_X_pow_ne_one u c
  rw [mem_pbwMonomials_iff hC]
  refine exists_congr fun c => ?_
  simp only [LatticeDatum.rootLattice_root, ← Finsupp.single_neg]
  rw [key c, toUq_star]
  constructor
  · intro h
    rw [h, Uq.sigma_sigma]
  · intro h
    rw [← h, Uq.sigma_sigma]

/-- **Lusztig's form on the PBW monomials.**  In finite type and for a reduced word `u`, let
`p` and `p'` be the elements of `f` whose images under `*` are, in `U⁺`, the ordered monomials
in the divided powers of the root vectors of `u` with exponents `c` and `c'`.  They are
orthogonal when `c ≠ c'`, and for `c = c'` their form is the product over the positions `r` of
`u`, with letter `i`, of the factors `(1 - q_i ^ (2 s))⁻¹`, `1 ≤ s ≤ c r`. -/
theorem form_eq_of_toUq_star_eq (hC : C.IsFiniteType) {u : List I} (hu : C.IsReducedWord u)
    {p p' : LusztigAlgebraB C} {c c' : Fin u.length → ℕ}
    (hp : toUq hC (star C p) =
      pbwDividedE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ C
        (Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
          (RootDatum.rootLattice C))
        (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
          (RootDatum.rootLattice C))
        (fun i => Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
          (RootDatum.rootLattice C) (Finsupp.single i 1))
        (fun i => Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
          (RootDatum.rootLattice C) (Finsupp.single i (-1))) u c)
    (hp' : toUq hC (star C p') =
      pbwDividedE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ C
        (Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
          (RootDatum.rootLattice C))
        (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
          (RootDatum.rootLattice C))
        (fun i => Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
          (RootDatum.rootLattice C) (Finsupp.single i 1))
        (fun i => Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
          (RootDatum.rootLattice C) (Finsupp.single i (-1))) u c') :
    form C p p' = if c = c' then ∏ r : Fin u.length, ∏ s ∈ Finset.range (c r),
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d (u.get r)) ^ (2 * (s + 1)))⁻¹ else 0 := by
  have key := Uq.zpow_dHeight_mul_posForm_pbwDividedE hC inv_mk0_X_pow_ne_one hu c c'
  have hX : ∀ d : ℕ, ((((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ ^ d)⁻¹ :
      (RatFunc ℚ)ˣ) : RatFunc ℚ) = RatFunc.X ^ d := fun d => by
    rw [inv_pow, inv_inv, Units.val_pow_eq_pow_val, Units.val_mk0]
  simp only [hX] at key
  rw [← key, ← hp, ← hp', ← form_star]
  by_cases h0 : star C p = 0
  · rw [h0, map_zero, map_zero, map_zero, LinearMap.zero_apply, LinearMap.zero_apply, mul_zero]
  · obtain ⟨ν, hν, hmem⟩ := exists_mem_weightSpace_of_toUq_mem_gradedPart hC
      (hp ▸ Uq.pbwDividedE_mem_gradedPart_of_isFiniteType hC inv_mk0_X_pow_ne_one u c) h0
    rw [form_eq_posForm hC hmem, ← hν, C.dHeight_mapRange, zpow_natCast,
      Units.val_pow_eq_pow_val]

/-- **Orthogonality of the PBW monomials.**  In finite type, two distinct PBW monomials of a
reduced word are orthogonal for Lusztig's form on `f`. -/
theorem form_eq_zero_of_mem_pbwMonomials (hC : C.IsFiniteType) {u : List I}
    (hu : C.IsReducedWord u) {p p' : LusztigAlgebraB C} (hp : p ∈ pbwMonomials C u)
    (hp' : p' ∈ pbwMonomials C u) (hne : p ≠ p') : form C p p' = 0 := by
  obtain ⟨c, hc⟩ := (mem_pbwMonomials_iff_toUq_star hC u p).mp hp
  obtain ⟨c', hc'⟩ := (mem_pbwMonomials_iff_toUq_star hC u p').mp hp'
  rw [form_eq_of_toUq_star_eq hC hu hc hc', if_neg]
  rintro rfl
  exact hne (star_injective C (toUq_injective hC (hc.trans hc'.symm)))

/-- **The norms of the PBW monomials.**  In finite type, the norm for Lusztig's form of a PBW
monomial of a reduced word `u` is a product of factors `(1 - q_i ^ (2 s))⁻¹`: for some exponents
`c`, the product over the positions `r` of `u`, with letter `i`, of the factors with
`1 ≤ s ≤ c r`. -/
theorem exists_form_self_of_mem_pbwMonomials (hC : C.IsFiniteType) {u : List I}
    (hu : C.IsReducedWord u) {p : LusztigAlgebraB C} (hp : p ∈ pbwMonomials C u) :
    ∃ c : Fin u.length → ℕ, form C p p = ∏ r : Fin u.length, ∏ s ∈ Finset.range (c r),
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d (u.get r)) ^ (2 * (s + 1)))⁻¹ := by
  obtain ⟨c, hc⟩ := (mem_pbwMonomials_iff_toUq_star hC u p).mp hp
  exact ⟨c, by rw [form_eq_of_toUq_star_eq hC hu hc hc, if_pos rfl]⟩

/-- **The PBW monomials of a longest word span `f`.**  In finite type, every element of
Lusztig's algebra `f` is a linear combination of the PBW monomials of a longest word. -/
theorem span_pbwMonomials (hC : C.IsFiniteType) {w : List I} (hw : C.IsLongestWord w) :
    Submodule.span (RatFunc ℚ) (pbwMonomials C w) = ⊤ := by
  have hspan := (Uq.linearIndependent_pbwMonomial (k := RatFunc ℚ) hC inv_mk0_X_pow_ne_one
    hw).2.2.1.2
  rw [← Uq.posSub_eq_posPart, ← range_toUq hC] at hspan
  have ha : ∀ n : Fin w.length → ℕ, (∏ r, Ring.inverse (qFactorial
      ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ ^ C.d (w.get r)) (n r))) ≠ 0 :=
    fun n => Finset.prod_ne_zero_iff.mpr fun r _ => by
      rw [Ring.inverse_eq_inv']
      refine inv_ne_zero (KBinomial.qFactorial_ne_zero (fun m hm => ?_) _)
      rw [← pow_mul]
      exact inv_mk0_X_pow_ne_one _ (Nat.mul_ne_zero (C.d_pos _).ne' hm)
  have hD : ∀ n : Fin w.length → ℕ, ∃ p ∈ pbwMonomials C w, toUq hC (star C p) =
      pbwDividedE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ C
        (Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
          (RootDatum.rootLattice C))
        (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
          (RootDatum.rootLattice C))
        (fun i => Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
          (RootDatum.rootLattice C) (Finsupp.single i 1))
        (fun i => Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
          (RootDatum.rootLattice C) (Finsupp.single i (-1))) w n := by
    intro n
    have h1 : pbwDividedE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ C
        (Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
          (RootDatum.rootLattice C))
        (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
          (RootDatum.rootLattice C))
        (fun i => Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
          (RootDatum.rootLattice C) (Finsupp.single i 1))
        (fun i => Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹
          (RootDatum.rootLattice C) (Finsupp.single i (-1))) w n ∈
        LinearMap.range (toUq hC).toLinearMap := by
      rw [pbwDividedE_eq_smul, ← hspan]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
    obtain ⟨y, hy⟩ := h1
    refine ⟨star C y, (mem_pbwMonomials_iff_toUq_star hC w _).mpr ⟨n, ?_⟩, ?_⟩
    · rw [star_star]
      exact hy
    · rw [star_star]
      exact hy
  refine eq_top_iff.mpr fun x _ => ?_
  have h1 : toUq hC (star C x) ∈ LinearMap.range (toUq hC).toLinearMap := ⟨_, rfl⟩
  have h2 : LinearMap.range (toUq hC).toLinearMap ≤
      (Submodule.span (RatFunc ℚ) (pbwMonomials C w)).map
        ((toUq hC).toLinearMap ∘ₗ star C) := by
    rw [← hspan, Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    obtain ⟨p, hp, hpD⟩ := hD n
    refine ⟨(∏ r, Ring.inverse (qFactorial
      ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ ^ C.d (w.get r)) (n r)))⁻¹ • p,
      Submodule.smul_mem _ _ (Submodule.subset_span hp), ?_⟩
    rw [map_smul, LinearMap.comp_apply, AlgHom.toLinearMap_apply, hpD, pbwDividedE_eq_smul,
      inv_smul_smul₀ (ha n)]
  obtain ⟨y, hy, hxy⟩ := h2 h1
  have h3 : y = x := star_injective C (toUq_injective hC hxy)
  rwa [h3] at hy

end LusztigAlgebraB

end QuantumGroup
