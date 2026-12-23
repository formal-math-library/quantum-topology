/-
The quasi-R-matrix exists at every unit of every commutative ring, in finite type.
-/
import Canon.Lemmas.QuantumGroup.QuasiRFamily.Unique
import Canon.Lemmas.QuantumGroup.QuasiRFamily.FiniteType
import Canon.Lemmas.QuantumGroup.RMatrix.OrthogonalExpansion
import Canon.Lemmas.QuantumGroup.RMatrix.QuasiDivided
import Canon.Lemmas.QuantumGroup.UhIntegral.RootVector
import Canon.Lemmas.QuantumGroup.RepFd.Integrality
import Canon.Lemmas.QuantumGroup.BarField

/-!
# Existence of the quasi-R-matrix at a unit of a commutative ring

Let `C` be a Cartan datum of finite type and `w` a longest word.  Over `ℚ(X)` the component of
degree `ν` of the quasi-R-matrix is a combination of the tensors `σω(M) ⊗ σ(M)`, where `M` runs
over the ordered monomials in the divided powers of the root vectors of `w` of degree `ν`
(`Uq.quasiR_eq_sum_pbwFiber`).  These monomials lie in Lusztig's integral form of the positive
part and the coefficients lie in `ℤ[X, X⁻¹]`, so the family can be specialised at every unit of
every commutative ring.

* `Uq.pbwDividedE_mem_lusztigFormPos`: the monomials are integral.
* `Uq.inv_pbwNorm_mul_mem_laurentSubalgebra`: the coefficients are integral.
* `RestrictedUq.exists_isQuasiRMatrix`: the quasi-R-matrix exists at every unit.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace Uq

open LusztigAlgebraB LusztigFree

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- The ordered monomials in the divided powers of the root vectors `E_γ` of a reduced word lie
in the integral form of the positive part, at the parameter `v = X⁻¹`. -/
theorem pbwDividedE_mem_lusztigFormPosOver_vParameter (hC : C.IsFiniteType) {u : List I}
    (hu : C.IsReducedWord u) (m : Fin u.length → ℕ) :
    pbwDividedE vParameter C (E (RatFunc ℚ) vParameter (RootDatum.rootLattice C))
        (F (RatFunc ℚ) vParameter (RootDatum.rootLattice C))
        (fun i => K (RatFunc ℚ) vParameter (RootDatum.rootLattice C) (Finsupp.single i 1))
        (fun i => K (RatFunc ℚ) vParameter (RootDatum.rootLattice C) (Finsupp.single i (-1)))
        u m ∈
      lusztigFormPosOver (laurentSubalgebra ℤ ℚ) vParameter (RootDatum.rootLattice C) := by
  have hpos : pbwDividedE vParameter C (E (RatFunc ℚ) vParameter (RootDatum.rootLattice C))
      (F (RatFunc ℚ) vParameter (RootDatum.rootLattice C))
      (fun i => K (RatFunc ℚ) vParameter (RootDatum.rootLattice C) (Finsupp.single i 1))
      (fun i => K (RatFunc ℚ) vParameter (RootDatum.rootLattice C) (Finsupp.single i (-1)))
      u m ∈ posPart (RatFunc ℚ) vParameter (RootDatum.rootLattice C) := by
    refine list_prod_mem fun x hx => ?_
    obtain ⟨r, rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hx)
    have h := (braidWord_take_E_mem_posPart (k := RatFunc ℚ) (q := vParameter) hC
      inv_mk0_X_pow_ne_one hu r).1
    rw [← rootVectorE_eq_braidWord hC inv_mk0_X_pow_ne_one] at h
    exact Subalgebra.smul_mem _ (pow_mem h _) _
  obtain ⟨y, hy⟩ : pbwDividedE vParameter C (E (RatFunc ℚ) vParameter (RootDatum.rootLattice C))
      (F (RatFunc ℚ) vParameter (RootDatum.rootLattice C))
      (fun i => K (RatFunc ℚ) vParameter (RootDatum.rootLattice C) (Finsupp.single i 1))
      (fun i => K (RatFunc ℚ) vParameter (RootDatum.rootLattice C) (Finsupp.single i (-1)))
      u m ∈ LinearMap.range (toUq hC).toLinearMap := by
    rw [range_toUq, posSub_eq_posPart]
    exact hpos
  rw [AlgHom.toLinearMap_apply] at hy
  have h2 : star C y ∈ pbwMonomials C u := by
    rw [mem_pbwMonomials_iff_toUq_star hC]
    exact ⟨m, by rw [star_star, hy]⟩
  have h3 := star_mem_dividedPowerSubalgebra C (laurentSubalgebra ℤ ℚ)
    (mem_integralForm_of_mem_pbwMonomials hC hu h2)
  rw [star_star] at h3
  rw [← hy]
  exact toUq_mem_lusztigFormPosOver hC h3

/-- The bar involution of `ℚ(X)` maps `ℤ[X, X⁻¹]` into itself. -/
theorem ratFuncBar_mem_laurentSubalgebra {x : RatFunc ℚ} (hx : x ∈ laurentSubalgebra ℤ ℚ) :
    ratFuncBar x ∈ laurentSubalgebra ℤ ℚ := by
  unfold laurentSubalgebra at hx
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with rfl | rfl
    · rw [Units.val_mk0, ratFuncBar_X]
      exact Algebra.subset_adjoin (Or.inr (Units.val_inv_eq_inv_val (genericParameter ℚ)).symm)
    · rw [Units.val_inv_eq_inv_val, map_inv₀, Units.val_mk0, ratFuncBar_X, inv_inv]
      exact Algebra.subset_adjoin (Or.inl rfl)
  | algebraMap a =>
    rw [eq_intCast, map_intCast]
    exact intCast_mem _ a
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | mul y z _ _ hy hz => rw [map_mul]; exact mul_mem hy hz

/-- **The ordered monomials in the divided powers of the root vectors `E_γ` of a reduced word
lie in Lusztig's integral form of the positive part** of the generic quantum group. -/
theorem pbwDividedE_mem_lusztigFormPos (hC : C.IsFiniteType) {u : List I}
    (hu : C.IsReducedWord u) (m : Fin u.length → ℕ) :
    pbwDividedE (genericParameter ℚ) C
        (E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
        (F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
        (fun i => K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
          (Finsupp.single i 1))
        (fun i => K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
          (Finsupp.single i (-1)))
        u m ∈
      lusztigFormPos ℤ ℚ (RootDatum.rootLattice C) := by
  have hq : Units.map (ratFuncBar : RatFunc ℚ →* RatFunc ℚ) vParameter = genericParameter ℚ := by
    ext
    rw [Units.coe_map, MonoidHom.coe_coe, vParameter, Units.val_inv_eq_inv_val, map_inv₀,
      Units.val_mk0, ratFuncBar_X, inv_inv]
  have h := fieldChange_mem_lusztigFormPosOver (A := laurentSubalgebra ℤ ℚ) hq
    (fun a => ⟨⟨_, ratFuncBar_mem_laurentSubalgebra a.2⟩, rfl⟩)
    (pbwDividedE_mem_lusztigFormPosOver_vParameter hC hu m)
  have h1 : fieldChange ratFuncBar vParameter (genericParameter ℚ) (RootDatum.rootLattice C) hq
      (pbwDividedE vParameter C (E (RatFunc ℚ) vParameter (RootDatum.rootLattice C))
        (F (RatFunc ℚ) vParameter (RootDatum.rootLattice C))
        (fun i => K (RatFunc ℚ) vParameter (RootDatum.rootLattice C) (Finsupp.single i 1))
        (fun i => K (RatFunc ℚ) vParameter (RootDatum.rootLattice C) (Finsupp.single i (-1)))
        u m) =
      pbwDividedE (genericParameter ℚ) C
        (E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
        (F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
        (fun i => K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
          (Finsupp.single i 1))
        (fun i => K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
          (Finsupp.single i (-1))) u m := by
    unfold pbwDividedE
    rw [map_list_prod, List.map_reverse, List.map_ofFn]
    congr 3
    funext r
    rw [Function.comp_apply, fieldChange_dividedPower,
      fieldChange_rootVectorE _ inv_mk0_X_pow_ne_one, map_pow, hq]
  rwa [h1] at h

omit [Fintype I] [DecidableEq I] in
variable (C) in
/-- The coefficient of the tensor of two monomials in divided powers of root vectors in the
quasi-R-matrix: the inverse of the norm of the monomial times the square of the product of the
quantum factorials lies in `ℤ[X, X⁻¹]`. -/
theorem inv_pbwNorm_mul_mem_laurentSubalgebra (u : List I) (m : Fin u.length → ℕ) :
    (pbwNorm (genericParameter ℚ) C u m)⁻¹ *
        ((∏ r, qFactorial ((genericParameter ℚ) ^ C.d (u.get r)) (m r)) *
          ∏ r, qFactorial ((genericParameter ℚ) ^ C.d (u.get r)) (m r)) ∈
      laurentSubalgebra ℤ ℚ := by
  have hX : ((genericParameter ℚ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ∈
      (laurentSubalgebra ℤ ℚ).toSubring := Algebra.subset_adjoin (Or.inl rfl)
  have hX' : (((genericParameter ℚ)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ∈
      (laurentSubalgebra ℤ ℚ).toSubring := Algebra.subset_adjoin (Or.inr rfl)
  rw [pbwNorm, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine prod_mem fun r _ => ?_
  set d := C.d (u.get r) with hd
  set e : ℤ := (d : ℤ) - C.dHeight (C.wordRoot u r) with he
  set v : (RatFunc ℚ)ˣ := (genericParameter ℚ ^ d)⁻¹ with hv
  have hvne : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1 := fun n hn h => by
    rw [hv, inv_pow, inv_eq_one, ← pow_mul] at h
    exact genericParameter_pow_ne_one _ (Nat.mul_ne_zero (C.d_pos _).ne' hn) h
  have hvA : (v : RatFunc ℚ) ∈ (laurentSubalgebra ℤ ℚ).toSubring := by
    rw [hv, ← inv_pow, Units.val_pow_eq_pow_val]
    exact pow_mem hX' _
  have hvA' : ((v⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ∈ (laurentSubalgebra ℤ ℚ).toSubring := by
    rw [hv, inv_inv, Units.val_pow_eq_pow_val]
    exact pow_mem hX _
  have hcoef := quasiCoeff_mul_qFactorial_mul_qFactorial_mem (laurentSubalgebra ℤ ℚ).toSubring
    hvne hvA hvA' (m r)
  have hsum : ∀ t : ℕ, (∑ s ∈ Finset.range (t + 1),
      ((genericParameter ℚ ^ (C.pairing (u.get r) (u.get r) * (s : ℤ)) : (RatFunc ℚ)ˣ) :
        RatFunc ℚ)) =
      ∑ s ∈ Finset.range (t + 1), ((v ^ (-2 : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ s := by
    intro t
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Units.val_pow_eq_pow_val, hv, inv_zpow', neg_neg, ← zpow_natCast (genericParameter ℚ) d,
      ← zpow_mul, ← zpow_natCast (_ ^ _) s, ← zpow_mul]
    congr 2
    rw [CartanDatum.pairing, C.cartan_diag, hd]
  have hmem : ((genericParameter ℚ ^ (-e) : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ m r * (-1) ^ m r *
      (quasiCoeff (RatFunc ℚ) v (m r) * qFactorial v (m r) * qFactorial v (m r)) ∈
      (laurentSubalgebra ℤ ℚ).toSubring :=
    mul_mem (mul_mem (pow_mem (val_zpow_mem _ _ hX hX' _) _)
      (pow_mem (neg_mem (one_mem _)) _)) hcoef
  change _ ∈ (laurentSubalgebra ℤ ℚ).toSubring
  convert hmem using 1
  have hq0 : ((genericParameter ℚ ^ e : (RatFunc ℚ)ˣ) : RatFunc ℚ)⁻¹ =
      ((genericParameter ℚ ^ (-e) : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
    rw [zpow_neg, Units.val_inv_eq_inv_val]
  have hd2 : (v : RatFunc ℚ) - ((v⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
      -1 * (((genericParameter ℚ ^ d : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
        (((genericParameter ℚ ^ d)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ)) := by
    rw [hv, inv_inv]
    ring
  have h1 : ((-1 : RatFunc ℚ) ^ m r) * (-1) ^ m r = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  have hf : qFactorial v (m r) = qFactorial (genericParameter ℚ ^ d) (m r) := by
    rw [hv, qFactorial_inv]
  rw [Finset.prod_congr rfl fun t _ => hsum t, quasiCoeff, hd2, hf, Words.cst, ← hd, mul_inv,
    ← inv_pow, mul_inv, inv_inv, hq0, mul_pow, mul_pow]
  linear_combination -(((genericParameter ℚ ^ (-e) : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ m r *
    (((genericParameter ℚ ^ d : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
      (((genericParameter ℚ ^ d)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ)) ^ m r *
    (∏ t ∈ Finset.range (m r), ∑ s ∈ Finset.range (t + 1),
      ((v ^ (-2 : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ s)⁻¹ *
    qFactorial (genericParameter ℚ ^ d) (m r) * qFactorial (genericParameter ℚ ^ d) (m r)) * h1

omit [Fintype I] [DecidableEq I] in
/-- The anti-involution `σ` maps the integral form of the positive part into itself. -/
theorem sigma_mem_lusztigFormPos {x : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)}
    (hx : x ∈ lusztigFormPos ℤ ℚ (RootDatum.rootLattice C)) :
    sigma (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) x ∈
      lusztigFormPos ℤ ℚ (RootDatum.rootLattice C) := by
  change x ∈ lusztigFormPosOver _ _ _ at hx
  unfold lusztigFormPosOver at hx
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨i, n, rfl⟩ := hy
    rw [sigma_dividedPower, sigma_E]
    exact Algebra.subset_adjoin ⟨i, n, rfl⟩
  | algebraMap a =>
    rw [Algebra.algebraMap_eq_smul_one]
    change sigma _ _ _ ((a : RatFunc ℚ) • (1 : Uq (RatFunc ℚ) (genericParameter ℚ)
      (RootDatum.rootLattice C))) ∈ _
    rw [map_smul, sigma_one]
    exact Subalgebra.smul_mem _ (one_mem _) a
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | mul y z _ _ hy hz => rw [sigma_mul]; exact mul_mem hz hy

omit [Fintype I] [DecidableEq I] in
/-- `σ ω` maps the integral form of the positive part into that of the negative part. -/
theorem sigma_chevalleyHom_mem_lusztigFormNeg
    {x : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)}
    (hx : x ∈ lusztigFormPos ℤ ℚ (RootDatum.rootLattice C)) :
    sigma (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
        (chevalleyHom (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) x) ∈
      lusztigFormNeg ℤ ℚ (RootDatum.rootLattice C) := by
  change x ∈ lusztigFormPosOver _ _ _ at hx
  unfold lusztigFormPosOver at hx
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨i, n, rfl⟩ := hy
    rw [map_dividedPower, chevalleyHom_E, sigma_dividedPower, sigma_F]
    exact Algebra.subset_adjoin ⟨i, n, rfl⟩
  | algebraMap a =>
    rw [Algebra.algebraMap_eq_smul_one]
    change sigma _ _ _ (chevalleyHom _ _ _ ((a : RatFunc ℚ) • (1 : Uq (RatFunc ℚ)
      (genericParameter ℚ) (RootDatum.rootLattice C)))) ∈ _
    rw [map_smul, map_one, map_smul, sigma_one]
    exact Subalgebra.smul_mem _ (one_mem _) a
  | add y z _ _ hy hz => rw [map_add, map_add]; exact add_mem hy hz
  | mul y z _ _ hy hz => rw [map_mul, sigma_mul]; exact mul_mem hz hy

end Uq

namespace RestrictedUq

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {B : Type*} [CommRing B]
  {ζ : Bˣ}

/-- **The quasi-R-matrix exists at every unit of every commutative ring**, for a Cartan datum of
finite type.  With `RestrictedUq.IsQuasiRMatrix.eq` it is unique. -/
theorem exists_isQuasiRMatrix (hC : C.IsFiniteType) :
    ∃ Θ : (I →₀ ℤ) → RestrictedUq (RootDatum.rootLattice C) B ζ ⊗[B]
      RestrictedUq (RootDatum.rootLattice C) B ζ, IsQuasiRMatrix C B ζ Θ := by
  classical
  obtain ⟨w, hw⟩ := hC.exists_isLongestWord
  let _ := specializationAlgebra B ζ
  have hq := Uq.genericParameter_pow_ne_one
  have key : ∀ ν : I →₀ ℤ, ∃ (n : ℕ)
      (x y : Fin n → Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)),
      (∀ s, (x s).1 ∈ Uq.lusztigFormNeg ℤ ℚ (RootDatum.rootLattice C) ∧
          (x s).1 ∈ Uq.monomialSpan (RatFunc ℚ) (genericParameter ℚ) C (Uq.F _ _ _) ν ∧
          (y s).1 ∈ Uq.lusztigFormPos ℤ ℚ (RootDatum.rootLattice C) ∧
          (y s).1 ∈ Uq.monomialSpan (RatFunc ℚ) (genericParameter ℚ) C (Uq.E _ _ _) ν) ∧
        Uq.quasiFamily (genericParameter ℚ) C ν =
          ∑ s, (x s).1 ⊗ₜ[RatFunc ℚ] (y s).1 := by
    intro ν
    by_cases hν : ∃ m : Multiset I, Uq.multisetRoot C m = ν
    swap
    · refine ⟨0, Fin.elim0, Fin.elim0, fun s => s.elim0, ?_⟩
      rw [Uq.quasiFamily_of_forall_ne fun m hm => hν ⟨m, hm⟩, Fin.sum_univ_zero]
    obtain ⟨l, rfl⟩ := hν
    have hμ : (l.map (RootDatum.rootLattice C).root).sum = Uq.multisetRoot C l := rfl
    let q := genericParameter ℚ
    let S := Uq.pbwFiber C w (l.map (RootDatum.rootLattice C).root).sum
    let f : (Fin w.length → ℕ) → RatFunc ℚ := fun m =>
      ∏ r, qFactorial (q ^ C.d (w.get r)) (m r)
    let R := RootDatum.rootLattice C
    let M : (Fin w.length → ℕ) → Uq (RatFunc ℚ) q R := fun m =>
      pbwDividedE q C (Uq.E (RatFunc ℚ) q R) (Uq.F (RatFunc ℚ) q R)
        (fun i => Uq.K (RatFunc ℚ) q R (Finsupp.single i 1))
          (fun i => Uq.K (RatFunc ℚ) q R (Finsupp.single i (-1)))
        w m
    let D : (Fin w.length → ℕ) → Uq (RatFunc ℚ) q R := fun m =>
      (List.ofFn fun r => rootVectorE q C (Uq.E (RatFunc ℚ) q R) (Uq.F (RatFunc ℚ) q R)
        (fun i => Uq.K (RatFunc ℚ) q R (Finsupp.single i 1))
          (fun i => Uq.K (RatFunc ℚ) q R (Finsupp.single i (-1)))
        w r ^ m r).reverse.prod
    have hne : ∀ (i : I) (n : ℕ), qFactorial (q ^ C.d i) n ≠ 0 := fun i n =>
      KBinomial.qFactorial_ne_zero (fun j hj h => by
        rw [← pow_mul] at h
        exact hq _ (Nat.mul_ne_zero (C.d_pos i).ne' hj) h) n
    have hD : ∀ m, D m = f m • M m := by
      intro m
      have h1 : ∀ r : Fin w.length, rootVectorE q C (Uq.E (RatFunc ℚ) q R) (Uq.F (RatFunc ℚ) q R)
          (fun i => Uq.K (RatFunc ℚ) q R (Finsupp.single i 1))
          (fun i => Uq.K (RatFunc ℚ) q R (Finsupp.single i (-1))) w r ^ m r =
          qFactorial (q ^ C.d (w.get r)) (m r) • dividedPowerB (q ^ C.d (w.get r))
            (rootVectorE q C (Uq.E (RatFunc ℚ) q R) (Uq.F (RatFunc ℚ) q R)
              (fun i => Uq.K (RatFunc ℚ) q R (Finsupp.single i 1))
              (fun i => Uq.K (RatFunc ℚ) q R (Finsupp.single i (-1))) w r) (m r) := fun r =>
        (qFactorial_smul_dividedPower _ _ (hne _ _)).symm
      have h2 : ∀ (t : ℕ) (c : Fin t → RatFunc ℚ)
          (z : Fin t → Uq (RatFunc ℚ) q R),
          (List.ofFn fun r => c r • z r).reverse.prod =
            (∏ r, c r) • (List.ofFn z).reverse.prod := by
        intro t
        induction t with
        | zero => intro c z; simp
        | succ t ih =>
          intro c z
          rw [List.ofFn_succ, List.ofFn_succ, List.reverse_cons, List.reverse_cons,
            List.prod_append, List.prod_append, ih, List.prod_singleton, List.prod_singleton,
            Fin.prod_univ_succ, smul_mul_smul_comm, mul_comm (c 0)]
      simp only [D, h1]
      exact h2 _ _ _
    obtain ⟨hgr, -, ⟨-, hspan⟩, -⟩ :=
      Uq.linearIndependent_pbwMonomial (k := RatFunc ℚ) hC hq hw
    have hword : ∀ m ∈ S, ∃ b ∈ Words.wt (RatFunc ℚ) l,
      Words.eval (Uq.E (RatFunc ℚ) q R) b = M m := by
      intro m hm
      have hgrade : D m ∈ Uq.gradedPart (RatFunc ℚ) q (RootDatum.rootLattice C)
          (∑ r, m r • C.wordRoot w r) := by
        have h1 := SetLike.list_prod_map_mem_graded
          (A := Uq.gradedPart (RatFunc ℚ) q (RootDatum.rootLattice C))
          (List.finRange w.length).reverse (fun r => m r • C.wordRoot w r)
          (fun r => rootVectorE q C (Uq.E (RatFunc ℚ) q R) (Uq.F (RatFunc ℚ) q R)
            (fun i => Uq.K (RatFunc ℚ) q R (Finsupp.single i 1))
            (fun i => Uq.K (RatFunc ℚ) q R (Finsupp.single i (-1))) w r ^ m r)
          (fun r _ => SetLike.pow_mem_graded (m r) (hgr r).1)
        rwa [List.map_reverse, List.map_reverse, List.sum_reverse, ← List.ofFn_eq_map,
          ← List.ofFn_eq_map, List.sum_ofFn] at h1
      obtain ⟨z, hz⟩ : D m ∈ Uq.posSub q (RootDatum.rootLattice C) := by
        rw [Uq.posSub_eq_posPart, ← hspan]
        exact Submodule.subset_span ⟨m, rfl⟩
      refine ⟨(f m)⁻¹ • Words.comp l z, Submodule.smul_mem _ _ (Words.comp_mem_wt l z), ?_⟩
      rw [map_smul, Uq.eval_E_comp, hz, Uq.degreeProj_of_mem _ _ _ hgrade,
        if_pos ((Uq.mem_pbwFiber hw.1).mp hm), hD, smul_smul,
        inv_mul_cancel₀ (Finset.prod_ne_zero_iff.mpr fun r _ => hne _ _), one_smul]
    let c : (Fin w.length → ℕ) → laurentSubalgebra ℤ ℚ := fun m =>
      ⟨(-1) ^ l.card * ((Uq.pbwNorm q C w m)⁻¹ * (f m * f m)),
        mul_mem (pow_mem (neg_mem (one_mem _)) _)
          (Uq.inv_pbwNorm_mul_mem_laurentSubalgebra C w m)⟩
    have hPle : Uq.lusztigFormPos ℤ ℚ (RootDatum.rootLattice C) ≤
        Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C) :=
      Algebra.adjoin_mono fun _ hx => Or.inl (Or.inl hx)
    have hNle : Uq.lusztigFormNeg ℤ ℚ (RootDatum.rootLattice C) ≤
        Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C) :=
      Algebra.adjoin_mono fun _ hx => Or.inl (Or.inr hx)
    let e := S.equivFin.symm
    have hM : ∀ m, M m ∈ Uq.lusztigFormPos ℤ ℚ (RootDatum.rootLattice C) := fun m =>
      Uq.pbwDividedE_mem_lusztigFormPos hC hw.1 m
    have hy := fun m => Uq.sigma_mem_lusztigFormPos (hM m)
    have hx := fun m => (Uq.lusztigFormNeg ℤ ℚ (RootDatum.rootLattice C)).smul_mem
      (Uq.sigma_chevalleyHom_mem_lusztigFormNeg (hM m)) (c m)
    refine ⟨S.card, fun s => ⟨_, hNle (hx (e s))⟩, fun s => ⟨_, hPle (hy (e s))⟩,
      fun s => ⟨hx (e s), ?_, hy (e s), ?_⟩, ?_⟩
    · obtain ⟨b, hb, hbM⟩ := hword (e s) (e s).2
      dsimp only
      rw [← hbM, ← Uq.evalRev_F]
      exact Submodule.smul_mem _ (c (e s) : RatFunc ℚ) (Uq.evalRev_mem_monomialSpan _ hb)
    · obtain ⟨b, hb, hbM⟩ := hword (e s) (e s).2
      dsimp only
      rw [← hbM, ← Uq.evalRev_E]
      exact Uq.evalRev_mem_monomialSpan _ hb
    rw [Uq.quasiFamily_multisetRoot, Uq.quasiR_eq_sum_pbwFiber hC hq hw, map_smul, map_sum,
      Finset.smul_sum, ← Finset.sum_coe_sort, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, Algebra.TensorProduct.comm_tmul]
    change (-1 : RatFunc ℚ) ^ l.card • ((Uq.pbwNorm q C w (e s))⁻¹ •
        (Uq.sigma (RatFunc ℚ) q R (Uq.chevalleyHom (RatFunc ℚ) q R (D (e s))) ⊗ₜ[RatFunc ℚ]
          Uq.sigma (RatFunc ℚ) q R (D (e s)))) =
      ((c (e s) : RatFunc ℚ) • Uq.sigma (RatFunc ℚ) q R
          (Uq.chevalleyHom (RatFunc ℚ) q R (M (e s)))) ⊗ₜ[RatFunc ℚ]
        Uq.sigma (RatFunc ℚ) q R (M (e s))
    rw [hD, map_smul, map_smul, map_smul, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
      ← TensorProduct.smul_tmul', smul_smul, smul_smul, smul_smul]
    congr 1
    simp only [c, mul_assoc]
  choose n x y hxy hsum using key
  exact ⟨fun ν => ∑ s, ofLusztigForm (RootDatum.rootLattice C) B ζ (x ν s) ⊗ₜ[B]
      ofLusztigForm (RootDatum.rootLattice C) B ζ (y ν s),
    isQuasiRMatrix_of_isSpecialization (Uq.isQuasiRMatrix_quasiFamily hC hq)
      fun ν => ⟨n ν, x ν, y ν, hxy ν, hsum ν, rfl⟩⟩

end RestrictedUq

end QuantumGroup
