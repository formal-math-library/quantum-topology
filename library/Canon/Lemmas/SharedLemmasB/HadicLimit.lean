/-
The h-adic quantum group is the limit of its presented truncations.
-/
import Canon.Lemmas.SharedLemmasB.HadicRescale
import Canon.Lemmas.Hadic.Truncation.Tensor
import Canon.Lemmas.QuantumGroup.UhRelations
import Canon.Lemmas.QuantumGroup.UqAtEquiv
import Canon.RepresentationTheory.QuantumGroup.HabiroLe.HAdicAlgebra

/-!
# The h-adic quantum group as a limit

The library has the `h`-adic quantum group of a Cartan datum as a quotient of a ring of power series
over a free algebra, and over `ℂ` as the inverse limit of the algebras that the same relations
present modulo the powers of `h`.  This file identifies them at `q = e^h`.

## Main results

* `SharedLemmasB.exists_algEquiv_uh`: the isomorphism, which matches the generators and the `K_i`.
-/

open PowerSeries QuantumGroup

noncomputable section

namespace SharedLemmasB

namespace HadicLimit

open HadicRescale

/-- A natural number as a constant series. -/
theorem nsmul_one_eq_C (c : ℕ) : (c • 1 : ℂ⟦X⟧) = PowerSeries.C (c : ℂ) := by
  rw [nsmul_one, map_natCast]

/-- The rational number `1 / m!` is the constant polynomial `1 / m!`. -/
theorem algebraMap_inv_factorial (m : ℕ) :
    algebraMap ℚ (Polynomial ℂ) ((m.factorial : ℚ)⁻¹) = Polynomial.C ((m.factorial : ℂ)⁻¹) := by
  rw [IsScalarTower.algebraMap_apply ℚ ℂ, Polynomial.algebraMap_eq, map_inv₀, map_natCast]

/-- The two forms of the series `sinh (c h T) / sinh (c h)`. -/
theorem sinhQuotient_eq (c : ℕ) : sinhQuotient c = UhB.cartanSeries ℂ (c • 1) := by
  have h : (PowerSeries.mk fun m => if Even m then (c : ℂ) ^ m / ((m + 1).factorial : ℂ) else 0) =
      (UhB.sinhc ℂ).subst (X * C (c : ℂ)) := by
    rw [subst_X_mul_C]
    ext m
    rw [coeff_mk, coeff_rescale, UhB.sinhc, coeff_mk]
    split_ifs
    · rw [div_eq_mul_inv, map_inv₀, map_natCast]
    · rw [mul_zero]
  rw [sinhQuotient, h, nsmul_one_eq_C, UhB.cartanSeries, invOfUnit_eq' _ 1 (by
    rw [subst_X_mul_C, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale, UhB.sinhc, coeff_mk]
    simp)]
  congr 1
  rw [subst_cartanArg_C]
  ext1 m
  rw [coeff_mk, coeff_C_mul, coeff_rescale, UhB.sinhc, coeff_mk]
  split_ifs
  · rw [algebraMap_inv_factorial, mul_pow, ← map_pow, pow_succ', div_eq_mul_inv, map_mul]
    ring
  · rw [mul_zero, mul_zero]

section Truncated

variable {B : Type*} [Ring B] [Algebra ℂ⟦X⟧ B] [IsAdicComplete (Ideal.span {(X : ℂ⟦X⟧)}) B]

/-- The value of a series whose terms vanish from the `n`-th on. -/
theorem cartanEval_eq_sum {n : ℕ} (hn : ∀ x : B, (X ^ n : ℂ⟦X⟧) • x = 0) (b : B)
    (P : (Polynomial ℂ)⟦X⟧) :
    UhB.cartanEval ℂ b P = ∑ m ∈ Finset.range n, (X ^ m : ℂ⟦X⟧) • UhB.polyHom ℂ b (coeff m P) := by
  obtain ⟨y, hy⟩ := Hadic.hsum_spec (X : ℂ⟦X⟧) (fun m => UhB.polyHom ℂ b (coeff m P)) n
  exact sub_eq_zero.1 (hy.trans (hn y))

end Truncated

variable {I : Type} (C : CartanDatum I) (n : ℕ)

/-- The truncation with the ring structure that comes from its algebra structure. -/
def Level : Type := Uh.Level C.cartan C.d n

instance : Semiring (Level C n) := inferInstanceAs (Semiring (Uh.Level C.cartan C.d n))

instance : Algebra ℂ⟦X⟧ (Level C n) := inferInstanceAs (Algebra ℂ⟦X⟧ (Uh.Level C.cartan C.d n))

instance : Ring (Level C n) := Algebra.semiringToRing ℂ⟦X⟧

/-- The class of a noncommutative polynomial in the generators. -/
def mk : FreeAlgebra ℂ⟦X⟧ (Uh.Gen I) →ₐ[ℂ⟦X⟧] Level C n :=
  RingQuot.mkAlgHom ℂ⟦X⟧ (Uh.Rel C.cartan C.d n)

/-- The defining relations hold in the truncation. -/
theorem mk_rel {x y : FreeAlgebra ℂ⟦X⟧ (Uh.Gen I)} (h : Uh.Rel C.cartan C.d n x y) :
    mk C n x = mk C n y :=
  RingQuot.mkAlgHom_rel ℂ⟦X⟧ h

/-- The class of a difference is the difference of the classes. -/
theorem mk_sub (x y : FreeAlgebra ℂ⟦X⟧ (Uh.Gen I)) : mk C n (x - y) = mk C n x - mk C n y := by
  refine eq_sub_of_add_eq ?_
  rw [← map_add]
  exact congrArg (mk C n) (sub_add_cancel x y)

/-- In the truncation `h ^ n` is zero. -/
theorem pow_smul_level (x : Level C n) : (X ^ n : ℂ⟦X⟧) • x = 0 := by
  have h := mk_rel C n Uh.Rel.hPow
  rw [map_smul, map_one, map_zero] at h
  rw [← one_mul x, ← smul_mul_assoc, h, zero_mul]

instance : IsAdicComplete (Ideal.span {(X : ℂ⟦X⟧)}) (Level C n) :=
  Hadic.isAdicComplete_of_pow_smul_eq_zero ℂ n (pow_smul_level C n)

/-- The power `q ^ c` is the exponential series of `c h`. -/
theorem qPow_eq (c : ℕ) : qPow c = UhB.q ℂ 1 ^ c :=
  Units.ext (by rw [UhB.q_pow_val, nsmul_one_eq_C, subst_X_mul_C]; rfl)

/-- The left sides of the quantum Serre relations of the two forms agree. -/
theorem serreSum_eq {A : Type*} [Ring A] [Algebra ℂ⟦X⟧ A] (i j : I) (x y : A) :
    serreSum (qPow (C.d i)) (C.cartan i j) x y =
      qSerre ℂ⟦X⟧ (UhB.q ℂ 1 ^ C.d i) (C.serreExp i j) x y := by
  simp only [serreSum, qSerre, CartanDatum.serreExp, Uq.balancedBinomial_natCast, qPow_eq]

/-- Evaluation of a polynomial with complex coefficients after a homomorphism. -/
theorem polyHom_algHom {B : Type*} [Ring B] [Algebra ℂ⟦X⟧ B]
    (φ : FreeAlgebra ℂ⟦X⟧ (Uh.Gen I) →ₐ[ℂ⟦X⟧] B) (g : Uh.Gen I) (p : Polynomial ℂ) :
    UhB.polyHom ℂ (φ (FreeAlgebra.ι ℂ⟦X⟧ g)) p =
      φ (Polynomial.aeval (FreeAlgebra.ι ℂ⟦X⟧ g) p) := by
  have h : UhB.polyHom ℂ (φ (FreeAlgebra.ι ℂ⟦X⟧ g)) =
      (φ : FreeAlgebra ℂ⟦X⟧ (Uh.Gen I) →+* B).comp
        (Polynomial.aeval (FreeAlgebra.ι ℂ⟦X⟧ g)).toRingHom := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · rw [UhB.polyHom_C, RingHom.comp_apply, RingHom.coe_coe, ← AlgHom.commutes φ]
      exact congrArg φ (Polynomial.aeval_C (FreeAlgebra.ι ℂ⟦X⟧ g) c).symm
    · rw [UhB.polyHom_X, RingHom.comp_apply, RingHom.coe_coe]
      exact congrArg φ (Polynomial.aeval_X (FreeAlgebra.ι ℂ⟦X⟧ g)).symm
  exact RingHom.congr_fun h p

/-- The generators of the truncation satisfy the defining relations of the quantum group. -/
theorem preEval_mk : ∀ r ∈ UhB.relators ℂ 1 C,
    UhB.preEval ℂ (fun i => mk C n (FreeAlgebra.ι ℂ⟦X⟧ (.E i)))
      (fun i => mk C n (FreeAlgebra.ι ℂ⟦X⟧ (.F i)))
      (fun i => mk C n (FreeAlgebra.ι ℂ⟦X⟧ (.H i))) r = 0 := by
  refine UhB.preEval_eq_zero_of_relations _ _ _ (fun i j => ?_) (fun i j => ?_) (fun i j => ?_)
    (fun i => ?_) (fun i j hij => ?_) (fun i j hij => ?_) (fun i j hij => ?_)
  · rw [← map_mul, ← map_mul, mk_rel C n (Uh.Rel.H_H i j)]
  · rw [← map_mul, ← map_mul, ← mk_sub, mk_rel C n (Uh.Rel.H_E i j), map_smul,
      Int.cast_smul_eq_zsmul]
  · rw [← map_mul, ← map_mul, ← mk_sub, mk_rel C n (Uh.Rel.H_F i j), map_smul,
      neg_smul, Int.cast_smul_eq_zsmul]
  · rw [← map_mul, ← map_mul, ← mk_sub, mk_rel C n (Uh.Rel.E_F i), map_sum,
      cartanEval_eq_sum (pow_smul_level C n), ← sinhQuotient_eq]
    simp only [map_smul, polyHom_algHom]
  · rw [← map_mul, ← map_mul, mk_rel C n (Uh.Rel.E_F_ne i j hij)]
  · have h := mk_rel C n (Uh.Rel.serre_E i j hij)
    rw [serreSum_eq, map_zero, map_qSerre] at h
    exact h
  · have h := mk_rel C n (Uh.Rel.serre_F i j hij)
    rw [serreSum_eq, map_zero, map_qSerre] at h
    exact h

/-- The reduction of the quantum group modulo `h ^ n`, onto the truncation. -/
def toLevel : UhB ℂ C 1 →ₐ[ℂ⟦X⟧] Level C n :=
  UhB.lift ℂ C 1 _ _ _ (preEval_mk C n)

/-- The reduction takes `E_i` to the generator of the truncation. -/
theorem toLevel_E (i : I) : toLevel C n (UhB.E ℂ C 1 i) = mk C n (FreeAlgebra.ι ℂ⟦X⟧ (.E i)) :=
  UhB.lift_E _ _ _ _ i

/-- The reduction takes `F_i` to the generator of the truncation. -/
theorem toLevel_F (i : I) : toLevel C n (UhB.F ℂ C 1 i) = mk C n (FreeAlgebra.ι ℂ⟦X⟧ (.F i)) :=
  UhB.lift_F _ _ _ _ i

/-- The reduction takes `H_i` to the generator of the truncation. -/
theorem toLevel_H (i : I) : toLevel C n (UhB.H ℂ C 1 i) = mk C n (FreeAlgebra.ι ℂ⟦X⟧ (.H i)) :=
  UhB.lift_H _ _ _ _ i

/-- The truncated exponential series of `h d_i H_i`. -/
theorem toLevel_K (i : I) : toLevel C n (UhB.K ℂ C 1 i : UhB ℂ C 1) =
    ∑ m ∈ Finset.range n, (PowerSeries.C ((m.factorial : ℂ)⁻¹) * X ^ m) •
      ((C.d i : ℂ⟦X⟧) • mk C n (FreeAlgebra.ι ℂ⟦X⟧ (.H i))) ^ m := by
  rw [UhB.K_val, UhB.map_cartan, toLevel_H, cartanEval_eq_sum (pow_smul_level C n)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [nsmul_one_eq_C, subst_cartanArg_C, coeff_rescale, coeff_exp, mul_pow, map_mul, map_mul,
    map_pow, map_pow, UhB.polyHom_C, UhB.polyHom_X, one_div, algebraMap_inv_factorial, UhB.polyHom_C,
    ← Algebra.commutes, ← map_pow, ← Algebra.smul_def, ← Algebra.smul_def, smul_pow, smul_smul,
    smul_smul, smul_smul, map_natCast]
  congr 1
  ring

/-- The values of the generators in the quotient by `h ^ n`. -/
def letterHom : FreeAlgebra ℂ⟦X⟧ (Uh.Gen I) →ₐ[ℂ⟦X⟧] Hadic.Truncation ℂ (UhB ℂ C 1) n :=
  FreeAlgebra.lift ℂ⟦X⟧ fun
    | .H i => Hadic.Truncation.mk ℂ _ n (UhB.H ℂ C 1 i)
    | .E i => Hadic.Truncation.mk ℂ _ n (UhB.E ℂ C 1 i)
    | .F i => Hadic.Truncation.mk ℂ _ n (UhB.F ℂ C 1 i)

/-- The value at `H_i` is the class of `H_i`. -/
theorem letterHom_H (i : I) : letterHom C n (FreeAlgebra.ι ℂ⟦X⟧ (.H i)) =
    Hadic.Truncation.mk ℂ _ n (UhB.H ℂ C 1 i) :=
  FreeAlgebra.lift_ι_apply _ _

/-- The value at `E_i` is the class of `E_i`. -/
theorem letterHom_E (i : I) : letterHom C n (FreeAlgebra.ι ℂ⟦X⟧ (.E i)) =
    Hadic.Truncation.mk ℂ _ n (UhB.E ℂ C 1 i) :=
  FreeAlgebra.lift_ι_apply _ _

/-- The value at `F_i` is the class of `F_i`. -/
theorem letterHom_F (i : I) : letterHom C n (FreeAlgebra.ι ℂ⟦X⟧ (.F i)) =
    Hadic.Truncation.mk ℂ _ n (UhB.F ℂ C 1 i) :=
  FreeAlgebra.lift_ι_apply _ _

/-- The value at a difference is the difference of the values. -/
theorem letterHom_sub (x y : FreeAlgebra ℂ⟦X⟧ (Uh.Gen I)) :
    letterHom C n (x - y) = letterHom C n x - letterHom C n y := by
  refine eq_sub_of_add_eq ?_
  rw [← map_add]
  exact congrArg (letterHom C n) (sub_add_cancel x y)

/-- The classes of the generators satisfy the defining relations of the truncation. -/
theorem letterHom_rel {x y : FreeAlgebra ℂ⟦X⟧ (Uh.Gen I)} (h : Uh.Rel C.cartan C.d n x y) :
    letterHom C n x = letterHom C n y := by
  cases h with
  | hPow => rw [map_smul, map_zero, Hadic.Truncation.pow_smul]
  | H_H i j =>
    rw [map_mul, map_mul, letterHom_H, letterHom_H, ← map_mul, ← map_mul, UhB.H_mul_H]
  | H_E i j =>
    rw [letterHom_sub, map_mul, map_mul, map_smul, letterHom_H, letterHom_E, ← map_mul, ← map_mul,
      ← map_sub, ← map_smul, UhB.H_mul_E_sub, Int.cast_smul_eq_zsmul]
  | H_F i j =>
    rw [letterHom_sub, map_mul, map_mul, map_smul, letterHom_H, letterHom_F, ← map_mul, ← map_mul,
      ← map_sub, ← map_smul, UhB.H_mul_F_sub, neg_smul, Int.cast_smul_eq_zsmul]
  | E_F i =>
    rw [letterHom_sub, map_mul, map_mul, letterHom_E, letterHom_F, ← map_mul, ← map_mul, ← map_sub,
      UhB.E_mul_F_sub, UhB.map_cartan, ← sinhQuotient_eq,
      ← letterHom_H, cartanEval_eq_sum (Hadic.Truncation.pow_smul ℂ _ n), map_sum]
    simp only [map_smul, polyHom_algHom]
  | E_F_ne i j hij =>
    rw [map_mul, map_mul, letterHom_E, letterHom_F, ← map_mul, ← map_mul,
      UhB.E_mul_F_of_ne _ _ _ hij]
  | serre_E i j hij =>
    rw [serreSum_eq, map_qSerre, letterHom_E, letterHom_E, ← map_qSerre, UhB.qSerre_E _ _ _ hij,
      map_zero, map_zero]
  | serre_F i j hij =>
    rw [serreSum_eq, map_qSerre, letterHom_F, letterHom_F, ← map_qSerre, UhB.qSerre_F _ _ _ hij,
      map_zero, map_zero]

/-- The map from the truncation to the quotient by `h ^ n`. -/
def ofLevel : Level C n →ₐ[ℂ⟦X⟧] Hadic.Truncation ℂ (UhB ℂ C 1) n :=
  RingQuot.liftAlgHom ℂ⟦X⟧ ⟨letterHom C n, fun _ _ => letterHom_rel C n⟩

/-- The class of a noncommutative polynomial goes to its value in the quotient by `h ^ n`. -/
theorem ofLevel_mk (x : FreeAlgebra ℂ⟦X⟧ (Uh.Gen I)) : ofLevel C n (mk C n x) = letterHom C n x :=
  RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _

/-- An element of the quantum group goes over the truncation to its class in the quotient by
`h ^ n`. -/
theorem ofLevel_toLevel (u : UhB ℂ C 1) :
    ofLevel C n (toLevel C n u) = Hadic.Truncation.mk ℂ _ n u := by
  have h : (ofLevel C n).comp (toLevel C n) = Hadic.Truncation.mk ℂ _ n :=
    UhB.hom_ext (fun i => by rw [AlgHom.comp_apply, toLevel_E, ofLevel_mk, letterHom_E])
      (fun i => by rw [AlgHom.comp_apply, toLevel_F, ofLevel_mk, letterHom_F])
      fun i => by rw [AlgHom.comp_apply, toLevel_H, ofLevel_mk, letterHom_H]
  exact AlgHom.congr_fun h u

/-- The reduction onto the truncation is surjective. -/
theorem toLevel_surjective : Function.Surjective (toLevel C n) := by
  intro y
  obtain ⟨x, rfl⟩ : ∃ x, mk C n x = y := RingQuot.mkAlgHom_surjective ℂ⟦X⟧ _ y
  induction x using FreeAlgebra.induction with
  | grade0 r => exact ⟨algebraMap ℂ⟦X⟧ _ r, by rw [AlgHom.commutes, AlgHom.commutes]⟩
  | grade1 g =>
    cases g with
    | H i => exact ⟨UhB.H ℂ C 1 i, toLevel_H C n i⟩
    | E i => exact ⟨UhB.E ℂ C 1 i, toLevel_E C n i⟩
    | F i => exact ⟨UhB.F ℂ C 1 i, toLevel_F C n i⟩
  | mul a b ha hb =>
    obtain ⟨u, hu⟩ := ha
    obtain ⟨v, hv⟩ := hb
    exact ⟨u * v, by rw [map_mul, map_mul, hu, hv]⟩
  | add a b ha hb =>
    obtain ⟨u, hu⟩ := ha
    obtain ⟨v, hv⟩ := hb
    exact ⟨u + v, by rw [map_add, map_add, hu, hv]⟩

/-- The reductions of the truncations. -/
theorem map_toLevel (u : UhB ℂ C 1) :
    Uh.Level.map C.cartan C.d n (toLevel C (n + 1) u) = toLevel C n u := by
  let φ : Level C (n + 1) →ₐ[ℂ⟦X⟧] Level C n := Uh.Level.map C.cartan C.d n
  have hφ (x : FreeAlgebra ℂ⟦X⟧ (Uh.Gen I)) : φ (mk C (n + 1) x) = mk C n x := by
    change Uh.Level.map C.cartan C.d n (RingQuot.mkAlgHom ℂ⟦X⟧ (Uh.Rel C.cartan C.d (n + 1)) x) =
      RingQuot.mkAlgHom ℂ⟦X⟧ (Uh.Rel C.cartan C.d n) x
    rw [Uh.Level.map, RingQuot.liftAlgHom_mkAlgHom_apply]
  have h : φ.comp (toLevel C (n + 1)) = toLevel C n :=
    UhB.hom_ext (fun i => by rw [AlgHom.comp_apply, toLevel_E, toLevel_E, hφ])
      (fun i => by rw [AlgHom.comp_apply, toLevel_F, toLevel_F, hφ])
      fun i => by rw [AlgHom.comp_apply, toLevel_H, toLevel_H, hφ]
  exact AlgHom.congr_fun h u

/-- The map from the quantum group to the limit. -/
def toUh : UhB ℂ C 1 →ₐ[ℂ⟦X⟧] Uh C.cartan C.d :=
  AlgHom.codRestrict (AlgHom.pi (A := fun n => Uh.Level C.cartan C.d n) fun n => toLevel C n)
    (Uh C.cartan C.d) fun u n => map_toLevel C n u

/-- The component of degree `n` in the limit is the reduction modulo `h ^ n`. -/
theorem toUh_apply (u : UhB ℂ C 1) : (toUh C u).1 n = toLevel C n u :=
  rfl

/-- The compatible sequences are determined below `n` by their term at `n`. -/
theorem toLevel_eq_of_le (y : Uh C.cartan C.d) (u : UhB ℂ C 1) {m n : ℕ} (hmn : m ≤ n)
    (h : toLevel C n u = y.1 n) : toLevel C m u = y.1 m := by
  induction n, hmn using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact ih (by rw [← map_toLevel, ← y.2 n, ← h])

/-- The map from the quantum group to the limit is bijective. -/
theorem toUh_bijective : Function.Bijective (toUh C) := by
  have hmk (n : ℕ) (u v : UhB ℂ C 1) (h : toLevel C n u = toLevel C n v) :
      Hadic.Truncation.mk ℂ _ n u = Hadic.Truncation.mk ℂ _ n v := by
    rw [← ofLevel_toLevel, h, ofLevel_toLevel]
  refine ⟨fun u v h => Hadic.Truncation.eq_of_forall_mk_eq ℂ fun n => hmk n u v ?_, fun y => ?_⟩
  · rw [← toUh_apply, h, toUh_apply]
  · choose x hx using fun n => toLevel_surjective C n (y.1 n)
    have hc : IsPrecomplete (Ideal.span {(X : ℂ⟦X⟧)}) (UhB ℂ C 1) := inferInstance
    obtain ⟨u, hu⟩ := hc.prec (f := x) fun {m n} hmn => by
      rw [Hadic.smodEq_span_pow_iff]
      have h := hmk m (x m) (x n) ((hx m).trans (toLevel_eq_of_le C y (x n) hmn (hx n)).symm)
      rw [← sub_eq_zero, ← map_sub, Hadic.Truncation.mk_eq_zero_iff] at h
      exact h.imp fun _ => Eq.symm
    refine ⟨u, Subtype.ext (funext fun n => ?_)⟩
    obtain ⟨z, hz⟩ := (Hadic.smodEq_span_pow_iff _).1 (hu n)
    have h : toLevel C n u = toLevel C n (x n) := by
      rw [← sub_eq_zero, ← map_sub, ← neg_sub, hz, map_neg, map_smul, pow_smul_level, neg_zero]
    exact h.trans (hx n)

end HadicLimit

open HadicLimit

/-- **The two forms of the `h`-adic quantum group agree.**  At `q = e^h` over `ℂ` the algebra of a
Cartan datum is the limit of the algebras presented by the same relations modulo the powers of `h`,
by an isomorphism that matches `E i`, `F i`, `H i` and `K i`. -/
theorem exists_algEquiv_uh {I : Type} (C : CartanDatum I) :
    ∃ e : UhB ℂ C 1 ≃ₐ[ℂ⟦X⟧] Uh C.cartan C.d,
      (∀ i, e (UhB.E ℂ C 1 i) = Uh.E C.cartan C.d i) ∧
      (∀ i, e (UhB.F ℂ C 1 i) = Uh.F C.cartan C.d i) ∧
      (∀ i, e (UhB.H ℂ C 1 i) = Uh.H C.cartan C.d i) ∧
      ∀ i, e (UhB.K ℂ C 1 i : UhB ℂ C 1) = Uh.K C.cartan C.d i := by
  refine ⟨AlgEquiv.ofBijective (toUh C) (toUh_bijective C),
    fun i => Subtype.ext (funext fun n => ?_), fun i => Subtype.ext (funext fun n => ?_),
    fun i => Subtype.ext (funext fun n => ?_), fun i => Subtype.ext (funext fun n => ?_)⟩
  · exact toLevel_E C n i
  · exact toLevel_F C n i
  · exact toLevel_H C n i
  · exact toLevel_K C n i

end SharedLemmasB
