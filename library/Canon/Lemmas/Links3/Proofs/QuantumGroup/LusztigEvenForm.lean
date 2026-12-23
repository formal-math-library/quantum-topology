import Canon.Lemmas.Links3.Proofs.QuantumGroup.DeConciniProcesiHalves
import Canon.Lemmas.QuantumGroup.EvenPart.Generators
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralLattice.EvenCartanSpan
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralLattice.PBWSpans

/-!
# The even parts of Lusztig's integral form

The proofs work in the formal quantum group of a symmetrised Cartan matrix, presented by series in
a free algebra.  Its isomorphism with the quantum group of the Cartan datum takes the even negative
part and the even Cartan part used there to the official ones, for a Cartan datum of finite type.

The official parts are intersections of Lusztig's form with two subalgebras of the quantum group
over the rational functions in `v`; the parts of the proofs are given by generators.  That both are
the same is shown in `Published3.EvenPart.toSubmodule_evenCartanPart` and
`Published3.EvenPart.evenNegativePart_eq_adjoin`, for data of finite type.

## Main results

* `Published3.Links.LusztigEvenForm.equiv_mem_evenNegativePart_iff`: the even negative part.
* `Published3.Links.LusztigEvenForm.mem_evenCartanPart_iff`: the even Cartan part consists of the
  values of the series in the span of the products of even binomials.
-/

noncomputable section

open PowerSeries Canon.FormalQuantumGroup
open QuantumGroup (CartanDatum qInt)
open QuantumGroup.UhB (halfParameter cartanArg)

namespace Published3.Links.LusztigEvenForm

/-- An isomorphism of algebras that takes one family to another takes the algebras that they
generate over a subring of scalars to one another. -/
theorem equiv_mem_adjoin_iff {R A B ι : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B]
    [Algebra R B] {S S' : Subring R} (h : S = S') (e : A ≃ₐ[R] B) {f : ι → A} {g : ι → B}
    (hfg : ∀ i, e (f i) = g i) (x : A) :
    e x ∈ Algebra.adjoin S (Set.range g) ↔ x ∈ Algebra.adjoin S' (Set.range f) := by
  subst h
  obtain rfl : e ∘ f = g := funext hfg
  rw [Set.range_comp]
  have h1 := AlgHom.map_adjoin (e.restrictScalars S).toAlgHom (Set.range f)
  exact (congrArg (e x ∈ ·) h1.symm).to_iff.trans
    (e.injective.mem_set_image (s := (Algebra.adjoin S (Set.range f) : Set A)))

/-- The positive quantum integers are units. -/
theorem isUnit_qInt_succ (d s : ℕ) :
    IsUnit (qInt (QuantumGroup.UhB.q ℂ (halfParameter ℂ) ^ d) ((s : ℤ) + 1)) := by
  have h := QuantumGroup.UhB.isUnit_qFactorial_q_pow ℂ (halfParameter ℂ) d (s + 1)
  rw [QuantumGroup.qFactorial_succ] at h
  exact isUnit_of_mul_isUnit_right h

/-- The quotient `(1 - q_i ^ b K ^ 2) / (1 - q_i ^ (s + 1))` as a series in one variable. -/
def ratioSeries (e : ℕ) (b : ℤ) (s : ℕ) : (Polynomial ℂ)⟦X⟧ :=
  let v := QuantumGroup.UhB.q ℂ (halfParameter ℂ) ^ e
  PowerSeries.map Polynomial.C
      ((v ^ (b - s - 1) : ℂ⟦X⟧ˣ) * Ring.inverse (qInt v (s + 1)) : ℂ⟦X⟧) *
    (PowerSeries.map Polynomial.C ((v ^ b : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) *
        ((exp (Polynomial ℂ)).subst (cartanArg ℂ (e • halfParameter ℂ)) *
          QuantumGroup.UhB.cartanSeries ℂ (e • halfParameter ℂ)) +
      PowerSeries.map Polynomial.C (qInt v b))

variable {I : Type*} {C : CartanDatum I}

/-- The quotient in the quantum group is the value of the series. -/
theorem cartan_ratioSeries (i : I) (b : ℤ) (s : ℕ) :
    QuantumGroup.UhB.cartan ℂ C (halfParameter ℂ) i (ratioSeries (C.d i) b s) =
      LusztigForm.cartanRatio ℂ C (halfParameter ℂ) i b s := by
  have h (r : ℂ⟦X⟧) : QuantumGroup.UhB.cartan ℂ C (halfParameter ℂ) i
      (PowerSeries.map Polynomial.C r) = algebraMap ℂ⟦X⟧ _ r := by
    rw [QuantumGroup.UhB.cartan_eq_cartanEval, QuantumGroup.UhB.cartanEval_map_C]
  rw [LusztigForm.cartanRatio, QuantumGroup.UhB.K_val, QuantumGroup.UhB.E_mul_F_sub,
    Algebra.smul_def, Units.smul_def, Algebra.smul_def, ← h, ← h, ← h, ← map_mul, ← map_mul,
    ← map_add, ← map_mul]
  rfl

/-- The series times its denominator. -/
theorem mul_ratioSeries (e : ℕ) (b : ℤ) (s : ℕ) :
    PowerSeries.map Polynomial.C
        ((((QuantumGroup.UhB.q ℂ (halfParameter ℂ) ^ e) ^ (2 * ((s : ℤ) + 1)) : ℂ⟦X⟧ˣ) :
          ℂ⟦X⟧) - 1) * ratioSeries e b s =
      PowerSeries.map Polynomial.C
        (((QuantumGroup.UhB.q ℂ (halfParameter ℂ) ^ e) ^ (2 * b) : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) *
        (exp (Polynomial ℂ)).subst (cartanArg ℂ (e • halfParameter ℂ)) ^ 2 - 1 := by
  have h7 := QuantumGroup.UhB.exp_subst_mul_neg
    (QuantumGroup.UhB.constantCoeff_cartanArg ℂ (e • halfParameter ℂ))
  have h6 := QuantumGroup.UhB.map_C_mul_cartanSeries (e • halfParameter ℂ)
  rw [← QuantumGroup.UhB.q_val, ← QuantumGroup.UhB.q_inv_val, QuantumGroup.UhB.q_nsmul_eq] at h6
  have h3 := Ring.mul_inverse_cancel _ (isUnit_qInt_succ e s)
  have h4 := QuantumGroup.sub_inv_mul_qInt (QuantumGroup.UhB.q ℂ (halfParameter ℂ) ^ e)
    ((s : ℤ) + 1)
  have h5 := QuantumGroup.sub_inv_mul_qInt (QuantumGroup.UhB.q ℂ (halfParameter ℂ) ^ e) b
  rw [ratioSeries]
  generalize QuantumGroup.UhB.q ℂ (halfParameter ℂ) ^ e = v at *
  have e1 := QuantumGroup.val_zpow_mul_neg v ((s : ℤ) + 1)
  have e2 := QuantumGroup.val_zpow_mul_neg v b
  have f1 : ((v ^ (2 * ((s : ℤ) + 1)) : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) =
      (v ^ ((s : ℤ) + 1) : ℂ⟦X⟧ˣ) * (v ^ ((s : ℤ) + 1) : ℂ⟦X⟧ˣ) := by
    rw [← Units.val_mul, ← zpow_add, two_mul]
  have f2 : ((v ^ (2 * b) : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) = (v ^ b : ℂ⟦X⟧ˣ) * (v ^ b : ℂ⟦X⟧ˣ) := by
    rw [← Units.val_mul, ← zpow_add, two_mul]
  have f3 : ((v ^ (b - s - 1) : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) =
      (v ^ b : ℂ⟦X⟧ˣ) * (v ^ (-((s : ℤ) + 1)) : ℂ⟦X⟧ˣ) := by
    rw [← Units.val_mul, ← zpow_add]
    congr 2
    ring
  rw [f1, f2, f3]
  generalize ((v ^ ((s : ℤ) + 1) : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) = x at e1 h4 ⊢
  generalize ((v ^ (-((s : ℤ) + 1)) : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) = x' at e1 h4 ⊢
  generalize ((v ^ b : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) = y at e2 h5 ⊢
  generalize ((v ^ (-b) : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) = y' at e2 h5
  generalize (v : ℂ⟦X⟧) - ((v⁻¹ : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) = z at h4 h5 h6
  generalize Ring.inverse (qInt v ((s : ℤ) + 1)) = r at h3 ⊢
  have h8 : (x * x - 1) * (y * x' * r) = y * z := by
    linear_combination (x * y * r) * e1 + (y * z) * h3 - (y * r) * h4
  have h9 := congrArg (PowerSeries.map (Polynomial.C : ℂ →+* Polynomial ℂ)) h5
  have h10 := congrArg (PowerSeries.map (Polynomial.C : ℂ →+* Polynomial ℂ)) e2
  rw [← mul_assoc, ← map_mul, h8]
  simp only [map_mul, map_sub, map_one] at h9 h10 ⊢
  linear_combination (PowerSeries.map Polynomial.C y) * (PowerSeries.map Polynomial.C y) *
    (exp (Polynomial ℂ)).subst (cartanArg ℂ (e • halfParameter ℂ)) * h6 +
    (PowerSeries.map Polynomial.C y) * h9 -
    (PowerSeries.map Polynomial.C y) * (PowerSeries.map Polynomial.C y) * h7 - h10

/-- A power of an exponential. -/
theorem expSeries_pow (x : Polynomial ℂ) (m : ℕ) :
    expSeries (k := ℂ) x ^ m = expSeries (k := ℂ) ((m : ℂ) • x) := by
  induction m with
  | zero => simp [expSeries_zero_eq_one]
  | succ m ih =>
    rw [pow_succ, ih, ← expSeries_add_of_commute (Commute.all _ _), Nat.cast_succ, add_smul,
      one_smul]

/-- The even powers of `v_i` as exponentials. -/
theorem q_zpow_two_mul (e : ℕ) (m : ℤ) :
    (QuantumGroup.UhB.q ℂ (halfParameter ℂ) ^ e) ^ (2 * m) =
      Canon.QuantumGroup.formalExp ((e : ℂ) * m) := by
  rw [EvenCartanPart.q_halfParameter, ← zpow_natCast, ← zpow_mul,
    Canon.QuantumGroup.formalExp_zpow]
  congr 1
  push_cast [map_div₀, map_one, map_ofNat]
  ring

/-- The exponentials `K_i` and `K_i⁻¹` as series in one variable. -/
theorem exp_cartanArg (e : ℕ) : (exp (Polynomial ℂ)).subst
      (cartanArg ℂ (e • halfParameter ℂ)) =
        expSeries (k := ℂ) (((e : ℂ) / 2) • (Polynomial.X : Polynomial ℂ)) ∧
    (exp (Polynomial ℂ)).subst (-cartanArg ℂ (e • halfParameter ℂ)) =
      expSeries (k := ℂ) ((-((e : ℂ) / 2)) • (Polynomial.X : Polynomial ℂ)) := by
  have h : e • halfParameter ℂ = PowerSeries.C ((e : ℂ) / 2) := by
    rw [halfParameter, ← map_nsmul, nsmul_eq_mul, map_div₀, map_one, map_ofNat]
    ring_nf
  have h' : -cartanArg ℂ (PowerSeries.C ((e : ℂ) / 2)) =
      cartanArg ℂ (PowerSeries.C (-((e : ℂ) / 2))) := by
    simp [cartanArg]
  rw [h, h', FormalQuantumGroup.exp_subst_cartanArg, FormalQuantumGroup.exp_subst_cartanArg]
  exact ⟨rfl, rfl⟩

/-- The even quantum binomials as series in one variable. -/
theorem evenCartanSeries_eq {e : ℕ} (he : e ≠ 0) (n : ℕ) :
    evenCartanSeries (e : ℂ) ((e : ℂ) • (Polynomial.X : Polynomial ℂ)) n =
      (exp (Polynomial ℂ)).subst (-cartanArg ℂ (e • halfParameter ℂ)) ^
          (2 * (n / 2)) *
        ∏ s ∈ Finset.range n, ratioSeries e (s - ((n - 1) / 2 : ℕ)) s := by
  have hc : (e : ℂ) ≠ 0 := Nat.cast_ne_zero.2 he
  have hS (r : ℂ⟦X⟧) : scalarSeries (A := Polynomial ℂ) r = PowerSeries.map Polynomial.C r := rfl
  refine mul_left_cancel₀ (a := scalarSeries (A := Polynomial ℂ) (pochhammerSeries (e : ℂ) n))
    (fun h => pochhammerSeries_ne_zero hc n (PowerSeries.map_injective _
      (RingHom.injective _) (h.trans (map_zero _).symm))) ?_
  rw [scalarSeries_mul_evenCartanSeries hc, mul_left_comm, pochhammerSeries, map_prod,
    ← Finset.prod_mul_distrib, (exp_cartanArg e).2, expSeries_pow]
  congr 1
  · congr 1
    rw [smul_smul, smul_smul]
    congr 1
    push_cast
    ring
  · refine Finset.prod_congr rfl fun s _ => ?_
    have h1 := mul_ratioSeries e (s - ((n - 1) / 2 : ℕ)) s
    rw [q_zpow_two_mul, q_zpow_two_mul, (exp_cartanArg e).1, expSeries_pow] at h1
    simp only [Int.cast_sub, Int.cast_natCast, Int.cast_add, Int.cast_one] at h1
    rw [hS, h1, expSeries_add_of_commute (Commute.all _ _), expSeries_smul_one, hS, mul_comm,
      smul_smul, Nat.cast_ofNat, mul_div_cancel₀ _ (two_ne_zero' ℂ)]

/-- The even quantum binomials in the quantum group are values of series. -/
theorem cartan_evenCartanSeries (i : I) (n : ℕ) :
    QuantumGroup.UhB.cartan ℂ C (halfParameter ℂ) i
        (evenCartanSeries (C.d i : ℂ) ((C.d i : ℂ) • (Polynomial.X : Polynomial ℂ)) n) =
      LusztigForm.cartanFactor ℂ C (halfParameter ℂ) i n := by
  have h (f : ℕ → (Polynomial ℂ)⟦X⟧) : ∏ s ∈ Finset.range n, f s = ((List.range n).map f).prod :=
    rfl
  rw [evenCartanSeries_eq (C.d_pos i).ne', h, map_mul, map_pow, map_list_prod, List.map_map,
    ← QuantumGroup.UhB.K_inv_val, LusztigForm.cartanFactor]
  simp only [Function.comp_def, cartan_ratioSeries]

variable [Fintype I] [DecidableEq I] {d : I → ℂˣ}

/-- The even quantum binomial of one simple root. -/
theorem equiv_mk_evenCartanSeries (hd : ∀ i, (d i : ℂ) = C.d i) (i : I) (n : ℕ) :
    FormalQuantumGroup.equiv C d hd (mk C.toOther.a d (evenCartanSeries (d i : ℂ)
        (cartanRow (Matrix.diagonal fun i => (d i : ℂ)) i) n)) =
      LusztigForm.cartanFactor ℂ C (halfParameter ℂ) i n := by
  have h : FormalQuantumGroup.symbols I ℂ (cartanRow (Matrix.diagonal fun i => (d i : ℂ)) i) =
      Polynomial.aeval (FreeAlgebra.ι ℂ (Sum.inr (Sum.inr i) : I ⊕ I ⊕ I))
        ((C.d i : ℂ) • (Polynomial.X : Polynomial ℂ)) := by
    rw [cartanRow, Finset.sum_eq_single i (fun j _ hj => by
      rw [Matrix.diagonal_apply_ne' _ hj, zero_smul]) (by simp), Matrix.diagonal_apply_eq, hd]
    simp
  rw [← cartan_evenCartanSeries, FormalQuantumGroup.equiv_mk, FormalQuantumGroup.series_apply,
    mapAlgHom_evenCartanSeries, hd]
  refine congrArg (QuantumGroup.UhB.mk ℂ C (halfParameter ℂ)) ?_
  refine Eq.trans ?_ (mapAlgHom_evenCartanSeries (Polynomial.aeval (R := ℂ)
    (FreeAlgebra.ι ℂ (Sum.inr (Sum.inr i) : I ⊕ I ⊕ I))) _ _ _).symm
  exact congrArg (fun x => evenCartanSeries (C.d i : ℂ) x n) h

/-- The elements `Q^ev` agree. -/
theorem equiv_evenCartanMonomial (hd : ∀ i, (d i : ℂ) = C.d i) (n : I →₀ ℕ) :
    FormalQuantumGroup.equiv C d hd (evenCartanMonomial C.toOther.a d
        (Matrix.diagonal fun i => (d i : ℂ)) n) =
      LusztigForm.cartanQEv ℂ C (halfParameter ℂ) n := by
  refine (Finset.map_noncommProd _ _ _ (FormalQuantumGroup.equiv C d hd)).trans ?_
  refine (Finset.noncommProd_congr (s₁ := Finset.univ)
    (s₂ := n.support ∪ (Finset.univ \ n.support))
    (g := fun i => LusztigForm.cartanFactor ℂ C (halfParameter ℂ) i (n i))
    (Finset.union_sdiff_of_subset (Finset.subset_univ _)).symm
    (fun i _ => equiv_mk_evenCartanSeries hd i (n i)) _).trans ?_
  refine (Finset.noncommProd_union_of_disjoint Finset.disjoint_sdiff _ _).trans ?_
  rw [Finset.noncommProd_eq_pow_card (Finset.univ \ n.support) _ _ 1 (fun i hi => by
    rw [Finsupp.notMem_support_iff.1 (Finset.mem_sdiff.1 hi).2]; simp [LusztigForm.cartanFactor]),
    one_pow, mul_one]
  rfl

/-- The value of a series in commuting variables `y_i` at the elements `d_i H_i` of the quantum
group. -/
def value (hd : ∀ i, (d i : ℂ) = C.d i) :
    VariableSeries I →+* QuantumGroup.UhB ℂ C (halfParameter ℂ) :=
  (FormalQuantumGroup.equiv C d hd : _ →+* _).comp
    (seriesInRows C.toOther.a d (Matrix.diagonal fun i => (d i : ℂ)))

/-- The constant coefficient of the parameter `1 / 2` does not vanish. -/
theorem constantCoeff_halfParameter_ne_zero : constantCoeff (halfParameter ℂ) ≠ 0 := by
  simp [halfParameter]

/-- **The even Cartan part** of Lusztig's integral form, for a Cartan datum of finite type, consists
of the values of the series in the span of the products of even binomials. -/
theorem mem_evenCartanPart_iff (hC : C.IsFiniteType) (hd : ∀ i, (d i : ℂ) = C.d i)
    (x : QuantumGroup.UhB ℂ C (halfParameter ℂ)) :
    x ∈ LusztigForm.evenCartanPart ℂ C (halfParameter ℂ) ↔
      ∃ f ∈ binomialSpan C.d, value hd f = x := by
  obtain ⟨y, rfl⟩ := (FormalQuantumGroup.equiv C d hd).surjective x
  rw [← Subalgebra.mem_toSubmodule,
    EvenPart.toSubmodule_evenCartanPart hC constantCoeff_halfParameter_ne_zero]
  have h1 := DeConciniProcesiHalves.equiv_mem_span_iff EvenCartanPart.integerRing_eq_range _
    (equiv_evenCartanMonomial hd) y
  have h2 := mem_evenCartanSpan_iff (a := C.toOther.a) (D := C.toOther)
    (M := Matrix.diagonal fun i => (d i : ℂ)) hd (x := y)
  rw [evenCartanSpan, ← Function.Surjective.range_comp
    (Finsupp.equivFunOnFinite : (I →₀ ℕ) ≃ (I → ℕ)).surjective] at h2
  refine (h1.trans h2).trans (exists_congr fun f => and_congr_right fun _ => ?_)
  exact (FormalQuantumGroup.equiv C d hd).injective.eq_iff.symm

/-- The generators of the even negative part. -/
theorem equiv_dividedF_mul_K (hd : ∀ i, (d i : ℂ) = C.d i) (p : I × ℕ) :
    FormalQuantumGroup.equiv C d hd (dividedF C.toOther.a d p.1 p.2 *
        K C.toOther.a d ((p.2 : ℤ) • Finsupp.single p.1 (1 : ℤ))) =
      QuantumGroup.dividedPowerB (QuantumGroup.UhB.q ℂ (halfParameter ℂ) ^ C.d p.1)
        (QuantumGroup.UhB.F ℂ C (halfParameter ℂ) p.1) p.2 *
          (QuantumGroup.UhB.K ℂ C (halfParameter ℂ) p.1 : QuantumGroup.UhB ℂ C (halfParameter ℂ)) ^
            p.2 := by
  rw [← K_pow, map_mul, map_pow, FormalQuantumGroup.K_single, FormalQuantumGroup.equiv_kSeries hd,
    dividedF, map_smul, map_pow, FormalQuantumGroup.equiv_F, invFactorial,
    QuantumGroup.otherQFactorial_eq, FormalQuantumGroup.q_eq hd]
  rfl

/-- **The even negative part**, for a Cartan datum of finite type.  The isomorphism with the
official quantum group takes the algebra generated by the elements `F_i^(s) K_i ^ s` over the ring
of Laurent polynomials in `v = e^{ℏ / 2}` onto the even negative part of Lusztig's form. -/
theorem equiv_mem_evenNegativePart_iff (hC : C.IsFiniteType) (hd : ∀ i, (d i : ℂ) = C.d i)
    (x : Canon.FormalQuantumGroup C.toOther.a d) :
    FormalQuantumGroup.equiv C d hd x ∈ LusztigForm.evenNegativePart ℂ C (halfParameter ℂ) ↔
      x ∈ integralEvenNegative C.toOther d := by
  rw [EvenPart.evenNegativePart_eq_adjoin hC constantCoeff_halfParameter_ne_zero]
  exact equiv_mem_adjoin_iff EvenCartanPart.integerRing_eq_range _ (equiv_dividedF_mul_K hd) x

end Published3.Links.LusztigEvenForm
