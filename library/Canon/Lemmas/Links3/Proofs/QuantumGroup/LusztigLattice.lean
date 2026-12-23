/-
The forms over the Laurent polynomials of a highest weight module in the two parts of the library.
-/
import Canon.Bridge.Proofs.QuantumGroup.Generic
import Canon.Bridge.Proofs.QuantumGroup.HighestWeight
import Canon.Lemmas.QuantumGroup.IntegrableLattice
import Canon.Lemmas.QuantumGroup.LusztigFormSlTwo
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.IntegralSl2
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylModule

/-!
# The lattice of a highest weight module in the two parts of the library

The proofs use the span over `ℚ[q, q⁻¹]` of the vectors `F^(w) v_λ` of an integrable highest
weight module, where `F^(w)` is a product of divided powers of the generators `F_i`. The official
lattice `U_q^ℤ(𝔤) v_λ` is a module over `ℤ[q, q⁻¹]`. The first is the span of the second over
`ℚ[q, q⁻¹]`, and it is strictly larger.

## Main statements

* `Published3.Links.HighestWeight.mem_formSpan_iff`: the isomorphism of the modules takes the
  span to the `ℚ[q, q⁻¹]`-span of the official lattice.
* `Published3.Links.HighestWeight.exists_mem_formSpan_notMem_lusztigLattice`: half the highest
  weight vector lies in the span, but not in the official lattice.
-/

noncomputable section

open QuantumGroup QuantumGroup.IntegrableModule

namespace Published3.Links.HighestWeight

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P] (W : WeightLattice C P)
  (lam : P) (hlam : W.IsDominant lam)

/-- The module `V(λ)` of the proofs is the official module `V(λ)` of a weight lattice. -/
def moduleEquiv : Canon.QuantumGroup.HighestWeightModule C.toOther (labels W lam) ≃ₗ[RatFunc ℚ]
    IntegrableModule W lam hlam :=
  RootForm.ofOther C (labels W lam)

/-- The highest weight vectors correspond. -/
theorem moduleEquiv_vector :
    moduleEquiv W lam hlam (Canon.QuantumGroup.highestWeightVector C.toOther (labels W lam)) =
      vector W lam hlam :=
  RootForm.ofOther_vector C (labels W lam)

/-- The divided powers of the generators `F_i` correspond. -/
theorem moduleEquiv_dividedF_smul (i : I) (r : ℕ)
    (v : Canon.QuantumGroup.HighestWeightModule C.toOther (labels W lam)) :
    moduleEquiv W lam hlam
        ((Canon.QuantumGroup.dividedF i r : Canon.GenericQuantumGroup C.toOther) • v) =
      dividedPowerB (genericParameter ℚ ^ C.d i)
        (Uq.F (RatFunc ℚ) (genericParameter ℚ) W.torusDatum i) r • moduleEquiv W lam hlam v := by
  obtain ⟨x, rfl⟩ := Canon.QuantumGroup.projHighestWeight_surjective v
  rw [dividedPower_F_smul, ← Canon.QuantumGroup.projHighestWeight_dividedPower_mul]
  have h := RootForm.ofOther_proj C (labels W lam)
  refine (h _).trans ?_
  rw [map_mul, LusztigAlgebraB.ofOther_dividedPower, mul_smul]
  exact congrArg _ (h x).symm

/-- The vectors `F^(w) v_λ` lie in the official lattice. -/
theorem moduleEquiv_fVector_mem (w : List (I × ℕ)) :
    moduleEquiv W lam hlam (Canon.lusztigForm.fVector C.toOther (labels W lam) w) ∈
      lusztigLattice W lam hlam := by
  induction w with
  | nil =>
    rw [Canon.lusztigForm.fVector_nil, moduleEquiv_vector]
    exact vector_mem_lusztigLattice W lam hlam
  | cons x w ih =>
    rw [Canon.lusztigForm.fVector_cons, moduleEquiv_dividedF_smul]
    exact smul_mem_lusztigLattice W lam hlam (dividedPower_F_mem_dividedPowerForm W _ _) ih

/-- The value at `q` of a Laurent polynomial is in the official ring `ℚ[q, q⁻¹]`. -/
theorem rationalLaurentHom_mem (c : LaurentPolynomial ℚ) :
    Canon.rationalLaurentHom c ∈ laurentSubalgebra ℚ ℚ := by
  rw [← coe_genericLaurentEquiv]
  exact (genericLaurentEquiv c).2

/-- Every element of the official ring `ℚ[q, q⁻¹]` is the value at `q` of a Laurent polynomial. -/
theorem exists_rationalLaurentHom_eq (a : laurentSubalgebra ℚ ℚ) :
    ∃ c : LaurentPolynomial ℚ, Canon.rationalLaurentHom c = (a : RatFunc ℚ) :=
  ⟨genericLaurentEquiv.symm a, (coe_genericLaurent_eq a).symm⟩

/-- Every element of the official ring `ℤ[q, q⁻¹]` is the value at `q` of a Laurent polynomial with
rational coefficients. -/
theorem exists_rationalLaurentHom_eq_int (a : laurentSubalgebra ℤ ℚ) :
    ∃ c : LaurentPolynomial ℚ, Canon.rationalLaurentHom c = (a : RatFunc ℚ) := by
  obtain ⟨a, ha⟩ := a
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact ⟨LaurentPolynomial.T 1, by simp [Canon.rationalLaurentHom_T]⟩
    · exact ⟨LaurentPolynomial.T (-1), by simp [Canon.rationalLaurentHom_T]⟩
  | algebraMap r => exact ⟨(r : LaurentPolynomial ℚ), by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hy
    exact ⟨c + d, by rw [map_add, hc, hd]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hy
    exact ⟨c * d, by rw [map_mul, hc, hd]⟩

/-- The span over `ℚ[q, q⁻¹]` of the vectors `F^(w) v_λ` is stable under the official integral form
of the negative part. -/
theorem symm_smul_mem_formSpan {Q : LusztigAlgebraB C} (hQ : Q ∈ LusztigAlgebraB.integralForm C)
    {v : Canon.QuantumGroup.HighestWeightModule C.toOther (labels W lam)}
    (hv : v ∈ Canon.lusztigForm.formSpan C.toOther (labels W lam)) :
    (moduleEquiv W lam hlam).symm (Q • moduleEquiv W lam hlam v) ∈
      Canon.lusztigForm.formSpan C.toOther (labels W lam) := by
  induction hQ using Algebra.adjoin_induction generalizing v with
  | mem Q hQ =>
    obtain ⟨i, r, rfl⟩ := hQ
    have h := moduleEquiv_dividedF_smul W lam hlam i r v
    rw [dividedPower_F_smul] at h
    refine (congrArg (· ∈ _) ((LinearEquiv.symm_apply_eq _).2 h.symm)).mpr ?_
    exact Canon.lusztigForm.dividedF_smul_mem i r hv
  | algebraMap a =>
    obtain ⟨c, hc⟩ := exists_rationalLaurentHom_eq_int a
    have h : algebraMap (laurentSubalgebra ℤ ℚ) (LusztigAlgebraB C) a • moduleEquiv W lam hlam v =
        Canon.rationalLaurentHom c • moduleEquiv W lam hlam v := by
      rw [hc]
      exact algebraMap_smul (LusztigAlgebraB C) (a : RatFunc ℚ) _
    rw [h, map_smul, LinearEquiv.symm_apply_apply]
    exact Canon.lusztigForm.smul_mem_formSpan c hv
  | add Q Q' _ _ hQ hQ' =>
    rw [add_smul, map_add]
    exact add_mem (hQ hv) (hQ' hv)
  | mul Q Q' _ _ hQ hQ' =>
    have h := hQ (hQ' hv)
    rwa [LinearEquiv.apply_symm_apply, ← mul_smul] at h

/-- The span over `ℚ[q, q⁻¹]` of the vectors `F^(w) v_λ` in the module `V(λ)` of the proofs is the
span over `ℚ[q, q⁻¹]` of the official lattice `U_q^ℤ(𝔤) v_λ`. -/
theorem mem_formSpan_iff (v : Canon.QuantumGroup.HighestWeightModule C.toOther (labels W lam)) :
    v ∈ Canon.lusztigForm.formSpan C.toOther (labels W lam) ↔
      moduleEquiv W lam hlam v ∈ Submodule.span (laurentSubalgebra ℚ ℚ)
        (lusztigLattice W lam hlam : Set (IntegrableModule W lam hlam)) := by
  constructor
  · intro hv
    induction hv using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨x, rfl⟩ := hy
      simp only [map_smul]
      exact Submodule.smul_mem _ (⟨_, rationalLaurentHom_mem x.1⟩ : laurentSubalgebra ℚ ℚ)
        (Submodule.subset_span (moduleEquiv_fVector_mem W lam hlam x.2))
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | neg a _ ha => rw [map_neg]; exact neg_mem ha
  · intro hv
    obtain ⟨y, hy⟩ : ∃ y, moduleEquiv W lam hlam v = y := ⟨_, rfl⟩
    rw [hy] at hv
    obtain rfl : v = (moduleEquiv W lam hlam).symm y := by
      rw [← hy, LinearEquiv.symm_apply_apply]
    clear hy
    induction hv using Submodule.span_induction with
    | mem y hy =>
      rw [SetLike.mem_coe, lusztigLattice_eq_integralForm] at hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨Q, hQ, rfl⟩ := hy
        rw [← moduleEquiv_vector]
        refine symm_smul_mem_formSpan W lam hlam hQ ?_
        rw [← Canon.lusztigForm.fVector_nil]
        exact Canon.lusztigForm.fVector_mem []
      | zero => rw [map_zero]; exact zero_mem _
      | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
      | smul a y _ hy =>
        obtain ⟨c, hc⟩ := exists_rationalLaurentHom_eq_int a
        have h : a • y = Canon.rationalLaurentHom c • y := by rw [hc]; rfl
        rw [h, map_smul]
        exact Canon.lusztigForm.smul_mem_formSpan c hy
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul a y _ hy =>
      obtain ⟨c, hc⟩ := exists_rationalLaurentHom_eq a
      have h : a • y = Canon.rationalLaurentHom c • y := by rw [hc]; rfl
      rw [h, map_smul]
      exact Canon.lusztigForm.smul_mem_formSpan c hy

/-- The span of the proofs is strictly larger than the official lattice: half the highest weight
vector lies in the first, but its image does not lie in the second. -/
theorem exists_mem_formSpan_notMem_lusztigLattice :
    ∃ v ∈ Canon.lusztigForm.formSpan C.toOther (labels W lam),
      moduleEquiv W lam hlam v ∉ lusztigLattice W lam hlam := by
  refine ⟨(2 : RatFunc ℚ)⁻¹ •
    Canon.QuantumGroup.highestWeightVector C.toOther (labels W lam), ?_, fun h => ?_⟩
  · have h := Canon.lusztigForm.smul_mem_formSpan (LaurentPolynomial.C (2 : ℚ)⁻¹)
      (Canon.lusztigForm.fVector_mem (D := C.toOther) (n := labels W lam) [])
    rwa [Canon.lusztigForm.fVector_nil, Canon.rationalLaurentHom, LaurentPolynomial.eval₂_C,
      map_inv₀, map_ofNat] at h
  · rw [map_smul, moduleEquiv_vector, lusztigLattice_eq_integralForm] at h
    exact inv_two_not_mem_laurentSubalgebra
      ((RootForm.smul_vector_mem_dividedPowerSpan_iff C (labels W lam) _ _).1 h)

end Published3.Links.HighestWeight

end
