/-
The integral form of Lusztig's algebra `f` and the PBW monomials of a reduced word.
-/
import Canon.Lemmas.QuantumGroup.LusztigPBW.Orthogonal
import Canon.Lemmas.QuantumGroup.LusztigPBW.Recursion
import Canon.Lemmas.QuantumGroup.IntegrableBraidAction
import Canon.Lemmas.QuantumGroup.IntegrableBraidIntegral
import Canon.Lemmas.Crystal.Global.OrthogonalFamily
import Canon.Lemmas.Crystal.Global.Step
import Canon.Lemmas.Crystal.PBWLattice

/-!
# The integral form of `f`, the PBW monomials and the global basis

Let `C` be a Cartan datum of finite type and `u` a reduced word.  The PBW monomials of `u` in
Lusztig's algebra `f` are pairwise orthogonal for Lusztig's form, and their square lengths are
products of factors `(1 - q_i^(2 s))⁻¹`.

## Main results

* `QuantumGroup.LusztigAlgebraB.mem_integralForm_of_braidInv_mem`: the inverse of the operator
  `τ_i = T'_{i,-1}` of `f` preserves the integral form `A_f`: if `r_i(x) = 0` and `τ_i(x)` lies
  in `A_f`, so does `x`.  Indeed `x • v_λ = T_i⁻¹ (τ_i(x) • T_i v_λ)` in every module `V(λ)`, and
  the braid operators of `V(λ)` preserve its integral form.
* `QuantumGroup.LusztigAlgebraB.evalZero_form_self_of_mem_pbwMonomials`: the square length of a
  PBW monomial is regular at `q = 0`, with value `1`.
* `QuantumGroup.LusztigAlgebraB.form_div_form_mem_laurentSubalgebra`: the dual integrality: for
  `x` in the integral form `A_f` and a PBW monomial `p`, the coefficient `(x, p) / (p, p)` lies
  in `ℤ[q, q⁻¹]`.  The proof is an induction along the word: a PBW monomial of `i :: u` is
  `θ_i^(c) τ_i(p')` with `p'` a PBW monomial of `u`, and `τ_i` is an isometry from the kernel of
  `r_i` onto the kernel of `_i r` under which the integral forms correspond.
* `QuantumGroup.LusztigAlgebraB.integralForm_le_span_pbwMonomials`: for a longest word, `A_f`
  lies in the `ℤ[q, q⁻¹]`-span of the PBW monomials.
* `QuantumGroup.LusztigAlgebraB.mem_integralForm_of_mem_pbwMonomials`: the PBW monomials of a
  reduced word lie in `A_f`, since `τ_i` maps the elements of `A_f` in the kernel of `r_i` into
  `A_f` (`QuantumGroup.LusztigAlgebraB.braidInv_mem_integralForm`); hence, for a longest word,
  `A_f` is the `ℤ[q, q⁻¹]`-span of the PBW monomials
  (`QuantumGroup.LusztigAlgebraB.span_laurent_pbwMonomials`).
* `QuantumGroup.LusztigAlgebraB.exists_pbwMonomial_sub_mem_of_mem_globalBasis`: for a longest
  word, every member of the lower global basis of `f` is congruent to a PBW monomial modulo the
  `q ℤ[q]`-span of the PBW monomials.
-/

namespace QuantumGroup

namespace LusztigAlgebraB

open Crystal (regularAtZero evalZero)

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- The inverse of `τ_i` preserves the integral form: an element `x` of the kernel of `r_i` whose
image `τ_i(x)` lies in `A_f` lies in `A_f`. -/
theorem mem_integralForm_of_braidInv_mem (hC : C.IsFiniteType) (i : I) {x : LusztigAlgebraB C}
    (hx : derRight C i x = 0) (h : braidInv hC i x ∈ integralForm C) : x ∈ integralForm C := by
  refine mem_integralForm_of_forall_smul_vector_mem fun n => ?_
  have h1 : x • IntegrableModule.RootForm.vector C n = IntegrableModule.RootForm.braidOpInv C n i
      (braidInv hC i x • IntegrableModule.RootForm.braidOp C n i (IntegrableModule.RootForm.vector C n)) := by
    rw [IntegrableModule.RootForm.braidInv_smul_braidOp C n hC i hx, ← Module.End.mul_apply,
      IntegrableModule.RootForm.braidOpInv_mul_braidOp C n hC i, Module.End.one_apply]
  rw [h1]
  exact IntegrableModule.RootForm.braidOpInv_mem_integralForm C n i
    (IntegrableModule.RootForm.smul_mem_dividedPowerSpan C n _ h
      (IntegrableModule.RootForm.braidOp_mem_integralForm C n i
        (IntegrableModule.RootForm.vector_mem_dividedPowerSpan C n _)))

/-- The value at `q = 0` of the square length of a PBW monomial of a reduced word is `1`. -/
theorem evalZero_form_self_of_mem_pbwMonomials (hC : C.IsFiniteType) {u : List I}
    (hu : C.IsReducedWord u) {p : LusztigAlgebraB C} (hp : p ∈ pbwMonomials C u) :
    evalZero (form C p p) = 1 := by
  obtain ⟨c, hc⟩ := exists_form_self_of_mem_pbwMonomials hC hu hp
  rw [hc]
  refine Crystal.evalZero_prod_eq_one _ _ fun r _ => Crystal.evalZero_prod_eq_one _ _ fun s _ =>
    Crystal.evalZero_inv_eq_one ?_
  have hX : ((RatFunc.X : RatFunc ℚ) ^ C.d (u.get r)) ^ (2 * (s + 1)) ∈ regularAtZero :=
    pow_mem (pow_mem Crystal.X_mem_regularAtZero _) _
  rw [Crystal.evalZero_sub (one_mem _) hX, Crystal.evalZero_one, ← pow_mul,
    Crystal.evalZero_X_pow (Nat.mul_ne_zero (C.d_pos _).ne' (by omega)), sub_zero]

/-- The square length of a PBW monomial of a reduced word is not zero. -/
theorem form_self_ne_zero_of_mem_pbwMonomials (hC : C.IsFiniteType) {u : List I}
    (hu : C.IsReducedWord u) {p : LusztigAlgebraB C} (hp : p ∈ pbwMonomials C u) :
    form C p p ≠ 0 := by
  intro h0
  have h1 := evalZero_form_self_of_mem_pbwMonomials hC hu hp
  rw [h0, Crystal.evalZero_zero] at h1
  exact zero_ne_one h1

/-- **The dual integrality of the PBW monomials.**  For a reduced word `u`, an element `x` of
the integral form `A_f` and a PBW monomial `p` of `u`, the coefficient `(x, p) / (p, p)` of `x`
along `p` lies in `ℤ[q, q⁻¹]`. -/
theorem form_div_form_mem_laurentSubalgebra (hC : C.IsFiniteType) {u : List I}
    (hu : C.IsReducedWord u) {x : LusztigAlgebraB C} (hx : x ∈ integralForm C)
    {p : LusztigAlgebraB C} (hp : p ∈ pbwMonomials C u) :
    form C x p / form C p p ∈ laurentSubalgebra ℤ ℚ := by
  induction u generalizing x p with
  | nil =>
    rw [eq_one_of_mem_pbwMonomials_nil hC hp, form_one_one, div_one, form_symm]
    exact form_one_mem_of_mem_integralForm C (laurentSubalgebra ℤ ℚ) hx
  | cons i u ih =>
    obtain ⟨c, p', hp', rfl⟩ := (mem_pbwMonomials_cons_iff hC hu p).mp hp
    have hu' : C.IsReducedWord u := CartanDatum.IsReducedWord.of_append_right C (u := [i]) hu
    refine form_div_form_dividedPower_mul_map_mem C i (braidInv hC i)
      (fun x hx => der_braidInv hC i hx) (fun x y hx hy => form_braidInv_braidInv hC i hx hy)
      (fun y hyA hy => ?_) (derRight_eq_zero_of_mem_pbwMonomials hC hu hp')
      (fun x hx => ih hu' hx hp') c hx
    obtain ⟨y', hy', rfl⟩ := exists_braidInv_eq hC i hy
    exact ⟨y', mem_integralForm_of_braidInv_mem hC i hy' hyA, hy', rfl⟩

/-- **The integral form in the lattice of the PBW monomials.**  For a longest word `w`, the
integral form `A_f` lies in the `ℤ[q, q⁻¹]`-span of the PBW monomials of `w`. -/
theorem integralForm_le_span_pbwMonomials (hC : C.IsFiniteType) {w : List I}
    (hw : C.IsLongestWord w) :
    Subalgebra.toSubmodule (integralForm C) ≤
      Submodule.span (laurentSubalgebra ℤ ℚ) (pbwMonomials C w) := fun _ hx =>
  mem_span_int_of_form_div_mem C
    (fun _ hp _ hp' hne => form_eq_zero_of_mem_pbwMonomials hC hw.1 hp hp' hne)
    (fun _ hp => form_self_ne_zero_of_mem_pbwMonomials hC hw.1 hp) (span_pbwMonomials hC hw)
    (fun _ hx _ hp => form_div_form_mem_laurentSubalgebra hC hw.1 hx hp) hx

/-- The operator `τ_i` preserves the integral form: the image `τ_i(x)` of an element `x` of `A_f`
in the kernel of `r_i` lies in `A_f`.  Indeed `τ_i(x) • v_λ = T_i (x • T_i⁻¹ v_λ)` in every module
`V(λ)`, and the braid operators of `V(λ)` preserve its integral form. -/
theorem braidInv_mem_integralForm (hC : C.IsFiniteType) (i : I) {x : LusztigAlgebraB C}
    (hx : derRight C i x = 0) (h : x ∈ integralForm C) : braidInv hC i x ∈ integralForm C := by
  refine mem_integralForm_of_forall_smul_vector_mem fun n => ?_
  have h1 : braidInv hC i x • IntegrableModule.RootForm.vector C n = IntegrableModule.RootForm.braidOp C n i
      (x • IntegrableModule.RootForm.braidOpInv C n i (IntegrableModule.RootForm.vector C n)) := by
    rw [← IntegrableModule.RootForm.braidInv_smul_braidOp C n hC i hx, ← Module.End.mul_apply,
      IntegrableModule.RootForm.braidOp_mul_braidOpInv C n hC i, Module.End.one_apply]
  rw [h1]
  exact IntegrableModule.RootForm.braidOp_mem_integralForm C n i
    (IntegrableModule.RootForm.smul_mem_dividedPowerSpan C n _ h
      (IntegrableModule.RootForm.braidOpInv_mem_integralForm C n i
        (IntegrableModule.RootForm.vector_mem_dividedPowerSpan C n _)))

/-- **The PBW monomials are integral.**  In finite type, the PBW monomials of a reduced word lie
in the integral form `A_f`. -/
theorem mem_integralForm_of_mem_pbwMonomials (hC : C.IsFiniteType) {u : List I}
    (hu : C.IsReducedWord u) {p : LusztigAlgebraB C} (hp : p ∈ pbwMonomials C u) :
    p ∈ integralForm C := by
  induction u generalizing p with
  | nil =>
    rw [eq_one_of_mem_pbwMonomials_nil hC hp]
    exact one_mem _
  | cons i u ih =>
    obtain ⟨c, p', hp', rfl⟩ := (mem_pbwMonomials_cons_iff hC hu p).mp hp
    have hu' : C.IsReducedWord u := CartanDatum.IsReducedWord.of_append_right C (u := [i]) hu
    exact mul_mem (dividedPower_theta_mem_integralForm C (laurentSubalgebra ℤ ℚ) i c)
      (braidInv_mem_integralForm hC i (derRight_eq_zero_of_mem_pbwMonomials hC hu hp')
        (ih hu' hp'))

/-- **The PBW basis of the integral form.**  For a longest word `w`, the integral form `A_f` is
the `ℤ[q, q⁻¹]`-span of the PBW monomials of `w`. -/
theorem span_laurent_pbwMonomials (hC : C.IsFiniteType) {w : List I} (hw : C.IsLongestWord w) :
    Submodule.span (laurentSubalgebra ℤ ℚ) (pbwMonomials C w) =
      Subalgebra.toSubmodule (integralForm C) :=
  le_antisymm (Submodule.span_le.mpr fun _ hp => mem_integralForm_of_mem_pbwMonomials hC hw.1 hp)
    (integralForm_le_span_pbwMonomials hC hw)

/-- **The congruence of the global basis with the PBW monomials.**  For a Cartan datum of
finite type and a longest word `w`, every member `b` of the lower global basis of `f` is
congruent to one PBW monomial of `w` modulo the `q ℤ[q]`-span of the PBW monomials of `w`. -/
theorem exists_pbwMonomial_sub_mem_of_mem_globalBasis (hC : C.IsFiniteType) {w : List I}
    (hw : C.IsLongestWord w) {b : LusztigAlgebraB C} (hb : b ∈ globalBasis C) :
    ∃ p ∈ pbwMonomials C w,
      b - p ∈ Submodule.span (Algebra.adjoin ℤ {(RatFunc.X : RatFunc ℚ)})
        ((fun x => (RatFunc.X : RatFunc ℚ) • x) '' pbwMonomials C w) := by
  classical
  refine exists_sub_mem_span_X_smul_of_smul_vector (IntegrableModule.RootForm.loopOutput C) (globalInv C)
    (fun p hp p' hp' => ?_) (fun p hp p' hp' => ?_)
    (fun x hx => integralForm_le_span_pbwMonomials hC hw hx)
    (fun p hp n => (IntegrableModule.RootForm.pbwMonomial_smul_vector C n hC hw.1 hp).2) hb
  · by_cases h : p = p'
    · subst h
      exact Crystal.mem_regularAtZero_of_evalZero_eq_one
        (evalZero_form_self_of_mem_pbwMonomials hC hw.1 hp)
    · rw [form_eq_zero_of_mem_pbwMonomials hC hw.1 hp hp' h]
      exact zero_mem _
  · split_ifs with h
    · subst h
      exact evalZero_form_self_of_mem_pbwMonomials hC hw.1 hp
    · rw [form_eq_zero_of_mem_pbwMonomials hC hw.1 hp hp' h, Crystal.evalZero_zero]

end LusztigAlgebraB

end QuantumGroup
