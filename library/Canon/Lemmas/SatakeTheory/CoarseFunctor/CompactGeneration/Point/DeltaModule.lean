import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Induced
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Frame
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Point.FieldAction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Point.TraceOfRoots
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Point.WeightsExact

/-!
# The module of delta functions at a point

Let `S` be an algebra with coordinates over a field of characteristic zero, `D` its differential
operators and `m` the ideal of a rational point.  In `D ⧸ D m` the operators that the `j`-th power
of `m` kills are those of order less than `j`, and a vector field that vanishes at the point acts on
the delta function by minus its trace on the conormal space.

## Main results

* `SatakeTheory.CoarseFunctor.Point.exists_mem_orderLT_of_pow_mul_mem`
* `SatakeTheory.CoarseFunctor.Point.exists_fieldOperator_sub_mem`
-/

noncomputable section

open MvPolynomial DerivedGeometry

namespace SatakeTheory.CoarseFunctor.Point

universe u

section Frame

variable {R D : Type u} [CommRing R] [Ring D] {n : ℕ} (Φ : DifferentialFrame R D n)

/-- A coordinate in front of a monomial of the frame. -/
theorem coeff_mul_opMonomial {y : R} {i : Fin n} (hy : ∀ j, Φ.der j y = if j = i then 1 else 0)
    (β : Fin n →₀ ℕ) : Φ.coeff y * Φ.opMonomial β =
      Φ.opMonomial β * Φ.coeff y - β i • Φ.opMonomial (β - Finsupp.single i 1) := by
  obtain ⟨d, hd⟩ : ∃ d, β.degree = d := ⟨_, rfl⟩
  induction d generalizing β with
  | zero =>
    rw [(Finsupp.degree_eq_zero_iff β).1 hd, Φ.opMonomial_zero]
    simp
  | succ d ih =>
    obtain ⟨γ, j, rfl⟩ := DifferentialFrame.exists_eq_add_single (α := β) (by
      rintro rfl
      simp at hd)
    have h1 : Φ.op j * Φ.coeff y - Φ.coeff (Φ.der j y) = Φ.coeff y * Φ.op j := by
      rw [Φ.op_coeff, add_sub_cancel_right]
    rw [Φ.opMonomial_add, Φ.opMonomial_single, ← mul_assoc, ih γ (by simpa using hd), sub_mul,
      mul_assoc, ← h1, mul_sub, ← mul_assoc, hy, sub_sub, smul_mul_assoc, ← Φ.opMonomial_single,
      ← Φ.opMonomial_add]
    congr 1
    by_cases hj : j = i
    · subst hj
      rcases Nat.eq_zero_or_pos (γ j) with h0 | h0
      · simp [h0]
      · rw [← Φ.opMonomial_add, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 h0)]
        simp [add_smul, add_comm]
    · rcases Nat.eq_zero_or_pos (γ i) with h0 | h0
      · simp [h0, hj]
      · have h2 : γ - Finsupp.single i 1 + Finsupp.single j 1 =
            γ + Finsupp.single j 1 - Finsupp.single i 1 :=
          tsub_add_eq_add_tsub (Finsupp.single_le_iff.2 h0 : Finsupp.single i 1 ≤ γ)
        rw [← Φ.opMonomial_add, h2]
        simp [hj]

/-- A coordinate in front of an operator in right normal form. -/
theorem coeff_mul_rightNormalForm {y : R} {i : Fin n}
    (hy : ∀ j, Φ.der j y = if j = i then 1 else 0) (s : MvPolynomial (Fin n) R) :
    Φ.coeff y * Φ.rightNormalForm s =
      Φ.rightNormalForm s * Φ.coeff y - Φ.rightNormalForm (pderiv i s) := by
  induction s using MvPolynomial.induction_on' with
  | monomial β b =>
    rw [Φ.rightNormalForm_monomial, ← mul_assoc, coeff_mul_opMonomial Φ hy, pderiv_monomial,
      Φ.rightNormalForm_monomial, sub_mul, mul_assoc, mul_assoc, ← map_mul, ← map_mul, mul_comm y,
      smul_mul_assoc, ← nsmul_eq_mul', map_nsmul, mul_smul_comm]
  | add p q hp hq => rw [map_add, mul_add, hp, hq, map_add (pderiv i), map_add, add_mul]; abel

/-- The coefficients of an operator in right normal form are its coordinates. -/
theorem repr_rightNormalForm (s : MvPolynomial (Fin n) R) :
    Φ.rightBasis.repr (Φ.toRight (Φ.rightNormalForm s)) = (basisMonomials (Fin n) R).repr s := by
  rw [DifferentialFrame.rightBasis, Module.Basis.map_repr]
  exact congrArg (basisMonomials (Fin n) R).repr
    (LinearEquiv.ofBijective_symm_apply_apply (h := Φ.rightNormalForm_bijective) _ s)

/-- The left ideal of an ideal of functions consists of the operators whose coefficients in right
normal form lie in this ideal. -/
theorem rightNormalForm_mem_map {J : Ideal R} {s : MvPolynomial (Fin n) R} :
    Φ.rightNormalForm s ∈ J.map Φ.coeff ↔ ∀ α, coeff α s ∈ J := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have key : ∀ Q α, Φ.rightBasis.repr (Φ.toRight (Q * Φ.rightNormalForm s)) α ∈ J := by
      refine Submodule.span_induction ?_ (fun Q α => ?_) (fun x y _ _ hx hy Q α => ?_)
        (fun P x _ hx Q α => ?_) h
      · rintro _ ⟨a, ha, rfl⟩ Q α
        rw [← Φ.smul_toRight, map_smul]
        exact J.mul_mem_right _ ha
      · rw [mul_zero]
        exact (congrArg (· α) (map_zero Φ.rightBasis.repr)).symm ▸ J.zero_mem
      · rw [mul_add, Φ.toRight_add, map_add]
        exact J.add_mem (hx Q α) (hy Q α)
      · rw [smul_eq_mul, ← mul_assoc]
        exact hx _ α
    intro α
    have := key 1 α
    rwa [one_mul, repr_rightNormalForm] at this
  · rw [s.as_sum, map_sum]
    refine sum_mem fun α _ => ?_
    rw [Φ.rightNormalForm_monomial]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (h α))

/-- **Operators that a power of the ideal of a point kills modulo this ideal** have coefficients
in the ideal from the order of this power on. -/
theorem coeff_mem_of_pow_mul_mem {J : Ideal R} {y : Fin n → R} (hyJ : ∀ i, y i ∈ J)
    (hy : ∀ i j, Φ.der j (y i) = if j = i then 1 else 0)
    (hJ : ∀ (d : ℕ) (r : R), r * (d + 1) ∈ J → r ∈ J) {j : ℕ} {s : MvPolynomial (Fin n) R}
    (h : ∀ a ∈ J ^ j, Φ.coeff a * Φ.rightNormalForm s ∈ J.map Φ.coeff) {α : Fin n →₀ ℕ}
    (hα : j ≤ α.degree) : coeff α s ∈ J := by
  induction j generalizing s α with
  | zero =>
    have := h 1 (by simp)
    rw [map_one, one_mul, rightNormalForm_mem_map] at this
    exact this α
  | succ j ih =>
    obtain ⟨β, i, rfl⟩ := DifferentialFrame.exists_eq_add_single (α := α) (by
      rintro rfl
      simp at hα)
    have h1 := coeff_mul_rightNormalForm Φ (hy i) s
    refine hJ (β i) _ ?_
    rw [← coeff_pderiv]
    refine ih (fun a ha => ?_) (by simpa using hα)
    rw [← sub_eq_iff_eq_add.2 (sub_eq_iff_eq_add'.1 h1.symm), mul_sub, ← mul_assoc, ← mul_assoc,
      ← map_mul]
    refine sub_mem (Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hyJ i))) (h _ ?_)
    rw [pow_succ]
    exact Ideal.mul_mem_mul ha (hyJ i)

/-- **Operators that a power of the ideal of a point kills** modulo this ideal are operators of
lower order. -/
theorem exists_sub_mem_of_pow_mul_mem {J : Ideal R} {y : Fin n → R} (hyJ : ∀ i, y i ∈ J)
    (hy : ∀ i j, Φ.der j (y i) = if j = i then 1 else 0)
    (hJ : ∀ (d : ℕ) (r : R), r * (d + 1) ∈ J → r ∈ J) {j : ℕ} {P : D}
    (h : ∀ a ∈ J ^ j, Φ.coeff a * P ∈ J.map Φ.coeff) :
    ∃ Q ∈ Φ.orderLT j, P - Q ∈ J.map Φ.coeff := by
  classical
  obtain ⟨s, rfl⟩ := Φ.rightNormalForm_bijective.surjective P
  let s' := ∑ α ∈ s.support with α.degree < j, monomial α (coeff α s)
  refine ⟨Φ.rightNormalForm s', ?_, ?_⟩
  · rw [map_sum]
    refine sum_mem fun α hα => ?_
    rw [Φ.rightNormalForm_monomial]
    have h1 : Φ.opMonomial α ∈ Φ.orderLT (α.degree + 1) := by
      rw [← one_mul (Φ.opMonomial α), ← map_one Φ.coeff, ← Φ.nf_monomial]
      exact Φ.nf_mem_orderLT (DifferentialFrame.monomial_mem_polyLT 1 (Nat.lt_succ_self _))
    have h2 : α.degree + 1 ≤ j := Nat.succ_le_of_lt (Finset.mem_filter.1 hα).2
    exact Φ.orderLT_mono h2 (Φ.mul_mem_orderLT h1 (Φ.coeff_mem_orderLT (coeff α s)))
  · rw [← map_sub, rightNormalForm_mem_map]
    intro α
    rw [coeff_sub, coeff_sum]
    simp only [coeff_monomial, Finset.sum_ite_eq', Finset.mem_filter, mem_support_iff]
    split_ifs with hα
    · rw [sub_self]
      exact J.zero_mem
    · rw [sub_zero]
      by_cases h0 : coeff α s = 0
      · rw [h0]
        exact J.zero_mem
      · exact coeff_mem_of_pow_mul_mem Φ hyJ hy hJ h (not_lt.1 fun hlt => hα ⟨h0, hlt⟩)

end Frame

variable {k : Type*} {S : Type u} [Field k] [CharZero k] [CommRing S] [Algebra k S] {n : ℕ}
  (c : CoordinateSystem k S (Fin n)) (t : S →ₐ[k] k)

/-- **Operators that a power of the ideal of a point kills** modulo this ideal are operators of
lower order, for the differential operators of an algebra with coordinates. -/
theorem exists_mem_orderLT_of_pow_mul_mem {j : ℕ} {P : differentialOperators k S}
    (h : ∀ a ∈ RingHom.ker t ^ j, (mulOperator (k := k)).toRingHom a * P ∈
      (RingHom.ker t).map (mulOperator (k := k) (A := S)).toRingHom) :
    ∃ Q ∈ c.differentialFrame.orderLT j,
      P - Q ∈ (RingHom.ker t).map (mulOperator (k := k) (A := S)).toRingHom := by
  refine exists_sub_mem_of_pow_mul_mem c.differentialFrame
    (y := fun i => c.coord i - algebraMap k S (t (c.coord i))) (fun i => ?_) (fun i j => ?_)
    (fun d r hr => ?_) h
  · simp [RingHom.mem_ker]
  · change c.deriv j (c.coord i - algebraMap k S (t (c.coord i))) = _
    rw [map_sub, Derivation.map_algebraMap, sub_zero, c.deriv_coord]
  · rw [RingHom.mem_ker, map_mul, map_add, map_natCast, map_one] at hr
    exact (mul_eq_zero.1 hr).resolve_right (Nat.cast_add_one_ne_zero d)

variable {L : Type*} [LieRing L] [LieAlgebra k L] [Module S L] [LieRingModule L S]
  [LieRinehartRing S L] [LieRinehartAlgebra k S L] {ξ : L}

omit [CharZero k] in
/-- A vector field in coordinates. -/
theorem lie_eq_sum_deriv (ξ : L) (f : S) : ⁅ξ, f⁆ = ∑ j, ⁅ξ, c.coord j⁆ * c.deriv j f := by
  refine (Derivation.congr_fun
    (c.derivation_eq_sum (LieRinehartAlgebra.anchor k S L ξ)) f).trans ?_
  change Derivation.coeFnAddMonoidHom (∑ i, ⁅ξ, c.coord i⁆ • c.deriv i) f = _
  simp [Derivation.coeFnAddMonoidHom]

omit [CharZero k] in
/-- The divergence of a vector field at a point where it vanishes is its trace on the conormal
space, so it is a natural number when the roots there are. -/
theorem exists_apply_sum_deriv_eq_natCast [IsAlgClosed k] (hξ : ∀ a : S, ⁅ξ, a⁆ ∈ RingHom.ker t)
    {l : List ℤ} (hl : ∀ a ∈ l, 0 ≤ a)
    (h : ∀ r ∈ RingHom.ker t, applyRoots (lieHom S ξ) l r ∈ RingHom.ker t ^ 2) :
    ∃ d : ℕ, t (∑ i, c.deriv i ⁅ξ, c.coord i⁆) = d := by
  classical
  let M : Matrix (Fin n) (Fin n) k := fun i j => t (c.deriv i ⁅ξ, c.coord j⁆)
  let φ : S →+ (Fin n → k) := AddMonoidHom.mk' (fun f i => t (c.deriv i f)) fun f g => by
    ext i
    simp
  have hφ : ∀ f, φ (lieHom S ξ f) = ((M.toLin' : _ →ₗ[k] _) : _ →+ _) (φ f) := fun f => by
    ext i
    change t (c.deriv i ⁅ξ, f⁆) = ∑ j, M i j * t (c.deriv j f)
    rw [lie_eq_sum_deriv c ξ f, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2 : t ⁅ξ, c.coord j⁆ = 0 := hξ _
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, h2, zero_mul,
      zero_add, mul_comm]
  have hφ2 : ∀ r ∈ RingHom.ker t ^ 2, φ r = 0 := fun r hr => by
    rw [pow_two] at hr
    refine Submodule.mul_induction_on hr (fun a ha b hb => ?_) fun a b ha hb => ?_
    · ext i
      change t (c.deriv i (a * b)) = 0
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
        (RingHom.mem_ker).1 ha, (RingHom.mem_ker).1 hb]
      simp
    · rw [map_add, ha, hb, add_zero]
  obtain ⟨d, hd⟩ := exists_trace_eq_natCast M.toLin' hl fun v => by
    let r := ∑ j, algebraMap k S (v j) * (c.coord j - algebraMap k S (t (c.coord j)))
    have hr : r ∈ RingHom.ker t := by simp [r, RingHom.mem_ker]
    have hv : φ r = v := by
      ext i
      change t (c.deriv i r) = v i
      simp [r, Derivation.leibniz]
    rw [← hv, ← map_applyRoots hφ, hφ2 _ (h r hr)]
  refine ⟨d, ?_⟩
  rw [Matrix.trace_toLin'_eq] at hd
  rw [map_sum, ← hd]
  rfl

omit [CharZero k] in
include c in
/-- **A vector field that vanishes at a point acts on the delta function** by minus its trace on
the conormal space, an integer at most zero when the roots there are at least zero. -/
theorem exists_fieldOperator_sub_mem [IsAlgClosed k] (hξ : ∀ a : S, ⁅ξ, a⁆ ∈ RingHom.ker t)
    {l : List ℤ} (hl : ∀ a ∈ l, 0 ≤ a)
    (h : ∀ r ∈ RingHom.ker t, applyRoots (lieHom S ξ) l r ∈ RingHom.ker t ^ 2) :
    ∃ a : ℤ, a ≤ 0 ∧ fieldOperator k S ξ - (a : differentialOperators k S) ∈
      (RingHom.ker t).map (mulOperator (k := k) (A := S)).toRingHom := by
  obtain ⟨d, hd⟩ := exists_apply_sum_deriv_eq_natCast c t hξ hl h
  refine ⟨-d, by simp, ?_⟩
  have key : fieldOperator k S ξ - ((-d : ℤ) : differentialOperators k S) =
      ∑ i, c.derivOperator i * (mulOperator (k := k) (A := S)).toRingHom ⁅ξ, c.coord i⁆ +
        (mulOperator (k := k) (A := S)).toRingHom (d - ∑ i, c.deriv i ⁅ξ, c.coord i⁆) := by
    refine Subtype.ext (LinearMap.ext fun b => ?_)
    have h1 : (fieldOperator k S ξ : Module.End k S) b = ∑ j, ⁅ξ, c.coord j⁆ * c.deriv j b :=
      lie_eq_sum_deriv c ξ b
    have h2 : ∀ i, (c.derivOperator i : Module.End k S) (⁅ξ, c.coord i⁆ * b) =
        ⁅ξ, c.coord i⁆ * c.deriv i b + c.deriv i ⁅ξ, c.coord i⁆ * b := fun i => by
      change c.deriv i _ = _
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm b]
    simp [AddSubgroupClass.coe_sub, LinearMap.sum_apply, h1, h2, Finset.sum_add_distrib]
  rw [key]
  refine add_mem (sum_mem fun i _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hξ _)))
    (Ideal.mem_map_of_mem _ ?_)
  rw [RingHom.mem_ker, map_sub, hd, map_natCast, sub_self]

end SatakeTheory.CoarseFunctor.Point
