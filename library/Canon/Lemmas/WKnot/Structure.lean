import Canon.Lemmas.WKnot.WeightWheel
import Canon.Lemmas.WKnot.Wheel
import Mathlib.Data.Finsupp.Interval
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.MvPowerSeries.Basic

/-!
# The graded completion of the space of arrow diagrams is a power series algebra

The weight system identifies the part of degree `m` of the space of arrow diagrams with the
polynomials in `X 0, X 1, …` that are homogeneous of degree `m`, the variable `X i` having
degree `i + 1`; so the graded completion is the algebra of power series in these variables.
This file proves the passage from the parts of each degree to the completion for any
homomorphism of algebras with the properties of the weight system, and applies it to the
weight system.
-/

namespace WKnot

namespace ArrowSpace

open Finset

/-- The monomials of a given degree, the variable `X i` having degree `i + 1`, are finitely
many: such a monomial has exponents at most `m` and involves only variables of index below
`m`. -/
theorem finite_setOf_weight_eq (m : ℕ) :
    {d : ℕ →₀ ℕ | Finsupp.weight (fun i : ℕ => i + 1) d = m}.Finite := by
  classical
  refine ((Finset.Iic (∑ i ∈ Finset.range m, Finsupp.single i m :
    ℕ →₀ ℕ)).finite_toSet).subset fun d hd => ?_
  rw [Set.mem_ofPred_eq] at hd
  rw [Finset.mem_coe, Finset.mem_Iic]
  intro i
  rw [Finsupp.coe_finsetSum, Finset.sum_apply]
  by_cases hi : d i = 0
  · rw [hi]; exact Nat.zero_le _
  · have h1 : i + 1 ≤ Finsupp.weight (fun i : ℕ => i + 1) d :=
      Finsupp.le_weight_of_ne_zero (w := fun i : ℕ => i + 1) (fun _ => Nat.zero_le _) hi
    have h2 : d i ≤ Finsupp.weight (fun i : ℕ => i + 1) d :=
      Finsupp.le_weight (fun i : ℕ => i + 1) (Nat.succ_ne_zero i) d
    rw [Finset.sum_eq_single i]
    · rw [Finsupp.single_eq_same]; omega
    · intro j _ hj
      rw [Finsupp.single_apply, if_neg hj]
    · intro hi'
      exact absurd (Finset.mem_range.2 (by omega)) hi'

variable (W : ArrowSpace →ₐ[ℚ] MvPolynomial ℕ ℚ)

/-- The power series of an element of the graded completion under a homomorphism `W` from
the space of arrow diagrams to the polynomials: the coefficient of a monomial of degree `m`
is its coefficient in the image of the term of degree `m`. -/
noncomputable def seriesOf (a : Completion) : MvPowerSeries ℕ ℚ :=
  fun d => MvPolynomial.coeff d (W (a (Finsupp.weight (fun i : ℕ => i + 1) d) : ArrowSpace))

/-- The coefficients of the power series of an element of the graded completion. -/
theorem coeff_seriesOf (a : Completion) (d : ℕ →₀ ℕ) :
    MvPowerSeries.coeff d (seriesOf W a) =
      MvPolynomial.coeff d (W (a (Finsupp.weight (fun i : ℕ => i + 1) d) : ArrowSpace)) :=
  rfl

/-- The coefficient of a monomial of degree `m` is read off the term of degree `m`. -/
theorem coeff_seriesOf_of_eq (a : Completion) {d : ℕ →₀ ℕ} {m : ℕ}
    (h : Finsupp.weight (fun i : ℕ => i + 1) d = m) :
    MvPowerSeries.coeff d (seriesOf W a) = MvPolynomial.coeff d (W (a m : ArrowSpace)) := by
  subst h
  rfl

variable {W}

/-- A polynomial that is homogeneous of degree `m` has no monomial of another degree. -/
theorem coeff_eq_zero_of_weight_ne
    (hhom : ∀ {m : ℕ} {x : ArrowSpace}, x ∈ degreePart m →
      MvPolynomial.IsWeightedHomogeneous (fun i : ℕ => i + 1) (W x) m)
    {m : ℕ} {x : ArrowSpace} (hx : x ∈ degreePart m) {d : ℕ →₀ ℕ}
    (hd : Finsupp.weight (fun i : ℕ => i + 1) d ≠ m) : MvPolynomial.coeff d (W x) = 0 := by
  by_contra h
  exact hd (hhom hx h)

/-- The power series of an element of the space of arrow diagrams that has a degree is its
image under `W`. -/
theorem seriesOf_of
    (hhom : ∀ {m : ℕ} {x : ArrowSpace}, x ∈ degreePart m →
      MvPolynomial.IsWeightedHomogeneous (fun i : ℕ => i + 1) (W x) m)
    {n : ℕ} {x : ArrowSpace} (hx : x ∈ degreePart n) :
    seriesOf W (Completion.of x) = ((W x : MvPolynomial ℕ ℚ) : MvPowerSeries ℕ ℚ) := by
  refine MvPowerSeries.ext fun d => ?_
  rw [coeff_seriesOf, MvPolynomial.coeff_coe, Completion.coe_of_apply_of_mem hx]
  split_ifs with h
  · rfl
  · rw [map_zero, MvPolynomial.coeff_zero, coeff_eq_zero_of_weight_ne hhom hx h]

/-- The power series of a sum is the sum of the power series. -/
theorem seriesOf_add (a b : Completion) :
    seriesOf W (a + b) = seriesOf W a + seriesOf W b := by
  refine MvPowerSeries.ext fun d => ?_
  rw [map_add, coeff_seriesOf, coeff_seriesOf, coeff_seriesOf]
  change MvPolynomial.coeff d (W ((a _ + b _ : degreePart _) : ArrowSpace)) = _
  rw [Submodule.coe_add, map_add, MvPolynomial.coeff_add]

/-- The power series of a scalar multiple is the scalar multiple of the power series. -/
theorem seriesOf_smul (c : ℚ) (a : Completion) : seriesOf W (c • a) = c • seriesOf W a := by
  refine MvPowerSeries.ext fun d => ?_
  rw [MvPowerSeries.coeff_smul, coeff_seriesOf, coeff_seriesOf]
  change MvPolynomial.coeff d (W ((c • a _ : degreePart _) : ArrowSpace)) = _
  rw [Submodule.coe_smul, map_smul, MvPolynomial.coeff_smul, smul_eq_mul]

/-- The power series of the unit of the graded completion is `1`. -/
theorem seriesOf_one
    (hhom : ∀ {m : ℕ} {x : ArrowSpace}, x ∈ degreePart m →
      MvPolynomial.IsWeightedHomogeneous (fun i : ℕ => i + 1) (W x) m) :
    seriesOf W 1 = 1 := by
  change seriesOf W (Completion.of 1) = 1
  rw [seriesOf_of hhom one_mem_degreePart, map_one, MvPolynomial.coe_one]

/-- The power series of a product is the product of the power series: in the image of a
product of terms of degrees `i` and `j` only the products of a monomial of degree `i` and a
monomial of degree `j` occur. -/
theorem seriesOf_mul
    (hhom : ∀ {m : ℕ} {x : ArrowSpace}, x ∈ degreePart m →
      MvPolynomial.IsWeightedHomogeneous (fun i : ℕ => i + 1) (W x) m)
    (a b : Completion) : seriesOf W (a * b) = seriesOf W a * seriesOf W b := by
  classical
  refine MvPowerSeries.ext fun d => ?_
  rw [MvPowerSeries.coeff_mul, coeff_seriesOf]
  change MvPolynomial.coeff d (W ((Completion.mul a b _ : degreePart _) : ArrowSpace)) = _
  rw [Completion.coe_mul_apply, map_sum, MvPolynomial.coeff_sum]
  simp only [map_mul, MvPolynomial.coeff_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' : x.1 + x.2 = d := Finset.mem_antidiagonal.1 hx
  rw [Finset.sum_eq_single (Finsupp.weight (fun i : ℕ => i + 1) x.1,
    Finsupp.weight (fun i : ℕ => i + 1) x.2)]
  · rfl
  · intro p _ hp
    by_cases h1 : Finsupp.weight (fun i : ℕ => i + 1) x.1 = p.1
    · rw [coeff_eq_zero_of_weight_ne hhom (b p.2).2 (d := x.2), mul_zero]
      intro h2
      exact hp (Prod.ext h1.symm h2.symm)
    · rw [coeff_eq_zero_of_weight_ne hhom (a p.1).2 h1, zero_mul]
  · intro hp
    refine absurd (Finset.mem_antidiagonal.2 ?_) hp
    rw [← map_add, hx']

/-- The power series of an element of the graded completion, as a homomorphism of
algebras. -/
noncomputable def seriesHom
    (hhom : ∀ {m : ℕ} {x : ArrowSpace}, x ∈ degreePart m →
      MvPolynomial.IsWeightedHomogeneous (fun i : ℕ => i + 1) (W x) m) :
    Completion →ₐ[ℚ] MvPowerSeries ℕ ℚ :=
  AlgHom.ofLinearMap
    { toFun := seriesOf W
      map_add' := seriesOf_add
      map_smul' := seriesOf_smul }
    (seriesOf_one hhom) (seriesOf_mul hhom)

/-- A term of an element of the graded completion vanishes as soon as the power series of the
element has no monomial of the degree of that term. -/
theorem apply_eq_zero_of_coeff_seriesOf
    (hhom : ∀ {m : ℕ} {x : ArrowSpace}, x ∈ degreePart m →
      MvPolynomial.IsWeightedHomogeneous (fun i : ℕ => i + 1) (W x) m)
    (hinj : Function.Injective W) (a : Completion) (m : ℕ)
    (h : ∀ d : ℕ →₀ ℕ, Finsupp.weight (fun i : ℕ => i + 1) d = m →
      MvPowerSeries.coeff d (seriesOf W a) = 0) : a m = 0 := by
  apply Subtype.ext
  apply hinj
  rw [Submodule.coe_zero, map_zero]
  refine MvPolynomial.ext _ _ fun d => ?_
  rw [MvPolynomial.coeff_zero]
  by_cases hd : Finsupp.weight (fun i : ℕ => i + 1) d = m
  · rw [← coeff_seriesOf_of_eq W a hd]
    exact h d hd
  · exact coeff_eq_zero_of_weight_ne hhom (a m).2 hd

/-- If `W` is injective and respects degrees, an element of the graded completion is
determined by its power series. -/
theorem seriesOf_injective
    (hhom : ∀ {m : ℕ} {x : ArrowSpace}, x ∈ degreePart m →
      MvPolynomial.IsWeightedHomogeneous (fun i : ℕ => i + 1) (W x) m)
    (hinj : Function.Injective W) : Function.Injective (seriesOf W) := by
  intro a b hab
  rw [← sub_eq_zero]
  funext m
  refine apply_eq_zero_of_coeff_seriesOf hhom hinj (a - b) m fun d _ => ?_
  have h : seriesOf W (a - b) = seriesOf W a - seriesOf W b := by
    rw [sub_eq_add_neg, sub_eq_add_neg, seriesOf_add, ← neg_one_smul ℚ b, seriesOf_smul,
      neg_one_smul]
  rw [h, hab, sub_self, map_zero]

/-- If `W` is surjective and an element with homogeneous image of degree `m` has degree `m`,
every power series is the power series of an element of the graded completion: its term of
degree `m` is a preimage of the sum of the monomials of degree `m` of the series. -/
theorem seriesOf_surjective
    (hsurj : Function.Surjective W)
    (hdeg : ∀ {m : ℕ} {x : ArrowSpace},
      MvPolynomial.IsWeightedHomogeneous (fun i : ℕ => i + 1) (W x) m → x ∈ degreePart m) :
    Function.Surjective (seriesOf W) := by
  classical
  intro f
  have key : ∀ m : ℕ, ∃ x : ArrowSpace, x ∈ degreePart m ∧
      ∀ d : ℕ →₀ ℕ, Finsupp.weight (fun i : ℕ => i + 1) d = m →
        MvPolynomial.coeff d (W x) = MvPowerSeries.coeff d f := by
    intro m
    obtain ⟨x, hx⟩ := hsurj (∑ d ∈ (finite_setOf_weight_eq m).toFinset,
      MvPolynomial.monomial d (MvPowerSeries.coeff d f))
    have hc : ∀ d : ℕ →₀ ℕ, MvPolynomial.coeff d (W x) =
        if Finsupp.weight (fun i : ℕ => i + 1) d = m then MvPowerSeries.coeff d f else 0 := by
      intro d
      rw [hx, MvPolynomial.coeff_sum]
      simp only [MvPolynomial.coeff_monomial]
      rw [Finset.sum_ite_eq' (finite_setOf_weight_eq m).toFinset d
        fun e => MvPowerSeries.coeff e f]
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨x, hdeg fun d hd => ?_, fun d hd => ?_⟩
    · by_contra hne
      rw [hc d, if_neg hne] at hd
      exact hd rfl
    · rw [hc d, if_pos hd]
  choose x hx hxc using key
  let a : Completion := fun m => ⟨x m, hx m⟩
  refine ⟨a, MvPowerSeries.ext fun d => ?_⟩
  rw [coeff_seriesOf]
  exact hxc _ d rfl

/-- **The structure of the graded completion**, for any homomorphism of algebras `W` from
the space of arrow diagrams to the polynomials in `X 0, X 1, …` with the properties of the
weight system: it respects degrees, `X i` having degree `i + 1`, it is bijective, it sends
the arrow to `X 0` and the wheel with `k + 2` spokes to `X (k + 1)`.  Then the graded
completion is the algebra of power series in these variables. -/
theorem exists_algEquiv_mvPowerSeries_of
    (hhom : ∀ {m : ℕ} {x : ArrowSpace}, x ∈ degreePart m →
      MvPolynomial.IsWeightedHomogeneous (fun i : ℕ => i + 1) (W x) m)
    (hdeg : ∀ {m : ℕ} {x : ArrowSpace},
      MvPolynomial.IsWeightedHomogeneous (fun i : ℕ => i + 1) (W x) m → x ∈ degreePart m)
    (hinj : Function.Injective W) (hsurj : Function.Surjective W)
    (harrow : W arrowClass = MvPolynomial.X 0)
    (hwheel : ∀ k : ℕ, W (wheelClass (k + 2)) = MvPolynomial.X (k + 1)) :
    ∃ Φ : MvPowerSeries ℕ ℚ ≃ₐ[ℚ] Completion,
      Φ (MvPowerSeries.X 0) = Completion.arrow ∧
        (∀ k : ℕ, Φ (MvPowerSeries.X (k + 1)) = Completion.wheel (k + 2)) ∧
          ∀ (f : MvPowerSeries ℕ ℚ) (m : ℕ),
            (∀ d : ℕ →₀ ℕ, Finsupp.weight (fun i : ℕ => if i = 0 then 1 else i + 1) d = m →
              MvPowerSeries.coeff d f = 0) → Φ f m = 0 := by
  have hw : (fun i : ℕ => if i = 0 then 1 else i + 1) = fun i : ℕ => i + 1 := by
    funext i
    split_ifs with h
    · rw [h]
    · rfl
  let Ψ : Completion ≃ₐ[ℚ] MvPowerSeries ℕ ℚ :=
    AlgEquiv.ofBijective (seriesHom hhom)
      ⟨seriesOf_injective hhom hinj, seriesOf_surjective hsurj hdeg⟩
  have hΨ : ∀ a, Ψ a = seriesOf W a := fun a => rfl
  refine ⟨Ψ.symm, ?_, fun k => ?_, fun f m hf => ?_⟩
  · rw [AlgEquiv.symm_apply_eq, hΨ, Completion.arrow_eq_of]
    have h1 : arrowClass ∈ degreePart 1 := hdeg (by
      rw [harrow]
      exact MvPolynomial.isWeightedHomogeneous_X ℚ (fun i : ℕ => i + 1) 0)
    rw [seriesOf_of hhom h1, harrow, MvPolynomial.coe_X]
  · rw [AlgEquiv.symm_apply_eq, hΨ, Completion.wheel_eq_of]
    have h1 : wheelClass (k + 2) ∈ degreePart (k + 2) := hdeg (by
      rw [hwheel]
      exact MvPolynomial.isWeightedHomogeneous_X ℚ (fun i : ℕ => i + 1) (k + 1))
    rw [seriesOf_of hhom h1, hwheel, MvPolynomial.coe_X]
  · refine apply_eq_zero_of_coeff_seriesOf hhom hinj (Ψ.symm f) m fun d hd => ?_
    rw [← hΨ, AlgEquiv.apply_symm_apply]
    exact hf d (by rw [hw]; exact hd)

/-- The graded completion of the space of arrow diagrams is the algebra of formal power
series in the arrow and the wheels with at least two spokes. -/
theorem exists_algEquiv_mvPowerSeries :
    ∃ Φ : MvPowerSeries ℕ ℚ ≃ₐ[ℚ] Completion,
      Φ (MvPowerSeries.X 0) = Completion.arrow ∧
        (∀ k : ℕ, Φ (MvPowerSeries.X (k + 1)) = Completion.wheel (k + 2)) ∧
          ∀ (f : MvPowerSeries ℕ ℚ) (m : ℕ),
            (∀ d : ℕ →₀ ℕ, Finsupp.weight (fun i : ℕ => if i = 0 then 1 else i + 1) d = m →
              MvPowerSeries.coeff d f = 0) → Φ f m = 0 :=
  exists_algEquiv_mvPowerSeries_of isWeightedHomogeneous_weightSystem
    mem_degreePart_of_isWeightedHomogeneous weightSystem_injective weightSystem_surjective
    weightSystem_arrowClass weightSystem_wheelClass

end ArrowSpace

end WKnot
