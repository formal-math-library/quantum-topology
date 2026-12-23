import Canon.Lemmas.ClassicalLanglands.LocalFrame.Frame
import Canon.Lemmas.MainEquivalence.Chart.ChartCoordinates
import Canon.Lemmas.MainEquivalence.Vacuum.HomogeneousFields

/-!
# Charts along exponentials have weighted coordinates

The coordinates of a chart along exponentials with their weights, and a character of those of weight
one, are weighted coordinates of the frame of differential operators. All functions are sums of
homogeneous ones.

## Main definitions

* `SatakeTheory.CoarseFunctor.ExponentialChart.weightedCoordinates`: the weighted coordinates.

## Main results

* `SatakeTheory.CoarseFunctor.ExponentialChart.iSup_homogeneous`: homogeneous functions.
-/

noncomputable section

open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)
open DerivedGeometry DifferentialFrame

universe u

namespace DifferentialFrame.WeightedCoordinates

variable {A R D B : Type*} [CommRing A] [CommRing R] [Ring D] [Algebra A R] [Algebra A D] {n m : ℕ}
  {Φ : DifferentialFrame R D n} {W : Φ.WeightedCoordinates A} [CommRing B]
  {φ : MvPolynomial (Fin m) B →+* R} {w : Fin m → ℤ}

/-- Functions without derivatives in the directions of weights other than zero have weight zero. -/
theorem eulerField_eq_zero {r : R} (h : ∀ i, W.weight i = 0 ∨ Φ.der i r = 0) :
    W.eulerField r = 0 := by
  rw [eulerField_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  obtain h | h := h i <;> simp [h]

/-- Monomials in homogeneous functions are homogeneous. -/
theorem eulerField_monomial (hB : ∀ b, W.eulerField (φ (.C b)) = 0)
    (hX : ∀ i, W.eulerField (φ (.X i)) = w i • φ (.X i)) (l : Fin m →₀ ℕ) (b : B) :
    W.eulerField (φ (.monomial l b)) = Finsupp.weight w l • φ (.monomial l b) := by
  have hadd {l l' : Fin m →₀ ℕ}
      (h : ∀ b, W.eulerField (φ (.monomial l b)) = Finsupp.weight w l • φ (.monomial l b))
      (h' : ∀ b, W.eulerField (φ (.monomial l' b)) = Finsupp.weight w l' • φ (.monomial l' b))
      (b : B) : W.eulerField (φ (.monomial (l + l') b)) =
        Finsupp.weight w (l + l') • φ (.monomial (l + l') b) := by
    have h₁ : MvPolynomial.monomial (l + l') b = .monomial l b * .monomial l' 1 := by simp
    rw [h₁, map_mul, map_add]
    exact W.eulerField_mul (h b) (h' 1)
  have h₀ (b : B) : W.eulerField (φ (.monomial 0 b)) =
      Finsupp.weight w (0 : Fin m →₀ ℕ) • φ (.monomial 0 b) := by
    rw [map_zero, zero_smul]
    exact hB b
  induction l using Finsupp.induction_linear generalizing b with
  | zero => exact h₀ b
  | add l l' h h' => exact hadd h h' b
  | single i e =>
    induction e generalizing b with
    | zero =>
      rw [Finsupp.single_zero]
      exact h₀ b
    | succ e ih =>
      rw [Finsupp.single_add]
      refine hadd ih (fun b ↦ ?_) b
      have h₁ : MvPolynomial.monomial (Finsupp.single i 1) b = .C b * .X i := by
        rw [MvPolynomial.C_mul_X_eq_monomial]
      have h₂ : W.eulerField (φ (.C b)) = (0 : ℤ) • φ (.C b) := by rw [hB, zero_smul]
      rw [h₁, map_mul, W.eulerField_mul h₂ (hX i), zero_add, Finsupp.weight_apply,
        Finsupp.sum_single_index (h := fun i c ↦ c • w i) (zero_smul ℕ _), one_smul]

/-- Functions on a localisation of a polynomial ring are sums of homogeneous ones, if the variables
and the function that is inverted are homogeneous. -/
theorem iSup_homogeneous_of_localization (hB : ∀ b, W.eulerField (φ (.C b)) = 0)
    (hX : ∀ i, W.eulerField (φ (.X i)) = w i • φ (.X i)) {f : MvPolynomial (Fin m) B}
    (hf : MvPolynomial.IsWeightedHomogeneous w f 0) (hu : IsUnit (φ f))
    (hφ : ∀ r, ∃ (N : ℕ) (p : MvPolynomial (Fin m) B), r * φ f ^ N = φ p) :
    ⨆ l, W.homogeneous l = ⊤ := by
  have hf₀ : W.eulerField (φ f) = 0 := by
    rw [← f.support_sum_monomial_coeff, map_sum, map_sum]
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    rw [eulerField_monomial hB hX, hf (MvPolynomial.mem_support_iff.1 hl), zero_smul]
  refine eq_top_iff.2 fun r _ ↦ ?_
  obtain ⟨N, p, hp⟩ := hφ r
  obtain ⟨v, hv⟩ := (hu.pow N).exists_right_inv
  have hv₀ : W.eulerField v = 0 := by
    have h := congrArg W.eulerField hv
    rw [Derivation.leibniz, Derivation.leibniz_pow, hf₀, smul_zero, smul_zero, smul_zero, add_zero,
      Derivation.map_one_eq_zero, smul_eq_mul] at h
    exact (hu.pow N).mul_right_eq_zero.1 h
  have hr : r = φ p * v := by rw [← hp, mul_assoc, hv, mul_one]
  rw [hr, ← p.support_sum_monomial_coeff, map_sum, Finset.sum_mul]
  refine sum_mem fun l _ ↦ AddSubgroup.mem_iSup_of_mem (Finsupp.weight w l) ?_
  have h := W.eulerField_mul (eulerField_monomial hB hX l (p.coeff l))
    (hv₀.trans (zero_smul ℤ v).symm)
  rwa [add_zero] at h

end DifferentialFrame.WeightedCoordinates

namespace SatakeTheory.CoarseFunctor.ExponentialChart

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {T₀ : TwoChartTorsor H C k} {R : Type u} [CommRing R] [Algebra k R] {d n : ℕ}
  (V : ExponentialChart T₀ R d n)

/-- The ideal of the coordinates of weight at most zero. -/
def nonposIdeal : Ideal V.functions :=
  Ideal.span (V.coordinates.coord '' {i | V.weights i ≤ 0})

theorem algebraMap_sub_mem (r : R) :
    algebraMap R V.functions r - algebraMap k V.functions (V.point r) ∈ V.nonposIdeal := by
  have h : r - algebraMap k R (V.point r) ∈ Ideal.span (Set.range V.base.coord) := by
    rw [← V.ker_point]
    simp
  rw [IsScalarTower.algebraMap_apply k R V.functions, ← map_sub]
  refine Ideal.span_le (I := V.nonposIdeal.comap (algebraMap R V.functions)).2 ?_ h
  rintro _ ⟨i, rfl⟩
  exact Ideal.subset_span ⟨i.castAdd n, by simp, V.coordinates_coord_castAdd i⟩

theorem x_mem {i : Fin n} (hi : V.weight i ≤ 0) : V.x i ∈ V.nonposIdeal :=
  Ideal.subset_span ⟨i.natAdd d, by simpa using hi, V.coordinates_coord_natAdd i⟩

/-- Functions of weight zero are constant where the coordinates of weight at most zero vanish. -/
theorem algebraMap_sub_C_mem {p : MvPolynomial (Fin n) R}
    (hp : MvPolynomial.IsWeightedHomogeneous V.weight p 0) :
    algebraMap (MvPolynomial (Fin n) R) V.functions p - algebraMap R V.functions (p.coeff 0) ∈
      V.nonposIdeal := by
  let φ := algebraMap (MvPolynomial (Fin n) R) V.functions
  let π := Ideal.Quotient.mk V.nonposIdeal
  have h₁ (m : Fin n →₀ ℕ) (hm : m ∈ p.support) (h₀ : m ≠ 0) :
      π (φ (.monomial m (p.coeff m))) = 0 := by
    obtain ⟨i, hi, hw⟩ : ∃ i ∈ m.support, V.weight i ≤ 0 := by
      by_contra! h
      have h₂ := hp (MvPolynomial.mem_support_iff.1 hm)
      rw [Finsupp.weight_apply, Finsupp.sum] at h₂
      exact (Finset.sum_pos (fun i hi ↦ nsmul_pos (h i hi) (Finsupp.mem_support_iff.1 hi))
        (Finsupp.support_nonempty_iff.2 h₀)).ne' h₂
    rw [Ideal.Quotient.eq_zero_iff_mem, MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
    refine Ideal.mul_mem_left _ _ (Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ hi) ?_)
    rw [map_pow]
    exact Ideal.pow_mem_of_mem _ (V.x_mem hw) _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hi))
  have h₂ : π (φ p) = π (φ (.C (p.coeff 0))) := by
    conv_lhs => rw [← p.support_sum_monomial_coeff, map_sum, map_sum]
    exact Finset.sum_eq_single 0 h₁ fun h ↦ by rw [MvPolynomial.notMem_support_iff.1 h]; simp
  exact Ideal.Quotient.eq.1 (h₂.trans (congrArg π
    (IsScalarTower.algebraMap_apply R (MvPolynomial (Fin n) R) V.functions _).symm))

/-- The function whose zeros are left out is one where the coordinates of weight at most zero
vanish. -/
theorem multiplier_sub_one_mem :
    algebraMap (MvPolynomial (Fin n) R) V.functions V.multiplier - 1 ∈ V.nonposIdeal := by
  have h₁ := V.algebraMap_sub_mem (V.multiplier.coeff 0)
  have h₂ : V.point (V.multiplier.coeff 0) = 1 := by
    rw [← V.point_multiplier]
    simp [MvPolynomial.aeval_zero, MvPolynomial.constantCoeff_eq]
  rw [h₂, map_one] at h₁
  have := add_mem (V.algebraMap_sub_C_mem V.isWeightedHomogeneous) h₁
  rwa [sub_add_sub_cancel] at this

/-- **The weighted coordinates of the chart** with a character `c` of those of weight one. -/
def weightedCoordinates (c : Fin (d + n) → k) (hc : ∀ i, V.weights i ≠ 1 → c i = 0) :
    V.coordinates.differentialFrame.WeightedCoordinates k where
  coord := V.coordinates.coord
  weight := V.weights
  value := c
  coeff_algebraMap a := (mulOperator (k := k)).commutes a
  der_coord i j := V.coordinates.deriv_coord i j
  value_eq_zero := hc
  exists_sub_mem f := by
    let π := Ideal.Quotient.mkₐ k V.nonposIdeal
    let S := ((Algebra.adjoin k (V.coordinates.coord '' {i | 0 < V.weights i})).map π).comap π
    suffices hS : f ∈ S by
      obtain ⟨g, hg, h⟩ := hS
      exact ⟨g, hg, Ideal.Quotient.eq.1 h.symm⟩
    have hS (p : MvPolynomial (Fin n) R) : algebraMap _ V.functions p ∈ S := by
      induction p using MvPolynomial.induction_on with
      | C r =>
        refine ⟨_, Subalgebra.algebraMap_mem _ (V.point r), (Ideal.Quotient.eq.2 ?_).symm⟩
        have := V.algebraMap_sub_mem r
        rwa [IsScalarTower.algebraMap_apply R (MvPolynomial (Fin n) R) V.functions] at this
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | mul_X p i hp =>
        rw [map_mul]
        refine mul_mem hp ?_
        by_cases hi : 0 < V.weight i
        · exact ⟨_, Algebra.subset_adjoin ⟨i.natAdd d, by simpa using hi, rfl⟩,
            congrArg π (V.coordinates_coord_natAdd i)⟩
        · exact ⟨0, zero_mem _, (map_zero π).trans
            (Ideal.Quotient.eq_zero_iff_mem.2 (V.x_mem (not_lt.1 hi))).symm⟩
    obtain ⟨⟨p, _, N, rfl⟩, h⟩ := IsLocalization.surj (Submonoid.powers V.multiplier) f
    obtain ⟨g, hg, h'⟩ := hS p
    refine ⟨g, hg, h'.trans ?_⟩
    have h₁ : π (algebraMap (MvPolynomial (Fin n) R) V.functions V.multiplier) = 1 :=
      (Ideal.Quotient.eq.2 V.multiplier_sub_one_mem).trans (map_one π)
    exact (congrArg π h).symm.trans (by simp [h₁])

variable {c : Fin (d + n) → k} (hc : ∀ i, V.weights i ≠ 1 → c i = 0)

/-- **Functions on the chart are sums of homogeneous ones.** -/
theorem iSup_homogeneous : ⨆ m, (V.weightedCoordinates c hc).homogeneous m = ⊤ := by
  refine WeightedCoordinates.iSup_homogeneous_of_localization
    (φ := algebraMap (MvPolynomial (Fin n) R) V.functions) (fun r ↦ ?_) (fun i ↦ ?_)
    V.isWeightedHomogeneous (IsLocalization.Away.algebraMap_isUnit _) fun f ↦ ?_
  · refine WeightedCoordinates.eulerField_eq_zero fun i ↦ ?_
    induction i using Fin.addCases with
    | left i => exact .inl (V.weights_castAdd i)
    | right i =>
      refine .inr (Eq.trans ?_ (V.deriv_natAdd_algebraMap i r))
      exact congrArg (V.coordinates.deriv (i.natAdd d)) (IsScalarTower.algebraMap_apply ..).symm
  · have h := (V.weightedCoordinates c hc).eulerField_coord (i.natAdd d)
    have h₁ : (V.weightedCoordinates c hc).coord (i.natAdd d) =
        algebraMap (MvPolynomial (Fin n) R) V.functions (.X i) := V.coordinates_coord_natAdd i
    have h₂ : (V.weightedCoordinates c hc).weight (i.natAdd d) = V.weight i := V.weights_natAdd i
    rwa [h₁, h₂] at h
  · obtain ⟨⟨p, _, N, rfl⟩, h⟩ := IsLocalization.surj (Submonoid.powers V.multiplier) f
    exact ⟨N, p, by rw [← h, map_pow]⟩

end SatakeTheory.CoarseFunctor.ExponentialChart
