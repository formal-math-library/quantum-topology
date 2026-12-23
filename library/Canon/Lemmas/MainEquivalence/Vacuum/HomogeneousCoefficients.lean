import Canon.Lemmas.MainEquivalence.Frame.WeightedCoefficients
import Canon.Lemmas.MainEquivalence.Vacuum.HomogeneousFields

/-!
# Homogeneous fields and coefficients

An algebra acts on a module over the operators on a chart with weighted coordinates. The functions
with coefficients in the algebra are sums of homogeneous ones if the functions on the chart are. So
vector fields on the chart whose symbols vanish on the characteristic variety of the module over the
operators with coefficients give coordinates that vanish there, too.

## Main results

* `WeightedCoordinates.iSup_homogeneous_withCoefficients`
* `WeightedCoordinates.symbol_mem_withCoefficients`
-/

noncomputable section

open Module MvPolynomial TensorProduct

namespace DifferentialFrame.WeightedCoordinates

variable {k R D : Type*} [Field k] [CommRing R] [Algebra k R] [Ring D] [Algebra k D] {n : ℕ}
  {Φ : DifferentialFrame R D n} (W : Φ.WeightedCoordinates k) (A : Type*) [CommRing A] [Algebra k A]

theorem eulerField_withCoefficients_tmul (a : A) (r : R) :
    (W.withCoefficients A).eulerField (a ⊗ₜ r) = a ⊗ₜ W.eulerField r := by
  rw [eulerField_apply, eulerField_apply, tmul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Eq.trans ?_ (map_zsmul (TensorProduct.mk k A R a)
    (W.weight i) (W.coord i * Φ.der i r)).symm
  refine congrArg (W.weight i • ·) ((Algebra.TensorProduct.tmul_mul_tmul 1 a (W.coord i)
    (Φ.der i r)).trans ?_)
  rw [one_mul, TensorProduct.mk_apply]

theorem euler_withCoefficients : (W.withCoefficients A).euler = 1 ⊗ₜ W.euler := by
  rw [euler, euler, tmul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Eq.trans ?_ (map_zsmul (TensorProduct.mk k A D 1)
    (W.weight i) (Φ.coeff (W.coord i) * Φ.op i)).symm
  refine congrArg (W.weight i • ·) ((Algebra.TensorProduct.tmul_mul_tmul 1 1
    (Φ.coeff (W.coord i)) (Φ.op i)).trans ?_)
  rw [one_mul, TensorProduct.mk_apply]

/-- **Functions with coefficients** are sums of homogeneous ones. -/
theorem iSup_homogeneous_withCoefficients (hR : ⨆ m, W.homogeneous m = ⊤) :
    ⨆ m, (W.withCoefficients A).homogeneous m = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  induction x with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
  | tmul a r =>
    have hr : r ∈ ⨆ m, W.homogeneous m := hR ▸ AddSubgroup.mem_top r
    induction hr using AddSubgroup.iSup_induction' with
    | hp m r hr =>
      refine AddSubgroup.mem_iSup_of_mem m ((W.eulerField_withCoefficients_tmul A a r).trans ?_)
      rw [show W.eulerField r = m • r from hr]
      exact map_zsmul (TensorProduct.mk k A R a) m r
    | h1 => rw [tmul_zero]; exact zero_mem _
    | hadd x y _ _ hx hy => rw [tmul_add]; exact add_mem (hx trivial) (hy trivial)

variable {W A} {M : Type*} [AddCommGroup M] [Module (A ⊗[k] D) M] [Module ℚ M]
  [Algebra ℚ (A ⊗[k] R)] [IsNoetherianRing (A ⊗[k] R)]

/-- **Coordinates that vanish near the origin** on the characteristic variety of a module on which
an algebra acts. -/
theorem symbol_mem_withCoefficients (hR : ⨆ m, W.homogeneous m = ⊤)
    (hE : ⨆ μ, ((W.withCoefficients A).eulerEnd M).eigenspace μ = ⊤) {J : Finset (Fin n)}
    (hJ : ∀ j ∈ J, W.weight j ≤ 0) (t : Fin n → Fin n → R)
    (ht : ∀ j ∈ J, ∀ P ∈ (Φ.withCoefficients W.coeff_algebraMap A).characteristicPrimes M,
      ∑ i, C ((1 : A) ⊗ₜ[k] t j i) * X i ∈ P.asIdeal)
    (h₀ : ∀ j ∈ J, ∀ i, t j i ∈ Ideal.span (Set.range W.coord))
    (h₁ : ∀ j ∈ J, ∀ l ∈ J, ∑ i, algebraMap k R (W.value i) * Φ.der l (t j i) -
      (if j = l then 1 else 0) ∈ Ideal.span (Set.range W.coord))
    {P : PrimeSpectrum (MvPolynomial (Fin n) (A ⊗[k] R))}
    (hP : P ∈ (Φ.withCoefficients W.coeff_algebraMap A).characteristicPrimes M)
    (hP₀ : P.asIdeal ⊔ (W.withCoefficients A).origin ≠ ⊤)
    (hu : ∀ i ∉ J, (W.withCoefficients A).symbol i ∈ P.asIdeal) :
    ∀ j ∈ J, (W.withCoefficients A).symbol j ∈ P.asIdeal := by
  let ι : R →ₐ[k] A ⊗[k] R := Algebra.TensorProduct.includeRight
  have hι {r : R} (hr : r ∈ Ideal.span (Set.range W.coord)) :
      ι r ∈ Ideal.span (Set.range (W.withCoefficients A).coord) := by
    have h := Ideal.mem_map_of_mem ι hr
    rw [Ideal.map_span, ← Set.range_comp] at h
    exact h
  refine symbol_mem_of_fields (W.iSup_homogeneous_withCoefficients A hR) hE hJ (fun j i ↦ ι (t j i))
    ht (fun j hj i ↦ hι (h₀ j hj i)) (fun j hj l hl ↦ ?_) hP hP₀ hu
  have h := hι (h₁ j hj l hl)
  rw [map_sub, map_sum] at h
  convert h using 2
  · refine Finset.sum_congr rfl fun i _ ↦ (congrArg (· * _) ?_).trans (map_mul ι _ _).symm
    exact (IsScalarTower.algebraMap_apply k A (A ⊗[k] R) _).symm.trans (ι.commutes _).symm
  · split_ifs <;> simp

end DifferentialFrame.WeightedCoordinates
