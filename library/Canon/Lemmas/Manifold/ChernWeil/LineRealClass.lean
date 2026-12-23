/-
The real Chern-Weil classes of the plane bundle beneath a complex line bundle.
-/
import Canon.Lemmas.Manifold.ChernWeil.LineClass
import Canon.Lemmas.Manifold.ChernWeil.RealClass

/-!
# The real plane bundle beneath a complex line bundle

* `Manifold.HermitianLineConnection.realClass_eq`: for the polynomial `-tr X² / 8π²` the class of
  the real plane bundle in degree four is the square of the class of `iR/2π`, where `R` is the
  curvature of the line bundle.
-/

open Bundle Module Set
open scoped Manifold ContDiff Topology IsMulCommutative TensorProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernWeil

/-- The element of degree two that stands for a real two-form. -/
theorem formValue_realTwoForm {T κ : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [Fintype κ]
    (e : Basis κ ℝ T) (w : T [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 2 → T) :
    formValue v (twoFormElement e fun v z => 2⁻¹ * w ![v, z] : CliffordAlgebra.even 0) = w v := by
  let f : ℝ →ₗ[ℝ] ℝ := (2⁻¹ : ℝ) • LinearMap.id
  refine (formValue_twoFormElement e (bilinearForm w f) v).trans ?_
  have h1 : w ![v 0, v 1] = w v := congrArg w (funext fun i => by fin_cases i <;> rfl)
  have h2 : w ![v 1, v 0] = -w v :=
    (congrArg w (funext fun i => by fin_cases i <;> rfl)).trans
      (w.toAlternatingMap.map_swap v (by decide : (0 : Fin 2) ≠ 1))
  change (2⁻¹ : ℝ) * w ![v 0, v 1] - (2⁻¹ : ℝ) * w ![v 1, v 0] = _
  rw [h1, h2]
  ring

/-- **The value of `tr X²` at a rotation**: in the plane `ℂ`, at the two-form `c w i` with a real
two-form `w`. -/
theorem chernWeilValue_rotation {T κ : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [Fintype κ]
    (e : Basis κ ℝ T) {K : T [⋀^Fin 2]→L[ℝ] (ℂ →L[ℝ] ℂ)} {w : T [⋀^Fin 2]→L[ℝ] ℝ} {c : ℝ}
    (hK : ∀ u v z, K ![u, v] z = (c * Complex.I * (w ![u, v] : ℂ)) * z) (v : Fin (2 * 2) → T) :
    chernWeilValue (∑ i, ∑ j, MvPolynomial.X (i, j) * MvPolynomial.X (j, i)) e Complex.basisOneI K
      v = -(2 * c ^ 2) * twoFormPower w 2 v := by
  let W : CliffordAlgebra.even (0 : QuadraticForm ℝ (T →ₗ[ℝ] ℝ)) :=
    twoFormElement e fun v z => 2⁻¹ * w ![v, z]
  have h0 : (twoFormElement e fun _ _ => (0 : ℝ) :
      CliffordAlgebra.even (0 : QuadraticForm ℝ (T →ₗ[ℝ] ℝ))) = 0 :=
    Finset.sum_eq_zero fun _ _ => zero_smul ℝ _
  have hc : ∀ r : ℝ, (twoFormElement e fun v z => 2⁻¹ * (r * w ![v, z])) = r • W := fun r => by
    simp only [W, twoFormElement, Finset.smul_sum, smul_smul, mul_left_comm _ r]
  have h : ∀ ij : Fin 2 × Fin 2, (twoFormElement e fun v z => 2⁻¹ *
      Complex.basisOneI.repr (K ![v, z] (Complex.basisOneI ij.1)) ij.2) =
        !![0, c • W; -c • W, 0] ij.1 ij.2 := by
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j
    · refine Eq.trans (congrArg _ (funext₂ fun v z => ?_)) h0
      simp [hK]
    · refine Eq.trans (congrArg _ (funext₂ fun v z => ?_)) (hc c)
      simp [hK]
    · refine Eq.trans (congrArg _ (funext₂ fun v z => ?_)) (hc (-c))
      simp [hK]
    · refine Eq.trans (congrArg _ (funext₂ fun v z => ?_)) h0
      simp [hK]
  rw [chernWeilValue, funext h, polynomialValue]
  have h1 : (MvPolynomial.aeval (fun ij : Fin 2 × Fin 2 => !![0, c • W; -c • W, 0] ij.1 ij.2)
      (∑ i, ∑ j, MvPolynomial.X (i, j) * MvPolynomial.X (j, i) : MvPolynomial (Fin 2 × Fin 2) ℝ) :
        CliffordAlgebra.even (0 : QuadraticForm ℝ (T →ₗ[ℝ] ℝ))) = (-(2 * c ^ 2)) • W ^ 2 := by
    simp only [Fin.sum_univ_two, map_add, map_mul, MvPolynomial.aeval_X, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', mul_zero, zero_add, add_zero,
      smul_mul_smul_comm]
    rw [pow_two W]
    module
  rw [h1, Subalgebra.coe_smul, map_smul, Subalgebra.coe_pow,
    (pow_mem_and_formValue_pow (coe_twoFormElement_mem e _) (formValue_realTwoForm e w) 2).2]
  rfl

end ChernWeil

namespace Manifold.HermitianLineConnection

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {B : HermitianLineConnection I M} {w : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}

/-- The curvature tensor of the real plane bundle. -/
theorem exists_isRealCurvatureTensor (hw : B.HasCurvature w) :
    ∃ K : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] (B.core.Fiber x →L[ℝ] B.core.Fiber x),
      CovariantDerivative.IsRealCurvatureTensor B.connection.toCovariantDerivative K ∧
        ∀ (x : M) (u v : E) (z : B.core.Fiber x),
          K x ![u, v] z = (-(2 * Real.pi) * Complex.I * (w x ![u, v] : ℝ) : ℂ) • z := by
  obtain ⟨K, hK⟩ := ChernWeil.exists_isCurvature B.connection.hasLeibniz B.connection.contMDiff
  refine ⟨fun x => (ContinuousLinearMap.restrictScalarsL ℂ (B.core.Fiber x) (B.core.Fiber x) ℝ
    ℝ).compContinuousAlternatingMap (K x), ?_, fun x u v z => apply_of_isCurvature hw hK x u v z⟩
  exact (CovariantDerivative.isRealCurvatureTensor_iff_isCurvature B.connection.contMDiff).2 hK

/-- **The class of `tr X²`** for the real plane bundle beneath a line bundle is, in degree four,
`-8π²` times the square of the class of `iR/2π`. -/
theorem realClass_eq (hw : B.HasCurvature w) {c : (q : ℕ) → Manifold.deRhamCohomology I M q}
    (hc : CovariantDerivative.IsRealChernWeilClass B.connection.toCovariantDerivative
      (∑ i : Fin 2, ∑ j : Fin 2, MvPolynomial.X (i, j) * MvPolynomial.X (j, i)) c) :
    c (2 * 2) = Submodule.Quotient.mk (-(8 * Real.pi ^ 2) • hw.power 2) := by
  obtain ⟨η, hη, hc⟩ := hc
  obtain ⟨K, hK, hKw⟩ := exists_isRealCurvatureTensor hw
  let e : ∀ x : M, Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) := fun _ => finBasis ℝ E
  let s : ∀ x : M, Basis (Fin 2) ℝ (B.core.Fiber x) := fun _ => Complex.basisOneI
  have h := ((hK.isRealChernWeilForm_iff_apply B.connection.contMDiff e s).1 hη).2 (2 * 2)
  rw [hc]
  refine congrArg _ (Subtype.ext (Subtype.ext (funext fun x => ContinuousAlternatingMap.ext fun v =>
    (h x v).trans ((ChernWeil.chernWeilValue_rotation (T := E) (finBasis ℝ E) (c := -(2 * Real.pi))
      (w := w x) (fun u v z => (hKw x u v z).trans ?_) v).trans ?_))))
  · push_cast
    rfl
  · change _ = -(8 * Real.pi ^ 2) * _
    congr 1
    ring

end Manifold.HermitianLineConnection
