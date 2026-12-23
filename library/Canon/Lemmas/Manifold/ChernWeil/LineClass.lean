/-
The Chern-Weil classes of a line bundle with connection.
-/
import Canon.Lemmas.Manifold.ChernWeil.FormProduct
import Canon.Lemmas.Manifold.ChernWeil.LineCurvature
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.Lemmas.Manifold.WedgeAlgebra.Leibniz

/-!
# The Chern-Weil classes of a line bundle

* `ChernWeil.chernWeilValue_scalar`: the Chern-Weil forms of a curvature with scalar values.
* `Manifold.HermitianLineConnection.class_eq`: the classes of a line bundle are polynomials in the
  class of `iR/2π`, where `R` is the curvature.
-/

open Bundle Module Set
open scoped Manifold ContDiff Topology IsMulCommutative TensorProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernWeil

section Power

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The exterior powers of a real two-form on a manifold. -/
def formPower (w : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (k : ℕ) (x : M) :
    TangentSpace I x [⋀^Fin (2 * k)]→L[ℝ] ℝ :=
  twoFormPower (E := E) (w x) k

variable [IsManifold I ∞ M]

/-- The powers of a smooth closed form are smooth and closed. -/
theorem isSmoothForm_and_extDeriv_formPower {w : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hw : Manifold.IsSmoothForm I w) (hd : Manifold.extDeriv I w = 0) (k : ℕ) :
    Manifold.IsSmoothForm I (formPower w k) ∧ Manifold.extDeriv I (formPower w k) = 0 := by
  induction k with
  | zero => exact ⟨Manifold.isSmoothForm_constOfIsEmpty_const 1,
      Manifold.extDeriv_constOfIsEmpty_const 1⟩
  | succ k ih =>
    have h : formPower w (k + 1) = Manifold.wedgeForms (formPower w k) w := rfl
    rw [h]
    refine ⟨Manifold.WedgeAlgebra.isSmoothForm_wedgeForms ih.1 hw, funext fun x =>
      ContinuousAlternatingMap.ext fun v => ?_⟩
    refine (Manifold.WedgeAlgebra.extDeriv_wedgeForms_apply ih.1 hw x v).trans ?_
    have h1 := congrArg (fun a => a (v ∘ finCongr (Nat.add_right_comm (2 * k) 1 2)))
      (Manifold.WedgeAlgebra.wedgeAt_smul_left (E := E) 0 (0 : E [⋀^Fin (2 * k + 1)]→L[ℝ] ℝ) (w x))
    have h2 := congrArg (fun a => a v)
      (Manifold.WedgeAlgebra.wedgeAt_smul_right (E := E) 0 (formPower w k x)
        (0 : E [⋀^Fin (2 + 1)]→L[ℝ] ℝ))
    rw [zero_smul, zero_smul] at h1 h2
    rw [ih.2, hd]
    exact (congrArg₂ (· + ·) h1 (congrArg ((-1 : ℝ) ^ (2 * k) • ·) h2)).trans
      ((congrArg (0 + ·) (smul_zero _)).trans (add_zero 0))

end Power

/-- The element of degree two that stands for a real two-form. -/
theorem formValue_twoForm {T κ : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [Fintype κ]
    (e : Basis κ ℝ T) (w : T [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 2 → T) :
    formValue v (twoFormElement e fun v z => 2⁻¹ * (w ![v, z] : ℂ) : CliffordAlgebra.even 0) =
      (w v : ℂ) := by
  let f : ℝ →ₗ[ℝ] ℂ := (2⁻¹ : ℂ) • Complex.ofRealCLM.toLinearMap
  refine (formValue_twoFormElement e (bilinearForm w f) v).trans ?_
  have h1 : w ![v 0, v 1] = w v := congrArg w (funext fun i => by fin_cases i <;> rfl)
  have h2 : w ![v 1, v 0] = -w v :=
    (congrArg w (funext fun i => by fin_cases i <;> rfl)).trans
      (w.toAlternatingMap.map_swap v (by decide : (0 : Fin 2) ≠ 1))
  change (2⁻¹ : ℂ) * (w ![v 0, v 1] : ℂ) - (2⁻¹ : ℂ) * (w ![v 1, v 0] : ℂ) = _
  rw [h1, h2]
  push_cast
  ring

/-- **The Chern-Weil values of a two-form with scalar values** `c w`, where `w` is real, for a
polynomial in one variable. -/
theorem chernWeilValue_scalar {T A κ : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [Fintype κ]
    [AddCommGroup A] [Module ℂ A] [Module ℝ A] [IsScalarTower ℝ ℂ A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [ContinuousConstSMul ℝ A] [ContinuousConstSMul ℂ A]
    (e : Basis κ ℝ T) (s : Basis Unit ℂ A) {K : T [⋀^Fin 2]→L[ℝ] (A →L[ℂ] A)}
    {w : T [⋀^Fin 2]→L[ℝ] ℝ} {c : ℂ} (hK : ∀ u v z, K ![u, v] z = (c * (w ![u, v] : ℂ)) • z)
    {d : ℕ} {b : ℕ → ℂ} {P : MvPolynomial (Unit × Unit) ℂ}
    (hP : P = ∑ k ∈ Finset.range (d + 1), b k • MvPolynomial.X ((), ()) ^ k) :
    (∀ m ≤ d, ∀ v : Fin (2 * m) → T,
      chernWeilValue P e s K v = b m * c ^ m * (twoFormPower w m v : ℂ)) ∧
    ∀ m, ∀ v : Fin (2 * m + 1) → T, chernWeilValue P e s K v = 0 := by
  let W' : CliffordAlgebra.even (0 : QuadraticForm ℂ (T →ₗ[ℝ] ℂ)) :=
    twoFormElement e fun v z => 2⁻¹ * (w ![v, z] : ℂ)
  let W : ExteriorAlgebra ℂ (T →ₗ[ℝ] ℂ) := W'
  have hW := pow_mem_and_formValue_pow (coe_twoFormElement_mem e _) (formValue_twoForm e w)
  have hent : ∀ ij : Unit × Unit, (twoFormElement e fun v z =>
      2⁻¹ * s.repr (K ![v, z] (s ij.1)) ij.2) = c • W' := fun ij => by
    have h : ∀ v z : T, s.repr (K ![v, z] (s ij.1)) ij.2 = c * (w ![v, z] : ℂ) := fun v z => by
      rw [hK, LinearEquiv.map_smul, Basis.repr_self, Subsingleton.elim ij.2 ij.1]
      simp
    simp only [h, W', twoFormElement, Finset.smul_sum, smul_smul, mul_left_comm _ c]
  have key : ∀ {q : ℕ} (v : Fin q → T), chernWeilValue P e s K v =
      ∑ k ∈ Finset.range (d + 1), b k * c ^ k * formValue v (W ^ k) := by
    intro q v
    have h1 : (MvPolynomial.aeval (fun _ : Unit × Unit => c • W') P :
        CliffordAlgebra.even (0 : QuadraticForm ℂ (T →ₗ[ℝ] ℂ))) =
          ∑ k ∈ Finset.range (d + 1), (b k * c ^ k) • W' ^ k := by
      rw [hP, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, map_pow, MvPolynomial.aeval_X, smul_pow, smul_smul]
    rw [chernWeilValue, funext hent, polynomialValue, h1, AddSubmonoidClass.coe_finsetSum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Subalgebra.coe_smul, map_smul, Subalgebra.coe_pow, smul_eq_mul]
  refine ⟨fun m hm v => ?_, fun m v => ?_⟩
  · rw [key, Finset.sum_eq_single m]
    · rw [(hW m).2]
      rfl
    · intro k _ hk
      rw [formValue_eq_zero_of_mem (hW k).1 (by omega), mul_zero]
    · intro h
      exact absurd (Finset.mem_range.2 (by omega)) h
  · rw [key]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [formValue_eq_zero_of_mem (hW k).1 (by omega), mul_zero]

end ChernWeil

namespace Manifold.HermitianLineConnection

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {B : HermitianLineConnection I M} {w : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}

/-- The powers of the curvature form as closed forms. -/
def HasCurvature.power (hw : B.HasCurvature w) (k : ℕ) :
    LinearMap.ker (Manifold.extDerivLinear I M (2 * k)) :=
  ⟨⟨ChernWeil.formPower w k,
    (ChernWeil.isSmoothForm_and_extDeriv_formPower hw.isSmoothForm hw.extDeriv_eq_zero k).1⟩,
    (ChernWeil.isSmoothForm_and_extDeriv_formPower hw.isSmoothForm hw.extDeriv_eq_zero k).2⟩

/-- The values of the Chern-Weil forms of a line bundle. -/
theorem formValue_eq (hw : B.HasCurvature w) {b : ℕ → ℂ} {d : ℕ}
    {P : MvPolynomial (Unit × Unit) ℂ}
    (hP : P = ∑ k ∈ Finset.range (d + 1), b k • MvPolynomial.X ((), ()) ^ k)
    {θ : (x : M) → ExteriorAlgebra ℂ (TangentSpace I x →ₗ[ℝ] ℂ)}
    (hθ : B.connection.IsChernWeilForm P θ) (x : M) :
    (∀ m ≤ d, ∀ v : Fin (2 * m) → TangentSpace I x, ExteriorAlgebra.formValue v (θ x) =
      b m * (-(2 * Real.pi) * Complex.I) ^ m * (ChernWeil.formPower w m x v : ℂ)) ∧
    ∀ m, ∀ v : Fin (2 * m + 1) → TangentSpace I x, ExteriorAlgebra.formValue v (θ x) = 0 := by
  obtain ⟨hinv, -, K, hK, -⟩ := id hθ
  have hK' := ComplexVectorBundle.Connection.isCurvatureTensor_iff_isCurvature.1 hK
  let e : ∀ x : M, Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) := fun _ => finBasis ℝ E
  let s : ∀ x : M, Basis Unit ℂ (B.core.Fiber x) := fun _ => Basis.singleton Unit ℂ
  have h := ChernWeil.chernWeilValue_scalar (T := E) (finBasis ℝ E) (s x)
    (apply_of_isCurvature hw hK' x) hP
  exact ⟨fun m hm v => (hK.formValue_eq hinv hθ e s x v).trans (h.1 m hm v),
    fun m v => (hK.formValue_eq hinv hθ e s x v).trans (h.2 m v)⟩

/-- **The Chern-Weil classes of a line bundle** are polynomials in the class of `iR/2π`. -/
theorem class_eq (hw : B.HasCurvature w) {a : ℕ → ℝ} {P : MvPolynomial (Unit × Unit) ℂ}
    (hP : P = ∑ k ∈ Finset.range (finrank ℝ E + 1),
      ((a k : ℂ) * (Complex.I / (2 * Real.pi)) ^ k) • MvPolynomial.X ((), ()) ^ k)
    {c : (q : ℕ) → ℂ ⊗[ℝ] Manifold.deRhamCohomology I M q}
    (hc : B.connection.IsComplexChernWeilClass P c) :
    (∀ k, c (2 * k) = (1 : ℂ) ⊗ₜ[ℝ] (Submodule.Quotient.mk (a k • hw.power k) :
      Manifold.deRhamCohomology I M (2 * k))) ∧ ∀ k, c (2 * k + 1) = 0 := by
  obtain ⟨θ, hθ, α, β, h, hc⟩ := hc
  have hI : ∀ k, (Complex.I / (2 * Real.pi)) ^ k * (-(2 * Real.pi) * Complex.I) ^ k = 1 := by
    intro k
    have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [← mul_pow, show Complex.I / (2 * Real.pi) * (-(2 * Real.pi) * Complex.I) = 1 by
      field_simp
      linear_combination -Complex.I_sq, one_pow]
  have hri : ∀ r s t : ℝ, (r : ℂ) + Complex.I * s = t → r = t ∧ s = 0 := fun r s t h =>
    ⟨by simpa using congrArg Complex.re h, by simpa using congrArg Complex.im h⟩
  have hval : ∀ k, α (2 * k) = a k • hw.power k ∧ β (2 * k) = 0 := by
    intro k
    rcases le_or_gt k (finrank ℝ E) with hk | hk
    · have hv : ∀ x v, ((α (2 * k)).1.1 x v : ℂ) + Complex.I * (β (2 * k)).1.1 x v =
          (a k * ChernWeil.formPower w k x v : ℝ) := fun x v => by
        rw [← h, (formValue_eq hw hP hθ x).1 k hk v, mul_assoc (a k : ℂ), hI, mul_one,
          Complex.ofReal_mul]
      exact ⟨Subtype.ext (Subtype.ext (funext fun x => ContinuousAlternatingMap.ext fun v =>
          (hri _ _ _ (hv x v)).1)),
        Subtype.ext (Subtype.ext (funext fun x => ContinuousAlternatingMap.ext fun v =>
          (hri _ _ _ (hv x v)).2))⟩
    · have h0 : ∀ η : LinearMap.ker (Manifold.extDerivLinear I M (2 * k)), η = 0 := fun η =>
        Subtype.ext (Subtype.ext (Manifold.eq_zero_of_finrank_lt (by omega) η.1.1))
      exact ⟨(h0 _).trans (h0 _).symm, h0 _⟩
  have hodd : ∀ k, α (2 * k + 1) = 0 ∧ β (2 * k + 1) = 0 := by
    intro k
    have hv : ∀ x v, ((α (2 * k + 1)).1.1 x v : ℂ) + Complex.I * (β (2 * k + 1)).1.1 x v =
        (0 : ℝ) := fun x v => by
      rw [← h, (formValue_eq hw hP hθ x).2 k v, Complex.ofReal_zero]
    exact ⟨Subtype.ext (Subtype.ext (funext fun x => ContinuousAlternatingMap.ext fun v =>
        (hri _ _ _ (hv x v)).1)),
      Subtype.ext (Subtype.ext (funext fun x => ContinuousAlternatingMap.ext fun v =>
        (hri _ _ _ (hv x v)).2))⟩
  have hz : ∀ q (z : ℂ), z ⊗ₜ[ℝ] (Submodule.Quotient.mk 0 : Manifold.deRhamCohomology I M q) = 0 :=
    fun q z => TensorProduct.tmul_zero (Manifold.deRhamCohomology I M q) z
  refine ⟨fun k => ?_, fun k => ?_⟩
  · rw [hc, (hval k).1, (hval k).2, hz, add_zero]
  · rw [hc, (hodd k).1, (hodd k).2, hz, hz, add_zero]
    rfl

end Manifold.HermitianLineConnection
