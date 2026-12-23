/-
The forms of an invariant polynomial on an open set.
-/
import Canon.Lemmas.Manifold.ChernWeil.Bianchi
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The forms of an invariant polynomial on an open set
-/

open scoped ContDiff Topology IsMulCommutative

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernWeil

variable {𝕂 E κ ι : Type*} [NormedField 𝕂] [NormedAlgebra ℝ 𝕂] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [Fintype κ] [Fintype ι]

/-- The entry `dθ_ij - ∑ θ_ik θ_kj` of the curvature of a matrix of one-forms, before
antisymmetrisation. -/
def curvatureEntry (θ : ι → ι → E → E →L[ℝ] 𝕂) (ij : ι × ι) (y v w : E) : 𝕂 :=
  fderiv ℝ (θ ij.1 ij.2) y v w - ∑ k, θ ij.1 k y v * θ k ij.2 y w

/-- The entries are bilinear forms. -/
def curvatureForm (θ : ι → ι → E → E →L[ℝ] 𝕂) (ij : ι × ι) (y : E) : E →ₗ[ℝ] E →ₗ[ℝ] 𝕂 :=
  LinearMap.mk₂ ℝ (curvatureEntry θ ij y)
    (fun v v' w => by simp [curvatureEntry, add_mul, Finset.sum_add_distrib]; abel)
    (fun r v w => by simp [curvatureEntry, smul_sub, Finset.smul_sum])
    (fun v w w' => by simp [curvatureEntry, mul_add, Finset.sum_add_distrib]; abel)
    (fun r v w => by simp [curvatureEntry, smul_sub, Finset.smul_sum])

variable {θ : ι → ι → E → E →L[ℝ] 𝕂} {N : Set E}

/-- The entries of the curvature are smooth functions. -/
theorem contDiffOn_curvatureEntry (hN : IsOpen N) (hθ : ∀ i j, ContDiffOn ℝ ∞ (θ i j) N)
    (ij : ι × ι) (v w : E) : ContDiffOn ℝ ∞ (fun y => curvatureEntry θ ij y v w) N := by
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ (θ ij.1 ij.2)) N := (hθ _ _).fderiv_of_isOpen hN (by simp)
  exact ((h1.clm_apply contDiffOn_const).clm_apply contDiffOn_const).sub
    (ContDiffOn.sum fun k _ => ((hθ _ _).clm_apply contDiffOn_const).mul
      ((hθ _ _).clm_apply contDiffOn_const))

/-- The derivative of an entry of the curvature in the direction `u`. -/
def curvatureDerivative (θ : ι → ι → E → E →L[ℝ] 𝕂) (ij : ι × ι) (x u v w : E) : 𝕂 :=
  fderiv ℝ (fderiv ℝ (θ ij.1 ij.2)) x u v w - ∑ k, (fderiv ℝ (θ ij.1 k) x u v * θ k ij.2 x w +
    θ ij.1 k x v * fderiv ℝ (θ k ij.2) x u w)

/-- The derivative of an entry of the curvature. -/
theorem hasFDerivAt_curvatureEntry (hN : IsOpen N) (hθ : ∀ i j, ContDiffOn ℝ ∞ (θ i j) N) {x : E}
    (hx : x ∈ N) (ij : ι × ι) (v w : E) : ∃ L : E →L[ℝ] 𝕂,
      HasFDerivAt (fun y => curvatureEntry θ ij y v w) L x ∧
        ∀ u, L u = curvatureDerivative θ ij x u v w := by
  have hd : ∀ i j, HasFDerivAt (θ i j) (fderiv ℝ (θ i j) x) x := fun i j =>
    (((hθ i j).contDiffAt (hN.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hd2 : HasFDerivAt (fderiv ℝ (θ ij.1 ij.2)) (fderiv ℝ (fderiv ℝ (θ ij.1 ij.2)) x) x :=
    ((((hθ _ _).fderiv_of_isOpen hN (m := ∞) (by simp)).contDiffAt
      (hN.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  refine ⟨_, ((hd2.clm_apply (hasFDerivAt_const v x)).clm_apply (hasFDerivAt_const w x)).sub
    (HasFDerivAt.fun_sum fun k _ => ((hd ij.1 k).clm_apply (hasFDerivAt_const v x)).mul
      ((hd k ij.2).clm_apply (hasFDerivAt_const w x))), fun u => ?_⟩
  simp [curvatureDerivative]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- A map to alternating forms whose values are smooth is smooth. -/
theorem contDiffOn_of_forall_apply [FiniteDimensional ℝ E] [FiniteDimensional ℝ 𝕂] {q : ℕ}
    {η : E → E [⋀^Fin q]→L[ℝ] 𝕂} (h : ∀ v, ContDiffOn ℝ ∞ (fun y => η y v) N) :
    ContDiffOn ℝ ∞ η N := by
  let e := Module.finBasis ℝ E
  let L : (E [⋀^Fin q]→L[ℝ] 𝕂) →ₗ[ℝ] (Fin q → Fin (Module.finrank ℝ E)) → 𝕂 :=
    LinearMap.pi fun s => (ContinuousAlternatingMap.apply ℝ E 𝕂 (e ∘ s)).toLinearMap
  have hL : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro β hβ
    exact ContinuousAlternatingMap.toAlternatingMap_injective
      (e.ext_alternating fun s _ => congrFun hβ s)
  obtain ⟨R, hR⟩ := L.exists_leftInverse_of_injective hL
  have h1 : ContDiffOn ℝ ∞ (fun y => L (η y)) N := contDiffOn_pi.2 fun s => h (e ∘ s)
  exact (R.toContinuousLinearMap.contDiff.comp_contDiffOn h1).congr fun q _ =>
    (LinearMap.congr_fun hR (η q)).symm

variable {P : MvPolynomial (ι × ι) 𝕂} {q : ℕ} {η : E → E [⋀^Fin q]→L[ℝ] 𝕂}

/-- **The forms of a polynomial in the curvature are smooth.** -/
theorem contDiffOn_of_eq_polynomialValue [FiniteDimensional ℝ E] [FiniteDimensional ℝ 𝕂]
    (hN : IsOpen N) (hθ : ∀ i j, ContDiffOn ℝ ∞ (θ i j) N) (e : Module.Basis κ ℝ E)
    (hη : ∀ y ∈ N, ∀ v, η y v =
      polynomialValue P (fun ij => twoFormElement e (curvatureEntry θ ij y)) v) :
    ContDiffOn ℝ ∞ η N := by
  refine contDiffOn_of_forall_apply fun v => ?_
  let S := CliffordAlgebra.even (0 : QuadraticForm 𝕂 (E →ₗ[ℝ] 𝕂))
  let f : S →ₗ[𝕂] 𝕂 := formValue v ∘ₗ S.val.toLinearMap
  have h := contDiffOn_aeval (A := S)
    (c := fun (ij : ι × ι) (pq : κ × κ) y => curvatureEntry θ ij y (e pq.1) (e pq.2))
    (fun ij pq => contDiffOn_curvatureEntry hN hθ ij (e pq.1) (e pq.2))
    (fun pq => pair (coordForm e pq.1) (coordForm e pq.2)) P f
  exact h.congr fun y hy => hη y hy v

/-- The derivative of a form of a polynomial in the curvature. -/
theorem fderiv_apply_of_eq_polynomialValue (hN : IsOpen N)
    (hθ : ∀ i j, ContDiffOn ℝ ∞ (θ i j) N) (e : Module.Basis κ ℝ E)
    (hη : ∀ y ∈ N, ∀ v, η y v =
      polynomialValue P (fun ij => twoFormElement e (curvatureEntry θ ij y)) v) {x : E}
    (hx : x ∈ N) (u : E) (w : Fin q → E) : fderiv ℝ (fun y => η y w) x u =
      formValue w (∑ ij, MvPolynomial.aeval (fun ij => twoFormElement e (curvatureEntry θ ij x))
        (MvPolynomial.pderiv ij P) * twoFormElement e (curvatureDerivative θ ij x u) :
          CliffordAlgebra.even (0 : QuadraticForm 𝕂 (E →ₗ[ℝ] 𝕂))) := by
  let S := CliffordAlgebra.even (0 : QuadraticForm 𝕂 (E →ₗ[ℝ] 𝕂))
  choose c' hc' hc'' using fun (ij : ι × ι) (pq : κ × κ) =>
    hasFDerivAt_curvatureEntry hN hθ hx ij (e pq.1) (e pq.2)
  let f : S →ₗ[𝕂] 𝕂 := formValue w ∘ₗ S.val.toLinearMap
  obtain ⟨L, hL, hL'⟩ := exists_hasFDerivAt_aeval (A := S)
    (c := fun (ij : ι × ι) (pq : κ × κ) y => curvatureEntry θ ij y (e pq.1) (e pq.2)) hc'
    (fun pq => pair (coordForm e pq.1) (coordForm e pq.2)) P f
  have h2 : HasFDerivAt (fun y => η y w) L x := by
    refine hL.congr_of_eventuallyEq ?_
    filter_upwards [hN.mem_nhds hx] with y hy using hη y hy w
  rw [h2.fderiv, hL']
  simp only [hc'']
  rfl

/-- The derivative of the curvature is linear in the direction. -/
theorem twoFormElement_curvatureDerivative (hN : IsOpen N) (hθ : ∀ i j, ContDiffOn ℝ ∞ (θ i j) N)
    (e : Module.Basis κ ℝ E) {x : E} (hx : x ∈ N) (ij : ι × ι) (u : E) :
    twoFormElement e (curvatureDerivative θ ij x u) =
      ∑ r, (coordForm e r u : 𝕂) • twoFormElement e (curvatureDerivative θ ij x (e r)) := by
  have h : ∀ v w, curvatureDerivative θ ij x u v w =
      ∑ r, (coordForm e r u : 𝕂) * curvatureDerivative θ ij x (e r) v w := fun v w => by
    obtain ⟨L, -, hL⟩ := hasFDerivAt_curvatureEntry hN hθ hx ij v w
    have h := LinearMap.congr_fun (sum_smul_coordForm e L.toLinearMap) u
    rw [LinearMap.sum_apply] at h
    simp only [← hL]
    exact h.symm.trans (Finset.sum_congr rfl fun r _ => mul_comm _ _)
  rw [← twoFormElement_sum_mul]
  congr 1
  funext v w
  exact h v w

/-- A coordinate of a basis as an element of the exterior algebra. -/
def coordElement (𝕂 : Type*) [NormedField 𝕂] [NormedAlgebra ℝ 𝕂] (e : Module.Basis κ ℝ E) (p : κ) :
    ExteriorAlgebra 𝕂 (E →ₗ[ℝ] 𝕂) :=
  ExteriorAlgebra.ι 𝕂 (coordForm e p)

/-- The element of a two-form in the exterior algebra. -/
theorem coe_twoFormElement (e : Module.Basis κ ℝ E) (α : E → E → 𝕂) :
    (twoFormElement e α : ExteriorAlgebra 𝕂 (E →ₗ[ℝ] 𝕂)) =
      ∑ pq : κ × κ, α (e pq.1) (e pq.2) • (coordElement 𝕂 e pq.1 * coordElement 𝕂 e pq.2) := by
  simp only [twoFormElement, AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_smul, coe_pair]
  rfl

/-- **The Bianchi identity** for the curvature of a matrix of one-forms. -/
theorem sum_mul_curvatureDerivative (hN : IsOpen N) (hθ : ∀ i j, ContDiffOn ℝ ∞ (θ i j) N)
    (e : Module.Basis κ ℝ E) {x : E} (hx : x ∈ N) (ij : ι × ι) :
    ∑ r, coordElement 𝕂 e r *
        (twoFormElement e (curvatureDerivative θ ij x (e r)) : ExteriorAlgebra 𝕂 (E →ₗ[ℝ] 𝕂)) =
      ∑ k, ((∑ p, θ ij.1 k x (e p) • coordElement 𝕂 e p) *
          (twoFormElement e (curvatureEntry θ (k, ij.2) x) : ExteriorAlgebra 𝕂 (E →ₗ[ℝ] 𝕂)) -
        (twoFormElement e (curvatureEntry θ (ij.1, k) x) : ExteriorAlgebra 𝕂 (E →ₗ[ℝ] 𝕂)) *
          ∑ p, θ k ij.2 x (e p) • coordElement 𝕂 e p) := by
  have h0 : CharZero 𝕂 := Algebra.charZero_of_charZero ℝ 𝕂
  simp only [coe_twoFormElement]
  refine sum_mul_derivative_eq (coordElement 𝕂 e)
    (fun i k p => θ i k x (e p)) (fun i k r p => fderiv ℝ (θ i k) x (e r) (e p))
    (fun p q => ?_) (s := fun i j r p q => fderiv ℝ (fderiv ℝ (θ i j)) x (e r) (e p) (e q))
    (fun i j r p q => ?_) ij.1 ij.2
  · exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
  · have h := ((hθ i j).contDiffAt (hN.mem_nhds hx)).isSymmSndFDerivAt
      (by simpa using WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
    exact congrArg (fun L : E →L[ℝ] 𝕂 => L (e q)) (h.eq (e r) (e p))

/-- **The forms of an invariant polynomial in the curvature are closed.** -/
theorem extDeriv_eq_zero_of_eq_polynomialValue [FiniteDimensional ℝ E] [FiniteDimensional ℝ 𝕂]
    (hP : Matrix.IsInvariantPolynomial P) (hN : IsOpen N) (hθ : ∀ i j, ContDiffOn ℝ ∞ (θ i j) N)
    (e : Module.Basis κ ℝ E) (hη : ∀ y ∈ N, ∀ v, η y v =
      polynomialValue P (fun ij => twoFormElement e (curvatureEntry θ ij y)) v) {x : E}
    (hx : x ∈ N) : extDeriv η x = 0 := by
  let S := CliffordAlgebra.even (0 : QuadraticForm 𝕂 (E →ₗ[ℝ] 𝕂))
  let Q : ι × ι → S := fun ij => MvPolynomial.aeval
    (fun ij => twoFormElement e (curvatureEntry θ ij x)) (MvPolynomial.pderiv ij P)
  let Z : κ → S := fun r => ∑ ij, Q ij * twoFormElement e (curvatureDerivative θ ij x (e r))
  have hd : DifferentiableAt ℝ η x :=
    ((contDiffOn_of_eq_polynomialValue hN hθ e hη).contDiffAt (hN.mem_nhds hx)).differentiableAt
      (by simp)
  have h3 : ∀ u (w : Fin q → E), fderiv ℝ (fun y => η y w) x u =
      ∑ r, (coordForm e r u : 𝕂) * formValue w (Z r : ExteriorAlgebra 𝕂 (E →ₗ[ℝ] 𝕂)) := by
    intro u w
    have h4 : (∑ ij, Q ij * twoFormElement e (curvatureDerivative θ ij x u) : S) =
        ∑ r, (coordForm e r u : 𝕂) • Z r := by
      simp only [twoFormElement_curvatureDerivative hN hθ e hx _ u, Finset.mul_sum, mul_smul_comm,
        Finset.smul_sum, Z]
      exact Finset.sum_comm
    refine (fderiv_apply_of_eq_polynomialValue hN hθ e hη hx u w).trans ?_
    refine (congrArg (fun z : S => formValue w (z : ExteriorAlgebra 𝕂 (E →ₗ[ℝ] 𝕂))) h4).trans ?_
    simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_smul, map_sum, map_smul, smul_eq_mul]
  have hZ : ∑ r, coordElement 𝕂 e r * (Z r : ExteriorAlgebra 𝕂 (E →ₗ[ℝ] 𝕂)) = 0 := by
    have h := sum_pderiv_mul_commutator hP (fun ij => twoFormElement e (curvatureEntry θ ij x))
      fun i k => ∑ p, θ i k x (e p) • coordElement 𝕂 e p
    refine Eq.trans ?_ ((Finset.sum_congr rfl fun ij _ =>
      congrArg _ (sum_mul_curvatureDerivative hN hθ e hx ij)).trans h)
    simp only [Z, AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ij _ => Finset.sum_congr rfl fun r _ => ?_
    rw [← mul_assoc, ← mul_assoc, (commute_coe (Q ij) (coordElement 𝕂 e r)).eq]
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [extDeriv_apply hd]
  have h5 : ∑ i : Fin (q + 1), (-1) ^ (i : ℕ) • fderiv ℝ (fun y => η y (i.removeNth v)) x (v i) =
      formValue v (∑ r, coordElement 𝕂 e r * (Z r : ExteriorAlgebra 𝕂 (E →ₗ[ℝ] 𝕂))) := by
    simp only [h3, map_sum, coordElement, formValue_ι_mul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc]
    rcases neg_one_pow_eq_or ℝ (i : ℕ) with h | h <;> simp
  rw [h5, hZ, map_zero]
  rfl

end ChernWeil
