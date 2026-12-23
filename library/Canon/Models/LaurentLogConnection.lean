import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Canon.Geometry.Manifold.VectorBundle.FlatConnection.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Data.Complex.Basic

noncomputable section

namespace LaurentLogConnection

open LaurentPolynomial TensorProduct

/-- The coordinate `T` on `𝔾_m`. -/
abbrev u : ℂ[T;T⁻¹] := T 1

/-- The inverse coordinate `T⁻¹` on `𝔾_m`. -/
abbrev v : ℂ[T;T⁻¹] := T (-1)

/-- `T⁻¹ T = 1`. -/
theorem v_mul_u : v * u = 1 := by rw [← T_add]; rfl

/-- A vector field kills `T⁻¹` as `ξ(T⁻¹) = -T⁻² ξ(T)`. -/
theorem derivation_v (ξ : Derivation ℂ ℂ[T;T⁻¹] ℂ[T;T⁻¹]) : ξ v = -(v * v) * ξ u := by
  have h := congrArg ξ v_mul_u
  rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
  linear_combination v * h - ξ v * v_mul_u

/-- The connection form `ξ ↦ T⁻¹ ξ(T)` of `dT/T`. -/
def logForm : Derivation ℂ ℂ[T;T⁻¹] ℂ[T;T⁻¹] →ₗ[ℂ[T;T⁻¹]] ℂ[T;T⁻¹] where
  toFun ξ := v * ξ u
  map_add' ξ η := by simp only [Derivation.coe_add, Pi.add_apply]; ring
  map_smul' a ξ := by simp only [Derivation.coe_smul, Pi.smul_apply, smul_eq_mul,
    RingHom.id_apply]; ring

/-- `dT/T` is closed: `ξ(ω(η)) - η(ω(ξ)) = ω([ξ, η])`. -/
theorem logForm_closed (ξ η : Derivation ℂ ℂ[T;T⁻¹] ℂ[T;T⁻¹]) :
    ξ (logForm η) - η (logForm ξ) = logForm ⁅ξ, η⁆ := by
  change ξ (v * η u) - η (v * ξ u) = v * ⁅ξ, η⁆ u
  rw [Derivation.commutator_apply, Derivation.leibniz, Derivation.leibniz, derivation_v,
    derivation_v, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

/-- The operator `∇_ξ (f, g) = (ξ f + T⁻¹ ξ(T) g, ξ g)` on sections of `O²`. -/
def nablaOp (ξ : Derivation ℂ ℂ[T;T⁻¹] ℂ[T;T⁻¹]) : Module.End ℂ (Fin 2 → ℂ[T;T⁻¹]) where
  toFun m := ![ξ (m 0) + logForm ξ * m 1, ξ (m 1)]
  map_add' m n := by
    funext i
    fin_cases i <;> simp [map_add]
    ring
  map_smul' c m := by
    funext i
    fin_cases i <;> simp

/-- The unipotent logarithmic flat connection `d + N dT/T` on `O²` over `𝔾_m`. -/
def logFlatKoszul : FlatKoszulConnection ℂ ℂ[T;T⁻¹] (Fin 2 → ℂ[T;T⁻¹]) where
  toLinearMap :=
    { toFun := nablaOp
      map_add' ξ η := LinearMap.ext fun m => funext fun i => by
        fin_cases i <;> simp [nablaOp, map_add]
        ring
      map_smul' a ξ := LinearMap.ext fun m => funext fun i => by
        fin_cases i <;> simp [nablaOp, map_smul]
        ring }
  leibniz ξ a m := funext fun i => by
    fin_cases i <;> simp [nablaOp, Derivation.leibniz] <;> ring
  isFlat ξ η := LinearMap.ext fun m => funext fun i => by
    have h := logForm_closed ξ η
    fin_cases i <;>
      simp [nablaOp, Ring.lie_def, Derivation.commutator_apply, Derivation.leibniz]
    linear_combination (m 1) * h

/-- The trivial flat connection `∇_ξ (f, g) = (ξ f, ξ g)` (`∇ = d`) on `O²` over `𝔾_m`. -/
def trivialPairFlatKoszul : FlatKoszulConnection ℂ ℂ[T;T⁻¹] (Fin 2 → ℂ[T;T⁻¹]) where
  toLinearMap :=
    { toFun := fun ξ =>
        { toFun := fun m => ![ξ (m 0), ξ (m 1)]
          map_add' := fun m n => funext fun i => by fin_cases i <;> simp
          map_smul' := fun c m => funext fun i => by fin_cases i <;> simp }
      map_add' ξ η := LinearMap.ext fun m => funext fun i => by fin_cases i <;> simp
      map_smul' a ξ := LinearMap.ext fun m => funext fun i => by fin_cases i <;> simp }
  leibniz ξ a m := funext fun i => by
    fin_cases i <;> simp [Derivation.leibniz] <;> ring
  isFlat ξ η := LinearMap.ext fun m => funext fun i => by
    fin_cases i <;> simp [Ring.lie_def, Derivation.commutator_apply]

/-- The Euler operator `T d/dT` on coefficients: `T^n ↦ n T^n`, as a linear map. -/
def thetaLin : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ[T;T⁻¹] :=
  (Finsupp.lsum ℂ fun n : ℤ => (n : ℂ) • AddMonoidAlgebra.lsingle (R := ℂ) n) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

/-- `T d/dT` multiplies the monomial `c T^n` by `n`. -/
theorem thetaLin_single (n : ℤ) (c : ℂ) :
    thetaLin (AddMonoidAlgebra.single n c) = (n : ℂ) • AddMonoidAlgebra.single n c := by
  change (Finsupp.lsum ℂ fun n : ℤ => (n : ℂ) • AddMonoidAlgebra.lsingle (R := ℂ) n)
    (Finsupp.single n c) = _
  rw [Finsupp.lsum_single, LinearMap.smul_apply, AddMonoidAlgebra.lsingle_apply]

/-- The Euler vector field `θ = T d/dT` on `𝔾_m`. -/
def theta : Derivation ℂ ℂ[T;T⁻¹] ℂ[T;T⁻¹] :=
  Derivation.mk' thetaLin fun a b => by
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a a' ha ha' => rw [add_mul, map_add, ha, ha', add_smul, map_add, smul_add]; abel
    | single m c =>
      induction b using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add b b' hb hb' => rw [mul_add, map_add, hb, hb', add_smul, map_add, smul_add]; abel
      | single n d =>
        rw [AddMonoidAlgebra.single_mul_single, thetaLin_single, thetaLin_single,
          thetaLin_single, smul_eq_mul, smul_eq_mul, mul_smul_comm, mul_smul_comm,
          AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
          add_comm n m, mul_comm d c, ← add_smul, Int.cast_add, add_comm (n : ℂ)]

/-- The coefficient of `T^n` in `θ f` is `n` times that of `f`. -/
theorem coeff_theta (f : ℂ[T;T⁻¹]) (n : ℤ) : (theta f).coeff n = (n : ℂ) * f.coeff n := by
  change (thetaLin f).coeff n = _
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg, mul_add]
  | single m c =>
    rw [thetaLin_single]
    by_cases h : m = n
    · subst h; simp
    · rw [AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
        if_neg h, smul_zero, mul_zero]

/-- `θ(T) = T`. -/
theorem theta_u : theta u = u := by
  change thetaLin (AddMonoidAlgebra.single 1 1) = AddMonoidAlgebra.single 1 1
  rw [thetaLin_single, Int.cast_one, one_smul]

/-- `(dT/T)(θ) = 1`. -/
theorem logForm_theta : logForm theta = 1 := by
  change v * theta u = 1
  rw [theta_u, v_mul_u]

/-- A section `(f, g)` with `∇_θ (f, g) = 0` has `g = 0`: the logarithm is not algebraic. -/
theorem snd_eq_zero_of_horizontal (m : Fin 2 → ℂ[T;T⁻¹])
    (h : logFlatKoszul.toLinearMap theta m = 0) : m 1 = 0 := by
  have h0 : theta (m 0) + logForm theta * m 1 = 0 := congrFun h 0
  have h1 : theta (m 1) = 0 := congrFun h 1
  rw [logForm_theta, one_mul] at h0
  refine LaurentPolynomial.ext fun n => ?_
  by_cases hn : n = 0
  · subst hn
    have := congrArg (fun f : ℂ[T;T⁻¹] => f.coeff 0) h0
    simpa [coeff_theta] using this
  · have := congrArg (fun f : ℂ[T;T⁻¹] => f.coeff n) h1
    simpa [coeff_theta, hn] using this

/-- The section `(0, 1)` is not horizontal: `∇_θ (0, 1) = (1, 0)`. -/
theorem nabla_theta_e1 : logFlatKoszul.toLinearMap theta ![0, 1] = ![1, 0] := by
  funext i
  fin_cases i
  · change theta 0 + logForm theta * 1 = 1
    rw [map_zero, logForm_theta, zero_add, one_mul]
  · change theta 1 = 0
    exact theta.map_one_eq_zero

/-- The constant section `(1, 0)` is horizontal along every vector field. -/
theorem nabla_e0 (ξ : Derivation ℂ ℂ[T;T⁻¹] ℂ[T;T⁻¹]) :
    logFlatKoszul.toLinearMap ξ ![1, 0] = 0 := by
  funext i
  fin_cases i
  · change ξ 1 + logForm ξ * 0 = 0
    rw [ξ.map_one_eq_zero, mul_zero, add_zero]
  · change ξ 0 = 0
    exact map_zero ξ

/-- For `(O², d)` every constant section is horizontal, `(0, 1)` among them. -/
theorem trivialPair_e1 (ξ : Derivation ℂ ℂ[T;T⁻¹] ℂ[T;T⁻¹]) :
    trivialPairFlatKoszul.toLinearMap ξ ![0, 1] = 0 := by
  funext i
  fin_cases i
  · change ξ 0 = 0
    exact map_zero ξ
  · change ξ 1 = 0
    exact ξ.map_one_eq_zero

/-- The base point `T = 1` of `𝔾_m`, as an algebra structure `ℂ[T, T⁻¹] → ℂ`. -/
abbrev evalOneAlgebra : Algebra ℂ[T;T⁻¹] ℂ := (eval₂ (RingHom.id ℂ) (1 : ℂˣ)).toAlgebra

section Point

attribute [local instance] evalOneAlgebra

/-- `ℂ → ℂ[T, T⁻¹] → ℂ` is the identity. -/
theorem isScalarTower_evalOne : IsScalarTower ℂ ℂ[T;T⁻¹] ℂ :=
  IsScalarTower.of_algebraMap_eq fun c => by
    rw [← C_eq_algebraMap]
    change c = eval₂ (RingHom.id ℂ) (1 : ℂˣ) (C c)
    rw [eval₂_C]
    rfl

attribute [local instance] isScalarTower_evalOne

/-- The frame of the fibre at `T = 1`: `ℂ ⊗ O² ≅ ℂ²`. -/
def frameOne : ℂ ⊗[ℂ[T;T⁻¹]] (Fin 2 → ℂ[T;T⁻¹]) ≃ₗ[ℂ] (Fin 2 → ℂ) :=
  piScalarRight ℂ[T;T⁻¹] ℂ ℂ (Fin 2)

/-- The frame sends `1 ⊗ s` to the value `s(1)` of the section at the base point. -/
theorem frameOne_tmul (m : Fin 2 → ℂ[T;T⁻¹]) :
    frameOne (1 ⊗ₜ m) = fun i => eval₂ (RingHom.id ℂ) (1 : ℂˣ) (m i) := by
  funext i
  rw [frameOne, piScalarRight_apply, piScalarRightHom_tmul]
  change m i • (1 : ℂ) = _
  rw [Algebra.smul_def, mul_one]
  rfl

end Point

end LaurentLogConnection
