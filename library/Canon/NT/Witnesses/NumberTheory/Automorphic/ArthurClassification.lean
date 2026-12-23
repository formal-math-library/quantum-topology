import Canon.NumberTheory.Automorphic.ArthurClassification
import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo

open Matrix ArthurParameter

noncomputable section

namespace NT.Witnesses.NumberTheory.Automorphic.ArthurClassification

/-- `g ↦ ᵗg⁻¹`, an automorphism of `GL(n, R)`. -/
def transposeInv (n R : Type*) [Fintype n] [DecidableEq n] [CommRing R] :
    GL n R ≃* GL n R where
  toFun g := ⟨(↑g⁻¹ : Matrix n n R)ᵀ, (g : Matrix n n R)ᵀ,
    by rw [← transpose_mul, Units.mul_inv, transpose_one],
    by rw [← transpose_mul, Units.inv_mul, transpose_one]⟩
  invFun g := ⟨(↑g⁻¹ : Matrix n n R)ᵀ, (g : Matrix n n R)ᵀ,
    by rw [← transpose_mul, Units.mul_inv, transpose_one],
    by rw [← transpose_mul, Units.inv_mul, transpose_one]⟩
  left_inv g := by ext : 1; simp
  right_inv g := by ext : 1; simp
  map_mul' g h := by ext : 1; simp [_root_.mul_inv_rev, transpose_mul]

/-- `J = [0, 1; -1, 0]`. -/
def J : GL (Fin 2) ℝ :=
  ⟨!![0, 1; -1, 0], !![0, -1; 1, 0], by simp [one_fin_two], by simp [one_fin_two]⟩

/-- Arthur's involution `θ(g) = J ᵗg⁻¹ J⁻¹` of `GL(2, ℝ)`. -/
def theta : GL (Fin 2) ℝ ≃* GL (Fin 2) ℝ :=
  (transposeInv (Fin 2) ℝ).trans (MulAut.conj J)

theorem theta_apply (g : GL (Fin 2) ℝ) : theta g = J * transposeInv (Fin 2) ℝ g * J⁻¹ := rfl

theorem transposeInv_transposeInv (g : GL (Fin 2) ℝ) :
    transposeInv (Fin 2) ℝ (transposeInv (Fin 2) ℝ g) = g :=
  (transposeInv (Fin 2) ℝ).symm_apply_apply g

theorem transposeInv_J : transposeInv (Fin 2) ℝ J = J := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem J_mul_J : J * J = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J]

theorem theta_theta (g : GL (Fin 2) ℝ) : theta (theta g) = g := by
  rw [theta_apply, theta_apply, map_mul, map_mul, map_inv, transposeInv_J,
    transposeInv_transposeInv]
  calc J * (J * g * J⁻¹) * J⁻¹ = (J * J) * g * (J * J)⁻¹ := by group
    _ = g := by rw [J_mul_J]; simp

/-- `U = {[1, x; 0, 1]}`, the maximal unipotent subgroup of `GL(2, ℝ)`. -/
def U : Subgroup (GL (Fin 2) ℝ) :=
  (GeneralLinearGroup.upperRightHom (R := ℝ)).toMonoidHom.range

theorem mem_U {g : GL (Fin 2) ℝ} : g ∈ U ↔ ∃ x : ℝ, GeneralLinearGroup.upperRightHom x = g :=
  ⟨fun ⟨x, hx⟩ => ⟨x.toAdd, hx⟩, fun ⟨x, hx⟩ => ⟨Multiplicative.ofAdd x, hx⟩⟩

theorem upperRightHom_entry (x : ℝ) :
    ((GeneralLinearGroup.upperRightHom x : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = x := by
  simp

/-- `χ([1, x; 0, 1]) = e^{2πix}`, the standard nondegenerate character of `U`. -/
def chi : U →* ℂˣ where
  toFun u := Circle.toUnits (Real.fourierChar (((u : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1))
  map_one' := by simp
  map_mul' := by
    rintro ⟨_, hu⟩ ⟨_, hv⟩
    obtain ⟨a, rfl⟩ := mem_U.1 hu
    obtain ⟨b, rfl⟩ := mem_U.1 hv
    simp only [Subgroup.coe_mul, ← AddChar.map_add_eq_mul, upperRightHom_entry]
    rw [AddChar.map_add_eq_mul, map_mul]

theorem theta_upperRightHom (x : ℝ) :
    theta (GeneralLinearGroup.upperRightHom x) = GeneralLinearGroup.upperRightHom x := by
  have hJ : ((J⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; 1, 0] := rfl
  have ht : ((transposeInv (Fin 2) ℝ (GeneralLinearGroup.upperRightHom x) : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; -x, 1] := by
    change ((((GeneralLinearGroup.upperRightHom x)⁻¹ : GL (Fin 2) ℝ)) :
      Matrix (Fin 2) (Fin 2) ℝ)ᵀ = _
    rw [← AddChar.map_neg_eq_inv, GeneralLinearGroup.upperRightHom_apply]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  ext i j
  rw [theta_apply, Units.val_mul, Units.val_mul, hJ, ht]
  fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two]

/-- `θ` fixes `U` pointwise. -/
theorem theta_of_mem_U {g : GL (Fin 2) ℝ} (hg : g ∈ U) : theta g = g := by
  obtain ⟨x, rfl⟩ := mem_U.1 hg
  exact theta_upperRightHom x

/-- `θ(U) = U`: `θ` fixes `U` pointwise. -/
theorem map_theta_U : U.map theta.toMonoidHom = U := by
  ext g
  constructor
  · rintro ⟨x, hx, rfl⟩
    change theta x ∈ U
    rwa [theta_of_mem_U hx]
  · intro hg
    exact ⟨g, hg, theta_of_mem_U hg⟩

/-- `χ(θ u) = χ(u)`. -/
theorem chi_theta (u : U) (hu : theta u ∈ U) : chi ⟨theta u, hu⟩ = chi u :=
  congrArg chi (Subtype.ext (theta_of_mem_U u.2))

open Classical in
/-- The Whittaker weight `g ↦ 1_U(g) χ(g)`. -/
def whittakerWeight (g : GL (Fin 2) ℝ) : ℂ := if h : g ∈ U then (chi ⟨g, h⟩ : ℂ) else 0

theorem whittakerWeight_theta (g : GL (Fin 2) ℝ) :
    whittakerWeight (theta g) = whittakerWeight g := by
  by_cases h : g ∈ U
  · rw [theta_of_mem_U h]
  · have h' : theta g ∉ U := fun h' => h (by
      have e := theta_of_mem_U h'
      rw [theta_theta] at e
      rwa [← e] at h')
    simp [whittakerWeight, h, h']

theorem whittakerWeight_mul (u : U) (g : GL (Fin 2) ℝ) :
    whittakerWeight (u * g) = (chi u : ℂ) * whittakerWeight g := by
  by_cases h : g ∈ U
  · have h' : (u : GL (Fin 2) ℝ) * g ∈ U := U.mul_mem u.2 h
    simp only [whittakerWeight, dif_pos h, dif_pos h']
    rw [show (⟨(u : GL (Fin 2) ℝ) * g, h'⟩ : U) = u * ⟨g, h⟩ from rfl, map_mul, Units.val_mul]
  · have h' : (u : GL (Fin 2) ℝ) * g ∉ U := fun h' => h (by
      simpa using U.mul_mem (U.inv_mem u.2) h')
    simp [whittakerWeight, h, h']

/-- `π`, the left regular representation of `GL(2, ℝ)` on `ℂ[GL(2, ℝ)]`. -/
abbrev regular : Representation ℂ (GL (Fin 2) ℝ) (MonoidAlgebra ℂ (GL (Fin 2) ℝ)) :=
  Representation.ofMulAction ℂ (GL (Fin 2) ℝ) (GL (Fin 2) ℝ)

/-- `Θ(δ_g) = δ_{θ g}`. -/
def bigTheta : MonoidAlgebra ℂ (GL (Fin 2) ℝ) ≃ₗ[ℂ] MonoidAlgebra ℂ (GL (Fin 2) ℝ) :=
  (MonoidAlgebra.domCongr ℂ ℂ theta).toLinearEquiv

/-- The Whittaker functional `δ_g ↦ 1_U(g) χ(g)`. -/
def whittakerFunctional : Module.Dual ℂ (MonoidAlgebra ℂ (GL (Fin 2) ℝ)) :=
  Finsupp.linearCombination ℂ whittakerWeight ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

theorem regular_single (g x : GL (Fin 2) ℝ) (r : ℂ) :
    regular g (MonoidAlgebra.single x r) = MonoidAlgebra.single (g * x) r := by
  simp

theorem bigTheta_single (x : GL (Fin 2) ℝ) (r : ℂ) :
    bigTheta (MonoidAlgebra.single x r) = MonoidAlgebra.single (theta x) r := by
  simp [bigTheta]

theorem whittakerFunctional_single (x : GL (Fin 2) ℝ) (r : ℂ) :
    whittakerFunctional (MonoidAlgebra.single x r) = r * whittakerWeight x := by
  simp [whittakerFunctional]

/-- `χ` is nondegenerate (nontrivial): `χ([1, 1/2; 0, 1]) = e^{πi} = -1`. -/
theorem chi_ne_one : chi ≠ 1 := by
  intro h
  have e := congrArg (fun f : U →* ℂˣ => ((f ⟨_, mem_U.2 ⟨1 / 2, rfl⟩⟩ : ℂˣ) : ℂ)) h
  simp only [chi, MonoidHom.coe_mk, OneHom.coe_mk, upperRightHom_entry, MonoidHom.one_apply,
    Units.val_one, Circle.toUnits_apply, Units.val_mk0, Real.fourierChar_apply] at e
  rw [show ((2 * Real.pi * (1 / 2) : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I by
    push_cast; ring, Complex.exp_pi_mul_I] at e
  norm_num at e

/-- The Whittaker-normalised extension of the left regular representation `π` of `GL(2, ℝ)` on
`ℂ[GL(2, ℝ)]` to `G̃⁺ = GL(2, ℝ) ⋊ ⟨θ⟩`, `θ(g) = J ᵗg⁻¹ J⁻¹`: `Θ(δ_g) = δ_{θ g}`, with the
`(U, χ)`-Whittaker functional `δ_g ↦ 1_U(g) e^{2πi g₁₂}` for the standard maximal unipotent `U`
and nondegenerate character `χ([1, x; 0, 1]) = e^{2πix}`.
See more: arthur-intro-trace-formula, §30, p. 244, unnumbered (the extension of `π_ψ` to `G̃⁺(k)`
normalised by a `θ`-stable Whittaker datum; here `k = ℝ`, `N = 2`). -/
def regularExtension : TwistedExtension theta regular U chi where
  map_whittakerSubgroup := map_theta_U
  whittakerCharacter_θ := chi_theta
  Θ := bigTheta
  map_rep g v := by
    induction v using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single x r => simp only [regular_single, bigTheta_single, map_mul]
  sq v := by
    induction v using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single x r => simp only [bigTheta_single, theta_theta]
  whittaker := whittakerFunctional
  whittaker_ne_zero h := by
    have e := LinearMap.congr_fun h (MonoidAlgebra.single 1 1)
    rw [whittakerFunctional_single, LinearMap.zero_apply, one_mul, whittakerWeight,
      dif_pos U.one_mem] at e
    exact Units.ne_zero _ e
  whittaker_map u v := by
    induction v using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, mul_add]
    | single x r =>
      rw [regular_single, whittakerFunctional_single, whittakerFunctional_single,
        whittakerWeight_mul]
      ring
  whittaker_Θ v := by
    induction v using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single x r =>
      rw [bigTheta_single, whittakerFunctional_single, whittakerFunctional_single,
        whittakerWeight_theta]

end NT.Witnesses.NumberTheory.Automorphic.ArthurClassification
