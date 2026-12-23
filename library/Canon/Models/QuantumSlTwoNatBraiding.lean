import Canon.Models.QuantumSl2.Hopf
import Canon.RepresentationTheory.QuantumGroup.RMatrix
import Mathlib.LinearAlgebra.Contraction
import Mathlib.RingTheory.Coalgebra.GroupLike
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.RingTheory.TensorProduct.Maps

noncomputable section

open TensorProduct Matrix
open scoped Kronecker

namespace QuantumSlTwoNatBraiding

open UqSl2

/-- The space `ℚ²`. -/
abbrev V2 : Type := Fin 2 → ℚ

/-- The standard basis of `ℚ²`. -/
abbrev b2 : Module.Basis (Fin 2) ℚ V2 := Pi.basisFun ℚ (Fin 2)

/-- The tensor basis `e_i ⊗ e_j` of `ℚ² ⊗ ℚ²`. -/
abbrev b22 : Module.Basis (Fin 2 × Fin 2) ℚ (V2 ⊗[ℚ] V2) := b2.tensorProduct b2

/-- The parameter `q = 1/4` (so that `K` acts by `diag(q, q⁻¹) = diag(1/4, 4)`). -/
def qQ : ℚˣ := Units.mk0 (1 / 4) (by norm_num)

/-- The natural representation of `U_q(sl₂)` at `q = 1/4` on `ℚ²`, as endomorphisms. -/
def natEnd : U qQ →ₐ[ℚ] Module.End ℚ V2 :=
  (Matrix.toLinAlgEquiv b2).toAlgHom.comp (natRep qQ)

/-- The matrix of `E` on `ℚ²`. -/
def eMat : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 0]

/-- The matrix of `F` on `ℚ²`. -/
def fMat : Matrix (Fin 2) (Fin 2) ℚ := !![0, 0; 1, 0]

/-- The matrix of `K` on `ℚ²`: `diag(1/4, 4)`. -/
def kMat : Matrix (Fin 2) (Fin 2) ℚ := diagonal ![1 / 4, 4]

/-- The matrix of `K⁻¹` on `ℚ²`: `diag(4, 1/4)`. -/
def kInvMat : Matrix (Fin 2) (Fin 2) ℚ := diagonal ![4, 1 / 4]

/-- Murakami's `N = 2` R-matrix in the basis `e_i ⊗ e_j`, at his parameter `t^{1/4} = 2`, i.e.
`t = 16`. This `t` is not the `U_q` parameter `q = 1/4` of `qQ`; the two are related by
`t = q⁻²`. -/
def brMat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ :=
  Matrix.of fun x y =>
    if x = (0, 0) ∧ y = (0, 0) then 2 else if x = (1, 1) ∧ y = (1, 1) then 2
    else if x = (0, 1) ∧ y = (0, 1) then 15 / 8 else if x = (1, 0) ∧ y = (0, 1) then 1 / 2
    else if x = (0, 1) ∧ y = (1, 0) then 1 / 2 else 0

/-- A generator acts by the `toLin` of its natural matrix. -/
lemma natEnd_gen (g : Gen) : natEnd (gen g) = toLin b2 b2 (natGen qQ g) := by
  simp only [natEnd, AlgHom.comp_apply, natRep_gen]
  rfl

/-- `E` acts by `e₀₁`. -/
lemma natGen_E : natGen qQ .E = eMat := rfl

/-- `F` acts by `e₁₀`. -/
lemma natGen_F : natGen qQ .F = fMat := rfl

/-- At `q = 1/4`, `K` acts by `diag(1/4, 4)`. -/
lemma natGen_K : natGen qQ .K = kMat := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [natGen, kMat, qQ]

/-- At `q = 1/4`, `K⁻¹` acts by `diag(4, 1/4)`. -/
lemma natGen_Kinv : natGen qQ .Kinv = kInvMat := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [natGen, kInvMat, qQ]

/-- `K` acts on `ℚ²` by `diag(1/4, 4)`. -/
theorem natEnd_K : natEnd (gen .K) = toLin b2 b2 (diagonal ![1 / 4, 4]) := by
  rw [natEnd_gen, natGen_K, kMat]

/-- `K` is a group-like element of `U_q(sl₂)`: `Δ K = K ⊗ K` and `ε K = 1`. -/
theorem isGroupLikeElem_K : IsGroupLikeElem ℚ (gen .K : U qQ) :=
  { counit_eq_one := by simp [Coalgebra.counit, counitAlgHom, counitGen]
    comul_eq_tmul_self := by simp [Coalgebra.comul, comulAlgHom, comulGen] }

/-- The action `Δ_V(x) = (ρ ⊗ ρ)(Δ x)` of `U_q(sl₂)` on `ℚ² ⊗ ℚ²`, as an algebra map. -/
def deltaV : U qQ →ₐ[ℚ] Module.End ℚ (V2 ⊗[ℚ] V2) :=
  (Module.endTensorEndAlgHom (R := ℚ) (S := ℚ) (A := ℚ)).comp
    ((Algebra.TensorProduct.map natEnd natEnd).comp (Bialgebra.comulAlgHom ℚ (U qQ)))

/-- `deltaV x` is `(ρ ⊗ ρ)(Δ x)` read in `End(ℚ² ⊗ ℚ²)`. -/
lemma deltaV_apply (x : U qQ) : deltaV x = homTensorHomEquiv ℚ V2 V2 V2 V2
    (TensorProduct.map natEnd.toLinearMap natEnd.toLinearMap (Coalgebra.comul x)) := by
  have h : (Module.endTensorEndAlgHom (R := ℚ) (S := ℚ) (A := ℚ) (M := V2) (N := V2)).toLinearMap
      ∘ₗ (Algebra.TensorProduct.map natEnd natEnd).toLinearMap =
      (homTensorHomEquiv ℚ V2 V2 V2 V2).toLinearMap ∘ₗ
        TensorProduct.map natEnd.toLinearMap natEnd.toLinearMap := by
    refine TensorProduct.ext' fun a b => ?_
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Algebra.TensorProduct.map_tmul,
      LinearEquiv.coe_coe, TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply,
      homTensorHomEquiv_apply, homTensorHomMap_apply]
    rfl
  exact LinearMap.congr_fun h (Coalgebra.comul x)

/-- A matrix commuting with `brMat` gives an endomorphism commuting with its `toLin`. -/
lemma toLin_commute {M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ}
    (h : brMat * M = M * brMat) : Commute (toLin b22 b22 brMat) (toLin b22 b22 M) := by
  exact Commute.map h (Matrix.toLinAlgEquiv b22)

/-- `brMat` commutes with the matrix of `Δ_V(E) = E ⊗ K + 1 ⊗ E`. -/
lemma brMat_comm_E :
    brMat * (eMat ⊗ₖ kMat + 1 ⊗ₖ eMat) = (eMat ⊗ₖ kMat + 1 ⊗ₖ eMat) * brMat := by
  decide +kernel

/-- `brMat` commutes with the matrix of `Δ_V(F) = F ⊗ 1 + K⁻¹ ⊗ F`. -/
lemma brMat_comm_F :
    brMat * (fMat ⊗ₖ 1 + kInvMat ⊗ₖ fMat) = (fMat ⊗ₖ 1 + kInvMat ⊗ₖ fMat) * brMat := by
  decide +kernel

/-- `brMat` commutes with the matrix of `Δ_V(K) = K ⊗ K`. -/
lemma brMat_comm_K : brMat * (kMat ⊗ₖ kMat) = (kMat ⊗ₖ kMat) * brMat := by
  decide +kernel

/-- `brMat` commutes with the matrix of `Δ_V(K⁻¹) = K⁻¹ ⊗ K⁻¹`. -/
lemma brMat_comm_Kinv : brMat * (kInvMat ⊗ₖ kInvMat) = (kInvMat ⊗ₖ kInvMat) * brMat := by
  decide +kernel

/-- The tensor product of two `toLin`s is the `toLin` of the Kronecker product. -/
lemma toLin_map (A B : Matrix (Fin 2) (Fin 2) ℚ) :
    TensorProduct.map (toLin b2 b2 A) (toLin b2 b2 B) = toLin b22 b22 (A ⊗ₖ B) :=
  (toLin_kronecker b2 b2 b2 b2 A B).symm

/-- `f ⊗ g ↦ f ⊗ g` on `toLin`s is the `toLin` of the Kronecker product. -/
lemma endTensorEnd_toLin (A B : Matrix (Fin 2) (Fin 2) ℚ) :
    Module.endTensorEndAlgHom (R := ℚ) (S := ℚ) (A := ℚ) (toLin b2 b2 A ⊗ₜ[ℚ] toLin b2 b2 B) =
      toLin b22 b22 (A ⊗ₖ B) := by
  rw [Module.endTensorEndAlgHom_apply, TensorProduct.AlgebraTensorModule.map_eq, toLin_map]

/-- `1 ⊗ toLin B` acts as the `toLin` of `1 ⊗ₖ B`. -/
lemma endTensorEnd_one_toLin (B : Matrix (Fin 2) (Fin 2) ℚ) :
    Module.endTensorEndAlgHom (R := ℚ) (S := ℚ) (A := ℚ) (1 ⊗ₜ[ℚ] toLin b2 b2 B) =
      toLin b22 b22 (1 ⊗ₖ B) := by
  rw [← endTensorEnd_toLin, toLin_one]
  rfl

/-- `toLin A ⊗ 1` acts as the `toLin` of `A ⊗ₖ 1`. -/
lemma endTensorEnd_toLin_one (A : Matrix (Fin 2) (Fin 2) ℚ) :
    Module.endTensorEndAlgHom (R := ℚ) (S := ℚ) (A := ℚ) (toLin b2 b2 A ⊗ₜ[ℚ] 1) =
      toLin b22 b22 (A ⊗ₖ 1) := by
  rw [← endTensorEnd_toLin, toLin_one]
  rfl

/-- The matrix of `Δ_V` on each generator. -/
lemma deltaV_gen (g : Gen) : deltaV (gen g) = toLin b22 b22 (match g with
    | .E => eMat ⊗ₖ kMat + 1 ⊗ₖ eMat
    | .F => fMat ⊗ₖ 1 + kInvMat ⊗ₖ fMat
    | .K => kMat ⊗ₖ kMat
    | .Kinv => kInvMat ⊗ₖ kInvMat) := by
  cases g <;>
  simp [deltaV, Coalgebra.comul, comulAlgHom, comulGen,
    natEnd_gen, natGen_E, natGen_F, natGen_K, natGen_Kinv] <;>
  simp only [endTensorEnd_toLin, endTensorEnd_one_toLin, endTensorEnd_toLin_one]

/-- An endomorphism of `ℚ² ⊗ ℚ²` with matrix `brMat` commutes with `Δ_V(x) = (ρ ⊗ ρ)(Δ x)` for
every `x ∈ U_q(sl₂)`, `ρ` the natural representation at `q = 1/4`. -/
theorem commute_comul (f : Module.End ℚ (V2 ⊗[ℚ] V2))
    (hf : LinearMap.toMatrix b22 b22 f = brMat) (x : U qQ) :
    Commute f (homTensorHomEquiv ℚ V2 V2 V2 V2
      (TensorProduct.map natEnd.toLinearMap natEnd.toLinearMap (Coalgebra.comul x))) := by
  rw [← deltaV_apply, ← Matrix.toLin_toMatrix b22 b22 f, hf]
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective ℚ (Rel qQ) x
  induction y using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes, AlgHom.commutes]; exact Algebra.commute_algebraMap_right _ _
  | grade1 g =>
    have h := deltaV_gen g
    cases g <;> rw [h]
    · exact toLin_commute brMat_comm_E
    · exact toLin_commute brMat_comm_F
    · exact toLin_commute brMat_comm_K
    · exact toLin_commute brMat_comm_Kinv
  | mul a b ha hb => rw [map_mul, map_mul]; exact ha.mul_right hb
  | add a b ha hb => rw [map_add, map_add]; exact ha.add_right hb

/-- The matrix of the flip of `ℚ² ⊗ ℚ²`. -/
def flipMat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ :=
  (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ).submatrix Prod.swap _root_.id

/-- The flip matrix does not commute with the matrix of `Δ_V(E)`. -/
lemma flipMat_not_comm_E :
    flipMat * (eMat ⊗ₖ kMat + 1 ⊗ₖ eMat) ≠ (eMat ⊗ₖ kMat + 1 ⊗ₖ eMat) * flipMat := by
  decide +kernel

/-- The flip `x ⊗ y ↦ y ⊗ x` of `ℚ² ⊗ ℚ²` does not commute with `Δ_V(E)`: `Δ E = E ⊗ K + 1 ⊗ E`
is not cocommutative on `ℚ²`. -/
theorem flip_not_commute_comul_E :
    ¬ Commute (TensorProduct.comm ℚ V2 V2).toLinearMap (homTensorHomEquiv ℚ V2 V2 V2 V2
      (TensorProduct.map natEnd.toLinearMap natEnd.toLinearMap (Coalgebra.comul (gen .E)))) := by
  rw [← deltaV_apply, deltaV_gen]
  intro h
  apply flipMat_not_comm_E
  have h' := congrArg (LinearMap.toMatrix b22 b22) h.eq
  rwa [LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, LinearMap.toMatrix_toLin,
    TensorProduct.toMatrix_comm] at h'

/-- A `4 × 4` matrix commuting with the matrices of `Δ_V(E)`, `Δ_V(F)` and `Δ_V(K)` is
`α · 1 + β · brMat`, with `α` its `(e_1 ⊗ e_0, e_1 ⊗ e_0)` entry and `β` twice its
`(e_1 ⊗ e_0, e_0 ⊗ e_1)` entry. -/
lemma brMat_commutant (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ)
    (hE : M * (eMat ⊗ₖ kMat + 1 ⊗ₖ eMat) = (eMat ⊗ₖ kMat + 1 ⊗ₖ eMat) * M)
    (hF : M * (fMat ⊗ₖ 1 + kInvMat ⊗ₖ fMat) = (fMat ⊗ₖ 1 + kInvMat ⊗ₖ fMat) * M)
    (hK : M * (kMat ⊗ₖ kMat) = (kMat ⊗ₖ kMat) * M) :
    M = M (1, 0) (1, 0) • 1 + (2 * M (1, 0) (0, 1)) • brMat := by
  have eE := fun x y => congrFun (congrFun hE x) y
  have eF := fun x y => congrFun (congrFun hF x) y
  have eK := fun x y => congrFun (congrFun hK x) y
  simp only [Prod.forall, Fin.forall_fin_two] at eE eF eK
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, eMat, fMat, kMat, kInvMat,
    Matrix.one_apply] at eE eF eK
  casesm* _ ∧ _
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [brMat] <;> linarith

/-- An endomorphism of `ℚ² ⊗ ℚ²` commuting with `Δ_V(x) = (ρ ⊗ ρ)(Δ x)` for every
`x ∈ U_q(sl₂)` is `α · id + β · toLin brMat`: the commutant of `U_q(sl₂)` at `q = 1/4` on
`ℚ² ⊗ ℚ²` is spanned by the identity and the R-matrix. -/
theorem commutant (f : Module.End ℚ (V2 ⊗[ℚ] V2))
    (hf : ∀ x : U qQ, Commute f (homTensorHomEquiv ℚ V2 V2 V2 V2
      (TensorProduct.map natEnd.toLinearMap natEnd.toLinearMap (Coalgebra.comul x)))) :
    ∃ α β : ℚ, f = α • 1 + β • toLin b22 b22 brMat := by
  have key : ∀ g : Gen, LinearMap.toMatrix b22 b22 f * LinearMap.toMatrix b22 b22 (deltaV (gen g))
      = LinearMap.toMatrix b22 b22 (deltaV (gen g)) * LinearMap.toMatrix b22 b22 f := by
    intro g
    rw [← LinearMap.toMatrix_mul, ← LinearMap.toMatrix_mul, deltaV_apply, (hf (gen g)).eq]
  have hE := key .E
  have hF := key .F
  have hK := key .K
  simp only [deltaV_gen, LinearMap.toMatrix_toLin] at hE hF hK
  refine ⟨LinearMap.toMatrix b22 b22 f (1, 0) (1, 0),
    2 * LinearMap.toMatrix b22 b22 f (1, 0) (0, 1),
    (LinearMap.toMatrix b22 b22).injective ?_⟩
  rw [map_add, map_smul, map_smul, LinearMap.toMatrix_one, LinearMap.toMatrix_toLin]
  exact brMat_commutant _ hE hF hK

section TwoStrands

open PiTensorProduct

/-- `W ⊗ W ≃ W^{⊗2}` sends `x ⊗ y` to `x ⊗ y`. -/
lemma tensorSquareEquiv_tmul (x y : V2) :
    TensorPower.tensorSquareEquiv (x ⊗ₜ[ℚ] y) = tprod ℚ ![x, y] := by
  rw [TensorPower.tensorSquareEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    PiTensorProduct.subsingletonEquiv_symm_apply, PiTensorProduct.subsingletonEquiv_symm_apply,
    ← TensorPower.gMul_def, TensorPower.tprod_mul_tprod]
  congr 1; funext i; fin_cases i <;> rfl

/-- `W^{⊗a} ⊗ W^{⊗b} ≃ W^{⊗(a+b)}` concatenates pure tensors. -/
lemma mulEquiv_tprod {a b : ℕ} (p : Fin a → V2) (q : Fin b → V2) :
    TensorPower.mulEquiv (tprod ℚ p ⊗ₜ[ℚ] tprod ℚ q) = tprod ℚ (Fin.append p q) :=
  TensorPower.tprod_mul_tprod ℚ p q

/-- `id^{⊗a} ⊗ c ⊗ id^{⊗b}` on a pure tensor of `W^{⊗(a+2+b)}`. -/
lemma pairCongr_tprod (c : V2 ⊗[ℚ] V2 ≃ₗ[ℚ] V2 ⊗[ℚ] V2) (a b : ℕ) (g : Fin (a + 2 + b) → V2) :
    TensorPower.pairCongr c a b (tprod ℚ g) =
      TensorPower.mulEquiv (TensorPower.mulEquiv
        (tprod ℚ (fun i => g (Fin.castAdd b (Fin.castAdd 2 i))) ⊗ₜ[ℚ]
          TensorPower.tensorSquareEquiv (c (g (Fin.castAdd b (Fin.natAdd a 0)) ⊗ₜ[ℚ]
            g (Fin.castAdd b (Fin.natAdd a 1))))) ⊗ₜ[ℚ]
        tprod ℚ (fun j => g (Fin.natAdd (a + 2) j))) := by
  have hg : tprod ℚ g = TensorPower.mulEquiv (TensorPower.mulEquiv
      (tprod ℚ (fun i => g (Fin.castAdd b (Fin.castAdd 2 i))) ⊗ₜ[ℚ]
        TensorPower.tensorSquareEquiv (g (Fin.castAdd b (Fin.natAdd a 0)) ⊗ₜ[ℚ]
          g (Fin.castAdd b (Fin.natAdd a 1)))) ⊗ₜ[ℚ]
      tprod ℚ (fun j => g (Fin.natAdd (a + 2) j))) := by
    rw [tensorSquareEquiv_tmul, mulEquiv_tprod, mulEquiv_tprod]
    congr 1
    funext i
    induction i using Fin.addCases with
    | left j =>
      rw [Fin.append_left]
      induction j using Fin.addCases with
      | left k => rw [Fin.append_left]
      | right k => rw [Fin.append_right]; fin_cases k <;> rfl
    | right j => rw [Fin.append_right]
  rw [hg, TensorPower.pairCongr]
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply]

/-- Padding an element of `W^{⊗2}` by empty tensors on both sides and casting back is the
identity. -/
lemma cast_pad {a b : ℕ} (ha : a = 0) (hb : b = 0) (h : a + 2 + b = 2) (e : Fin a → V2)
    (e' : Fin b → V2) (z : ⨂[ℚ]^2 V2) :
    TensorPower.cast ℚ V2 h (TensorPower.mulEquiv (TensorPower.mulEquiv (tprod ℚ e ⊗ₜ[ℚ] z) ⊗ₜ[ℚ]
      tprod ℚ e')) = z := by
  subst ha hb
  induction z using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    simp only [TensorProduct.tmul_smul, map_smul, ← TensorProduct.smul_tmul', mulEquiv_tprod,
      TensorPower.cast_tprod]
    congr 2; funext i; fin_cases i <;> rfl
  | add x y hx hy =>
    rw [TensorProduct.tmul_add, map_add, TensorProduct.add_tmul, map_add, map_add, hx, hy]

/-- On two strands the generator `σ_1` acts by `c`, read through `W ⊗ W ≃ W^{⊗2}`. -/
theorem braidWordHom_two (c : V2 ⊗[ℚ] V2 ≃ₗ[ℚ] V2 ⊗[ℚ] V2) :
    QuantumGroup.braidWordHom c 2 (FreeGroup.of 0) =
      TensorPower.tensorSquareEquiv.symm ≪≫ₗ c ≪≫ₗ TensorPower.tensorSquareEquiv := by
  refine LinearEquiv.toLinearMap_injective (PiTensorProduct.ext (MultilinearMap.ext fun g => ?_))
  have hg : tprod ℚ g = TensorPower.tensorSquareEquiv (g 0 ⊗ₜ[ℚ] g 1) := by
    rw [tensorSquareEquiv_tmul]; congr 1; funext i; fin_cases i <;> rfl
  simp only [LinearMap.compMultilinearMap_apply, LinearEquiv.coe_coe,
    QuantumGroup.braidWordHom, FreeGroup.lift_apply_of,
    QuantumGroup.braidGeneratorAction, LinearEquiv.trans_apply, TensorPower.cast_tprod,
    pairCongr_tprod]
  rw [cast_pad rfl rfl, hg, LinearEquiv.symm_apply_apply]
  rfl

/-- On two strands `μ ⊗ μ` on `W^{⊗2}` is `μ ⊗ μ` on `W ⊗ W`, read through `W ⊗ W ≃ W^{⊗2}`. -/
theorem map_two (f : Module.End ℚ V2) :
    (PiTensorProduct.map fun _ : Fin 2 => f) =
      TensorPower.tensorSquareEquiv.conj (TensorProduct.map f f) := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun g => ?_)
  have hg : tprod ℚ g = TensorPower.tensorSquareEquiv (g 0 ⊗ₜ[ℚ] g 1) := by
    rw [tensorSquareEquiv_tmul]; congr 1; funext i; fin_cases i <;> rfl
  rw [LinearMap.compMultilinearMap_apply, LinearMap.compMultilinearMap_apply, hg,
    LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, TensorProduct.map_tmul,
    tensorSquareEquiv_tmul, tensorSquareEquiv_tmul, PiTensorProduct.map_tprod]
  congr 1; funext i; fin_cases i <;> rfl

/-- `(e⁻¹ c e)^k = e⁻¹ c^k e` for `e : W ⊗ W ≃ W^{⊗2}`. -/
lemma conj_pow (c : V2 ⊗[ℚ] V2 ≃ₗ[ℚ] V2 ⊗[ℚ] V2) (k : ℕ) :
    ((TensorPower.tensorSquareEquiv.symm ≪≫ₗ c ≪≫ₗ TensorPower.tensorSquareEquiv) ^ k :
        ⨂[ℚ]^2 V2 ≃ₗ[ℚ] ⨂[ℚ]^2 V2).toLinearMap =
      TensorPower.tensorSquareEquiv.conj (c.toLinearMap ^ k) := by
  induction k with
  | zero =>
    ext v
    simp only [pow_zero, LinearEquiv.coe_toLinearMap_one, LinearMap.id_compMultilinearMap,
      LinearMap.compMultilinearMap_apply, LinearEquiv.conj_apply_apply, Module.End.one_apply,
      LinearEquiv.apply_symm_apply]
  | succ k ih =>
    rw [pow_succ, pow_succ, LinearEquiv.coe_toLinearMap_mul, ih]
    ext v
    simp [LinearEquiv.conj_apply]

/-- The trace of `σ_1^k` followed by `f^{⊗2}` on `W^{⊗2}` is the trace of `c^k (f ⊗ f)` on
`W ⊗ W`. -/
theorem trace_braid_two (c : V2 ⊗[ℚ] V2 ≃ₗ[ℚ] V2 ⊗[ℚ] V2) (f : Module.End ℚ V2) (k : ℕ) :
    LinearMap.trace ℚ (⨂[ℚ]^2 V2)
        ((QuantumGroup.braidWordHom c 2 (FreeGroup.of 0 ^ k)).toLinearMap ∘ₗ
          PiTensorProduct.map fun _ => f) =
      LinearMap.trace ℚ (V2 ⊗[ℚ] V2) (c.toLinearMap ^ k * TensorProduct.map f f) := by
  rw [map_pow, braidWordHom_two, conj_pow, map_two, ← LinearEquiv.conj_comp,
    LinearMap.trace_conj']
  rfl

end TwoStrands

end QuantumSlTwoNatBraiding
