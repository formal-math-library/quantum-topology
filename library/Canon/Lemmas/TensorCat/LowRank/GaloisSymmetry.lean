import Canon.Lemmas.ModularData.GaloisPermutation
import Canon.Lemmas.ModularData.GaloisSymmetry
import Canon.Lemmas.ModularGroup.CentralCover.Main
import Canon.Lemmas.TensorCat.CongruenceKernel
import Canon.Lemmas.TensorCat.ModularLift
import Canon.Lemmas.TensorCat.ModularLiftFinite
import Canon.Lemmas.TensorCat.PremodularData

/-!
# The Galois symmetry of a modular category

Let `C` be a modular category over an algebraically closed field `k` of characteristic zero,
with `S`-matrix `S`, dimensions `d` and twists `θ`, and let `D` be a square root of the global
dimension and `γ` a cube root of the quotient of the Gauss sum `∑ d² θ` by `D`.  Then every
field automorphism `σ` of `k` permutes the rows of `S / D` up to signs, and `σ²` permutes the
numbers `θ / γ` in the same way (`TensorCat.IsModular.exists_perm_sign_galois`): this is the
Galois symmetry of Dong, Lin and Ng (*Congruence property in conformal field theory*,
Theorem II), and the field `galois` of `ModularData.IsCongruenceData`.

The proof applies the matrix form `ModularData.map_map_lift_T_mul_eq_of_trace_families` to the
lift `𝔰 ↦ (S (dual a) b / D)`, `𝔱 ↦ diagonal (θ / γ)` of the projective modular
representation, whose kernel is a congruence subgroup by the theorem of Ng and Schauenburg, and
to the two families of traces of rotation operators of `C`.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory Matrix MatrixGroups CongruenceSubgroup

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]

omit [CharZero k] in
/-- **The linear lift of the projective modular representation given by a square root of the
global dimension and a cube root.**  In a modular category over an algebraically closed field,
let `D ^ 2` be the global dimension and `γ ^ 3 * D` the Gauss sum of the twists.  Then there is
a homomorphism from `SL(2, ℤ)` to the invertible matrices that lifts the projective modular
representation and sends `S` to the matrix `(s_{a^*, b} / D)` and `T` to the diagonal matrix of
the numbers `θ a / γ`. -/
theorem IsModular.exists_lift_div {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) {D γ : k}
    (hD : D ^ 2 = ∑ x : SimpleClass C, ribbonScalarDim k θ x.out ^ 2)
    (hγ : γ ^ 3 * D =
      ∑ x : SimpleClass C, ribbonScalarDim k θ x.out ^ 2 * twistScalar k θ x.out) :
    ∃ ρ : SL(2, ℤ) →* GL (SimpleClass C) k,
      ProjGenLinGroup.mk.comp ρ = modularRep k θ ∧
      (ρ ModularGroup.S : Matrix (SimpleClass C) (SimpleClass C) k) = D⁻¹ • dualSMatrix k θ ∧
      (ρ ModularGroup.T : Matrix (SimpleClass C) (SimpleClass C) k) =
        Matrix.diagonal fun a => twistScalar k θ a.out / γ := by
  have := h.1.1
  have hdim : premodularDim k θ ≠ 0 := (h.isUnit_premodularDim k).ne_zero
  have hτ : gaussSum k θ 1 ≠ 0 := (h.isUnit_gaussSum_one k).ne_zero
  have hdimD : premodularDim k θ = D ^ 2 := by rw [IsPremodular.premodularDim_eq_sum k h.1, hD]
  have hτγ : gaussSum k θ 1 = γ ^ 3 * D := by
    rw [IsPremodular.gaussSum_eq_sum k h.1, hγ]
    exact Finset.sum_congr rfl fun a _ => by simp [mul_comm]
  have hD0 : D ≠ 0 := by
    rintro rfl
    exact hdim (by rw [hdimD]; ring)
  have hγ0 : γ ≠ 0 := by
    rintro rfl
    exact hτ (by rw [hτγ]; ring)
  obtain ⟨A, B, hA, hB, hS, hT⟩ := h.exists_modularRep k
  -- the rescaled matrices
  obtain ⟨A', hA'⟩ : ∃ A' : GL (SimpleClass C) k,
      (A' : Matrix (SimpleClass C) (SimpleClass C) k) = D⁻¹ • dualSMatrix k θ :=
    ⟨⟨D⁻¹ • (A : Matrix (SimpleClass C) (SimpleClass C) k),
      D • ((A⁻¹ : GL (SimpleClass C) k) : Matrix (SimpleClass C) (SimpleClass C) k),
      by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hD0, one_smul,
        Units.mul_inv],
      by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hD0, one_smul,
        Units.inv_mul]⟩, by rw [← hA]⟩
  obtain ⟨B', hB'⟩ : ∃ B' : GL (SimpleClass C) k,
      (B' : Matrix (SimpleClass C) (SimpleClass C) k) = γ⁻¹ • twistMatrix k θ :=
    ⟨⟨γ⁻¹ • (B : Matrix (SimpleClass C) (SimpleClass C) k),
      γ • ((B⁻¹ : GL (SimpleClass C) k) : Matrix (SimpleClass C) (SimpleClass C) k),
      by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hγ0, one_smul,
        Units.mul_inv],
      by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hγ0, one_smul,
        Units.inv_mul]⟩, by rw [← hB]⟩
  have h₁ : (A' * B') ^ 3 = A' ^ 2 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_mul, hA', hB',
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_pow, smul_pow,
      h.dualSMatrix_mul_twistMatrix_pow_three k, smul_smul, hτγ]
    congr 1
    field_simp
  have h₂ : A' ^ 4 = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, hA', smul_pow, h.dualSMatrix_pow_four k, smul_smul, hdimD,
      Units.val_one]
    have h1 : D⁻¹ ^ 4 * (D ^ 2) ^ 2 = 1 := by field_simp
    rw [h1, one_smul]
  have hmkA : ProjGenLinGroup.mk A' = ProjGenLinGroup.mk A := by
    have h1 : ProjGenLinGroup.mk (A' * A⁻¹) = 1 :=
      ModularData.mk_eq_one_of_coe_eq_smul_one (c := D⁻¹)
        (by rw [Units.val_mul, hA', ← hA, Matrix.smul_mul, Units.mul_inv])
    rwa [map_mul, map_inv, mul_inv_eq_one] at h1
  have hmkB : ProjGenLinGroup.mk B' = ProjGenLinGroup.mk B := by
    have h1 : ProjGenLinGroup.mk (B' * B⁻¹) = 1 :=
      ModularData.mk_eq_one_of_coe_eq_smul_one (c := γ⁻¹)
        (by rw [Units.val_mul, hB', ← hB, Matrix.smul_mul, Units.mul_inv])
    rwa [map_mul, map_inv, mul_inv_eq_one] at h1
  refine ⟨ModularGroup.lift A' B' h₁ h₂, ?_, ?_, ?_⟩
  · refine ModularGroup.monoidHom_ext ?_ ?_
    · rw [MonoidHom.comp_apply, ModularGroup.lift_S, hmkA, hS]
    · rw [MonoidHom.comp_apply, ModularGroup.lift_T, hmkB, hT]
  · rw [ModularGroup.lift_S, hA']
  · rw [ModularGroup.lift_T, hB', twistMatrix, ← Matrix.diagonal_smul]
    congr 1
    funext a
    rw [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]

/-- **The Galois symmetry of a modular category** (Dong, Lin and Ng).  In a modular category
over an algebraically closed field of characteristic zero, let `D` be a square root of the
global dimension and `γ` a cube root of the quotient of the Gauss sum `∑ d² θ` by `D`.  Every
field automorphism `σ` permutes the rows of the normalised matrix `S / D` up to signs, and `σ²`
permutes the normalised twists `θ / γ` by the same permutation. -/
theorem IsModular.exists_perm_sign_galois {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) {D γ : k}
    (hD : D ^ 2 = ∑ x : SimpleClass C, ribbonScalarDim k θ x.out ^ 2)
    (hγ : γ ^ 3 * D =
      ∑ x : SimpleClass C, ribbonScalarDim k θ x.out ^ 2 * twistScalar k θ x.out)
    (σ : k ≃+* k) :
    ∃ (π : Equiv.Perm (SimpleClass C)) (ε : SimpleClass C → k),
      (∀ x, ε x = 1 ∨ ε x = -1) ∧
      (∀ x y, σ (sMatrix k θ x y / D) = ε x * (sMatrix k θ (π x) y / D)) ∧
      ∀ x, σ (σ (twistScalar k θ x.out / γ)) = twistScalar k θ (π x).out / γ := by
  have := h.1.1
  have hr := h.1.2
  have hpre := hr.isPremodularData k
  have hdet := h.isUnit_det_sMatrix k
  obtain ⟨π, ε, hε, hSσ⟩ := hpre.exists_perm_sign_map_div hdet hD σ
  refine ⟨π, ε, hε, hSσ, ?_⟩
  -- the projective modular representation and the families of traces
  obtain ⟨A, B, hA, hB, hS, hT⟩ := h.exists_modularRep k
  obtain ⟨ΘL, ΘR, hL, hR, hF, h0⟩ := h.exists_trace_families k
  have hNpos := (h.isOfFinOrder_diagonal_twistScalar k).orderOf_pos
  have hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X := fun X _ f =>
    (exists_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end k X) f).imp fun _ h => h.symm
  have hc : ∑ x : SimpleClass C, ribbonScalarDim k θ x.out ^ 2 ≠ 0 :=
    ModularData.sum_dim_sq_ne_zero hdet hpre.hdual hpre.hN1 hpre.hfrob hpre.hcomm hpre.hS
      hpre.hsymm hpre.hone hpre.hSdual hpre.hd hpre.hddual hpre.hd1
  have hAs : (A : Matrix (SimpleClass C) (SimpleClass C) k) * sMatrix k θ =
      (∑ x : SimpleClass C, ribbonScalarDim k θ x.out ^ 2) •
        (1 : Matrix (SimpleClass C) (SimpleClass C) k) := by
    have h1 := h.sMatrix_mul_dualSMatrix k
    rw [IsPremodular.premodularDim_eq_sum k h.1, ← hA] at h1
    have h2 : ((∑ x : SimpleClass C, ribbonScalarDim k θ x.out ^ 2)⁻¹ • sMatrix k θ) *
        (A : Matrix (SimpleClass C) (SimpleClass C) k) = 1 := by
      rw [Matrix.smul_mul, h1, smul_smul, inv_mul_cancel₀ hc, one_smul]
    have h3 := mul_eq_one_comm.mp h2
    rw [Matrix.mul_smul] at h3
    rw [← one_smul k ((A : Matrix (SimpleClass C) (SimpleClass C) k) * sMatrix k θ),
      ← mul_inv_cancel₀ hc, ← smul_smul, h3]
  have hV : ∀ a, sMatrix k θ * ΘL a 1 0 = Matrix.diagonal
      (fun i => sMatrix k θ i a / sMatrix k θ i (SimpleClass.unit k C)) * sMatrix k θ := by
    intro a
    have h1 := ModularData.S_mul_fusionMatrix (N := fun x y z : SimpleClass C =>
      fusionCoeff k x.out y.out z.out) (S := sMatrix k θ)
      (d := fun x => ribbonScalarDim k θ x.out) hpre.hS hpre.hd a
    have h2 : ΘL a 1 0 = Matrix.of fun w z : SimpleClass C =>
        (fusionCoeff k a.out z.out w.out : k) := by
      ext x b
      rw [h0, Matrix.of_apply]
    rw [h2, h1]
    congr 2
    funext i
    rw [hpre.hone]
  have hunit : ∀ a, ΘL a 1 0 a (SimpleClass.unit k C) ≠ 0 := by
    intro a
    rw [h0, SimpleClass.fusionCoeff_unit_right k hsplit, if_pos rfl, Nat.cast_one]
    exact one_ne_zero
  have hs0 : ∀ a, sMatrix k θ a (SimpleClass.unit k C) ≠ 0 := by
    intro a
    rw [hpre.hone]
    exact hpre.hd a
  -- the linear lift
  obtain ⟨ρ, hρ, hρS, hρT⟩ := h.exists_lift_div k hD hγ
  have hfin := h.isOfFinOrder_lift_T k ρ hρ
  have hNn := h.orderOf_twistMatrix_dvd_orderOf_lift_T k ρ hρ
  have := h.finite_range_lift k ρ hρ
  have hker : Gamma (orderOf (ρ ModularGroup.T)) ≤ ρ.ker :=
    ModularGroup.Gamma_le_ker_of_commute ρ hfin.orderOf_pos.ne' (pow_orderOf_eq_one _)
      fun γ hγ g => h.commute_lift_of_mem_Gamma k ρ hρ
        (ModularGroup.Gamma_le_Gamma_of_dvd hNn hγ) (ρ g)
  have key := ModularData.map_map_lift_T_mul_eq_of_trace_families (modularRep k θ) hS hT
    (s := sMatrix k θ) (θ := fun a => twistScalar k θ a.out) (zero := SimpleClass.unit k C)
    hNpos hAs hc hB (fun a => twistScalar_pow_orderOf_diagonal k θ a) hs0 ΘL ΘR hL hR hF hV
    hunit (h.Gamma_le_ker_modularRep k) ρ (fun g => by rw [← hρ]; rfl) hfin.orderOf_pos hNn
    hker σ
  have hρS' : ∀ a b, (ρ ModularGroup.S : Matrix (SimpleClass C) (SimpleClass C) k) a b =
      sMatrix k θ (SimpleClass.dual k a) b / D := by
    intro a b
    rw [hρS, Matrix.smul_apply, dualSMatrix_apply_eq_sMatrix, smul_eq_mul, div_eq_inv_mul]
  rw [hρT] at key
  exact ModularData.map_map_twist_div_eq_of_mul_eq hpre.hdual hpre.hθdual hρS' σ
    (fun x => by rcases hε x with h1 | h1 <;> rw [h1] <;> norm_num) hSσ key

end TensorCat
