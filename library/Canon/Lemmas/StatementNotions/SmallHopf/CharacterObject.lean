/-
The boundary matrix of a surface on the product of an object with a character.
-/
import Canon.Lemmas.FurtherTheory.CharacterVariety.MomentFamily
import Canon.Lemmas.StatementNotions.SmallHopf.DragLoop
import Canon.Lemmas.StatementNotions.SmallHopf.HandleFormula
import Canon.Lemmas.StatementNotions.SmallHopf.PointFunctional

/-!
# The boundary matrix on a product with a character

The matrix of the boundary circle is `1` on the objects of dimension one, so on the product of an
object `L` with such an object it has the quantum trace of its matrix on `L`.

* `StatementNotions.SmallHopf.momentMatrix_character`: it is `1` on a character.
* `StatementNotions.SmallHopf.entriesOf_momentMatrix_character`: the quantum trace.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization
open FurtherTheory.CharacterVariety
open ShortProofs.CharacterVariety.Model
open ShortProofs.CharacterVariety.Vacuum (IsDoubleBraidingTwist)

noncomputable section

namespace StatementNotions.SmallHopf

/-- A matrix on a space of dimension one is a scalar. -/
theorem exists_eq_one_tmul {M A : Type*} [AddCommGroup M] [Module ℂ M] [Ring A] [Algebra ℂ A]
    (h : Module.finrank ℂ M = 1) (X : Module.End ℂ M ⊗[ℂ] A) : ∃ a, X = 1 ⊗ₜ[ℂ] a := by
  induction X using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul e a =>
    obtain ⟨c, rfl, -⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one h e
    exact ⟨c • a, TensorProduct.smul_tmul _ _ _⟩
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, (TensorProduct.tmul_add _ _ _).symm⟩

/-- A bilinear map on matrices, at a constant on the right. -/
theorem map_lift_tensorTensorTensorComm_one {k E F A : Type*} [CommRing k] [Ring E] [Algebra k E]
    [Ring F] [Algebra k F] [Ring A] [Algebra k A] (d : E →ₗ[k] F →ₗ[k] F) (x : E ⊗[k] A) (a : A) :
    TensorProduct.map (TensorProduct.lift d) (LinearMap.mul' k A)
        (TensorProduct.tensorTensorTensorComm k _ _ _ _ (x ⊗ₜ[k] ((1 : F) ⊗ₜ[k] a))) =
      (d.flip 1).rTensor A x * 1 ⊗ₜ[k] a := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul e b => simp [Algebra.TensorProduct.tmul_mul_tmul]
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, add_mul, hx, hy]

/-- **The trace of a fusion** whose second matrix is `1`, on a space of dimension one. -/
theorem entriesOf_trace_of_fusion {k M N A : Type*} [Field k] [AddCommGroup M] [Module k M]
    [Module.Finite k M] [AddCommGroup N] [Module k N] [Module.Finite k N] [Ring A] [Algebra k A]
    (hN : Module.finrank k N = 1) {c : Module.End k M} {r : (Module.End k (M ⊗[k] N))ˣ}
    (hr : Commute (c.rTensor N) r.val) {X : Module.End k (M ⊗[k] N) ⊗[k] A}
    {Y : Module.End k M ⊗[k] A} {Z : Module.End k N ⊗[k] A} (hZ : Z = 1)
    (h : r.val ⊗ₜ[k] (1 : A) * X = leftFactor N Y * r.val ⊗ₜ[k] (1 : A) * rightFactor M Z) :
    entriesOf X (LinearMap.trace k _ ∘ₗ LinearMap.mulLeft k (c.rTensor N)) =
      entriesOf Y (LinearMap.trace k _ ∘ₗ LinearMap.mulLeft k c) := by
  have hX : X = r⁻¹.val ⊗ₜ[k] (1 : A) * (leftFactor N Y * r.val ⊗ₜ[k] (1 : A)) := by
    rw [hZ, map_one, mul_one] at h
    rw [← h, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, Units.inv_mul, mul_one,
      ← Algebra.TensorProduct.one_def, one_mul]
  have ht (e : Module.End k M) : LinearMap.trace k _ (c.rTensor N *
      (r⁻¹.val * (e.rTensor N * r.val))) = LinearMap.trace k _ (c * e) := by
    rw [← mul_assoc, ← mul_assoc, LinearMap.trace_mul_comm, ← mul_assoc, ← mul_assoc, ← hr.eq,
      mul_assoc _ r.val, Units.mul_inv, mul_one]
    refine Eq.trans ?_ ((LinearMap.trace_tensorProduct' (c * e) (1 : Module.End k N)).trans ?_)
    · exact congrArg _ (LinearMap.rTensor_comp N c e).symm
    · rw [LinearMap.trace_one, hN, Nat.cast_one, mul_one]
  subst hX
  clear h
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | tmul e a =>
    simp only [leftFactor, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, entriesOf_tmul]
    exact congrArg (· • a) (ht e)
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, mul_add, add_mul, hx, hy]

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}

-- the ring structures of the matrices agree only after unfolding that of the moduli algebra
set_option backward.isDefEq.respectTransparency false in
/-- **The boundary matrix is `1` on a character.** -/
theorem momentMatrix_character (hθ : IsDoubleBraidingTwist D) {χ : FreeLusztigRep G ℂ q}
    (hχ : Module.finrank ℂ χ.obj.V = 1) : momentMatrix D g χ = 1 := by
  refine List.prod_eq_one (M := Module.End ℂ χ.obj.V ⊗[ℂ] moduliAlgebra D g) fun x hx => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
  obtain ⟨a, ha⟩ := exists_eq_one_tmul hχ (loopMatrix D g (.aInv i) χ)
  rw [handleMatrix_eq D hθ, ha, map_lift_tensorTensorTensorComm_one, rTensor_drag_one_loopMatrix,
    one_mul, ← ha]
  exact loopMatrix_inv_mul_loopMatrix (.a i) χ

/-- `K_μ` on the first factor of a product with a character commutes with the R-matrix. -/
theorem commute_rTensor_K (μ : Λ →+ ℤ) (L : FreeLusztigRep G ℂ q) {χ : FreeLusztigRep G ℂ q}
    (hχ : Module.finrank ℂ χ.obj.V = 1) :
    Commute ((rep L (K G q μ)).rTensor χ.obj.V) (rMatrix D L χ) := by
  have : Module.Finite ℂ χ.obj.V := χ.property.1
  have : Nontrivial χ.obj.V := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  obtain ⟨c, hc⟩ := exists_braiding D L χ
  have h : (L ⊗ χ).obj.ρ (RestrictedUq.K G.latticeDatum ℂ q μ) =
      TensorProduct.map (rep L (K G q μ)) (rep χ (K G q μ)) :=
    RestrictedUq.tensorRep_K G.isFiniteType L.obj.ρ χ.obj.ρ μ
  have h' : (χ ⊗ L).obj.ρ (RestrictedUq.K G.latticeDatum ℂ q μ) =
      TensorProduct.map (rep χ (K G q μ)) (rep L (K G q μ)) :=
    RestrictedUq.tensorRep_K G.isFiniteType χ.obj.ρ L.obj.ρ μ
  have hR : Commute (TensorProduct.map (rep L (K G q μ)) (rep χ (K G q μ))) (rMatrix D L χ) := by
    have hK := c.hom.2.1 (RestrictedUq.K G.latticeDatum ℂ q μ)
    rw [hc, h, h'] at hK
    refine LinearMap.ext fun x => (TensorProduct.comm ℂ L.obj.V χ.obj.V).injective ?_
    refine Eq.trans ?_ (LinearMap.congr_fun hK x).symm
    exact (TensorProduct.map_comm (rep χ (K G q μ)) (rep L (K G q μ)) _).symm
  obtain ⟨a, ha, -⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hχ (rep χ (K G q μ))
  have ha0 : a ≠ 0 := by
    rintro rfl
    have h1 := congrArg (rep χ) (K_mul_K_neg (G := G) (q := q) μ)
    rw [map_mul, ha, zero_smul, zero_mul, map_one] at h1
    exact zero_ne_one h1
  rw [ha, TensorProduct.map_smul_right] at hR
  exact (Commute.smul_left_iff₀ ha0).1 hR

/-- **The quantum trace of the boundary matrix** on a product with a character. -/
theorem entriesOf_momentMatrix_character (hθ : IsDoubleBraidingTwist D) (μ : Λ →+ ℤ)
    (L : FreeLusztigRep G ℂ q) {χ : FreeLusztigRep G ℂ q} (hχ : Module.finrank ℂ χ.obj.V = 1) :
    entriesOf (momentMatrix D g (ModuliGenerators.tensorObj L χ)) (LinearMap.trace ℂ _ ∘ₗ
        LinearMap.mulLeft ℂ ((rep L (K G q (-μ))).rTensor χ.obj.V)) =
      entriesOf (momentMatrix D g L) (quantumTrace μ L) := by
  have : Module.Finite ℂ L.obj.V := L.property.1
  have : Module.Finite ℂ χ.obj.V := χ.property.1
  exact entriesOf_trace_of_fusion hχ (r := rFamily D L χ) (commute_rTensor_K (-μ) L hχ)
    (momentMatrix_character hθ hχ) ((isLoopFamily_momentMatrix D g).fusion L χ)

end StatementNotions.SmallHopf

end
