/-
Quantum traces of the loops of a surface on tensor products.
-/
import Canon.Lemmas.Hopf.RMatrix
import Canon.Lemmas.StatementNotions.SmallHopf.PointFunctional
import Canon.Lemmas.StatementNotions.SmallHopf.RMatrix

/-!
# Quantum traces are multiplicative

Over a quasitriangular Hopf algebra whose antipode has an inner square, the quantum trace of
`R⁻¹ (x ⊗ 1) R (1 ⊗ y)` is the product of the quantum traces of `x` and `y`.  So the entries of a
loop of a surface at the quantum traces of two objects have as product the entry at the quantum
trace of the tensor product.

## Main results

* `StatementNotions.SmallHopf.trace_conj_mul`: for Hopf algebras.
* `StatementNotions.SmallHopf.entriesOf_quantumTrace_mul`: for the loops of a surface.
-/

open TensorProduct QuantumGroup ChainFactorization
open ShortProofs.CharacterVariety.Model

noncomputable section

namespace StatementNotions.SmallHopf

section Hopf

variable {k H V W : Type*} [Field k] [Ring H] [HopfAlgebra k H] [AddCommGroup V] [Module k V]
  [Module.Finite k V] [AddCommGroup W] [Module k W] [Module.Finite k W]

open HopfAlgebra (antipode)

/-- **The quantum trace is multiplicative**: `tr (u' R⁻¹ (x ⊗ 1) R (1 ⊗ y)) = tr (u' x) tr (u' y)`
for a universal R-matrix `R` and an element `u'` with `h u' = u' S² h`. -/
theorem trace_conj_mul (ρ : H →ₐ[k] Module.End k V) (σ : H →ₐ[k] Module.End k W) {R : H ⊗[k] H}
    (hR : Hopf.IsUniversalRMatrix k R) {u' : H}
    (hu : ∀ h, h * u' = u' * antipode k (antipode k h)) (x : Module.End k V)
    (y : Module.End k W) :
    LinearMap.trace k (V ⊗[k] W) (TensorProduct.map (ρ u') (σ u') *
        (pairRep ρ σ ((antipode k).rTensor H R) * x.rTensor W * pairRep ρ σ R * y.lTensor V)) =
      LinearMap.trace k V (ρ u' * x) * LinearMap.trace k W (σ u' * y) := by
  let Φ : H ⊗[k] H →ₗ[k] k := TensorProduct.lift (LinearMap.mk₂ k
    (fun a b => LinearMap.trace k V (ρ (u' * antipode k a) * x) *
      LinearMap.trace k W (σ (u' * b) * y))
    (fun a a' b => by simp [mul_add, add_mul]) (fun c a b => by simp [mul_assoc])
    (fun a b b' => by simp [mul_add, add_mul]) (fun c a b => by simp [mul_left_comm]))
  have hΦ (a b : H) : Φ (a ⊗ₜ b) = LinearMap.trace k V (ρ (u' * antipode k a) * x) *
    LinearMap.trace k W (σ (u' * b) * y) := rfl
  have h1 (X Y : H ⊗[k] H) : LinearMap.trace k (V ⊗[k] W) (TensorProduct.map (ρ u') (σ u') *
      (pairRep ρ σ ((antipode k).rTensor H X) * x.rTensor W * pairRep ρ σ Y * y.lTensor V)) =
        Φ (X * (antipode k).rTensor H Y) := by
    induction X with
    | zero => simp
    | add X X' h h' => simp only [map_add, add_mul, mul_add, h, h']
    | tmul a b =>
      induction Y with
      | zero => simp
      | add Y Y' h h' => simp only [map_add, add_mul, mul_add, h, h']
      | tmul c d =>
        have h2 : TensorProduct.map (ρ u') (σ u') * (pairRep ρ σ (antipode k a ⊗ₜ b) *
            x.rTensor W * pairRep ρ σ (c ⊗ₜ d) * y.lTensor V) =
              TensorProduct.map (ρ u' * ρ (antipode k a) * x * ρ c) (σ u' * σ b * σ d * y) :=
          TensorProduct.ext' fun v w => rfl
        rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, h2, LinearMap.trace_tensorProduct',
          Algebra.TensorProduct.tmul_mul_tmul, hΦ, LinearMap.trace_mul_comm, ← mul_assoc,
          ← mul_assoc, ← map_mul, ← map_mul, hu, HopfAlgebra.antipode_mul_antidistrib]
        simp only [map_mul, mul_assoc]
  rw [h1, hR.mul_antipode_rTensor, Algebra.TensorProduct.one_def, hΦ, HopfAlgebra.antipode_one,
    mul_one]

end Hopf

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}

/-- The elements `K_μ` act on a tensor product by their actions on the factors. -/
theorem rep_tensorObj_K (V W : FreeLusztigRep G ℂ q) (μ : Λ →+ ℤ) :
    rep (ModuliGenerators.tensorObj V W) (K G q μ) =
      TensorProduct.map (rep V (K G q μ)) (rep W (K G q μ)) := by
  change RestrictedUq.tensorRep G.isFiniteType V.obj.ρ W.obj.ρ (RestrictedUq.K _ ℂ q μ) = _
  rw [restrictedTensorRep_eq]
  change Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
    (Algebra.TensorProduct.map V.obj.ρ W.obj.ρ
      (Coalgebra.comul (RestrictedUq.K G.latticeDatum ℂ q μ))) = _
  rw [RestrictedUq.comul_K]
  rfl

variable [hq : Fact (G.IsFrobeniusOrder q)]

/-- **Quantum traces are multiplicative**, on the entries of a loop of a surface. -/
theorem entriesOf_quantumTrace_mul (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
    {μ : Λ →+ ℤ} (hμ : ∀ h : SmallHopf G q,
      HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ h) = K G q μ * h * K G q (-μ))
    {l : SurfaceLoop g} (hl : l ∈ ModuliGenerators.positiveLoops g) (V W : FreeLusztigRep G ℂ q) :
    entriesOf (loopMatrix D g l V) (quantumTrace μ V) *
        entriesOf (loopMatrix D g l W) (quantumTrace μ W) =
      entriesOf (loopMatrix D g l (ModuliGenerators.tensorObj V W))
        (quantumTrace μ (ModuliGenerators.tensorObj V W)) := by
  obtain ⟨R, hR⟩ := exists_forall_map_eq_rMatrix hD
  have hR' := isUniversalRMatrix hR
  have hT : pairRep (rep V) (rep W) R = rMatrix D V W := hR V W
  have hT' : pairRep (rep V) (rep W) ((HopfAlgebra.antipode ℂ).rTensor _ R) =
      Ring.inverse (rMatrix D V W) := by
    have h : pairRep (rep V) (rep W) ((HopfAlgebra.antipode ℂ).rTensor _ R) *
        rMatrix D V W = 1 := by
      rw [← hT, ← map_mul, hR'.antipode_rTensor_mul, map_one]
    rw [← one_mul (Ring.inverse _), ← h, mul_assoc,
      Ring.mul_inverse_cancel _ (isUnit_rMatrix D V W), mul_one]
  have hu (h : SmallHopf G q) : h * K G q (-μ) = K G q (-μ) *
      HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ h) := by
    rw [hμ, ← mul_assoc, ← mul_assoc, ← neg_neg μ, neg_neg (-μ), K_mul_K_neg, one_mul]
  let θ : Module.Dual ℂ (Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V)) :=
    quantumTrace μ (ModuliGenerators.tensorObj V W)
  have hθ (z : Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V)) : θ z = LinearMap.trace ℂ _
      (TensorProduct.map (rep V (K G q (-μ))) (rep W (K G q (-μ))) * z) :=
    congrArg (fun w : Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) => LinearMap.trace ℂ _ (w * z))
      (rep_tensorObj_K V W (-μ))
  have key (X : Module.End ℂ V.obj.V ⊗[ℂ] moduliAlgebra D g)
      (Y : Module.End ℂ W.obj.V ⊗[ℂ] moduliAlgebra D g) :
      entriesOf (Ring.inverse (rMatrix D V W) ⊗ₜ[ℂ] (1 : moduliAlgebra D g) *
        leftFactor W.obj.V X * (rMatrix D V W ⊗ₜ[ℂ] (1 : moduliAlgebra D g)) *
          rightFactor V.obj.V Y) θ =
        entriesOf X (quantumTrace μ V) * entriesOf Y (quantumTrace μ W) := by
    induction X with
    | zero => simp
    | add X X' h h' => simp only [map_add, add_mul, mul_add, LinearMap.add_apply, h, h']
    | tmul x a =>
      induction Y with
      | zero => simp
      | add Y Y' h h' => simp only [map_add, mul_add, LinearMap.add_apply, h, h']
      | tmul y b =>
        simp only [leftFactor, rightFactor, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, entriesOf_tmul, smul_mul_smul_comm]
        rw [hθ, ← hT', ← hT]
        exact congrArg (· • (a * b)) (trace_conj_mul (rep V) (rep W) hR' hu x y)
  exact (key _ _).symm.trans (congrArg (fun Z => entriesOf Z _) (loopMatrix_fusion hl V W)).symm

end StatementNotions.SmallHopf
