/-
The quantum trace of the inverse of a loop of a surface.
-/
import Canon.Lemmas.Hopf.Drinfeld
import Canon.Lemmas.ShortProofs.CharacterVariety.Vacuum.Moment
import Canon.Lemmas.StatementNotions.SmallHopf.Drag
import Canon.Lemmas.StatementNotions.SmallHopf.PointFunctional
import Canon.Lemmas.StatementNotions.SmallHopf.RMatrix

/-!
# The quantum trace of an inverse loop

Let `V` be an object of finite rank on which only the scalars commute with the small quantum group.
The quantum trace of the matrix of the inverse of a loop on `V` is a non-zero multiple of that of
the loop on the dual of `V`.

* `StatementNotions.SmallHopf.exists_entriesOf_inv_quantumTrace`.
-/

open TensorProduct QuantumGroup ChainFactorization
open ShortProofs.CharacterVariety.Model (dualObj)

noncomputable section

namespace StatementNotions.SmallHopf

section Hopf

variable {k H V : Type*} [Field k] [Ring H] [HopfAlgebra k H] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] (ρ : H →ₐ[k] Module.End k V) (R : H ⊗[k] H)

/-- The trace of the contraction of an R-matrix with the coevaluation contains the Drinfeld
element. An endomorphism `y` of the representation may be inserted. -/
theorem trace_coevContract_mul (β : Module.End k (Module.Dual k V)) {y : Module.End k V}
    (hy : ∀ h, Commute y (ρ h)) :
    LinearMap.trace k V (QuantumDModule.coevContract k V
      (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
        (Algebra.TensorProduct.map ρ (Hopf.dualRep ρ) R) * β.lTensor V) * y) =
      LinearMap.trace k _
        (β * Module.Dual.transpose (R := k) (ρ (Hopf.drinfeldElement k R) * y)) := by
  rw [Hopf.drinfeldElement_eq]
  induction R using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    have h := QuantumDModule.coevContract_map_mul (ρ a) (Hopf.dualRep ρ b * β) 1
    rw [mul_one, QuantumDModule.coevContract_one, mul_one] at h
    have h1 : Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
        (Algebra.TensorProduct.map ρ (Hopf.dualRep ρ) (a ⊗ₜ b)) * β.lTensor V =
          TensorProduct.map (ρ a) (Hopf.dualRep ρ b * β) :=
      TensorProduct.ext' fun v φ => rfl
    have h2 (f : Module.End k V) (γ : Module.End k (Module.Dual k V)) :
        Module.Dual.transpose (R := k) (f * QuantumDModule.untranspose k V γ) =
          γ * Module.Dual.transpose (R := k) f := by
      conv_rhs => rw [← QuantumDModule.transpose_untranspose γ]
      rfl
    rw [h1, h, LinearMap.trace_mul_comm, ← mul_assoc, ← LinearMap.trace_transpose', h2,
      Hopf.drinfeldMap_tmul, map_mul ρ, mul_assoc (ρ _), ← (hy a).eq, mul_assoc,
      LinearMap.trace_mul_comm, mul_assoc]
    rfl
  | add x y hx hy => simp only [map_add, add_mul, mul_add, hx, hy]

/-- The contraction of an R-matrix with the coevaluation, times `K`, commutes with the action if the
square of the antipode is the conjugation by `K`. -/
private theorem commute_coevContract {R : H ⊗[k] H} (hR : Hopf.IsUniversalRMatrix k R) {K K' : H}
    (hK' : K' * K = 1)
    (hS : ∀ h, HopfAlgebra.antipode k (HopfAlgebra.antipode k h) = K * h * K') (h : H) :
    Commute (QuantumDModule.coevContract k V (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
        (Algebra.TensorProduct.map ρ (Hopf.dualRep ρ) R)) * ρ K) (ρ h) := by
  set T := Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
    (Algebra.TensorProduct.map ρ (Hopf.dualRep ρ) R)
  have h1 := QuantumDModule.mul_coevContract_eq ρ T (fun x => by
    have h2 := congrArg (Module.endTensorEndAlgHom (R := k) (S := k) (A := k) ∘
      Algebra.TensorProduct.map ρ (Hopf.dualRep ρ)) (hR.mul_comul x)
    simp only [Function.comp_apply, map_mul] at h2
    exact h2) h
  have h3 : ρ (K * h * K') * ρ K = ρ K * ρ h := by
    rw [← map_mul, mul_assoc, hK', mul_one, map_mul]
  rw [hS] at h1
  rw [Commute, SemiconjBy, mul_assoc, ← h3, ← mul_assoc, ← h1, mul_assoc]

end Hopf

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}

-- the dual object carries the dual space up to unfolding
set_option backward.isDefEq.respectTransparency false in
/-- The entries of a matrix on an object, from those of a matrix on the dual, if the contraction of
the latter with the R-matrix is the former, up to that of the R-matrix. -/
theorem entriesOf_eq_of_coevContract {B : Type*} [Ring B] [Algebra ℂ B] {L : FreeLusztigRep G ℂ q}
    {Y : Module.End ℂ L.obj.V ⊗[ℂ] B} {X : Module.End ℂ (dualObj L).obj.V ⊗[ℂ] B}
    (hY : haveI : Module.Finite ℂ L.obj.V := L.property.1
      (QuantumDModule.coevContract ℂ L.obj.V).rTensor B
          (rMatrix D L (dualObj L) ⊗ₜ[ℂ] 1 * rightFactor L.obj.V X) =
        Y * QuantumDModule.coevContract ℂ L.obj.V (rMatrix D L (dualObj L)) ⊗ₜ[ℂ] 1)
    {x : Module.End ℂ L.obj.V} {ξ : Module.Dual ℂ (Module.End ℂ L.obj.V)}
    {ζ : Module.Dual ℂ (Module.End ℂ (dualObj L).obj.V)}
    (hx : haveI : Module.Finite ℂ L.obj.V := L.property.1
      QuantumDModule.coevContract ℂ L.obj.V (rMatrix D L (dualObj L)) * x = 1)
    (h : haveI : Module.Finite ℂ L.obj.V := L.property.1
      ∀ β : Module.End ℂ (dualObj L).obj.V, ξ (QuantumDModule.coevContract ℂ L.obj.V
        (rMatrix D L (dualObj L) * β.lTensor L.obj.V) * x) = ζ β) :
    entriesOf Y ξ = entriesOf X ζ := by
  have : Module.Finite ℂ L.obj.V := L.property.1
  have h1 : Y = (QuantumDModule.coevContract ℂ L.obj.V).rTensor B
      (rMatrix D L (dualObj L) ⊗ₜ[ℂ] 1 * rightFactor L.obj.V X) * x ⊗ₜ[ℂ] 1 := by
    rw [hY, mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, hx, mul_one,
      ← Algebra.TensorProduct.one_def, mul_one]
  rw [h1]
  clear hY h1
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul β a =>
    simp only [rightFactor, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, LinearMap.rTensor_tmul, entriesOf_tmul]
    exact congrArg (· • a) (h β)
  | add X Y hX hY => simp only [map_add, mul_add, add_mul, LinearMap.add_apply, hX, hY]

/-- The action on the dual of an object. -/
theorem rep_dualObj (V : FreeLusztigRep G ℂ q) : rep (dualObj V) = Hopf.dualRep (rep V) := by
  refine Ideal.Quotient.algHom_ext _ (AlgHom.ext fun a => ?_)
  exact AlgHom.congr_fun (RestrictedUq.contragredient_eq_dualRep V.obj.ρ) a

/-- The antipode of `K_μ`. -/
theorem antipode_K (μ : Λ →+ ℤ) : HopfAlgebra.antipode ℂ (K G q μ) = K G q (-μ) :=
  congrArg (Ideal.Quotient.mk (kernel G q)) (Subtype.ext (RestrictedUq.antipode_K ..))

/-- The quantum trace on the dual of an object. -/
theorem quantumTrace_dualObj (μ : Λ →+ ℤ) (V : FreeLusztigRep G ℂ q)
    (β : Module.End ℂ (Module.Dual ℂ V.obj.V)) : quantumTrace μ (dualObj V) β =
      LinearMap.trace ℂ _ (β * Module.Dual.transpose (R := ℂ) (rep V (K G q μ))) := by
  rw [quantumTrace, rep_dualObj, LinearMap.trace_mul_comm]
  change LinearMap.trace ℂ (Module.Dual ℂ V.obj.V) (Module.Dual.transpose (R := ℂ)
    (rep V (HopfAlgebra.antipode ℂ (K G q (-μ)))) * β) = _
  rw [antipode_K, neg_neg]

private theorem K_neg_mul_K (μ : Λ →+ ℤ) : K G q (-μ) * K G q μ = 1 := by
  simpa using K_mul_K_neg (G := G) (q := q) (-μ)

variable [hq : Fact (G.IsFrobeniusOrder q)]

/-- **The quantum trace of an inverse loop** is a multiple of that of the loop on the dual. -/
theorem exists_entriesOf_inv_quantumTrace (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
    {μ : Λ →+ ℤ} (hμ : ∀ h : SmallHopf G q,
      HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ h) = K G q μ * h * K G q (-μ))
    {l : SurfaceLoop g} (hl : l ∈ ModuliGenerators.positiveLoops g) {L : FreeLusztigRep G ℂ q}
    (hL : ∀ f : Module.End ℂ L.obj.V, (∀ h, Commute f (rep L h)) → ∃ c : ℂ, f = c • 1) :
    ∃ c : ℂ, c ≠ 0 ∧ entriesOf (loopMatrix D g l.inv L) (quantumTrace μ L) =
      c • entriesOf (loopMatrix D g l (dualObj L)) (quantumTrace μ (dualObj L)) := by
  have : Module.Finite ℂ L.obj.V := L.property.1
  obtain ⟨R, hR⟩ := exists_forall_map_eq_rMatrix (G := G) (q := q) hD
  have hu := isUniversalRMatrix hR
  let T : Module.End ℂ (L.obj.V ⊗[ℂ] Module.Dual ℂ L.obj.V) := rMatrix D L (dualObj L)
  have hT : Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
      (Algebra.TensorProduct.map (rep L) (Hopf.dualRep (rep L)) R) = T := by
    rw [← rep_dualObj]
    exact hR L (dualObj L)
  have hL' (f : Module.End ℂ L.obj.V) (hf : IsUnit f) (h : ∀ h, Commute f (rep L h)) :
      ∃ c : ℂ, c ≠ 0 ∧ f = c • 1 := by
    obtain ⟨c, hc⟩ := hL f h
    rcases eq_or_ne c 0 with rfl | h0
    · rw [hc, zero_smul, isUnit_zero_iff] at hf
      exact ⟨1, one_ne_zero, by rw [hc, zero_smul, one_smul, hf]⟩
    · exact ⟨c, h0, hc⟩
  have hK (ν : Λ →+ ℤ) : IsUnit (K G q ν) := ⟨⟨_, _, K_mul_K_neg ν, K_neg_mul_K ν⟩, rfl⟩
  obtain ⟨e, he0, he⟩ := hL' (QuantumDModule.coevContract ℂ L.obj.V T * rep L (K G q μ))
    ((isUnit_coevContract_rMatrix D L).mul ((hK μ).map (rep L))) fun h => by
      have h1 := commute_coevContract (rep L) hu (K_neg_mul_K μ) hμ h
      rw [hT] at h1
      exact h1
  obtain ⟨c, hc0, hc⟩ := hL' (rep L (K G q (-μ) * Hopf.drinfeldElement ℂ R))
    (((hK _).mul hu.isUnit_drinfeldElement).map (rep L)) fun h => by
      have h1 := hu.antipode_antipode_mul_drinfeldElement h
      rw [hμ] at h1
      refine Commute.map (f := rep L) ?_
      rw [Commute, SemiconjBy, mul_assoc, ← h1, ← mul_assoc, ← mul_assoc, ← mul_assoc,
        K_neg_mul_K, one_mul, mul_assoc]
  refine ⟨e⁻¹ * c, mul_ne_zero (inv_ne_zero he0) hc0, ?_⟩
  rw [← map_smul]
  refine entriesOf_eq_of_coevContract (ShortProofs.CharacterVariety.Vacuum.coevContract_rMatrix_mul
    hl L) (x := e⁻¹ • rep L (K G q μ)) ?_ fun β => ?_
  · rw [mul_smul_comm]
    exact (congrArg (e⁻¹ • ·) he).trans (by rw [smul_smul, inv_mul_cancel₀ he0, one_smul])
  · have h2 : rep L (Hopf.drinfeldElement ℂ R) = c • rep L (K G q μ) := by
      have h3 := congrArg (rep L (K G q μ) * ·) hc
      simp only [← map_mul, ← mul_assoc, K_mul_K_neg, one_mul, mul_smul_comm, mul_one] at h3
      exact h3
    have h1 (β : Module.End ℂ (Module.Dual ℂ L.obj.V)) :
        LinearMap.trace ℂ L.obj.V (QuantumDModule.coevContract ℂ L.obj.V
          (T * β.lTensor L.obj.V)) = c • LinearMap.trace ℂ _
            (β * Module.Dual.transpose (R := ℂ) (rep L (K G q μ))) := by
      rw [← hT, ← mul_one (QuantumDModule.coevContract ℂ L.obj.V _),
        trace_coevContract_mul _ _ _ fun _ => Commute.one_left _, mul_one, h2, map_smul,
        mul_smul_comm, map_smul]
    have h3 (Y : Module.End ℂ L.obj.V) : quantumTrace μ L (Y * e⁻¹ • rep L (K G q μ)) =
        e⁻¹ • LinearMap.trace ℂ _ Y := by
      change LinearMap.trace ℂ _ (rep L (K G q (-μ)) * (Y * e⁻¹ • rep L (K G q μ))) = _
      rw [LinearMap.trace_mul_comm, mul_smul_comm, smul_mul_assoc, mul_assoc, ← map_mul,
        K_mul_K_neg, map_one, mul_one, map_smul]
    rw [h3, LinearMap.smul_apply, mul_smul]
    exact congrArg (e⁻¹ • ·) ((h1 β).trans (congrArg (c • ·)
      (quantumTrace_dualObj μ L β).symm))

end StatementNotions.SmallHopf

end
