/-
The handle relation of the moduli algebra on the quantum group.
-/
import Canon.Lemmas.GarsideBaxter.Loop.TensorDetect
import Canon.Lemmas.StatementNotions.GenusOne.RMatrixAction

/-!
# The handle relation on the quantum group

Let a Hopf algebra `H` act on the objects of `Rep_q(G)` with an R-matrix, and let an algebra map of
`H` take the double braiding to one loop of a handle.  The handle relation says how the other loop
acts on the values of `H`.

## Main results

* `StatementNotions.GenusOne.IsRMatrixLeg.mul_firstLeg`: the inverse of the other loop, times the
  R-matrix, moves the coproduct to its second factor.
* `StatementNotions.GenusOne.momentMatrix_mul_mul`: the moment map on a torus.
-/

open TensorProduct QuantumGroup ChainFactorization
open Algebra.TensorProduct (includeLeft includeRight)

noncomputable section

set_option maxSynthPendingDepth 3

namespace StatementNotions.GenusOne

section Legs

variable {k E E' H B C : Type*} [CommRing k] [Ring E] [Algebra k E] [Ring E'] [Algebra k E']
  [Ring H] [HopfAlgebra k H] [Ring B] [Algebra k B] [Ring C] [Algebra k C]

/-- The second leg is functorial. -/
theorem secondLeg_secondLeg (f : H →ₐ[k] B) (g : B →ₐ[k] C) (X : E ⊗[k] H) :
    secondLeg E g (secondLeg E f X) = secondLeg E (g.comp f) X :=
  (AlgHom.congr_fun (Algebra.TensorProduct.map_id_comp g f) X).symm

variable {ρ : H →ₐ[k] E} {L L' : E ⊗[k] H}

/-- The coproduct with an object on the second leg of `L`. -/
theorem IsRMatrixOn.firstLeg_lower (h : IsRMatrixOn ρ L L') (ρ' : H →ₐ[k] E') (l : H →ₐ[k] B) :
    secondLeg E ((secondLeg E' l).comp (firstLeg ρ')) L =
      secondLeg E includeRight (secondLeg E l L) * secondLeg E includeLeft (secondLeg E ρ' L) := by
  have h1 : (secondLeg E' l).comp (firstLeg ρ') =
      (Algebra.TensorProduct.map ρ' l).comp (Bialgebra.comulAlgHom k H) := by
    rw [firstLeg, ← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp, AlgHom.id_comp,
      AlgHom.comp_id]
  rw [h1, ← secondLeg_secondLeg, h.comul_lower, map_mul]
  simp only [secondLeg_secondLeg, Algebra.TensorProduct.map_comp_includeLeft]
  congr 2
  exact congrArg _ (AlgHom.ext fun u => by simp)

/-- The coproduct with an object on the second leg of `L'`. -/
theorem IsRMatrixOn.firstLeg_upper (h : IsRMatrixOn ρ L L') (ρ' : H →ₐ[k] E') (l : H →ₐ[k] B) :
    secondLeg E ((secondLeg E' l).comp (firstLeg ρ')) L' =
      secondLeg E includeLeft (secondLeg E ρ' L') *
        secondLeg E includeRight (secondLeg E l L') := by
  have h1 : (secondLeg E' l).comp (firstLeg ρ') =
      (Algebra.TensorProduct.map ρ' l).comp (Bialgebra.comulAlgHom k H) := by
    rw [firstLeg, ← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp, AlgHom.id_comp,
      AlgHom.comp_id]
  rw [h1, ← secondLeg_secondLeg, h.comul_upper, map_mul]
  simp only [secondLeg_secondLeg, Algebra.TensorProduct.map_comp_includeLeft]
  congr 2
  exact congrArg _ (AlgHom.ext fun u => by simp)

/-- An entry of a product with a constant. -/
theorem entriesOf_tmul_mul (T : B) (Y : E ⊗[k] B) (ξ : Module.Dual k E) :
    entriesOf (1 ⊗ₜ T * Y) ξ = T * entriesOf Y ξ ∧
      entriesOf (Y * 1 ⊗ₜ T) ξ = entriesOf Y ξ * T := by
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb =>
    simp only [mul_add, add_mul, map_add, LinearMap.add_apply, ha.1, ha.2, hb.1, hb.2, and_self]
  | tmul e b => simp [entriesOf_tmul]

/-- The double braiding commutes with the coproduct. -/
theorem IsRMatrixOn.commute_firstLeg (h : IsRMatrixOn ρ L L') (u : H) :
    Commute (L' * L) (firstLeg ρ u) := by
  rw [Commute, SemiconjBy, mul_assoc, h.lower_mul, ← mul_assoc, h.upper_mul, mul_assoc]

end Legs

section Join

variable {M N B : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N] [Ring B]
  [Algebra ℂ B]

variable (M N B) in
/-- Legs on two modules as one leg on their tensor product. -/
def joinLegs : Module.End ℂ M ⊗[ℂ] (Module.End ℂ N ⊗[ℂ] B) →ₐ[ℂ] Module.End ℂ (M ⊗[ℂ] N) ⊗[ℂ] B :=
  (Algebra.TensorProduct.map (Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)) (.id ℂ B)).comp
    (Algebra.TensorProduct.assoc ℂ ℂ ℂ (Module.End ℂ M) (Module.End ℂ N) B).symm.toAlgHom

/-- On modules of finite dimension the legs are determined. -/
theorem joinLegs_injective [Module.Finite ℂ M] [Module.Finite ℂ N] :
    Function.Injective (joinLegs M N B) := by
  refine Function.Injective.comp (g := Algebra.TensorProduct.map (Module.endTensorEndAlgHom (R := ℂ)
    (S := ℂ) (A := ℂ)) (.id ℂ B)) ?_ (AlgEquiv.injective _)
  exact Module.Flat.rTensor_preserves_injective_linearMap (M := B)
    (Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)).toLinearMap
    GarsideBaxter.endTensorEndAlgHom_injective

/-- A matrix on the second module. -/
theorem joinLegs_one_tmul (T : Module.End ℂ N ⊗[ℂ] B) :
    joinLegs M N B (1 ⊗ₜ T) = rightFactor M T := by
  induction T using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [tmul_add, map_add, map_add, ha, hb]
  | tmul g b => rfl

/-- A matrix on the first module. -/
theorem joinLegs_includeRight (T : Module.End ℂ M ⊗[ℂ] B) :
    joinLegs M N B (secondLeg _ includeRight T) = leftFactor N T := by
  induction T using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | tmul g b => rfl

/-- A constant matrix. -/
theorem joinLegs_includeLeft (T : Module.End ℂ M ⊗[ℂ] Module.End ℂ N) :
    joinLegs M N B (secondLeg _ includeLeft T) =
      Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ) T ⊗ₜ 1 := by
  induction T using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, add_tmul]
  | tmul g b => rfl

variable (M N B) in
/-- The exchange of the factors. -/
def flipFactors : Module.End ℂ (N ⊗[ℂ] M) ⊗[ℂ] B ≃ₐ[ℂ] Module.End ℂ (M ⊗[ℂ] N) ⊗[ℂ] B :=
  Algebra.TensorProduct.congr ((TensorProduct.comm ℂ N M).conjAlgEquiv ℂ) .refl

/-- The exchange takes the first factor to the second. -/
theorem flipFactors_leftFactor (T : Module.End ℂ N ⊗[ℂ] B) :
    flipFactors M N B (leftFactor M T) = rightFactor M T := by
  induction T using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | tmul g b => exact congrArg (· ⊗ₜ b) (TensorProduct.ext' fun v w => rfl)

/-- The exchange takes the second factor to the first. -/
theorem flipFactors_rightFactor (T : Module.End ℂ M ⊗[ℂ] B) :
    flipFactors M N B (rightFactor N T) = leftFactor N T := by
  induction T using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | tmul g b => exact congrArg (· ⊗ₜ b) (TensorProduct.ext' fun v w => rfl)

end Join

variable {I Λ : Type*} [Fintype I] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {H B : Type*} [Ring H] [HopfAlgebra ℂ H] [Ring B] [Algebra ℂ B]
  {D : RibbonDatum G ℂ q} {ρ : ∀ V : FreeLusztigRep G ℂ q, H →ₐ[ℂ] Module.End ℂ V.obj.V}
  {L L' : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] H}

/-- **The handle relation on the quantum group**: the inverse of one loop of a handle, times the
R-matrix, moves the coproduct to its second factor in the algebra of the other loop. -/
theorem IsRMatrixLeg.mul_firstLeg (hR : IsRMatrixLeg D ρ L L') {Z : Set H}
    (hH : Algebra.adjoin ℂ ({u | ∃ V ξ, entriesOf (L' V * L V) ξ = u} ∪ Z) = ⊤)
    (hZ : ∀ z ∈ Z, ∀ V, firstLeg (ρ V) z = 1 ⊗ₜ z) {g : ℕ} {i : Fin g}
    {π : moduliAlgebra D g →ₐ[ℂ] B} {l : H →ₐ[ℂ] B} (hlZ : ∀ z ∈ Z, ∀ b, Commute (l z) b)
    (hl : ∀ V, secondLeg _ l (L' V * L V) = secondLeg _ π (loopMatrix D g (.b i) V))
    (V : FreeLusztigRep G ℂ q) (u : H) :
    secondLeg _ l (L V) * secondLeg _ π (loopMatrix D g (.aInv i) V) *
        secondLeg _ l (firstLeg (ρ V) u) =
      1 ⊗ₜ l u * (secondLeg _ l (L V) * secondLeg _ π (loopMatrix D g (.aInv i) V)) := by
  set T := secondLeg _ l (L V) * secondLeg _ π (loopMatrix D g (.aInv i) V)
  have hu : u ∈ Algebra.adjoin ℂ ({u | ∃ V ξ, entriesOf (L' V * L V) ξ = u} ∪ Z) := hH ▸ trivial
  induction hu using Algebra.adjoin_induction with
  | algebraMap c =>
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, ← Algebra.commutes]
    exact congrArg (· * T) ((includeRight : B →ₐ[ℂ] Module.End ℂ V.obj.V ⊗[ℂ] B).commutes c).symm
  | add a b _ _ ha hb => rw [map_add, map_add, mul_add, ha, hb, map_add, tmul_add, add_mul]
  | mul a b _ _ ha hb =>
    rw [map_mul, map_mul, ← mul_assoc, ha, mul_assoc, hb, ← mul_assoc, map_mul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  | mem u hu =>
    obtain ⟨W, ξ, rfl⟩ | hu := hu
    · have : Module.Finite ℂ V.obj.V := V.property.1
      have : Module.Finite ℂ W.obj.V := W.property.1
      have key : (1 : Module.End ℂ W.obj.V) ⊗ₜ[ℂ] T *
          secondLeg _ ((secondLeg _ l).comp (firstLeg (ρ V))) (L' W * L W) =
            secondLeg _ includeRight (secondLeg _ l (L' W * L W)) * 1 ⊗ₜ T := by
        let r : Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) ⊗[ℂ] B := rMatrix D V W ⊗ₜ 1
        let r' : Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) ⊗[ℂ] B := rMatrixOp D V W ⊗ₜ 1
        let s : Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) ⊗[ℂ] B := rMatrixInv D V W ⊗ₜ 1
        let X := rightFactor V.obj.V (secondLeg _ l (L' W * L W))
        let A := leftFactor W.obj.V (secondLeg _ π (loopMatrix D g (.aInv i) V))
        let N := leftFactor W.obj.V (secondLeg _ l (L V))
        have ha : A * (r * X * r') = r * X * s * A := by
          have h := congrArg (secondLeg _ π) (SemiconjBy.units_inv_symm_left
            (a := loopUnit D V W (.a i)) (handle_semiconjBy D V W i).2).eq
          have h1 : secondLeg _ π (loopUnit D V W (.a i))⁻¹.val = A := map_leftFactor π _
          have h2 (f : Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V)) :
              secondLeg _ π (f ⊗ₜ 1) = f ⊗ₜ[ℂ] (1 : B) := congrArg (f ⊗ₜ ·) (map_one π)
          have h3 : rightFactor V.obj.V (secondLeg _ π (loopMatrix D g (.b i) W)) = X := by
            rw [← hl W]
          simp only [map_mul, crossed, pushed, map_rightFactor, h1, rUnit, rOpUnit, Units.inv_mk,
            scalarMatrix, h2, h3] at h
          exact h
        have hb : N * (r * X * s) = X * N := by
          have h1 (Y : Module.End ℂ V.obj.V ⊗[ℂ] H) : Commute (1 ⊗ₜ secondLeg _ l (L' W * L W))
              (secondLeg _ ((secondLeg _ l).comp (firstLeg (ρ W))) Y) := by
            induction Y using TensorProduct.induction_on with
            | zero => rw [map_zero]; exact .zero_right _
            | add a b ha hb => rw [map_add]; exact ha.add_right hb
            | tmul x u =>
              have h := congrArg (x ⊗ₜ[ℂ] secondLeg _ l ·)
                ((hR.isRMatrixOn W).commute_firstLeg u).eq
              simpa [Commute, SemiconjBy] using h
          have h2 := (h1 (L V)).map (joinLegs V.obj.V W.obj.V B)
          rw [(hR.isRMatrixOn V).firstLeg_lower, map_mul (joinLegs _ _ B), joinLegs_one_tmul,
            joinLegs_includeRight, joinLegs_includeLeft, hR.act_lower] at h2
          replace h2 : X * (N * r) = N * r * X := h2.eq
          have h3 : r * s = 1 := by
            simp [r, s, ← Algebra.TensorProduct.one_def]
          rw [← mul_assoc, ← mul_assoc, ← h2, mul_assoc, mul_assoc, h3, mul_one]
        refine joinLegs_injective ((flipFactors V.obj.V W.obj.V B).injective ?_)
        simp only [map_mul, (hR.isRMatrixOn W).firstLeg_lower, (hR.isRMatrixOn W).firstLeg_upper,
          joinLegs_one_tmul, joinLegs_includeRight, joinLegs_includeLeft, hR.act_lower,
          hR.act_upper, flipFactors_leftFactor, flipFactors_rightFactor]
        have h4 : flipFactors V.obj.V W.obj.V B (rMatrixOp D W V ⊗ₜ 1) = r :=
          congrArg (· ⊗ₜ 1) (TensorProduct.ext' fun v w => by
            simp [rMatrixOp, LinearEquiv.conjAlgEquiv_apply])
        have h5 : flipFactors V.obj.V W.obj.V B (rMatrix D W V ⊗ₜ 1) = r' :=
          congrArg (· ⊗ₜ 1) (TensorProduct.ext' fun v w => by
            simp [rMatrixOp, LinearEquiv.conjAlgEquiv_apply])
        have h6 : leftFactor W.obj.V T = N * A := map_mul _ _ _
        have h7 : rightFactor V.obj.V (secondLeg _ l (L' W)) *
            rightFactor V.obj.V (secondLeg _ l (L W)) = X := by
          rw [← map_mul, ← map_mul]
        rw [h4, h5, h6, ← mul_assoc (r * _), mul_assoc r, h7, mul_assoc N, ha, ← mul_assoc N, hb,
          mul_assoc]
      have h1 := congrArg (entriesOf · ξ) key
      simp only [(entriesOf_tmul_mul _ _ _).1, (entriesOf_tmul_mul _ _ _).2, entriesOf_map] at h1
      exact h1
    · rw [hZ u hu, Algebra.TensorProduct.map_tmul, map_one]
      induction T using TensorProduct.induction_on with
      | zero => rw [zero_mul, mul_zero]
      | add a b ha hb => rw [add_mul, ha, hb, mul_add]
      | tmul x b =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
          one_mul, (hlZ u hu b).eq]

/-- The moment map on a torus with the inverse of one loop. -/
theorem momentMatrix_mul_mul (D : RibbonDatum G ℂ q) (V : FreeLusztigRep G ℂ q) :
    momentMatrix D 1 V * loopMatrix D 1 (.aInv 0) V * loopMatrix D 1 (.b 0) V =
      twistSqInv D V ⊗ₜ 1 * loopMatrix D 1 (.b 0) V * loopMatrix D 1 (.aInv 0) V := by
  have h1 : loopMatrix D 1 (.a 0) V * loopMatrix D 1 (.aInv 0) V = 1 :=
    loopMatrix_mul_loopMatrix_inv (.a 0) V
  have h2 : loopMatrix D 1 (.bInv 0) V * loopMatrix D 1 (.b 0) V = 1 :=
    loopMatrix_inv_mul_loopMatrix (.b 0) V
  have h3 : momentMatrix D 1 V = handleMatrix D 1 0 V := by simp [momentMatrix]
  rw [h3, handleMatrix, mul_assoc _ (loopMatrix D 1 (.a 0) V), h1, mul_one, mul_assoc, h2, mul_one]

end StatementNotions.GenusOne

end
