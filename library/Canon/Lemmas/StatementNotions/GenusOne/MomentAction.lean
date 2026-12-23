/-
The action of a quantum group through the moment map.
-/
import Canon.Lemmas.ChainFactorization.CharacterVariety.BoundaryCommutation
import Canon.Lemmas.StatementNotions.GenusOne.RMatrixAction

/-!
# The moment map on the quantum group

Over an algebra map of the moduli algebra let the boundary matrices be the values of an algebra map
`m` of the quantum group on the monodromy `R₂₁ R`.  The moment map equation then says that the
matrices of the loops are invariant under the quantum group, which acts on their entries through
`m`.

## Main results

* `StatementNotions.GenusOne.IsRMatrixOn.commute_entriesOf`: what commutes with the monodromy between
  the R-matrices commutes with the coproducts of its entries.
* `StatementNotions.GenusOne.IsRMatrixLeg.commute_loopMatrix`: the matrices of the loops are
  invariant.
-/

open TensorProduct QuantumGroup ChainFactorization
open Algebra.TensorProduct (includeLeft includeRight)

noncomputable section

namespace StatementNotions.GenusOne

section Factors

variable {k H B P W : Type*} [Field k] [Ring H] [HopfAlgebra k H] [Ring B] [Algebra k B]
  [AddCommGroup P] [Module k P] [Module.Finite k P] [AddCommGroup W] [Module k W]
  [Module.Finite k W]

variable (k P W B) in
/-- The matrices on `P` with values in matrices on `W` are matrices on `P ⊗ W`. -/
theorem exists_joinFactors :
    ∃ J : Module.End k P ⊗[k] (Module.End k W ⊗[k] B) →ₐ[k] Module.End k (P ⊗[k] W) ⊗[k] B,
      Function.Injective J ∧ (∀ X, J (1 ⊗ₜ X) = rightFactor P X) ∧
        (∀ Y, J (secondLeg _ includeRight Y) = leftFactor W Y) ∧
          ∀ Z, J (secondLeg _ includeLeft Z) =
            Module.endTensorEndAlgHom (R := k) (S := k) (A := k) Z ⊗ₜ 1 := by
  let τ : Module.End k P ⊗[k] Module.End k W →ₐ[k] Module.End k (P ⊗[k] W) :=
    Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
  have hτ : Function.Injective τ := by
    have h1 : τ.toLinearMap = (homTensorHomEquiv k P W P W).toLinearMap :=
      TensorProduct.ext' fun f g => by simp [τ]; rfl
    exact fun x y h => (homTensorHomEquiv k P W P W).injective
      ((LinearMap.congr_fun h1 x).symm.trans (h.trans (LinearMap.congr_fun h1 y)))
  refine ⟨(Algebra.TensorProduct.map τ (AlgHom.id k B)).comp
    (Algebra.TensorProduct.assoc k k k (Module.End k P) (Module.End k W) B).symm.toAlgHom,
    (Module.Flat.rTensor_preserves_injective_linearMap (M := B) τ.toLinearMap hτ).comp
      (Algebra.TensorProduct.assoc k k k (Module.End k P) (Module.End k W) B).symm.injective,
    fun X => ?_, fun Y => ?_, fun Z => ?_⟩
  · induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul w b => rfl
    | add x y hx hy => rw [tmul_add, map_add, map_add, hx, hy]
  · induction Y using TensorProduct.induction_on with
    | zero => simp
    | tmul w b => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  · induction Z using TensorProduct.induction_on with
    | zero => simp
    | tmul w b => rfl
    | add x y hx hy => simp only [map_add, add_tmul, hx, hy]

/-- **What commutes with the monodromy** between the R-matrices commutes with the coproducts of its
entries. -/
theorem IsRMatrixOn.commute_entriesOf {ρ : H →ₐ[k] Module.End k P} {L L' : Module.End k P ⊗[k] H}
    (h : IsRMatrixOn ρ L L') (σ : H →ₐ[k] Module.End k W) (m : H →ₐ[k] B)
    {X : Module.End k W ⊗[k] B}
    (hX : Commute (rightFactor P X)
      (Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (secondLeg _ σ L') ⊗ₜ 1 *
        leftFactor W (secondLeg _ m (L' * L)) *
          Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (secondLeg _ σ L) ⊗ₜ 1))
    (ξ : Module.Dual k (Module.End k P)) :
    Commute X (secondLeg _ m (firstLeg σ (entriesOf (L' * L) ξ))) := by
  obtain ⟨J, hJ, hJ1, hJ2, hJ3⟩ := exists_joinFactors k B P W
  let f : H ⊗[k] H →ₐ[k] Module.End k W ⊗[k] B := Algebra.TensorProduct.map σ m
  have hf : f.comp includeLeft = includeLeft.comp σ := Algebra.TensorProduct.map_comp_includeLeft ..
  have hf' : f.comp includeRight = includeRight.comp m :=
    Algebra.TensorProduct.map_comp_includeRight ..
  have hF (u : H) : secondLeg _ m (firstLeg σ u) = f (Bialgebra.comulAlgHom k H u) := by
    rw [firstLeg, AlgHom.comp_apply, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp]
    rfl
  have h1 (g : H →ₐ[k] H ⊗[k] H) (x) : secondLeg (Module.End k P) f (secondLeg _ g x) =
      secondLeg _ (f.comp g) x := by
    rw [secondLeg, secondLeg, secondLeg, Algebra.TensorProduct.map_id_comp]
    rfl
  have h2 : Commute (1 ⊗ₜ X) (secondLeg (Module.End k P) (f.comp (Bialgebra.comulAlgHom k H))
      (L' * L)) := by
    have h3 (Z) : J (secondLeg _ (includeLeft.comp σ) Z) = Module.endTensorEndAlgHom (R := k)
        (S := k) (A := k) (secondLeg _ σ Z) ⊗ₜ 1 := by
      rw [← hJ3, secondLeg, Algebra.TensorProduct.map_id_comp]
      rfl
    have h4 (Z) : J (secondLeg _ (includeRight.comp m) Z) = leftFactor W (secondLeg _ m Z) := by
      rw [← hJ2, secondLeg, Algebra.TensorProduct.map_id_comp]
      rfl
    refine Commute.of_map hJ ?_
    rw [← h1, map_mul, h.comul_lower, h.comul_upper]
    simp only [map_mul, h1, hf, hf', h3, h4, hJ1, mul_assoc] at hX ⊢
    exact hX
  have h3 := congrArg (entriesOf · ξ) h2.eq
  simp only [entriesOf_scalar_mul, entriesOf_map] at h3
  rw [hF]
  exact h3

end Factors

variable {I Λ : Type*} [Fintype I] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {H B : Type*} [Ring H] [HopfAlgebra ℂ H] [Ring B] [Algebra ℂ B]
  {D : RibbonDatum G ℂ q} {ρ : ∀ V : FreeLusztigRep G ℂ q, H →ₐ[ℂ] Module.End ℂ V.obj.V}
  {L L' : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] H}

/-- **The moment map on the quantum group**: through it the quantum group acts on the matrices of
the loops as it acts on the objects. -/
theorem IsRMatrixLeg.commute_loopMatrix (hR : IsRMatrixLeg D ρ L L') {Z : Set H}
    (hH : Algebra.adjoin ℂ ({u | ∃ V ξ, entriesOf (L' V * L V) ξ = u} ∪ Z) = ⊤)
    (hZ : ∀ z ∈ Z, ∀ V, firstLeg (ρ V) z = 1 ⊗ₜ z) {g : ℕ} {π : moduliAlgebra D g →ₐ[ℂ] B}
    {m : H →ₐ[ℂ] B} (hmZ : ∀ z ∈ Z, ∀ b, Commute (m z) b)
    (hm : ∀ V, secondLeg _ m (L' V * L V) = secondLeg _ π (momentMatrix D g V)) (γ : SurfaceLoop g)
    (V : FreeLusztigRep G ℂ q) (u : H) :
    Commute (secondLeg _ π (loopMatrix D g γ V)) (secondLeg _ m (firstLeg (ρ V) u)) := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  have h1 : Algebra.adjoin ℂ ({u | ∃ V ξ, entriesOf (L' V * L V) ξ = u} ∪ Z) ≤
      (Subalgebra.centralizer ℂ {secondLeg _ π (loopMatrix D g γ V)}).comap
        ((secondLeg _ m).comp (firstLeg (ρ V))) := by
    refine Algebra.adjoin_le ?_
    rintro u (⟨P, ξ, rfl⟩ | hu) <;> rintro _ rfl
    · have : Module.Finite ℂ P.obj.V := P.property.1
      refine (hR.isRMatrixOn P).commute_entriesOf (ρ V) m ?_ ξ
      rw [hR.act_upper, hR.act_lower, hm]
      exact commute_rightFactor_loopMatrix π P V γ
    · change _ * secondLeg _ m (firstLeg (ρ V) u) = secondLeg _ m (firstLeg (ρ V) u) * _
      rw [hZ u hu V, Algebra.TensorProduct.map_tmul]
      generalize secondLeg _ π (loopMatrix D g γ V) = X
      induction X using TensorProduct.induction_on with
      | zero => simp
      | tmul w b => simp [(hmZ u hu b).eq]
      | add x y hx hy => rw [mul_add, add_mul, hx, hy]
  exact h1 (hH ▸ Algebra.mem_top (x := u)) _ rfl

end StatementNotions.GenusOne

end
