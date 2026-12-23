/-
The integral of the quotient of two copies of a loop is a Casimir element.
-/
import Canon.Lemmas.StatementNotions.SmallHopf.RMatrix
import Canon.Lemmas.StatementNotions.TwistedTrace.Balanced
import Canon.Lemmas.StatementNotions.TwistedTrace.Fibre

/-!
# The Casimir element of a loop over a point

Two commuting copies of the matrices of a loop over a point of the classical group differ by an
element of the small quantum group.  The integral of this element is a Casimir element of the
algebra of the loop.

## Main results

* `StatementNotions.TwistedTrace.IsFibre.tmul_mul_eq_mul_tmul`: the Casimir element.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization
open ChainFactorization.ClassicalCharacterVariety
open FurtherTheory.CharacterVariety ShortProofs.CharacterVariety.Model StatementNotions.SmallHopf

noncomputable section

namespace StatementNotions.TwistedTrace

section Matrices

variable {k H B P W : Type*} [Field k] [Ring H] [HopfAlgebra k H] [Ring B] [Algebra k B]
  [AddCommGroup P] [Module k P] [Module.Finite k P] [AddCommGroup W] [Module k W]
  [Module.Finite k W] {ρ : H →ₐ[k] Module.End k P}

/-- The relation of a quotient of two fused elements holds if it does for the matrices of the first
leg on a faithful representation. -/
theorem balance_of_matrices (hρ : Function.Injective ρ) (σ : H →ₐ[k] Module.End k W)
    {R : H ⊗[k] H} {n : H ⊗[k] B} {x x' : Module.End k W ⊗[k] B}
    (h : Slot.sc B (pairRep ρ σ R) * rightFactor P x *
        Algebra.TensorProduct.map (Hopf.tensorRep ρ σ) (AlgHom.id k B) n =
      leftFactor W (Algebra.TensorProduct.map ρ (AlgHom.id k B) n) * Slot.sc B (pairRep ρ σ R) *
        rightFactor P x') :
    Algebra.TensorProduct.map (AlgHom.id k H)
          (Algebra.TensorProduct.includeLeft.comp σ : H →ₐ[k] Module.End k W ⊗[k] B) R *
        ((1 : H) ⊗ₜ[k] x) *
        Algebra.TensorProduct.map (AlgHom.id k H) (Algebra.TensorProduct.map σ (AlgHom.id k B))
          (Algebra.TensorProduct.assoc k k k H H B
            (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k B) n)) =
      Algebra.TensorProduct.map (AlgHom.id k H)
          (Algebra.TensorProduct.includeRight : B →ₐ[k] Module.End k W ⊗[k] B) n *
        Algebra.TensorProduct.map (AlgHom.id k H)
          (Algebra.TensorProduct.includeLeft.comp σ : H →ₐ[k] Module.End k W ⊗[k] B) R *
        ((1 : H) ⊗ₜ[k] x') := by
  let e : Module.End k P ⊗[k] Module.End k W →ₐ[k] Module.End k (P ⊗[k] W) :=
    Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
  let a := (Algebra.TensorProduct.assoc k k k (Module.End k P) (Module.End k W) B).symm
  let Φ : H ⊗[k] (Module.End k W ⊗[k] B) →ₐ[k] Module.End k (P ⊗[k] W) ⊗[k] B :=
    (Algebra.TensorProduct.map e (AlgHom.id k B)).comp
      (a.toAlgHom.comp (Algebra.TensorProduct.map ρ (AlgHom.id k (Module.End k W ⊗[k] B))))
  have he : Function.Injective e := fun y z hyz => (endTensor k P W).injective
    ((endTensorEndAlgHom_eq y).symm.trans (hyz.trans (endTensorEndAlgHom_eq z)))
  have hΦ : Function.Injective Φ :=
    (Module.Flat.rTensor_preserves_injective_linearMap (M := B) e.toLinearMap he).comp
      (a.injective.comp (Module.Flat.rTensor_preserves_injective_linearMap
        (M := Module.End k W ⊗[k] B) ρ.toLinearMap hρ))
  have h1 (y : H ⊗[k] H) : Φ (Algebra.TensorProduct.map (AlgHom.id k H)
      (Algebra.TensorProduct.includeLeft.comp σ) y) = Slot.sc B (pairRep ρ σ y) := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul s t => rfl
    | add s t hs ht => simp only [map_add, hs, ht]
  have h2 (y : Module.End k W ⊗[k] B) : Φ ((1 : H) ⊗ₜ[k] y) = rightFactor P y := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul s t =>
      change e (ρ 1 ⊗ₜ[k] s) ⊗ₜ[k] t = s.lTensor P ⊗ₜ[k] t
      rw [map_one]
      exact congrArg (· ⊗ₜ[k] t) (TensorProduct.ext' fun u v => rfl)
    | add s t hs ht => simp only [tmul_add, map_add, hs, ht]
  have h3 (y : H ⊗[k] B) : Φ (Algebra.TensorProduct.map (AlgHom.id k H)
      Algebra.TensorProduct.includeRight y) =
        leftFactor W (Algebra.TensorProduct.map ρ (AlgHom.id k B) y) := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul s t => exact congrArg (· ⊗ₜ[k] t) (TensorProduct.ext' fun u v => rfl)
    | add s t hs ht => simp only [map_add, hs, ht]
  have h4 (y : (H ⊗[k] H) ⊗[k] B) : Φ (Algebra.TensorProduct.map (AlgHom.id k H)
      (Algebra.TensorProduct.map σ (AlgHom.id k B)) (Algebra.TensorProduct.assoc k k k H H B y)) =
        Algebra.TensorProduct.map (pairRep ρ σ) (AlgHom.id k B) y := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul s t =>
      induction s using TensorProduct.induction_on with
      | zero => simp
      | tmul u v => rfl
      | add u v hu hv => simp only [add_tmul, map_add, hu, hv]
    | add s t hs ht => simp only [map_add, hs, ht]
  have h5 : Algebra.TensorProduct.map (pairRep ρ σ) (AlgHom.id k B)
      (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k B) n) =
        Algebra.TensorProduct.map (Hopf.tensorRep ρ σ) (AlgHom.id k B) n := by
    rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.id_comp]
    rfl
  refine hΦ ?_
  rw [map_mul, map_mul, map_mul, map_mul, h1, h2, h2, h3, h4, h5]
  exact h

/-- The integral of a quotient of two fused elements balances them: it is enough to have the fusion
of the matrices on a faithful representation. -/
theorem mul_tmul_apply_eq_of_matrices (hρ : Function.Injective ρ) (σ : H →ₐ[k] Module.End k W)
    {R : H ⊗[k] H} (hR : Hopf.IsUniversalRMatrix k R) {l : H →ₗ[k] k}
    (hl : Hopf.IsRightIntegralOn k l)
    (hl' : ∀ x y, l (x * y) = l (HopfAlgebra.antipode k (HopfAlgebra.antipode k y) * x))
    {n : H ⊗[k] B} {x x' : Module.End k W ⊗[k] B}
    (h : Slot.sc B (pairRep ρ σ R) * rightFactor P x *
        Algebra.TensorProduct.map (Hopf.tensorRep ρ σ) (AlgHom.id k B) n =
      leftFactor W (Algebra.TensorProduct.map ρ (AlgHom.id k B) n) * Slot.sc B (pairRep ρ σ R) *
        rightFactor P x') :
    x * ((1 : Module.End k W) ⊗ₜ[k] TensorProduct.lid k B (l.rTensor B n)) =
      ((1 : Module.End k W) ⊗ₜ[k] TensorProduct.lid k B (l.rTensor B n)) * x' :=
  mul_tmul_apply_eq hR hl hl' σ (balance_of_matrices hρ σ h)

end Matrices

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} [hq : Fact (G.IsFrobeniusOrder q)]

section Families

variable {B : Type*} [Ring B] [Algebra ℂ B]
  {Y Z : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] B} {n : SmallHopf G q ⊗[ℂ] B}

omit hq in
/-- The fusion of the quotient of two loop families. -/
theorem fusion_quotient (hY : IsLoopFamily (rFamily D) Y) (hZ : IsLoopFamily (rFamily D) Z)
    (hn : ∀ V, Y V * Algebra.TensorProduct.map (rep V) (AlgHom.id ℂ B) n = Z V)
    (V W : FreeLusztigRep G ℂ q) :
    Slot.sc B (rFamily D V W).1 * rightFactor V.obj.V (Y W) *
        Algebra.TensorProduct.map (Hopf.tensorRep (rep V) (rep W)) (AlgHom.id ℂ B) n =
      leftFactor W.obj.V (Algebra.TensorProduct.map (rep V) (AlgHom.id ℂ B) n) *
        Slot.sc B (rFamily D V W).1 * rightFactor V.obj.V (Z W) := by
  obtain ⟨u, hu⟩ := hY.isUnit (isRMatrixFamily_rFamily D) V
  refine (Units.map (leftFactor W.obj.V).toMonoidHom u).isUnit.mul_right_inj.1 ?_
  change leftFactor W.obj.V u.val * _ = leftFactor W.obj.V u.val * _
  rw [hu]
  have h := hn (V ⊗ W)
  rw [← mul_assoc, ← mul_assoc, ← hY.fusion, ← mul_assoc, ← mul_assoc, ← map_mul, hn, ← hZ.fusion,
    ← rep_tensorObj, mul_assoc]
  exact congrArg _ h

/-- The integral of the quotient of two loop families carries one to the other. -/
theorem mul_tmul_integral (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
    {l : SmallHopf G q →ₗ[ℂ] ℂ} (hl : Hopf.IsRightIntegralOn ℂ l)
    (hl' : ∀ x y, l (x * y) = l (HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ y) * x))
    (hY : IsLoopFamily (rFamily D) Y) (hZ : IsLoopFamily (rFamily D) Z)
    (hn : ∀ V, Y V * Algebra.TensorProduct.map (rep V) (AlgHom.id ℂ B) n = Z V)
    (W : FreeLusztigRep G ℂ q) :
    Y W * ((1 : Module.End ℂ W.obj.V) ⊗ₜ[ℂ] TensorProduct.lid ℂ B (l.rTensor B n)) =
      ((1 : Module.End ℂ W.obj.V) ⊗ₜ[ℂ] TensorProduct.lid ℂ B (l.rTensor B n)) * Z W := by
  obtain ⟨R, hR⟩ := exists_forall_map_eq_rMatrix (D := D) hD
  obtain ⟨P, hP⟩ := exists_injective_rep hq.1
  refine mul_tmul_apply_eq_of_matrices hP (rep W) (isUniversalRMatrix hR) hl hl' ?_
  rw [show pairRep (rep P) (rep W) R = (rFamily D P W).1 from hR P W]
  exact fusion_quotient hY hZ hn P W

end Families

namespace IsFibre

variable {π : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] ℂ} {C : Type*} [Ring C] [Algebra ℂ C]
  {X : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] C} (hX : IsFibre D π X)

include hX

/-- **The Casimir element**: the integral of the quotient of two copies of the loop moves the
elements of the algebra from the first factor to the second. -/
theorem tmul_mul_eq_mul_tmul (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
    {l : SmallHopf G q →ₗ[ℂ] ℂ} (hl : Hopf.IsRightIntegralOn ℂ l)
    (hl' : ∀ x y, l (x * y) = l (HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ y) * x))
    {n : SmallHopf G q ⊗[ℂ] (C ⊗[ℂ] C)} (hn : ∀ V,
      Algebra.TensorProduct.map (AlgHom.id ℂ _) Algebra.TensorProduct.includeLeft (X V) *
          Algebra.TensorProduct.map (rep V) (AlgHom.id ℂ (C ⊗[ℂ] C)) n =
        Algebra.TensorProduct.map (AlgHom.id ℂ _) Algebra.TensorProduct.includeRight (X V))
    (c : C) : (c ⊗ₜ[ℂ] 1) * TensorProduct.lid ℂ _ (l.rTensor (C ⊗[ℂ] C) n) =
      TensorProduct.lid ℂ _ (l.rTensor (C ⊗[ℂ] C) n) * (1 ⊗ₜ[ℂ] c) := by
  set K := TensorProduct.lid ℂ _ (l.rTensor (C ⊗[ℂ] C) n)
  have hc : c ∈ ⨆ V, LinearMap.range (entriesOf (X V)) := hX.iSup_range ▸ Submodule.mem_top
  induction hc using Submodule.iSup_induction' with
  | zero => simp
  | add x y _ _ hx hy => rw [add_tmul, tmul_add, add_mul, mul_add, hx, hy]
  | mem W x hx =>
    obtain ⟨ξ, rfl⟩ := hx
    have h := mul_tmul_integral hD hl hl' (FurtherNotions.ModuliAlgebra.isLoopFamily_onEntries
      (Algebra.TensorProduct.includeLeft (S := ℂ) : C →ₐ[ℂ] C ⊗[ℂ] C) hX.isLoopFamily)
      (FurtherNotions.ModuliAlgebra.isLoopFamily_onEntries
        (Algebra.TensorProduct.includeRight : C →ₐ[ℂ] C ⊗[ℂ] C) hX.isLoopFamily) hn W
    have h1 (m : Module.End ℂ W.obj.V ⊗[ℂ] C) : entriesOf (Algebra.TensorProduct.map
        (AlgHom.id ℂ _) (Algebra.TensorProduct.includeLeft (S := ℂ) : C →ₐ[ℂ] C ⊗[ℂ] C) m *
          (1 ⊗ₜ[ℂ] K)) ξ = (entriesOf m ξ ⊗ₜ[ℂ] 1) * K := by
      induction m using TensorProduct.induction_on with
      | zero => simp
      | tmul e a => simp [entriesOf_tmul, ← smul_tmul']
      | add s t hs ht => simp only [map_add, add_mul, LinearMap.add_apply, hs, ht, add_tmul]
    have h2 (m : Module.End ℂ W.obj.V ⊗[ℂ] C) : entriesOf ((1 ⊗ₜ[ℂ] K) *
        Algebra.TensorProduct.map (AlgHom.id ℂ _)
          (Algebra.TensorProduct.includeRight : C →ₐ[ℂ] C ⊗[ℂ] C) m) ξ =
            K * (1 ⊗ₜ[ℂ] entriesOf m ξ) := by
      induction m using TensorProduct.induction_on with
      | zero => simp
      | tmul e a => simp [entriesOf_tmul]
      | add s t hs ht => simp only [map_add, mul_add, LinearMap.add_apply, hs, ht, tmul_add]
    rw [← h1, ← h2]
    exact congrArg (fun m => entriesOf m ξ) h

end IsFibre

end StatementNotions.TwistedTrace

end
