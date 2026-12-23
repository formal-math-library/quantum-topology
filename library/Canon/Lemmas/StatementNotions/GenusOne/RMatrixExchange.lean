/-
The exchange law of the R-matrix with one leg in a Hopf algebra.
-/
import Canon.Lemmas.ChainFactorization.CharacterVariety.RMatrixFamily
import Canon.Lemmas.StatementNotions.GenusOne.RMatrixAction

/-!
# The exchange law of the R-matrix with one leg in a Hopf algebra

The matrix `L` of `R` on `V` exchanges the two coproducts with a leg on `V`.  Their values on the
second leg of the matrix `L'` of `R₂₁` on `W` are the products of `L'` with the R-matrix of `V` and
`W`, in the two orders, so `L R L' = L' R L` on `V ⊗ W`.

## Main results

* `StatementNotions.GenusOne.IsRMatrixLeg.exchange`: the exchange law.
-/

open TensorProduct QuantumGroup ChainFactorization
open Algebra.TensorProduct (includeLeft includeRight)

noncomputable section

namespace StatementNotions.GenusOne

section Legs

variable {k : Type*} [CommRing k]

/-- The endomorphisms of `W` commute with the matrices on `V`. -/
theorem commute_sc_leftFactor {H V W : Type*} [Ring H] [Algebra k H] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (a : Module.End k W) (t : Module.End k V ⊗[k] H) :
    Commute ((Slot.sc H).comp (Module.End.lTensorAlgHom k W V) a) (leftFactor W t) := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Commute.zero_right _
  | add x y hx hy => rw [map_add]; exact hx.add_right hy
  | tmul c b =>
    refine (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans (Eq.trans ?_
      (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).symm)
    refine congrArg₂ (· ⊗ₜ ·) ?_ ((one_mul b).trans (mul_one b).symm)
    exact TensorProduct.ext' fun v w => rfl

/-- The endomorphisms of `W` and the matrices on `V`, as matrices on `V ⊗ W`. -/
def threeLegs (H V W : Type*) [Ring H] [Algebra k H] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] :
    Module.End k W ⊗[k] (Module.End k V ⊗[k] H) →ₐ[k] Module.End k (V ⊗[k] W) ⊗[k] H :=
  Algebra.TensorProduct.lift ((Slot.sc H).comp (Module.End.lTensorAlgHom k W V)) (leftFactor W)
    commute_sc_leftFactor

variable {H V W : Type*} [Ring H] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The value on a pure tensor. -/
theorem threeLegs_tmul [Algebra k H] (a : Module.End k W) (b : Module.End k V) (u : H) :
    threeLegs H V W (a ⊗ₜ (b ⊗ₜ u)) = TensorProduct.map b a ⊗ₜ u := by
  refine (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans
    ((Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans (congrArg₂ (· ⊗ₜ ·) ?_ (one_mul u)))
  exact TensorProduct.ext' fun v w => rfl

variable [HopfAlgebra k H] {ρ : H →ₐ[k] Module.End k V}

/-- The legs of `L'`, the first one of the coproduct on `V`. -/
theorem threeLegs_includeLeft (t : Module.End k W ⊗[k] H) :
    threeLegs H V W (secondLeg _ (Algebra.TensorProduct.map ρ (.id k H))
        (secondLeg _ includeLeft t)) =
      Slot.sc H ((TensorProduct.comm k W V).conjAlgEquiv k
        (Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (secondLeg _ ρ t))) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a u =>
    refine (threeLegs_tmul a (ρ u) 1).trans (congrArg (· ⊗ₜ 1) ?_)
    exact TensorProduct.ext' fun v w => rfl

/-- The legs of `L'`, the second one of the coproduct in `H`. -/
theorem threeLegs_includeRight (t : Module.End k W ⊗[k] H) :
    threeLegs H V W (secondLeg _ (Algebra.TensorProduct.map ρ (.id k H))
        (secondLeg _ includeRight t)) = rightFactor V t := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a u =>
    refine (threeLegs_tmul a (ρ 1) u).trans (congrArg (· ⊗ₜ u) ?_)
    rw [map_one]
    rfl

/-- A composition on the second leg. -/
theorem secondLeg_comp {E A B C : Type*} [Ring E] [Algebra k E] [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] [Ring C] [Algebra k C] (f : B →ₐ[k] C) (g : A →ₐ[k] B) (t : E ⊗[k] A) :
    secondLeg E (f.comp g) t = secondLeg E f (secondLeg E g t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a u => rfl

variable {L' : Module.End k W ⊗[k] H}
  (hL' : secondLeg _ (Bialgebra.comulAlgHom k H) L' =
    secondLeg _ includeLeft L' * secondLeg _ includeRight L')

include hL'

/-- The coproduct with a leg on `V`, in the second leg of `L'`. -/
theorem threeLegs_firstLeg : threeLegs H V W (secondLeg _ (firstLeg ρ) L') =
    Slot.sc H ((TensorProduct.comm k W V).conjAlgEquiv k
        (Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (secondLeg _ ρ L'))) *
      rightFactor V L' := by
  rw [firstLeg, secondLeg_comp, hL', map_mul, map_mul, threeLegs_includeLeft,
    threeLegs_includeRight]

/-- The opposite coproduct with a leg on `V`, in the second leg of `L'`. -/
theorem threeLegs_firstLegOp : threeLegs H V W (secondLeg _ (firstLegOp ρ) L') =
    rightFactor V L' * Slot.sc H ((TensorProduct.comm k W V).conjAlgEquiv k
        (Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (secondLeg _ ρ L'))) := by
  have h1 : (Algebra.TensorProduct.comm k H H).toAlgHom.comp includeLeft = includeRight :=
    AlgHom.ext fun u => rfl
  have h2 : (Algebra.TensorProduct.comm k H H).toAlgHom.comp includeRight = includeLeft :=
    AlgHom.ext fun u => rfl
  rw [firstLegOp, secondLeg_comp, secondLeg_comp, hL', map_mul, ← secondLeg_comp, ← secondLeg_comp,
    h1, h2, map_mul, map_mul, threeLegs_includeLeft, threeLegs_includeRight]

/-- **The exchange of the matrices of two objects**, from the laws of one and the coproduct of the
other. -/
theorem exchange_of_comul {L : Module.End k V ⊗[k] H}
    (hL : ∀ u, L * firstLeg ρ u = firstLegOp ρ u * L) :
    leftFactor W L * Slot.sc H ((TensorProduct.comm k W V).conjAlgEquiv k
        (Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (secondLeg _ ρ L'))) *
        rightFactor V L' =
      rightFactor V L' * Slot.sc H ((TensorProduct.comm k W V).conjAlgEquiv k
        (Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (secondLeg _ ρ L'))) *
        leftFactor W L := by
  have h (t : Module.End k W ⊗[k] H) :
      leftFactor W L * threeLegs H V W (secondLeg _ (firstLeg ρ) t) =
        threeLegs H V W (secondLeg _ (firstLegOp ρ) t) * leftFactor W L := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero, mul_zero, zero_mul]
    | add x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]
    | tmul a u =>
      have h1 (x : Module.End k V ⊗[k] H) : threeLegs H V W (a ⊗ₜ x) =
          (Slot.sc H).comp (Module.End.lTensorAlgHom k W V) a * leftFactor W x :=
        Algebra.TensorProduct.lift_tmul _ _ _ _ _
      have h2 (f : H →ₐ[k] Module.End k V ⊗[k] H) : secondLeg (Module.End k W) f (a ⊗ₜ u) =
        a ⊗ₜ f u := rfl
      rw [h2, h2, h1, h1, ← mul_assoc, ← (commute_sc_leftFactor a L).eq, mul_assoc, ← map_mul, hL,
        map_mul, mul_assoc]
  rw [mul_assoc, ← threeLegs_firstLeg hL', h, threeLegs_firstLegOp hL']

end Legs

variable {I Λ : Type*} [Fintype I] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {H : Type*} [Ring H] [HopfAlgebra ℂ H] {D : RibbonDatum G ℂ q}
  {ρ : ∀ V : FreeLusztigRep G ℂ q, H →ₐ[ℂ] Module.End ℂ V.obj.V}
  {L L' : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] H}

/-- **The exchange of the matrices of `R` and `R₂₁` on two objects.** -/
theorem IsRMatrixLeg.exchange (h : IsRMatrixLeg D ρ L L') (V W : FreeLusztigRep G ℂ q) :
    leftFactor W.obj.V (L V) * Slot.sc H (rFamily D V W).1 * rightFactor V.obj.V (L' W) =
      rightFactor V.obj.V (L' W) * Slot.sc H (rFamily D V W).1 * leftFactor W.obj.V (L V) := by
  have h1 := exchange_of_comul (ρ := ρ V) (h.isRMatrixOn W).comul_upper (h.isRMatrixOn V).lower_mul
  have h2 : (TensorProduct.comm ℂ W.obj.V V.obj.V).conjAlgEquiv ℂ (rMatrixOp D W V) =
      (rFamily D V W).1 := by
    refine LinearMap.ext fun t => ?_
    rw [LinearEquiv.conjAlgEquiv_apply_apply, TensorProduct.comm_symm]
    simp only [rMatrixOp, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_comm]
    rfl
  rw [h.act_upper, h2] at h1
  exact h1

end StatementNotions.GenusOne

end
