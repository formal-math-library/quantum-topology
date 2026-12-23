/-
The loop `b` on the product of the dual of an object and the object.
-/
import Canon.Lemmas.StatementNotions.SmallHopf.HandleAverage
import Canon.Lemmas.StatementNotions.SmallHopf.PointFunctionalMap

/-!
# The loop `b` on `V* ⊗ V`

The matrix of the loop `b` of a handle on `V* ⊗ V` acts on the endomorphisms of `V`.  The action
fixes `1` and is linear over the endomorphisms of `V` in `Rep_q(G)`.  An average of the loop over
the small quantum group is the average of the endomorphism.

* `StatementNotions.SmallHopf.rTensor_drag_one_loopMatrix`: it fixes `1`.
* `StatementNotions.SmallHopf.mul_rTensor_drag_loopMatrix`: it is linear.
* `StatementNotions.SmallHopf.map_rTensor_drag_of_isAverage`: the averages.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization
open ChainFactorization.ClassicalCharacterVariety FurtherTheory.CharacterVariety
open ShortProofs.CharacterVariety.Model

noncomputable section

namespace StatementNotions.SmallHopf

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}

section Loop

-- the dual object carries the dual space up to unfolding
set_option backward.isDefEq.respectTransparency false

/-- The matrix of a loop fixes the vector of a morphism from the unit object. -/
theorem applyVec_loopMatrix_hom (l : SurfaceLoop g) {W : FreeLusztigRep G ℂ q}
    (ω : 𝟙_ (FreeLusztigRep G ℂ q) ⟶ W) :
    QuantumDModule.applyVec (ω.hom.1 (1 : ℂ)) (loopMatrix D g l W) =
      ω.hom.1 (1 : ℂ) ⊗ₜ[ℂ] (1 : moduliAlgebra D g) := by
  have h := intertwines_loopMatrix (D := D) (g := g) l ω
  rw [show loopMatrix D g l (𝟙_ (FreeLusztigRep G ℂ q)) = 1 from loopMatrix_trivialFree _] at h
  refine (rTensor_applyₗ_beforeMap _ _ _).symm.trans ((congrArg _ h.symm).trans ?_)
  rw [Algebra.TensorProduct.one_def, afterMap_tmul]
  rfl

/-- **The loop `b` fixes `1`.** -/
theorem rTensor_drag_one_loopMatrix (i : Fin g) (V : FreeLusztigRep G ℂ q) :
    ((drag D V).flip 1).rTensor _
      (loopMatrix D g (.b i) (ModuliGenerators.tensorObj (dualObj V) V)) = 1 := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  obtain ⟨c, hc⟩ := exists_braiding D V (dualObj V)
  let ω : 𝟙_ (FreeLusztigRep G ℂ q) ⟶ dualObj V ⊗ V := η_ V (dualObj V) ≫ c
  have hω : ω.hom.1 (1 : ℂ) = TensorProduct.comm ℂ V.obj.V (dualObj V).obj.V
      (rMatrix D V (dualObj V) (coevaluation ℂ V.obj.V 1)) := by
    change c.hom.1 ((η_ V (dualObj V)).hom.1 (1 : ℂ)) = _
    rw [coevaluation_one, hc]
    rfl
  let L : (dualObj V).obj.V ⊗[ℂ] V.obj.V →ₗ[ℂ] Module.End ℂ V.obj.V :=
    LinearMap.mulRight ℂ (Ring.inverse
      (QuantumDModule.coevContract ℂ V.obj.V (rMatrix D V (dualObj V)))) ∘ₗ
        LinearMap.tensorDualToEnd ℂ V.obj.V ∘ₗ
          (TensorProduct.comm ℂ (dualObj V).obj.V V.obj.V).toLinearMap
  have hL : (drag D V).flip 1 = L ∘ₗ LinearMap.applyₗ (ω.hom.1 (1 : ℂ)) := by
    refine LinearMap.ext fun β => ?_
    simp only [LinearMap.flip_apply, LinearMap.comp_apply, hω]
    change QuantumDModule.coevContract ℂ V.obj.V (_ * LinearMap.rTensor _ LinearMap.id * _) * _ = _
    rw [LinearMap.rTensor_id]
    rfl
  have h := congrArg (L.rTensor _) (applyVec_loopMatrix_hom (D := D) (.b i) ω)
  rw [hL, LinearMap.rTensor_comp, LinearMap.comp_apply]
  refine h.trans ?_
  rw [LinearMap.rTensor_tmul, Algebra.TensorProduct.one_def]
  exact congrArg (· ⊗ₜ[ℂ] _) ((LinearMap.congr_fun hL 1).symm.trans (drag_one D V 1))

/-- An endomorphism of `V` in `Rep_q(G)` passes the action. -/
theorem drag_whiskerLeft_mul {V : FreeLusztigRep G ℂ q} (f : V ⟶ V)
    (β : Module.End ℂ (ModuliGenerators.tensorObj (dualObj V) V).obj.V) (y : Module.End ℂ V.obj.V) :
    drag D V ((dualObj V ◁ f).hom.1 * β) y = f.hom.1 * drag D V β y := by
  refine drag_eq_of_rTensor_eq D V ?_
  have hf : (TensorProduct.comm ℂ (dualObj V).obj.V V.obj.V).conjAlgEquiv ℂ (dualObj V ◁ f).hom.1 =
      LinearMap.rTensor (dualObj V).obj.V f.hom.1 := TensorProduct.ext' fun _ _ => rfl
  rw [map_mul, Module.End.mul_apply, hf, ← rTensor_drag]
  exact LinearMap.congr_fun (LinearMap.rTensor_comp _ _ _) _

/-- **The loop `b` is linear** over the endomorphisms of `V` in `Rep_q(G)`. -/
theorem mul_rTensor_drag_loopMatrix (i : Fin g) {V : FreeLusztigRep G ℂ q} (f : V ⟶ V)
    (y : Module.End ℂ V.obj.V) :
    f.hom.1 ⊗ₜ[ℂ] 1 * ((drag D V).flip y).rTensor _
        (loopMatrix D g (.b i) (ModuliGenerators.tensorObj (dualObj V) V)) =
      ((drag D V).flip (f.hom.1 * y)).rTensor _
        (loopMatrix D g (.b i) (ModuliGenerators.tensorObj (dualObj V) V)) := by
  let F := (dualObj V ◁ f).hom.1
  have h1 : (drag D V).flip (f.hom.1 * y) = (drag D V).flip y ∘ₗ LinearMap.mulRight ℂ F := by
    refine LinearMap.ext fun β => ?_
    change drag D V β (f.hom.1 * y) = drag D V (β * F) y
    rw [drag_mul, ← mul_one F, drag_whiskerLeft_mul, drag_one]
  have h2 : LinearMap.mulLeft ℂ f.hom.1 ∘ₗ (drag D V).flip y =
      (drag D V).flip y ∘ₗ LinearMap.mulLeft ℂ F :=
    LinearMap.ext fun β => (drag_whiskerLeft_mul f β y).symm
  have h3 : LinearMap.mulLeft ℂ (f.hom.1 ⊗ₜ[ℂ] (1 : moduliAlgebra D g)) =
      (LinearMap.mulLeft ℂ f.hom.1).rTensor _ := TensorProduct.ext' fun e a => by simp
  refine (LinearMap.congr_fun h3 _).trans ?_
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, h2, h1, LinearMap.rTensor_comp,
    LinearMap.rTensor_comp]
  exact congrArg (((drag D V).flip y).rTensor _) (intertwines_loopMatrix (.b i) (dualObj V ◁ f))

end Loop

/-- **An average of the loop `b`** over the small quantum group is one of the endomorphism. -/
theorem map_rTensor_drag_of_isAverage
    {Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g} {t : SmallHopf G q}
    (ht : HopfAlgebra.antipode ℂ t = t) {i : Fin g}
    {ψ : moduliAlgebra D g →ₗ[ℂ] ClassicalFunctions G} (hψ : IsAverage Fr t (.inl i) ψ)
    (V : FreeLusztigRep G ℂ q) (y : Module.End ℂ V.obj.V) :
    TensorProduct.map ((drag D V).flip y)
        (Fr.toLinearMap ∘ₗ (invertedPoint G g (.inl i)).hom.toLinearMap ∘ₗ ψ)
        (loopMatrix D g (.b i) (ModuliGenerators.tensorObj (dualObj V) V)) =
      ((drag D V).flip (conjMap (rep V) t y)).rTensor _
        (loopMatrix D g (.b i) (ModuliGenerators.tensorObj (dualObj V) V)) := by
  let W := ModuliGenerators.tensorObj (dualObj V) V
  have : Module.Finite ℂ W.obj.V := W.property.1
  have h : (Fr.toLinearMap ∘ₗ (invertedPoint G g (.inl i)).hom.toLinearMap ∘ₗ ψ).lTensor _
      (loopMatrix D g (.b i) W) = loopMatrix D g (.b i) W * rep W t ⊗ₜ[ℂ] 1 :=
    eq_of_entriesOf fun ξ => (entriesOf_lTensor_apply _ _ ξ).trans (hψ W ξ)
  rw [← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, h]
  generalize loopMatrix D g (.b i) W = M
  induction M using TensorProduct.induction_on with
  | zero => simp
  | tmul β a =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, LinearMap.rTensor_tmul,
      LinearMap.rTensor_tmul]
    refine congrArg (· ⊗ₜ[ℂ] a) ((drag_mul D V β (rep W t) y).trans (congrArg _ ?_))
    rw [← drag_rep_antipode, ht]
  | add M N hM hN => simp only [add_mul, map_add, hM, hN]

end StatementNotions.SmallHopf

end
