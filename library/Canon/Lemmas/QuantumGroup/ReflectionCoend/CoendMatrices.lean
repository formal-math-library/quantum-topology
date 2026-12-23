/-
The matrices of the coend algebra of Rep_q(G).
-/
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.CoendSpan
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.LoopMap
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.Matrices

/-!
# The matrices of the coend algebra of `Rep_q(G)`

The coend algebra `∫^V V* ⊗ V` of a braiding of `Rep_q(G)` has a matrix on every object, whose
coefficients are the matrix units `ι_V (φ ⊗ v)`.  These matrices are a loop family, and their
coefficients span the coend algebra.

* `QuantumGroup.ReflectionCoend.reversed`: the reversed braiding of `Rep_q(G)`.
* `QuantumGroup.ReflectionCoend.isLoopFamily_coend`: the matrices of the coend algebra.
-/

open CategoryTheory MonoidalCategory MonObj TensorProduct ChainFactorization BraidedCategory
open FurtherNotions.ModuliAlgebra ShortProofs.CharacterVariety.Model

noncomputable section

namespace QuantumGroup.ReflectionCoend

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

variable (D : RibbonDatum G ℂ q) in
/-- The reversed braiding of `Rep_q(G)`. -/
@[reducible]
def reversed : BraidedCategory (LocallyFiniteLusztigRep G ℂ q) :=
  @reverseBraiding _ _ _ (braided D)

/-- The reversed braiding is that of the inverse R-matrix with exchanged factors. -/
theorem braidLin_reversed (D : RibbonDatum G ℂ q) (V W : FreeLusztigRep G ℂ q) :
    @braidLin _ _ _ _ _ _ _ _ (reversed D) V W =
      (TensorProduct.comm ℂ V.obj.V W.obj.V).toLinearMap ∘ₗ (crossing (rFamily D) false V W).1 := by
  let b := @braidLin _ _ _ _ _ _ _ _ (braided D) W V
  let c := crossing (rFamily D) false V W
  let d := @braidLin _ _ _ _ _ _ _ _ (reversed D) V W
  have h1 : d ∘ₗ b = LinearMap.id :=
    congrArg lin (@BraidedCategory.braiding _ _ _ (braided D) (ofFree W) (ofFree V)).hom_inv_id
  have h2 : b ∘ₗ (TensorProduct.comm ℂ V.obj.V W.obj.V).toLinearMap = c⁻¹.1 := by
    rw [show b = _ from isRBraiding_braided D W V, show c⁻¹ = flipFamily (rFamily D) V W from
      inv_inv _]
    rfl
  calc d = d ∘ₗ (b ∘ₗ (TensorProduct.comm ℂ V.obj.V W.obj.V).toLinearMap) ∘ₗ c.1 := by
        rw [h2]
        exact congrArg (d ∘ₗ ·) c.inv_mul.symm
    _ = (d ∘ₗ b) ∘ₗ (TensorProduct.comm ℂ V.obj.V W.obj.V).toLinearMap ∘ₗ c.1 := rfl
    _ = _ := by rw [h1, LinearMap.id_comp]

variable [BraidedCategory (LocallyFiniteLusztigRep G ℂ q)]
  (A : CoendAlgebra (LocallyFiniteLusztigRep G ℂ q))

/-- The algebra object of a coend algebra. -/
@[instance_reducible]
def monCoend : MonObj A.X where
  one := A.one
  mul := A.mul
  one_mul := A.one_mul
  mul_one := A.mul_one
  mul_assoc := A.mul_assoc

/-- The coefficients of the matrices of the coend algebra are its legs. -/
theorem coef_loopMat_id (V : FreeLusztigRep G ℂ q) (v : V.obj.V) (φ : Module.Dual ℂ V.obj.V) :
    letI := monCoend A
    coef (loopMat (𝟙 A.X) V) v φ = lin (A.ι (ofFree V)) (φ ⊗ₜ[ℂ] v) := by
  let _ := monCoend A
  have h := LinearMap.congr_fun (congrArg lin (evaluation_coact (A := A) (ofFree V))) (φ ⊗ₜ[ℂ] v)
  rw [coef_eq_applyMatrix, applyMatrix_loopMat, coactLin, whiskerLeft_id, Category.comp_id]
  have key (t : V.obj.V ⊗[ℂ] A.X.obj.V) : TensorProduct.lid ℂ A.X.obj.V (φ.rTensor A.X.obj.V t) =
      TensorProduct.lid ℂ A.X.obj.V ((contractLeft ℂ V.obj.V).rTensor A.X.obj.V
        ((TensorProduct.assoc ℂ (Module.Dual ℂ V.obj.V) V.obj.V A.X.obj.V).symm (φ ⊗ₜ[ℂ] t))) := by
    induction t with
    | zero => simp
    | add s t hs ht => simp only [map_add, TensorProduct.tmul_add, hs, ht]
    | tmul w a => rfl
  exact (key _).trans h

/-- The matrices of the coend algebra are a loop family. -/
theorem isLoopFamily_coend {R : RFamily G ℂ q} (hβ : ∀ V W : FreeLusztigRep G ℂ q,
      braidLin V W = (TensorProduct.comm ℂ V.obj.V W.obj.V).toLinearMap ∘ₗ (R V W).1) :
    letI := monCoend A
    IsLoopFamily R (loopMat (𝟙 A.X)) := by
  let _ := monCoend A
  exact isLoopFamily_of_braidLin hβ (Category.comp_id _)
    ((congrArg (· ≫ A.mul) (id_tensorHom_id _ _)).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm))

/-- **The coefficients span the coend algebra.** -/
theorem iSup_entrySpan_coend :
    letI := monCoend A
    ⨆ V : FreeLusztigRep G ℂ q, entrySpan (loopMat (𝟙 A.X) V) = ⊤ := by
  let _ := monCoend A
  refine eq_top_iff.2 (legSpan_eq_top.ge.trans (iSup_le fun V => ?_))
  obtain ⟨V, d⟩ := V
  have : Module.Finite ℂ V.obj.V := finite_of_hasRightDual V
  have h : toStandardDual V ▷ V ≫ @CoendAlgebra.ι _ _ _ _ A V (standardDual V) = A.ι V :=
    (@CoendAlgebra.dinatural _ _ _ _ A V V (standardDual V) d (𝟙 V)).trans
      ((congrArg (· ≫ A.ι V) (whiskerLeft_id _ _)).trans (Category.id_comp _))
  rintro _ ⟨t, rfl⟩
  let F : (Vᘁ : LocallyFiniteLusztigRep G ℂ q).obj.V ⊗[ℂ] V.obj.V →ₗ[ℂ] A.X.obj.V := lin (A.ι V)
  change (Vᘁ : LocallyFiniteLusztigRep G ℂ q).obj.V ⊗[ℂ] V.obj.V at t
  change F t ∈ _
  induction t with
  | zero => rw [map_zero]; exact zero_mem _
  | add s t hs ht => rw [map_add]; exact add_mem hs ht
  | tmul φ v =>
    refine Submodule.mem_iSup_of_mem (freeObj V) ⟨_, (coef_loopMat_id A (freeObj V) v
      (toForm V φ)).trans (.trans ?_ (congrArg (fun f => lin f (φ ⊗ₜ[ℂ] v)) h))⟩
    exact congrArg (fun ψ => lin (@CoendAlgebra.ι _ _ _ _ A V (standardDual V)) (ψ ⊗ₜ[ℂ] v))
      (toStandardDual_apply V φ).symm

/-- **Endomorphisms that commute with the morphisms are the values of a functional** on the coend
algebra. -/
theorem exists_functional_coend (D : RibbonDatum G ℂ q)
    (z : ∀ U : FreeLusztigRep G ℂ q, Module.End ℂ U.obj.V)
    (hz : ∀ ⦃U U' : FreeLusztigRep G ℂ q⦄ (f : U ⟶ U'), f.hom.1 ∘ₗ z U = z U' ∘ₗ f.hom.1) :
    letI := monCoend A
    ∃ χ : Module.Dual ℂ (Carrier A.X), ∀ V ξ,
      χ (entriesOf (loopMat (𝟙 A.X) V) ξ) = ξ (z V) := by
  let _ := monCoend A
  let l : SurfaceLoop 1 := .a 0
  obtain ⟨χ, hχ⟩ := FurtherTheory.CharacterVariety.exists_functional_loopMatrix (D := D) (l := l)
    ⟨0, Or.inl rfl⟩ z hz
  let Ψ : Carrier A.X →ₗ[ℂ] moduliAlgebra D 1 :=
    (toRep D 1).symm.toLinearMap ∘ₗ lin (loopMap D l A)
  refine ⟨χ ∘ₗ Ψ, fun V ξ => ?_⟩
  have : Module.Finite ℂ V.obj.V := V.property.1
  have h1 (t : Module.End ℂ V.obj.V ⊗[ℂ] Carrier A.X) (ξ : Module.Dual ℂ (Module.End ℂ V.obj.V)) :
      entriesOf (Ψ.lTensor _ t) ξ = Ψ (entriesOf t ξ) := by
    induction t with
    | zero => simp
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
    | tmul f a => simp [entriesOf_tmul]
  have h2 : Ψ.lTensor _ (loopMat (𝟙 A.X) V) = loopMatrix D 1 l V := by
    refine eq_of_coef (Module.finBasis ℂ V.obj.V) fun a b => (h1 _ _).trans ?_
    let v := Module.finBasis ℂ V.obj.V b
    let φ := (Module.finBasis ℂ V.obj.V).coord a
    have h3 := congrArg (fun f => lin f (φ ⊗ₜ[ℂ] v)) (ι_loopMap D l A (ofFree V))
    refine (congrArg Ψ (coef_loopMat_id A V v φ)).trans ?_
    refine (congrArg (toRep D 1).symm (h3.trans (loopLeg_tmul D l (ofFree V) φ v))).trans ?_
    exact (toRep D 1).symm_apply_apply _
  rw [← hχ, ← h2, h1]
  rfl

end QuantumGroup.ReflectionCoend
