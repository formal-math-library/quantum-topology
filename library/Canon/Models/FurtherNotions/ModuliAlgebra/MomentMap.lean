import Canon.Lemmas.ChainFactorization.CharacterVariety.MomentEquation
import Canon.Lemmas.FurtherTheory.CharacterVariety.MomentFamily
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.FieldGoal
import Canon.Models.FurtherNotions.ModuliAlgebra.CoendMaps

/-!
# The quantum moment map of the moduli algebra

The boundary matrices of the moduli algebra are the matrices of a map of the coend algebra of
`Rep_q(G)`.  It is a quantum moment map: a map of algebras along which the product of the moduli
algebra commutes through the field goal.

## Main results

* `FurtherNotions.ModuliAlgebra.exists_isQuantumMomentMap`: the quantum moment map.
-/

open CategoryTheory MonoidalCategory MonObj TensorProduct QuantumGroup ChainFactorization
  BraidedCategory ShortProofs.CharacterVariety.Model FurtherTheory.CharacterVariety

noncomputable section

namespace FurtherNotions.ModuliAlgebra

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} (D : RibbonDatum G ℂ q) {g : ℕ}

/-- The moment map equation with the factors exchanged. -/
theorem momentMatrix_exchange (V W : FreeLusztigRep G ℂ q) (l : SurfaceLoop g) :
    Slot.sc _ (rMatrixInv D W V) * leftFactor V.obj.V (loopMatrix D g l W) *
        Slot.sc _ (rMatrix D W V) * rightFactor W.obj.V (momentMatrix D g V) =
      rightFactor W.obj.V (momentMatrix D g V) * (Slot.sc _ (rMatrixOp D W V) *
        leftFactor V.obj.V (loopMatrix D g l W) * Slot.sc _ (rMatrixOpInv D W V)) := by
  have h := congrArg (exchangeFactors D W V) (momentMatrix_mul_loopMatrix D V W l).eq
  simp only [pushed, pulled, map_mul, exchangeFactors_leftFactor, exchangeFactors_rightFactor,
    (exchangeFactors_rUnit D W V).1, (exchangeFactors_rUnit D W V).2.1,
    (exchangeFactors_rUnit D W V).2.2.1, (exchangeFactors_rUnit D W V).2.2.2] at h
  exact h.symm

variable {D} [BraidedCategory (LocallyFiniteLusztigRep G ℂ q)]
  {F : CoendAlgebra (LocallyFiniteLusztigRep G ℂ q)}

include F in
variable (D g) in
/-- The operators of the boundary matrices are morphisms. -/
theorem momentMatrix_mem_morphismMatrices (V : FreeLusztigRep G ℂ q) :
    momentMatrix D g V ∈ morphismMatrices D g V := by
  refine Submonoid.list_prod_mem _ fun X hX => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hX
  have hθ : twistSqInv D V ⊗ₜ[ℂ] (1 : moduliAlgebra D g) ∈ morphismMatrices D g V := by
    obtain ⟨f, hf⟩ := exists_endo_twistSqInv D V
    refine ⟨ofFreeHom f ▷ moduliObject D g, ?_⟩
    have h1 : onEntries (carrierEquiv D g).toAlgHom V (twistSqInv D V ⊗ₜ[ℂ] 1) =
        twistSqInv D V ⊗ₜ[ℂ] 1 := map_sc _ _
    rw [h1, applyExtend_const, ← hf]
    rfl
  have hl := fun l => loopMatrix_mem_morphismMatrices (F := F) (D := D) (g := g) l V
  exact mul_mem (mul_mem (mul_mem (mul_mem hθ (hl _)) (hl _)) (hl _)) (hl _)

/-- The operators of the boundary and of a loop, carried past each other. -/
theorem operator_exchange_moment (hβ : IsRBraiding D) {m : F.X ⟶ moduliObject D g}
    (hm : ∀ V, loopMat m V = onEntries (carrierEquiv D g).toAlgHom V (momentMatrix D g V))
    (l : SurfaceLoop g) (V W : FreeLusztigRep G ℂ q) :
    ofFree W ◁ operator (coact F (ofFree V)) m ≫
        conjLeft (ofFree V) (operator (coact F (ofFree W)) (loopMap D l F)) =
      @conjLeft _ _ _ (reverseBraiding _) (ofFree V) _ _ _ _
        (operator (coact F (ofFree W)) (loopMap D l F)) ≫
          ofFree W ◁ operator (coact F (ofFree V)) m := by
  let M := moduliObject D g
  let P := operator (coact F (ofFree V)) m
  let X := operator (coact F (ofFree W)) (loopMap D l F)
  let T := onEntries (carrierEquiv D g).toAlgHom V (momentMatrix D g V)
  let L := onEntries (carrierEquiv D g).toAlgHom W (loopMatrix D g l W)
  have hX : lin X = applyExtend L :=
    (applyExtend_loopMat (loopMap D l F) W).symm.trans (congrArg applyExtend (loopMat_loopMap l W))
  have hP : lin (onRight (ofFree W) P) = applyExtend (rightFactor W.obj.V T) :=
    (applyExtend_rightFactor_loopMat m W V).symm.trans
      (congrArg (fun T => applyExtend (rightFactor W.obj.V T)) (hm V))
  have h1 : lin ((α_ (ofFree W) (ofFree V) M).hom ≫ conjLeft (ofFree V) X ≫
      (α_ (ofFree W) (ofFree V) M).inv) = applyExtend (Slot.sc _ (rMatrixInv D W V) *
        leftFactor V.obj.V L * Slot.sc _ (rMatrix D W V)) :=
    lin_conjLeft (hβ W V) (braiding_inv_comp_comm hβ W V) hX
  have h4 : @braidLin _ _ _ _ _ _ _ _ (reverseBraiding _) W V =
      (TensorProduct.comm ℂ W.obj.V V.obj.V).toLinearMap ∘ₗ rMatrixOpInv D W V := by
    refine LinearMap.ext fun t => ?_
    let c := TensorProduct.comm ℂ W.obj.V V.obj.V
    let c' := TensorProduct.comm ℂ V.obj.V W.obj.V
    have h := LinearMap.congr_fun (braiding_inv_comp_comm hβ V W) (c t)
    exact (congrArg (lin (β_ (ofFree V) (ofFree W)).inv) (c.symm_apply_apply t)).symm.trans
      (h.trans (c'.symm_apply_apply _).symm)
  have h5 : (show V.obj.V ⊗[ℂ] W.obj.V →ₗ[ℂ] W.obj.V ⊗[ℂ] V.obj.V from
      lin (β_ (ofFree V) (ofFree W)).hom) ∘ₗ (TensorProduct.comm ℂ W.obj.V V.obj.V).toLinearMap =
        rMatrixOp D W V :=
    congrArg (· ∘ₗ (TensorProduct.comm ℂ W.obj.V V.obj.V).toLinearMap) (hβ V W)
  have h2 : lin ((α_ (ofFree W) (ofFree V) M).hom ≫
      @conjLeft _ _ _ (reverseBraiding _) (ofFree V) _ _ _ _ X ≫
      (α_ (ofFree W) (ofFree V) M).inv) = applyExtend (Slot.sc _ (rMatrixOp D W V) *
        leftFactor V.obj.V L * Slot.sc _ (rMatrixOpInv D W V)) :=
    @lin_conjLeft _ _ _ _ _ _ _ _ (reverseBraiding _) M _ W V _ _ h4 h5 X L hX
  have h3 : applyExtend (Slot.sc _ (rMatrixInv D W V) * leftFactor V.obj.V L *
      Slot.sc _ (rMatrix D W V)) ∘ₗ applyExtend (rightFactor W.obj.V T) =
        applyExtend (rightFactor W.obj.V T) ∘ₗ applyExtend (Slot.sc _ (rMatrixOp D W V) *
          leftFactor V.obj.V L * Slot.sc _ (rMatrixOpInv D W V)) := by
    have h := congrArg (Algebra.TensorProduct.map (AlgHom.id ℂ _) (carrierEquiv D g).toAlgHom)
      (momentMatrix_exchange D V W l)
    simp only [map_mul, map_leftFactor, map_rightFactor, map_sc] at h
    rw [← applyExtend_mul, ← applyExtend_mul]
    exact congrArg applyExtend h
  rw [← h1, ← h2, ← hP] at h3
  exact exchange_of_onRight (lin_ext h3)

omit [BraidedCategory (LocallyFiniteLusztigRep G ℂ q)] in
/-- A map that is onto can be cancelled next to another object. -/
theorem cancel_whiskerRight {A B Y Z : LocallyFiniteLusztigRep G ℂ q} {o : A ⟶ B}
    (ho : Function.Surjective (lin o)) {f f' : B ⊗ Y ⟶ Z} (h : o ▷ Y ≫ f = o ▷ Y ≫ f') :
    f = f' := by
  refine lin_ext (LinearMap.ext fun t => ?_)
  obtain ⟨s, rfl⟩ := LinearMap.rTensor_surjective Y.obj.V ho t
  exact LinearMap.congr_fun (congrArg lin h) s

/-- The operator of the boundary carries the product by the moduli algebra. -/
theorem carries_moment (hβ : IsRBraiding D) {m : F.X ⟶ moduliObject D g}
    (hm : ∀ V, loopMat m V = onEntries (carrierEquiv D g).toAlgHom V (momentMatrix D g V))
    (V : LocallyFiniteLusztigRep G ℂ q) [HasRightDual V] :
    Carries (mulOperator (F.ι V ≫ m)) (𝟙 (moduliObject D g)) := by
  have hl : ∀ l : SurfaceLoop g, Carries (mulOperator (F.ι V ≫ m)) (loopMap D l F) := fun l =>
    carries_of_legs fun W _ => carries_of_operator <| by
      rw [mulOperator_ι, mulOperator_ι, coact_congr V _ (hasRightDualOfFree (freeObj V)),
        coact_congr W _ (hasRightDualOfFree (freeObj W))]
      exact operator_exchange_moment hβ hm l (freeObj V) (freeObj W)
  have ho := carries_orderedMap (p := mulOperator (F.ι V ≫ m)) (x := surfaceMaps D g F) (2 * g)
    fun i hi => by rw [surfaceMaps, dif_pos hi]; exact hl _
  refine cancel_whiskerRight (surjective_surfaceMap D g F) ?_
  rw [id_whiskerRight, Category.id_comp, Category.id_comp, ← whisker_exchange_assoc]
  exact ho

variable (g) in
/-- **The boundary matrices are the values of a quantum moment map**: there is a quantum moment map
of the coend algebra to the moduli algebra that has at `f ⊗ v` in `Vᘁ ⊗ V` the coefficient of the
boundary matrix on `V` for `f` and `v`. -/
theorem exists_isQuantumMomentMap (hβ : IsRBraiding D)
    (F : CoendAlgebra (LocallyFiniteLusztigRep G ℂ q)) :
    ∃ m : F.X ⟶ moduliObject D g, F.IsQuantumMomentMap m ∧
      ∀ (V : LocallyFiniteLusztigRep G ℂ q) [HasRightDual V]
        (f : (Vᘁ : LocallyFiniteLusztigRep G ℂ q).obj.V) (v : V.obj.V),
        lin (F.ι V ≫ m) (f ⊗ₜ[ℂ] v) =
          toRep D g (coef (momentMatrix D g (freeObj V)) v (toForm V f)) := by
  have h := isLoopFamily_momentMatrix D g
  obtain ⟨m, hm⟩ := exists_map_of_natural F
    (momentMatrix_mem_morphismMatrices (F := F) D g) h.natural
  have h' : IsLoopFamily (rFamily D) (loopMat m) := by
    rw [funext hm]
    exact isLoopFamily_onEntries _ h
  obtain ⟨h1, h2⟩ := map_mul_of_isLoopFamily hβ h'
  refine ⟨m, ⟨h1, h2, fun V _ => mul_eq_of_carries (carries_moment hβ hm V)⟩, fun V _ f v => ?_⟩
  rw [← coef_loopMat m V f v, hm]
  exact entriesOf_map (carrierEquiv D g).toAlgHom _ _

end FurtherNotions.ModuliAlgebra

end
