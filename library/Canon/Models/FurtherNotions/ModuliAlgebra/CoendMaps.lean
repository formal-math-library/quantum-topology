import Canon.Lemmas.FurtherNotions.ModuliAlgebra.CoendExists
import Canon.Models.FurtherNotions.ModuliAlgebra.GraphIso

/-!
# Maps of the coend algebra of `Rep_q(G)` from their matrices

A map of the coend algebra of `Rep_q(G)` to the moduli algebra is the same as a family of matrices
with entries in the moduli algebra, natural in the object, whose operators are morphisms of
`Rep_q(G)`.  It is a map of algebras when the matrices have the fusion of the matrices of a loop.

## Main results

* `FurtherNotions.ModuliAlgebra.exists_map_of_natural`: the map with given matrices.
* `FurtherNotions.ModuliAlgebra.map_mul_of_isLoopFamily`: maps of algebras from their matrices.
-/

open CategoryTheory MonoidalCategory MonObj TensorProduct QuantumGroup ChainFactorization
  BraidedCategory ShortProofs.CharacterVariety.Model

noncomputable section

namespace FurtherNotions.ModuliAlgebra

section Category

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] {A : CoendAlgebra C}
  {M : C} [MonObj M]

/-- The multiplication by the matrices of a map of the coend is the operator of the coaction. -/
theorem mulOperator_ι (j : A.X ⟶ M) (V : C) [HasRightDual V] :
    mulOperator (A.ι V ≫ j) = operator (coact A V) j := by
  refine AGS.matrixOperator_eq _ _ ?_
  have h : A.ι V ▷ M = (α_ (Vᘁ : C) V M).hom ≫
      dualEval V (coact A V ▷ M ≫ (α_ V A.X M).hom) := by
    conv_lhs => rw [← evaluation_coact V]
    simp only [dualEval_eq]
    monoidal
  rw [comp_whiskerRight_assoc, h, Category.assoc, dualEval_comp, Category.assoc]
  rfl

omit [BraidedCategory C] [MonObj M] in
/-- An exchange of endomorphisms of `(W ⊗ V) ⊗ M` as one of endomorphisms of `W ⊗ (V ⊗ M)`. -/
theorem exchange_of_onRight {V W : C} {P : V ⊗ M ⟶ V ⊗ M} {Y Z : W ⊗ (V ⊗ M) ⟶ W ⊗ (V ⊗ M)}
    (h : onRight W P ≫ (α_ W V M).hom ≫ Y ≫ (α_ W V M).inv =
      ((α_ W V M).hom ≫ Z ≫ (α_ W V M).inv) ≫ onRight W P) : W ◁ P ≫ Y = Z ≫ W ◁ P := by
  rw [← cancel_mono (α_ W V M).inv, ← cancel_epi (α_ W V M).hom]
  simpa only [onRight, Category.assoc, Iso.inv_hom_id_assoc] using h

end Category

section Linear

variable {k : Type*} [CommRing k] {V W A : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W] [Ring A] [Algebra k A]

/-- The operator of a matrix on the second factor, between two braidings. -/
theorem applyExtend_conj {r r' : Module.End k (V ⊗[k] W)} {b : V ⊗[k] W →ₗ[k] W ⊗[k] V}
    {b' : W ⊗[k] V →ₗ[k] V ⊗[k] W} (hb : b = (TensorProduct.comm k V W).toLinearMap ∘ₗ r)
    (hb' : b' ∘ₗ (TensorProduct.comm k V W).toLinearMap = r') (X : Module.End k V ⊗[k] A) :
    b'.rTensor A ∘ₗ applyExtend (rightFactor W X) ∘ₗ b.rTensor A =
      applyExtend (Slot.sc A r' * leftFactor W X * Slot.sc A r) := by
  have hr' : applyExtend (Slot.sc A r') =
      b'.rTensor A ∘ₗ (TensorProduct.comm k V W).toLinearMap.rTensor A := by
    rw [← hb', ← LinearMap.rTensor_comp]
    exact applyExtend_const _
  rw [applyExtend_mul, applyExtend_mul, hr', ← comm_comp_applyExtend_sc (A := A) hb]
  simp only [LinearMap.comp_assoc]
  rw [← LinearMap.comp_assoc _ (applyExtend (leftFactor W X)), comm_comp_applyExtend_leftFactor,
    LinearMap.comp_assoc]

/-- The operator of a matrix on a vector. -/
theorem applyExtend_tmul_one (T : Module.End k V ⊗[k] A) (v : V) :
    applyExtend T (v ⊗ₜ[k] 1) = applyMatrix T v := by
  simp

end Linear

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

section Conj

variable [BraidedCategory (LocallyFiniteLusztigRep G ℂ q)]
  {X : LocallyFiniteLusztigRep G ℂ q} [MonObj X] {U V : FreeLusztigRep G ℂ q}

/-- The operator of a matrix on `U`, carried past `V`. -/
theorem lin_conjLeft {r r' : Module.End ℂ (U.obj.V ⊗[ℂ] V.obj.V)}
    (hb : braidLin U V = (TensorProduct.comm ℂ U.obj.V V.obj.V).toLinearMap ∘ₗ r)
    (hb' : (show V.obj.V ⊗[ℂ] U.obj.V →ₗ[ℂ] U.obj.V ⊗[ℂ] V.obj.V from
      lin (β_ (ofFree U) (ofFree V)).inv) ∘ₗ
        (TensorProduct.comm ℂ U.obj.V V.obj.V).toLinearMap = r')
    {p : ofFree U ⊗ X ⟶ ofFree U ⊗ X} {T : Module.End ℂ U.obj.V ⊗[ℂ] Carrier X}
    (hp : lin p = applyExtend T) :
    lin ((α_ (ofFree U) (ofFree V) X).hom ≫ conjLeft (ofFree V) p ≫
        (α_ (ofFree U) (ofFree V) X).inv) =
      applyExtend (Slot.sc (Carrier X) r' * leftFactor V.obj.V T * Slot.sc (Carrier X) r) := by
  have h : (α_ (ofFree U) (ofFree V) X).hom ≫ conjLeft (ofFree V) p ≫
      (α_ (ofFree U) (ofFree V) X).inv = (β_ (ofFree U) (ofFree V)).hom ▷ X ≫
        onRight (ofFree V) p ≫ (β_ (ofFree U) (ofFree V)).inv ▷ X := by
    simp only [conjLeft, onRight, Category.assoc, Iso.hom_inv_id, Iso.hom_inv_id_assoc,
      Category.comp_id]
  rw [h, ← applyExtend_conj hb hb', applyExtend_rightFactor, ← hp]
  rfl

end Conj

section Values

variable [BraidedCategory (LocallyFiniteLusztigRep G ℂ q)]
  {F : CoendAlgebra (LocallyFiniteLusztigRep G ℂ q)} {D : RibbonDatum G ℂ q} {g : ℕ}

/-- A map of the coend to the moduli algebra has the matrices whose coefficients it takes as
values. -/
theorem loopMat_eq {j : F.X ⟶ moduliObject D g}
    {T : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] moduliAlgebra D g}
    (h : ∀ (V : LocallyFiniteLusztigRep G ℂ q) [HasRightDual V]
      (f : (Vᘁ : LocallyFiniteLusztigRep G ℂ q).obj.V) (v : V.obj.V),
      lin (F.ι V ≫ j) (f ⊗ₜ[ℂ] v) = toRep D g (coef (T (freeObj V)) v (toForm V f)))
    (V : FreeLusztigRep G ℂ q) :
    loopMat j V = onEntries (carrierEquiv D g).toAlgHom V (T V) := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  let V' : LocallyFiniteLusztigRep G ℂ q := ofFree V
  have : Module.Finite ℂ V'.obj.V := V.property.1
  let _ : HasRightDual V' := standardDual V'
  refine eq_of_coef (Module.finBasis ℂ V.obj.V) fun i k => ?_
  generalize Module.finBasis ℂ V.obj.V k = v
  generalize (Module.finBasis ℂ V.obj.V).coord i = φ
  exact (coef_loopMat j V' φ v).trans ((h V' φ v).trans
    (entriesOf_map (carrierEquiv D g).toAlgHom (T V) _).symm)

/-- The matrices of the map of a loop are those of the loop. -/
theorem loopMat_loopMap (l : SurfaceLoop g) (V : FreeLusztigRep G ℂ q) :
    loopMat (loopMap D l F) V = onEntries (carrierEquiv D g).toAlgHom V (loopMatrix D g l V) :=
  loopMat_eq (fun V _ f v => by rw [ι_loopMap]; exact loopLeg_tmul D l V f v) V

variable (D g) in
/-- The matrices with entries in the moduli algebra whose operators are morphisms of
`Rep_q(G)`. -/
def morphismMatrices (V : FreeLusztigRep G ℂ q) :
    Submonoid (Module.End ℂ V.obj.V ⊗[ℂ] moduliAlgebra D g) where
  carrier := {T | ∃ p : ofFree V ⊗ moduliObject D g ⟶ ofFree V ⊗ moduliObject D g,
    lin p = applyExtend (onEntries (carrierEquiv D g).toAlgHom V T)}
  mul_mem' := by
    rintro S T ⟨p, hp⟩ ⟨r, hr⟩
    refine ⟨r ≫ p, ?_⟩
    rw [map_mul, applyExtend_mul, ← hp, ← hr]
    rfl
  one_mem' := by
    have h := congrArg applyExtend (onEntries (carrierEquiv D g).toAlgHom V).map_one'
    exact ⟨𝟙 _, ((h.trans (applyExtend_const (1 : Module.End ℂ V.obj.V))).trans
      (LinearMap.rTensor_id _ _)).symm⟩

include F in
/-- The operators of the matrices of the loops are morphisms. -/
theorem loopMatrix_mem_morphismMatrices (l : SurfaceLoop g) (V : FreeLusztigRep G ℂ q) :
    loopMatrix D g l V ∈ morphismMatrices D g V :=
  ⟨operator (coact F (ofFree V)) (loopMap D l F), by
    rw [← applyExtend_loopMat, loopMat_loopMap]⟩

omit [BraidedCategory (LocallyFiniteLusztigRep G ℂ q)] in
/-- An operator on a vector, evaluated, is a coefficient of its matrix. -/
theorem dualEval_tmul {V : LocallyFiniteLusztigRep G ℂ q} [HasRightDual V]
    {T : Module.End ℂ (freeObj V).obj.V ⊗[ℂ] moduliAlgebra D g}
    {p : V ⊗ moduliObject D g ⟶ V ⊗ moduliObject D g}
    (hp : lin p = applyExtend (onEntries (carrierEquiv D g).toAlgHom (freeObj V) T))
    (f : (Vᘁ : LocallyFiniteLusztigRep G ℂ q).obj.V) (v : V.obj.V) :
    lin (dualEval V ((ρ_ V).inv ≫ V ◁ η[moduliObject D g] ≫ p)) (f ⊗ₜ[ℂ] v) =
      toRep D g (coef T v (toForm V f)) := by
  let M := Carrier (moduliObject D g)
  let ev : (Vᘁ : LocallyFiniteLusztigRep G ℂ q).obj.V ⊗[ℂ] V.obj.V →ₗ[ℂ] ℂ := lin (ε_ V (Vᘁ))
  have key : ∀ y : V.obj.V ⊗[ℂ] M, TensorProduct.lid ℂ M (ev.rTensor M
      ((TensorProduct.assoc ℂ _ _ _).symm (f ⊗ₜ[ℂ] y))) =
        TensorProduct.lid ℂ M ((toForm V f).rTensor M y) := fun y => by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul w b => rfl
    | add s t hs ht => simp only [map_add, TensorProduct.tmul_add, hs, ht]
  have h1 : lin p (v ⊗ₜ[ℂ] (1 : M)) =
      applyMatrix (onEntries (carrierEquiv D g).toAlgHom (freeObj V) T) v :=
    (LinearMap.congr_fun hp _).trans (applyExtend_tmul_one _ v)
  refine (key (lin p (v ⊗ₜ[ℂ] (1 : M)))).trans ?_
  rw [h1]
  exact (coef_eq_applyMatrix _ _ _).symm.trans (entriesOf_map (carrierEquiv D g).toAlgHom T _)

variable (F) in
/-- **Natural matrices are those of a map of the coend**, if their operators are morphisms. -/
theorem exists_map_of_natural
    {T : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] moduliAlgebra D g}
    (hT : ∀ V, T V ∈ morphismMatrices D g V)
    (hn : ∀ {V W : FreeLusztigRep G ℂ q} (f : V ⟶ W), EndIntertwines f.hom.1 (T V) (T W)) :
    ∃ j : F.X ⟶ moduliObject D g,
      ∀ V, loopMat j V = onEntries (carrierEquiv D g).toAlgHom V (T V) := by
  choose p hp using hT
  let leg := fun (V : LocallyFiniteLusztigRep G ℂ q) (_ : HasRightDual V) =>
    dualEval V ((ρ_ V).inv ≫ V ◁ η[moduliObject D g] ≫
      (show V ⊗ moduliObject D g ⟶ V ⊗ moduliObject D g from p (freeObj V)))
  have hleg : ∀ (V : LocallyFiniteLusztigRep G ℂ q) (i : HasRightDual V)
      (f : (Vᘁ : LocallyFiniteLusztigRep G ℂ q).obj.V) (v : V.obj.V),
      lin (leg V i) (f ⊗ₜ[ℂ] v) = toRep D g (coef (T (freeObj V)) v (toForm V f)) :=
    fun V _ f v => dualEval_tmul (V := V) (p := p (freeObj V)) (hp (freeObj V)) f v
  obtain ⟨j, hj⟩ := F.exists_desc leg fun V W iV iW f => by
    refine lin_ext (TensorProduct.ext' fun φ v => ?_)
    refine (hleg V iV _ v).trans (Eq.trans (congrArg (toRep D g) ?_) (hleg W iW φ _).symm)
    let f' : freeObj V ⟶ freeObj W := ObjectProperty.homMk f.hom
    have e : toForm V ((rightAdjointMate f).hom.1 φ) = toForm W φ ∘ₗ f'.hom.1 :=
      LinearMap.ext fun w =>
        congrArg (fun k => k.hom.1 (φ ⊗ₜ[ℂ] w)) (rightAdjointMate_comp_evaluation f)
    exact (congrArg (coef (T (freeObj V)) v) e).trans ((hn f').coef_eq v (toForm W φ)).symm
  exact ⟨j, loopMat_eq fun V i f v =>
    (LinearMap.congr_fun (congrArg lin (hj V)) _).trans (hleg V i f v)⟩

end Values

section Algebra

variable [BraidedCategory (LocallyFiniteLusztigRep G ℂ q)]
  {F : CoendAlgebra (LocallyFiniteLusztigRep G ℂ q)} {D : RibbonDatum G ℂ q}
  {X : LocallyFiniteLusztigRep G ℂ q} [MonObj X]

/-- The inverse of the braiding of two objects of finite dimension. -/
theorem braiding_inv_comp_comm (hβ : IsRBraiding D) (U V : FreeLusztigRep G ℂ q) :
    (show V.obj.V ⊗[ℂ] U.obj.V →ₗ[ℂ] U.obj.V ⊗[ℂ] V.obj.V from
      lin (β_ (ofFree U) (ofFree V)).inv) ∘ₗ
        (TensorProduct.comm ℂ U.obj.V V.obj.V).toLinearMap = rMatrixInv D U V := by
  let d : V.obj.V ⊗[ℂ] U.obj.V →ₗ[ℂ] U.obj.V ⊗[ℂ] V.obj.V :=
    lin (β_ (ofFree U) (ofFree V)).inv
  have h0 : d ∘ₗ braidLin U V = LinearMap.id :=
    congrArg lin (β_ (ofFree U) (ofFree V)).hom_inv_id
  rw [hβ, ← LinearMap.comp_assoc] at h0
  exact (Units.inv_eq_of_mul_eq_one_left (u := rFamily D U V) h0).symm

/-- The operator of a tensor product, from the fusion of the matrices. -/
theorem operator_tensor_of_isLoopFamily (hβ : IsRBraiding D) {j : F.X ⟶ X}
    (h : ShortProofs.CharacterVariety.Model.IsLoopFamily (rFamily D) (loopMat j))
    (U V : FreeLusztigRep G ℂ q) :
    operator (@coact _ _ _ _ F (ofFree U ⊗ ofFree V) hasRightDualTensor) j =
      (α_ (ofFree U) (ofFree V) X).hom ≫ (ofFree U ◁ operator (coact F (ofFree V)) j ≫
        conjLeft (ofFree V) (operator (coact F (ofFree U)) j)) ≫
          (α_ (ofFree U) (ofFree V) X).inv := by
  have h1 : lin (operator (@coact _ _ _ _ F (ofFree U ⊗ ofFree V) hasRightDualTensor) j) =
      applyExtend (loopMat j (U ⊗ V)) := by
    rw [applyExtend_loopMat]
    congr 2
    exact coact_congr _ _ _
  have h2 := lin_conjLeft (hβ U V) (braiding_inv_comp_comm hβ U V) (applyExtend_loopMat j U).symm
  have h3 : Slot.sc (Carrier X) (rMatrixInv D U V) * leftFactor V.obj.V (loopMat j U) *
      Slot.sc (Carrier X) (rMatrix D U V) * rightFactor U.obj.V (loopMat j V) =
        tensorValue (loopMat j) U V := by
    have h4 := congrArg (Slot.sc (Carrier X) (rMatrixInv D U V) * ·) (h.fusion U V)
    simp only [← _root_.mul_assoc] at h4
    refine h4.symm.trans ?_
    have h5 : Slot.sc (Carrier X) (rMatrixInv D U V) * Slot.sc (Carrier X) (rFamily D U V).1 = 1 :=
      (map_mul _ _ _).symm.trans ((congrArg _ (rMatrixInv_mul_rMatrix D U V)).trans rfl)
    rw [h5, _root_.one_mul]
  refine lin_ext (h1.trans ?_)
  refine (congrArg applyExtend h3.symm).trans ?_
  rw [applyExtend_mul, ← h2, applyExtend_rightFactor_loopMat]
  refine congrArg lin (?_ : onRight (ofFree U) (operator (coact F (ofFree V)) j) ≫
    (α_ (ofFree U) (ofFree V) X).hom ≫ conjLeft (ofFree V) (operator (coact F (ofFree U)) j) ≫
      (α_ (ofFree U) (ofFree V) X).inv = _)
  simp only [onRight, Category.assoc, Iso.inv_hom_id_assoc]

/-- **A map of the coend whose matrices are a loop family is a map of algebras.** -/
theorem map_mul_of_isLoopFamily (hβ : IsRBraiding D) {j : F.X ⟶ X}
    (h : ShortProofs.CharacterVariety.Model.IsLoopFamily (rFamily D) (loopMat j)) :
    F.one ≫ j = η[X] ∧ F.mul ≫ j = (j ⊗ₘ j) ≫ μ[X] := by
  constructor
  · have h1 : @coact _ _ _ _ F (ofFree (𝟙_ (FreeLusztigRep G ℂ q))) (hasRightDualOfFree _) ≫
        ofFree (𝟙_ (FreeLusztigRep G ℂ q)) ◁ j = (λ_ (𝟙_ _)).inv ≫ 𝟙_ _ ◁ (F.one ≫ j) := by
      rw [MonoidalCategory.whiskerLeft_comp, ← Category.assoc, ← coact_unit]
      congr 1
      exact coact_congr _ _ _
    have h2 : (1 : ℂ) ⊗ₜ[ℂ] (lin (F.one ≫ j) (1 : ℂ) : Carrier X) =
        (1 : ℂ) ⊗ₜ[ℂ] (1 : Carrier X) := by
      have h3 := (applyMatrix_loopMat j (𝟙_ (FreeLusztigRep G ℂ q)) (1 : ℂ)).symm.trans
        (congrArg (fun T => applyMatrix T (1 : ℂ)) h.unit)
      exact (LinearMap.congr_fun (congrArg lin h1) (1 : ℂ)).symm.trans (h3.trans rfl)
    have h4 := congrArg (TensorProduct.lid ℂ (Carrier X)) h2
    rw [TensorProduct.lid_tmul, TensorProduct.lid_tmul, one_smul, one_smul] at h4
    exact lin_ext (LinearMap.ext_ring h4)
  have hop : ∀ (V : LocallyFiniteLusztigRep G ℂ q) [HasRightDual V],
      AGS.matrixOperator (j ▷ X ≫ μ[X]) (F.ι V) = operator (coact F V) j := fun V _ =>
    (matrixOperator_whiskerRight j μ[X] (F.ι V)).trans (mulOperator_ι j V)
  have key : F.mul ▷ X ≫ j ▷ X ≫ μ[X] =
      (α_ F.X F.X X).hom ≫ F.X ◁ (j ▷ X ≫ μ[X]) ≫ j ▷ X ≫ μ[X] :=
    mul_comp_of_tensor fun U V _ _ => by
      rw [hop U, hop V]
      refine (@matrixOperator_whiskerRight _ _ _ _ _ _ j μ[X] (U ⊗ V) hasRightDualTensor _).trans ?_
      refine (@mulOperator_ι _ _ _ _ F X _ j (U ⊗ V) hasRightDualTensor).trans ?_
      have h1 := operator_tensor_of_isLoopFamily hβ h (freeObj U) (freeObj V)
      rw [coact_congr U _ (hasRightDualOfFree (freeObj U)),
        coact_congr V _ (hasRightDualOfFree (freeObj V))]
      refine Eq.trans ?_ h1
      congr 1
      exact coact_congr _ _ _
  refine eq_of_whiskerRight_mul ?_
  rw [comp_whiskerRight_assoc, key, comp_whiskerRight_assoc, MonObj.mul_assoc,
    MonoidalCategory.tensorHom_def']
  calc _ = 𝟙 _ ⊗≫ F.X ◁ j ▷ X ⊗≫ (F.X ◁ μ[X] ≫ j ▷ X) ≫ μ[X] := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

end Algebra

end FurtherNotions.ModuliAlgebra

end
