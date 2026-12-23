import Canon.Other.Proofs.Category.EndomorphismMomentMap
import Canon.Other.Proofs.Lemmas.Category.BraidedModuleCategory
import Canon.Other.Proofs.Lemmas.Category.Coend.Algebra
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Existence and uniqueness of the moment map of internal endomorphisms

Every object of a braided module category which has an algebra of internal endomorphisms has a
quantum moment map into it: the two axioms of the loop make the family of loops contracted with
the duals multiplicative. Two moment maps of one object differ by exactly the isomorphism of their
algebras.

## Main results

* `Canon.exists_isEndomorphismMomentMap`: existence.
* `Canon.IsEndomorphismMomentMap.exists_iso`: uniqueness.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction ExactPairing

noncomputable section

namespace Canon

universe v u u'

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
  {M : Type u'} [Category.{v} M] [MonoidalLeftAction A M] [BraidedModuleCategory A M]

open BraidedModuleCategory (loop)

/-- The loop of `V` around `N`, with `X` standing to the left of both. -/
def whiskeredLoop (N : M) (X V : A) : (X ⊗ V) ⊙ₗ N ⟶ (X ⊗ V) ⊙ₗ N :=
  (αₗ X V N).hom ≫ X ⊴ₗ (loop V N).hom ≫ (αₗ X V N).inv

/-- The pair of `V` lets `V` loop around `N` and is then contracted. -/
def loopContraction (N : M) (V : A) [HasRightDual V] : ((Vᘁ : A) ⊗ V) ⊙ₗ N ⟶ N :=
  whiskeredLoop N (Vᘁ : A) V ≫ ε_ V (Vᘁ : A) ⊵ₗ N ≫ (λₗ[A] N).hom

variable (N : M)

theorem whiskeredLoop_natural {X X' : A} (f : X ⟶ X') (V : A) :
    (f ▷ V) ⊵ₗ N ≫ whiskeredLoop N X' V = whiskeredLoop N X V ≫ (f ▷ V) ⊵ₗ N := by
  simp only [whiskeredLoop, whiskerRight_actionHomLeft, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← action_exchange_assoc]

theorem whiskeredLoop_natural' (X : A) {V V' : A} (g : V ⟶ V') :
    (X ◁ g) ⊵ₗ N ≫ whiskeredLoop N X V' = whiskeredLoop N X V ≫ (X ◁ g) ⊵ₗ N := by
  simp only [whiskeredLoop, whiskerLeft_actionHomLeft, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← actionHomRight_comp_assoc, BraidedModuleCategory.loop_naturality_left,
    actionHomRight_comp_assoc]

theorem whiskeredLoop_tensor (X Y V : A) :
    whiskeredLoop N (X ⊗ Y) V =
      (α_ X Y V).hom ⊵ₗ N ≫ (αₗ X (Y ⊗ V) N).hom ≫ X ⊴ₗ whiskeredLoop N Y V ≫
        (αₗ X (Y ⊗ V) N).inv ≫ (α_ X Y V).inv ⊵ₗ N := by
  simp only [whiskeredLoop]
  rw [← cancel_mono ((α_ X Y V).hom ⊵ₗ N ≫ (αₗ X (Y ⊗ V) N).hom ≫ X ⊴ₗ (αₗ Y V N).hom)]
  simp only [Category.assoc, tensor_actionHomRight, actionHomRight_comp,
    inv_hom_actionHomLeft_assoc, Iso.inv_hom_id_assoc, actionHomRight_inv_hom, Category.comp_id]
  rw [associator_actionHom]
  simp

/-- The loop of a tensor product is made of the two loops and a braiding undone afterwards. -/
theorem loop_tensor_hom (V W : A) :
    (loop (V ⊗ W) N).hom =
      whiskeredLoop N V W ≫ (β_ V W).hom ⊵ₗ N ≫ whiskeredLoop N W V ≫ (β_ V W).inv ⊵ₗ N := by
  have h := BraidedModuleCategory.loop_naturality_left (A := A) ((β_ V W).hom ≫ (β_ W V).hom) N
  rw [BraidedModuleCategory.loop_tensor, BraidedModuleCategory.loop_action] at h ⊢
  simp only [whiskeredLoop, comp_actionHomLeft, Category.assoc,
    Iso.hom_inv_id, Category.comp_id, hom_inv_actionHomLeft_assoc] at h ⊢
  rw [← cancel_mono ((β_ V W).hom ⊵ₗ N), ← cancel_mono ((β_ W V).hom ⊵ₗ N)]
  simp only [Category.assoc, inv_hom_actionHomLeft_assoc]
  exact h.symm.trans (by simp)

/-- The loop of a tensor product with `X` standing to the left. -/
theorem whiskeredLoop_tensor_right (X V W : A) :
    whiskeredLoop N X (V ⊗ W) =
      (α_ X V W).inv ⊵ₗ N ≫ whiskeredLoop N (X ⊗ V) W ≫
        ((α_ X V W).hom ≫ X ◁ (β_ V W).hom ≫ (α_ X W V).inv) ⊵ₗ N ≫
        whiskeredLoop N (X ⊗ W) V ≫ ((α_ X W V).hom ≫ X ◁ (β_ V W).inv) ⊵ₗ N := by
  rw [whiskeredLoop_tensor N X V W, whiskeredLoop_tensor N X W V,
    show whiskeredLoop N X (V ⊗ W) = _ from rfl, whiskeredLoop, loop_tensor_hom]
  simp [← comp_actionHomLeft_assoc, -tensor_actionHomRight]

theorem loopContraction_dinatural {V W : A} [HasRightDual V] [HasRightDual W] (g : V ⟶ W) :
    ((Wᘁ : A) ◁ g) ⊵ₗ N ≫ loopContraction N W = (gᘁ ▷ V) ⊵ₗ N ≫ loopContraction N V := by
  unfold loopContraction
  rw [← Category.assoc, whiskeredLoop_natural', ← Category.assoc ((gᘁ ▷ V) ⊵ₗ N),
    whiskeredLoop_natural]
  simp only [Category.assoc, ← comp_actionHomLeft_assoc, rightAdjointMate_comp_evaluation]

theorem loopContraction_unit :
    (λ_ (𝟙_ A)).inv ⊵ₗ N ≫ loopContraction N (𝟙_ A) = (λₗ[A] N).hom := by
  have h : ε_ (𝟙_ A) ((𝟙_ A)ᘁ : A) = (ρ_ (𝟙_ A)).hom := rfl
  simp only [loopContraction, whiskeredLoop, BraidedModuleCategory.loop_unit, actionHomRight_id,
    Category.id_comp, h]
  rw [Iso.hom_inv_id, Category.id_comp, ← comp_actionHomLeft_assoc, ← unitors_equal, Iso.inv_hom_id,
      id_actionHomLeft,
    Category.id_comp]

/-- The braiding undone after the loops, followed by the evaluation of a tensor product, is the
braiding of the dual of the first object past the second followed by the two evaluations. -/
theorem braiding_inv_evaluation_tensor (V W : A) [HasRightDual V] [HasRightDual W] :
    (α_ ((Wᘁ : A) ⊗ (Vᘁ : A)) W V).hom ≫ ((Wᘁ : A) ⊗ (Vᘁ : A)) ◁ (β_ V W).inv ≫
        @evaluation A _ _ (V ⊗ W) ((Wᘁ : A) ⊗ (Vᘁ : A)) ExactPairing.tensor =
      ((α_ (Wᘁ : A) (Vᘁ : A) W).hom ≫ (Wᘁ : A) ◁ (β_ (Vᘁ : A) W).hom ≫
          (α_ (Wᘁ : A) W (Vᘁ : A)).inv ≫ ε_ W (Wᘁ : A) ▷ (Vᘁ : A) ≫ (λ_ (Vᘁ : A)).hom) ▷ V ≫
        ε_ V (Vᘁ : A) := by
  have h : (Vᘁ : A) ◁ (β_ V W).inv ≫ (α_ (Vᘁ : A) V W).inv ≫ ε_ V (Vᘁ : A) ▷ W =
      (α_ (Vᘁ : A) W V).inv ≫ (β_ (Vᘁ : A) W).hom ▷ V ≫ (α_ W (Vᘁ : A) V).hom ≫
        W ◁ ε_ V (Vᘁ : A) ≫ (ρ_ W).hom ≫ (λ_ W).inv := by
    rw [← cancel_epi ((Vᘁ : A) ◁ (β_ V W).hom), whiskerLeft_hom_inv_assoc]
    calc _ = 𝟙 _ ⊗≫ (ε_ V (Vᘁ : A) ▷ W ≫ (β_ (𝟙_ A) W).hom) ⊗≫ 𝟙 _ := by
          rw [braiding_tensorUnit_left]; monoidal
      _ = _ := by
          rw [BraidedCategory.braiding_naturality_left,
            BraidedCategory.braiding_tensor_left_hom]
          monoidal
  rw [ExactPairing.tensor_evaluation]
  calc _ = 𝟙 _ ⊗≫ (Wᘁ : A) ◁ ((Vᘁ : A) ◁ (β_ V W).inv ≫ (α_ (Vᘁ : A) V W).inv ≫
        ε_ V (Vᘁ : A) ▷ W) ⊗≫ ε_ W (Wᘁ : A) := by monoidal
    _ = 𝟙 _ ⊗≫ (Wᘁ : A) ◁ (β_ (Vᘁ : A) W).hom ▷ V ⊗≫
        (((Wᘁ : A) ⊗ W) ◁ ε_ V (Vᘁ : A) ≫ ε_ W (Wᘁ : A) ▷ 𝟙_ A) ⊗≫ 𝟙 _ := by
      rw [h]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- The second pair passes the whole first pair: first its dual, then the object. -/
theorem pair_passes_pair (V W : A) [HasRightDual V] [HasRightDual W] :
    ((β_ ((Vᘁ : A) ⊗ V) (Wᘁ : A)).hom ≫ (α_ (Wᘁ : A) (Vᘁ : A) V).inv) ▷ W ≫
        (α_ ((Wᘁ : A) ⊗ (Vᘁ : A)) V W).hom ≫ ((Wᘁ : A) ⊗ (Vᘁ : A)) ◁ (β_ V W).hom ≫
        (α_ ((Wᘁ : A) ⊗ (Vᘁ : A)) W V).inv ≫
        ((α_ (Wᘁ : A) (Vᘁ : A) W).hom ≫ (Wᘁ : A) ◁ (β_ (Vᘁ : A) W).hom ≫
          (α_ (Wᘁ : A) W (Vᘁ : A)).inv ≫ ε_ W (Wᘁ : A) ▷ (Vᘁ : A) ≫ (λ_ (Vᘁ : A)).hom) ▷ V =
      (α_ ((Vᘁ : A) ⊗ V) (Wᘁ : A) W).hom ≫ ((Vᘁ : A) ⊗ V) ◁ ε_ W (Wᘁ : A) ≫
        (ρ_ ((Vᘁ : A) ⊗ V)).hom := by
  calc _ = 𝟙 _ ⊗≫ (β_ ((Vᘁ : A) ⊗ V) (Wᘁ : A)).hom ▷ W ⊗≫
        (Wᘁ : A) ◁ (β_ ((Vᘁ : A) ⊗ V) W).hom ⊗≫ ε_ W (Wᘁ : A) ▷ ((Vᘁ : A) ⊗ V) ⊗≫ 𝟙 _ := by
          rw [BraidedCategory.braiding_tensor_left_hom (Vᘁ : A) V W]; monoidal
    _ = 𝟙 _ ⊗≫ ((β_ ((Vᘁ : A) ⊗ V) ((Wᘁ : A) ⊗ W)).hom ≫
        ε_ W (Wᘁ : A) ▷ ((Vᘁ : A) ⊗ V)) ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.braiding_tensor_right_hom]; monoidal
    _ = _ := by
      rw [← BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right]
      monoidal

/-- The contracted loops are multiplicative. -/
theorem loopContraction_mul (V W : A) [HasRightDual V] [HasRightDual W] :
    coendMulComponent V W ⊵ₗ N ≫ @loopContraction A _ _ _ M _ _ _ N (V ⊗ W) hasRightDualTensor =
      (αₗ ((Vᘁ : A) ⊗ V) ((Wᘁ : A) ⊗ W) N).hom ≫
        ((Vᘁ : A) ⊗ V) ⊴ₗ loopContraction N W ≫ loopContraction N V := by
  set g : ((Wᘁ : A) ⊗ (Vᘁ : A)) ⊗ W ⟶ (Vᘁ : A) := (α_ (Wᘁ : A) (Vᘁ : A) W).hom ≫
    (Wᘁ : A) ◁ (β_ (Vᘁ : A) W).hom ≫ (α_ (Wᘁ : A) W (Vᘁ : A)).inv ≫
    ε_ W (Wᘁ : A) ▷ (Vᘁ : A) ≫ (λ_ (Vᘁ : A)).hom
  have hr : ∀ Z : A, Z ⊴ₗ loopContraction N W = (αₗ Z ((Wᘁ : A) ⊗ W) N).inv ≫
      (α_ Z (Wᘁ : A) W).inv ⊵ₗ N ≫ whiskeredLoop N (Z ⊗ (Wᘁ : A)) W ≫
      ((α_ Z (Wᘁ : A) W).hom ≫ Z ◁ ε_ W (Wᘁ : A) ≫ (ρ_ Z).hom) ⊵ₗ N := fun Z => by
    rw [whiskeredLoop_tensor]
    simp [loopContraction]
  have hl := whiskeredLoop_tensor_right N ((Wᘁ : A) ⊗ (Vᘁ : A)) V W
  have he := braiding_inv_evaluation_tensor V W
  have hp := pair_passes_pair V W
  have hc : coendMulComponent V W ≫ (α_ ((Wᘁ : A) ⊗ (Vᘁ : A)) V W).inv =
      (α_ ((Vᘁ : A) ⊗ V) (Wᘁ : A) W).inv ≫
        ((β_ ((Vᘁ : A) ⊗ V) (Wᘁ : A)).hom ≫ (α_ (Wᘁ : A) (Vᘁ : A) V).inv) ▷ W := by
    simp only [coendMulComponent]; monoidal
  rw [hr ((Vᘁ : A) ⊗ V)]
  show coendMulComponent V W ⊵ₗ N ≫ whiskeredLoop N ((Wᘁ : A) ⊗ (Vᘁ : A)) (V ⊗ W) ≫
      @evaluation A _ _ (V ⊗ W) ((Wᘁ : A) ⊗ (Vᘁ : A)) ExactPairing.tensor ⊵ₗ N ≫ _ = _
  rw [hl]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_actionHomLeft_assoc (coendMulComponent V W), hc, comp_actionHomLeft_assoc]
  congr 1
  rw [← Category.assoc _ (whiskeredLoop N (((Wᘁ : A) ⊗ (Vᘁ : A)) ⊗ V) W), whiskeredLoop_natural,
      Category.assoc]
  congr 1
  rw [← comp_actionHomLeft_assoc ((α_ ((Wᘁ : A) ⊗ (Vᘁ : A)) W V).hom ≫ ((Wᘁ : A) ⊗ (Vᘁ : A)) ◁
      (β_ V W).inv), Category.assoc, he,
    comp_actionHomLeft_assoc (g ▷ V)]
  rw [← Category.assoc (whiskeredLoop N (((Wᘁ : A) ⊗ (Vᘁ : A)) ⊗ W) V), ← whiskeredLoop_natural,
      Category.assoc,
    ← comp_actionHomLeft_assoc, ← comp_actionHomLeft_assoc]
  simp only [Category.assoc]
  rw [hp]
  rfl

variable {N}

omit [BraidedCategory A] [BraidedModuleCategory A M] in
/-- Two maps into an object acting on `N` act one after the other. -/
theorem tensorHom_actionHomLeft {P Q B : A} (ev : B ⊙ₗ N ⟶ N) (f : P ⟶ B) (g : Q ⟶ B) :
    (f ⊗ₘ g) ⊵ₗ N ≫ (αₗ B B N).hom ≫ B ⊴ₗ ev ≫ ev =
      (αₗ P Q N).hom ≫ P ⊴ₗ (g ⊵ₗ N ≫ ev) ≫ f ⊵ₗ N ≫ ev := by
  simp [tensorHom_def', action_exchange_assoc]

/-- An algebra of internal endomorphisms receives an algebra map from the coend algebra which,
evaluated, is the contracted loop. -/
theorem exists_momentMap_internalEval (F : CoendAlgebra A) {C : Mon A}
    (e : ((actionRight A N).op ⋙ yoneda.obj N).RepresentableBy C.X) (he : IsCompositionRep e) :
    ∃ f : F.toMon ⟶ C, ∀ (V : A) [HasRightDual V],
      (F.ι V ≫ f.hom) ⊵ₗ N ≫ internalEval e = loopContraction N V := by
  let c : CoendCowedge A :=
    { pt := C.X
      ι := fun V _ => e.homEquiv.symm (loopContraction N V)
      dinatural := fun {V W} _ _ g => internalEval_ext e (by
        rw [comp_actionHomLeft, comp_actionHomLeft, Category.assoc, Category.assoc,
          symm_internalEval, symm_internalEval, loopContraction_dinatural]) }
  obtain ⟨φ, hφ, -⟩ := F.isUniversal c
  have hev : ∀ (V : A) [HasRightDual V],
      (F.ι V ≫ φ) ⊵ₗ N ≫ internalEval e = loopContraction N V := fun V _ => by
    rw [hφ V]; exact symm_internalEval e _
  let := F.monObj
  have h₁ : MonObj.one ≫ φ = MonObj.one (X := C.X) := internalEval_ext e (by
    rw [F.one_ι, Category.assoc, comp_actionHomLeft, Category.assoc, hev, loopContraction_unit,
      he.1])
  have h₂ : MonObj.mul ≫ φ = (φ ⊗ₘ φ) ≫ MonObj.mul (X := C.X) := by
    refine F.tensor_hom_ext _ _ fun V W _ _ => internalEval_ext e ?_
    have hm : (F.ι V ⊗ₘ F.ι W) ≫ MonObj.mul ≫ φ =
        coendMulComponent V W ≫ (@CoendCowedge.ι _ _ _ F.toCoendCowedge (V ⊗ W)
          hasRightDualTensor ≫ φ) :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ φ) (F.mul_ι V W)).trans (Category.assoc _ _ _))
    refine (congrArg (fun t => t ⊵ₗ N ≫ internalEval e) hm).trans ?_
    refine ((congrArg (· ≫ internalEval e) (comp_actionHomLeft (coendMulComponent V W) _ N)).trans
      (Category.assoc _ _ _)).trans ?_
    refine ((congrArg (coendMulComponent V W ⊵ₗ N ≫ ·) (@hev (V ⊗ W) hasRightDualTensor)).trans
      (loopContraction_mul N V W)).trans ?_
    rw [tensorHom_comp_tensorHom_assoc, comp_actionHomLeft, Category.assoc, he.2, ← hev W, ← hev V]
    exact (tensorHom_actionHomLeft (internalEval e) _ _).symm
  exact ⟨@Mon.Hom.mk' A _ _ F.toMon C φ h₁ h₂, fun V _ => hev V⟩

/-- Every object with an algebra of internal endomorphisms has a quantum moment map into it. -/
theorem exists_isEndomorphismMomentMap (F : CoendAlgebra A) {C : Mon A}
    (e : ((actionRight A N).op ⋙ yoneda.obj N).RepresentableBy C.X) (he : IsCompositionRep e) :
    ∃ f : F.toMon ⟶ C, IsEndomorphismMomentMap N C F f := by
  obtain ⟨f, hf⟩ := exists_momentMap_internalEval F e he
  refine ⟨f, e, he, fun V _ => (hf V).trans ?_⟩
  simp [loopContraction, whiskeredLoop]

/-- Two moment maps of one object differ by an isomorphism of algebras. -/
theorem IsEndomorphismMomentMap.exists_iso {F : CoendAlgebra A} {C C' : Mon A}
    {f : F.toMon ⟶ C} {f' : F.toMon ⟶ C'} (h : IsEndomorphismMomentMap N C F f)
    (h' : IsEndomorphismMomentMap N C' F f') : ∃ φ : C ≅ C', f ≫ φ.hom = f' := by
  obtain ⟨e, ⟨hη, hμ⟩, hf⟩ := h
  obtain ⟨e', ⟨hη', hμ'⟩, hf'⟩ := h'
  let g : C.X ⟶ C'.X := e'.homEquiv.symm (internalEval e)
  let g' : C'.X ⟶ C.X := e.homEquiv.symm (internalEval e')
  have hg : g ⊵ₗ N ≫ internalEval e' = internalEval e := symm_internalEval e' _
  have hg' : g' ⊵ₗ N ≫ internalEval e = internalEval e' := symm_internalEval e _
  have h₁ : MonObj.one ≫ g = MonObj.one (X := C'.X) := internalEval_ext e' (by
    rw [comp_actionHomLeft, Category.assoc, hg, hη, hη'])
  have h₂ : MonObj.mul ≫ g = (g ⊗ₘ g) ≫ MonObj.mul (X := C'.X) := internalEval_ext e' (by
    rw [comp_actionHomLeft, Category.assoc, hg, hμ, comp_actionHomLeft, Category.assoc, hμ']
    conv_lhs => rw [← hg]
    simp [tensorHom_def', action_exchange_assoc])
  let i : C.X ≅ C'.X := ⟨g, g',
    internalEval_ext e (by
      rw [comp_actionHomLeft, Category.assoc, hg', hg, id_actionHomLeft, Category.id_comp]),
    internalEval_ext e' (by
      rw [comp_actionHomLeft, Category.assoc, hg, hg', id_actionHomLeft, Category.id_comp])⟩
  refine ⟨Mon.mkIso i h₁ h₂, Mon.Hom.ext (F.isUniversal.hom_ext fun V _ => internalEval_ext e' ?_)⟩
  show (F.ι V ≫ f.hom ≫ g) ⊵ₗ N ≫ internalEval e' = _
  rw [← Category.assoc, comp_actionHomLeft, Category.assoc, hg, hf V, hf' V]

end Canon

end
