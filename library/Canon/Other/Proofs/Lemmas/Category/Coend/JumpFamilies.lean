import Canon.Other.Proofs.Lemmas.Category.Pattern.Jump

/-!
# Natural families on the maps out of a tensor product and the coend

A natural family of operations on the maps `x ⊗ y ⟶ N` is, on objects `x` with a left dual, the
jump into the coend followed by exactly one map `pt ⊗ N ⟶ N`, and maps out of `(pt ⊗ pt) ⊗ N` are
fixed by their composites with the double jumps.

See more: Ben-Zvi, Brochier, Jordan, *Integrating quantum groups over surfaces*, Section 5.2.

## Main definitions

* `Canon.CoendCowedge.jumpApply`: a map `pt ⊗ N ⟶ N` after the jump.

## Main results

* `Canon.CoendCowedge.IsUniversal.existsUnique_jumpApply`
* `Canon.CoendAlgebra.hom_ext_of_doubleJump`
-/

open CategoryTheory MonoidalCategory ExactPairing

noncomputable section

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The evaluation next to `N`. -/
def evaluationNext (W w N : C) [ExactPairing W w] : w ⊗ (W ⊗ N) ⟶ N :=
  (α_ w W N).inv ≫ ε_ W w ▷ N ≫ (λ_ N).hom

theorem eq_whiskerLeft_comp_evaluationNext (W w : C) [ExactPairing W w] {z N : C}
    (f : w ⊗ z ⟶ N) : w ◁ tensorLeftHomEquiv z W w N f ≫ evaluationNext W w N = f :=
  (tensorLeftHomEquiv z W w N).symm_apply_apply f

/-- A transpose next to `N` followed by the evaluation is the map it transposes. -/
theorem tensorRightHomEquiv_comp_evaluationNext (W w N : C) [ExactPairing W w] {Z : C}
    (m : w ⊗ W ⟶ Z) :
    tensorRightHomEquiv w W w Z m ▷ (W ⊗ N) ≫ (α_ _ _ _).hom ≫ Z ◁ evaluationNext W w N =
      (α_ w W N).inv ≫ m ▷ N := by
  conv_rhs => rw [← (tensorRightHomEquiv w W w Z).symm_apply_apply m]
  simp only [evaluationNext, tensorRightHomEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  monoidal

/-- A map out of `Z ⊗ N` after a transpose next to `N`. -/
theorem tensorRightHomEquiv_comp_evaluationNext_comp (W w N : C) [ExactPairing W w] {Z : C}
    (m : w ⊗ W ⟶ Z) (p : Z ⊗ N ⟶ N) :
    tensorRightHomEquiv w W w Z m ▷ (W ⊗ N) ≫ (α_ _ _ _).hom ≫ Z ◁ evaluationNext W w N ≫ p =
      (α_ w W N).inv ≫ m ▷ N ≫ p := by
  rw [reassoc_of% tensorRightHomEquiv_comp_evaluationNext W w N m]

namespace CoendCowedge

variable (c : CoendCowedge C)

/-- A map `pt ⊗ N ⟶ N` after the jump of `x`. -/
def jumpApply {N : C} (γ : c.pt ⊗ N ⟶ N) (V x : C) [ExactPairing V x] {y : C}
    (f : x ⊗ y ⟶ N) : x ⊗ y ⟶ N :=
  c.pairJump V x ▷ y ≫ (α_ c.pt x y).hom ≫ c.pt ◁ f ≫ γ

theorem whiskerLeft_comp_jumpApply {N : C} (γ : c.pt ⊗ N ⟶ N) (V x : C) [ExactPairing V x]
    {y y' : C} (h : y ⟶ y') (f : x ⊗ y' ⟶ N) :
    c.jumpApply γ V x (x ◁ h ≫ f) = x ◁ h ≫ c.jumpApply γ V x f := by
  simp only [jumpApply, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc]

theorem jumpApply_evaluationNext {N : C} (γ : c.pt ⊗ N ⟶ N) (V x : C) [ExactPairing V x] :
    c.jumpApply γ V x (evaluationNext V x N) = (α_ x V N).inv ≫ c.ιPair V x ▷ N ≫ γ :=
  tensorRightHomEquiv_comp_evaluationNext_comp V x N (c.ιPair V x) γ

variable {c} [BraidedCategory C]

/-- A family of operations on the maps `x ⊗ y ⟶ N`, natural in `x` and `y`, is the jump followed
by exactly one map out of `pt ⊗ N`. -/
theorem IsUniversal.existsUnique_jumpApply (hc : c.IsUniversal) (N : C)
    [(tensorLeft N).IsLeftAdjoint] (θ : ∀ x y : C, (x ⊗ y ⟶ N) → (x ⊗ y ⟶ N))
    (hx : ∀ {x x' : C} (f : x ⟶ x') (y : C) (g : x' ⊗ y ⟶ N),
      θ x y (f ▷ y ≫ g) = f ▷ y ≫ θ x' y g)
    (hy : ∀ (x : C) {y y' : C} (h : y ⟶ y') (g : x ⊗ y' ⟶ N),
      θ x y (x ◁ h ≫ g) = x ◁ h ≫ θ x y' g) :
    ∃! γ : c.pt ⊗ N ⟶ N, ∀ (V x : C) [ExactPairing V x] (y : C) (f : x ⊗ y ⟶ N),
      θ x y f = c.jumpApply γ V x f := by
  let g (V : C) [HasRightDual V] : ((Vᘁ : C) ⊗ V) ⊗ N ⟶ N :=
    (α_ _ _ _).hom ≫ θ (Vᘁ : C) (V ⊗ N) (evaluationNext V (Vᘁ : C) N)
  obtain ⟨γ, hγ⟩ := hc.exists_desc_whiskerRight N g fun {V W} _ _ f => by
    simp only [g]
    rw [associator_naturality_middle_assoc, associator_naturality_left_assoc, ← hy, ← hx]
    congr 2
    simp only [evaluationNext]
    rw [associator_inv_naturality_middle_assoc, associator_inv_naturality_left_assoc,
      ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, rightAdjointMate_comp_evaluation]
  have key (V x : C) [p : ExactPairing V x] :
      θ x (V ⊗ N) (evaluationNext V x N) = c.jumpApply γ V x (evaluationNext V x N) := by
    rw [jumpApply_evaluationNext]
    have h := @hγ V ⟨x⟩
    exact ((Iso.eq_inv_comp _).2 h.symm)
  refine ⟨γ, fun V x _ y f => ?_, fun γ' hγ' => hc.whiskerRight_hom_ext N fun V _ => ?_⟩
  · rw [← eq_whiskerLeft_comp_evaluationNext V x f, hy, key, whiskerLeft_comp_jumpApply]
  · rw [hγ V, ← cancel_epi (α_ _ _ _).inv]
    refine ((jumpApply_evaluationNext c γ' V (Vᘁ : C)).symm.trans
      (hγ' V (Vᘁ : C) _ _).symm).trans ?_
    simp [g]

end CoendCowedge

namespace CoendAlgebra

variable [BraidedCategory C] (F : CoendAlgebra C)

/-- Maps out of the square of the coend next to `N` are fixed after the double jumps. -/
theorem hom_ext_of_doubleJump {N : C} [(tensorLeft N).IsLeftAdjoint]
    {p q : (F.pt ⊗ F.pt) ⊗ N ⟶ N}
    (h : ∀ (V x W y : C) [ExactPairing V x] [ExactPairing W y] (z : C) (f : (x ⊗ y) ⊗ z ⟶ N),
      F.doubleJump V x W y ▷ z ≫ (α_ _ _ _).hom ≫ (F.pt ⊗ F.pt) ◁ f ≫ p =
        F.doubleJump V x W y ▷ z ≫ (α_ _ _ _).hom ≫ (F.pt ⊗ F.pt) ◁ f ≫ q) : p = q := by
  have := Functor.isLeftAdjoint_of_iso (BraidedCategory.tensorLeftIsoTensorRight N)
  let adj := Adjunction.ofIsLeftAdjoint (tensorRight N)
  refine (adj.homEquiv _ _).injective (F.tensor_hom_ext _ _ fun W V _ _ => ?_)
  rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left]
  refine congrArg _ ?_
  show (F.ι W ⊗ₘ F.ι V) ▷ N ≫ p = (F.ι W ⊗ₘ F.ι V) ▷ N ≫ q
  let := @ExactPairing.tensor C _ _ W V (Wᘁ : C) (Vᘁ : C) inferInstance inferInstance
  have e := h V (Vᘁ : C) W (Wᘁ : C) ((W ⊗ V) ⊗ N)
    (evaluationNext (W ⊗ V) ((Vᘁ : C) ⊗ (Wᘁ : C)) N)
  rw [CoendCowedge.doubleJump_eq, tensorRightHomEquiv_comp_evaluationNext_comp,
    tensorRightHomEquiv_comp_evaluationNext_comp, cancel_epi, comp_whiskerRight_assoc,
    comp_whiskerRight_assoc, cancel_epi] at e
  exact e

end CoendAlgebra

end Canon

end
