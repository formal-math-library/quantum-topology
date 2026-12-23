import Canon.Other.Proofs.Lemmas.Category.Coend.Product

/-!
# The jump of an object round a handle

An object `x` with a left dual `V` maps to the coend next to itself: the coevaluation produces
`V ⊗ x` behind it and the pair `x ⊗ V` goes to the coend. The product of two objects jumps with
the second first, its copy passing beneath the first on the way to the front, and this is exactly
the product of the coend algebra.

## Main definitions

* `Canon.CoendCowedge.pairJump`: the jump of an object with a chosen left dual.
* `Canon.CoendCowedge.doubleJump`: the jumps of two objects, the second first.

## Main results

* `Canon.CoendCowedge.pairJump_naturality`: the jump is natural.
* `Canon.CoendAlgebra.pairJump_tensor`, `Canon.CoendAlgebra.pairJump_unit`: it is multiplicative.
* `Canon.CoendAlgebra.doubleJump_hom_ext`: double jumps fix maps out of the square of the coend.
-/

open CategoryTheory MonoidalCategory ExactPairing MonObj

noncomputable section

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace CoendCowedge

variable (c : CoendCowedge C)

/-- The jump of `x` with the left dual `V`. -/
def pairJump (V x : C) [ExactPairing V x] : x ⟶ c.pt ⊗ x :=
  tensorRightHomEquiv x V x c.pt (c.ιPair V x)

theorem pairJump_eq (V x : C) [ExactPairing V x] :
    c.pairJump V x = (ρ_ x).inv ≫ x ◁ η_ V x ≫ (α_ _ _ _).inv ≫ c.ιPair V x ▷ x :=
  rfl

/-- The jump is natural; it does not depend on the chosen duals. -/
theorem pairJump_naturality {V x V₁ x₁ : C} [ExactPairing V x] [ExactPairing V₁ x₁] (f : x ⟶ x₁)
    (g : V₁ ⟶ V) (hc : η_ V₁ x₁ ≫ g ▷ x₁ = η_ V x ≫ V ◁ f)
    (he : f ▷ V₁ ≫ ε_ V₁ x₁ = x ◁ g ≫ ε_ V x) :
    c.pairJump V x ≫ c.pt ◁ f = f ≫ c.pairJump V₁ x₁ := by
  simp only [pairJump_eq, Category.assoc]
  calc
    _ = (ρ_ x).inv ≫ x ◁ (η_ V x ≫ V ◁ f) ≫ (α_ _ _ _).inv ≫ c.ιPair V x ▷ x₁ := by
      rw [← whisker_exchange, whiskerLeft_comp, Category.assoc,
        associator_inv_naturality_right_assoc]
    _ = (ρ_ x).inv ≫ x ◁ η_ V₁ x₁ ≫ (α_ _ _ _).inv ≫ (x ◁ g ≫ c.ιPair V x) ▷ x₁ := by
      rw [← hc, whiskerLeft_comp, Category.assoc, associator_inv_naturality_middle_assoc,
        comp_whiskerRight]
    _ = (ρ_ x).inv ≫ x ◁ η_ V₁ x₁ ≫ (α_ _ _ _).inv ≫ (f ▷ V₁ ≫ c.ιPair V₁ x₁) ▷ x₁ := by
      rw [c.ιPair_dinatural g f he]
    _ = _ := by
      rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, comp_whiskerRight,
        associator_inv_naturality_left_assoc]

variable [BraidedCategory C]

/-- The jumps of two objects, the second first: its copy passes beneath the first object to the
front, and then the first jumps. -/
def doubleJump (V x W y : C) [ExactPairing V x] [ExactPairing W y] :
    x ⊗ y ⟶ (c.pt ⊗ c.pt) ⊗ (x ⊗ y) :=
  x ◁ c.pairJump W y ≫ (α_ _ _ _).inv ≫ (β_ c.pt x).inv ▷ y ≫ (α_ _ _ _).hom ≫
    c.pt ◁ (c.pairJump V x ▷ y ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv

instance (P Q R S : C) : IsIso (crossing P Q R S) := by
  unfold crossing
  infer_instance

/-- The nested coevaluation of two objects, carried back to the two pairs. -/
theorem coevaluation_crossing (V x W y : C) [ExactPairing V x] [ExactPairing W y] :
    (ρ_ (x ⊗ y)).inv ≫ (x ⊗ y) ◁ @coevaluation C _ _ (W ⊗ V) (x ⊗ y) ExactPairing.tensor ≫
        (α_ _ _ _).inv ≫ inv (crossing y W x V) ▷ (x ⊗ y) =
      x ◁ ((ρ_ y).inv ≫ y ◁ η_ W y ≫ (α_ _ _ _).inv) ≫ (α_ _ _ _).inv ≫
        (β_ (y ⊗ W) x).inv ▷ y ≫ (α_ _ _ _).hom ≫
          (y ⊗ W) ◁ (((ρ_ x).inv ≫ x ◁ η_ V x ≫ (α_ _ _ _).inv) ▷ y ≫ (α_ _ _ _).hom) ≫
            (α_ _ _ _).inv := by
  have h : inv (crossing y W x V) = (α_ x y (W ⊗ V)).hom ≫ x ◁ (α_ y W V).inv ≫
      (α_ x (y ⊗ W) V).inv ≫ (β_ (y ⊗ W) x).inv ▷ V ≫ (α_ (y ⊗ W) x V).hom :=
    IsIso.inv_eq_of_hom_inv_id (by simp [crossing])
  rw [h, ExactPairing.tensor_coevaluation]
  calc
    _ = 𝟙 _ ⊗≫ x ◁ y ◁ η_ W y ⊗≫
          ((x ⊗ (y ⊗ W)) ◁ η_ V x ≫ (β_ (y ⊗ W) x).inv ▷ (V ⊗ x)) ▷ y ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [whisker_exchange]; monoidal

/-- The double jump is the nested jump of the product followed by the inverse of the crossing. -/
theorem doubleJump_eq (V x W y : C) [ExactPairing V x] [ExactPairing W y] :
    c.doubleJump V x W y =
      @tensorRightHomEquiv C _ _ (x ⊗ y) (W ⊗ V) (x ⊗ y) (c.pt ⊗ c.pt) ExactPairing.tensor
        (inv (crossing y W x V) ≫ (c.ιPair W y ⊗ₘ c.ιPair V x)) := by
  show _ = (ρ_ (x ⊗ y)).inv ≫ (x ⊗ y) ◁ @coevaluation C _ _ (W ⊗ V) (x ⊗ y) ExactPairing.tensor ≫
    (α_ _ _ _).inv ≫ (inv (crossing y W x V) ≫ (c.ιPair W y ⊗ₘ c.ιPair V x)) ▷ (x ⊗ y)
  rw [comp_whiskerRight, reassoc_of% (coevaluation_crossing V x W y)]
  simp only [doubleJump, pairJump_eq]
  calc
    _ = 𝟙 _ ⊗≫ x ◁ y ◁ η_ W y ⊗≫ (x ◁ c.ιPair W y ≫ (β_ c.pt x).inv) ▷ y ⊗≫
          c.pt ◁ x ◁ η_ V x ▷ y ⊗≫ c.pt ◁ c.ιPair V x ▷ x ▷ y ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ x ◁ y ◁ η_ W y ⊗≫ (β_ (y ⊗ W) x).inv ▷ y ⊗≫
          ((c.ιPair W y ▷ (x ⊗ 𝟙_ C) ≫ c.pt ◁ x ◁ η_ V x) ▷ y) ⊗≫
            c.pt ◁ c.ιPair V x ▷ x ▷ y ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.braiding_inv_naturality_right]; monoidal
    _ = _ := by
      rw [← whisker_exchange, tensorHom_def']
      calc
        _ = 𝟙 _ ⊗≫ x ◁ y ◁ η_ W y ⊗≫ (β_ (y ⊗ W) x).inv ▷ y ⊗≫
              (y ⊗ W) ◁ x ◁ η_ V x ▷ y ⊗≫
                ((c.ιPair W y ▷ (x ⊗ V) ≫ c.pt ◁ c.ιPair V x) ▷ x ▷ y) ⊗≫ 𝟙 _ := by
          monoidal
        _ = _ := by rw [← whisker_exchange]; monoidal

end CoendCowedge

namespace CoendAlgebra

variable [BraidedCategory C] (F : CoendAlgebra C)

/-- Double jumps fix maps out of the square of the coend. -/
theorem doubleJump_hom_ext {Z : C} {f g : F.pt ⊗ F.pt ⟶ Z}
    (h : ∀ (V x W y : C) [ExactPairing V x] [ExactPairing W y],
      F.doubleJump V x W y ≫ f ▷ (x ⊗ y) = F.doubleJump V x W y ≫ g ▷ (x ⊗ y)) : f = g := by
  refine F.tensor_hom_ext f g fun W V _ _ => ?_
  have e := h V (Vᘁ : C) W (Wᘁ : C)
  rw [CoendCowedge.doubleJump_eq,
    ← @tensorRightHomEquiv_naturality C _ _ _ _ _ _ _ ExactPairing.tensor,
    ← @tensorRightHomEquiv_naturality C _ _ _ _ _ _ _ ExactPairing.tensor] at e
  have e' := (tensorRightHomEquiv _ _ _ _).injective e
  simp only [Category.assoc] at e'
  exact (cancel_epi (inv (CoendCowedge.crossing (Wᘁ : C) W (Vᘁ : C) V))).1 e'

/-- The product of two objects jumps with the second first, the two copies multiplied. -/
theorem pairJump_tensor (V x W y : C) [ExactPairing V x] [ExactPairing W y] :
    @CoendCowedge.pairJump C _ _ F.toCoendCowedge (W ⊗ V) (x ⊗ y) ExactPairing.tensor =
      F.doubleJump V x W y ≫ F.monObj.mul ▷ (x ⊗ y) := by
  have h : (F.ιPair W y ⊗ₘ F.ιPair V x) ≫ F.monObj.mul = F.mulComponent W y V x :=
    @CoendAlgebra.mul_ι C _ _ _ F W V ⟨y⟩ ⟨x⟩
  rw [CoendCowedge.doubleJump_eq,
    ← @tensorRightHomEquiv_naturality C _ _ _ _ _ _ _ ExactPairing.tensor, Category.assoc,
    h, CoendCowedge.mulComponent, IsIso.inv_hom_id_assoc]
  rfl

/-- The jump of the unit object is the unit. -/
theorem pairJump_unit :
    @CoendCowedge.pairJump C _ _ F.toCoendCowedge (𝟙_ C) (𝟙_ C) exactPairingUnit =
      (λ_ (𝟙_ C)).inv ≫ F.monObj.one ▷ 𝟙_ C := by
  rw [CoendCowedge.pairJump_eq, F.one_ι]
  show _ ≫ _ ◁ (ρ_ (𝟙_ C)).inv ≫ _ = _
  simp only [CoendCowedge.ιPair]
  monoidal

end CoendAlgebra

end Canon

end
