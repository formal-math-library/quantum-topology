/-
The two gluings of two pairs of pants and the associator of the Drinfeld centre.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AssociatorSlide

/-!
# The associator on the vertices of two glued pairs of pants

Two pairs of pants glued along a circle have, on vertices of the Drinfeld centre, the loop of the
edge across the circle around the two discs of the second pants.  Sliding a spoke out of this loop
gives the star, in which every disc has its own loop.  The two ways of gluing the sphere with four
discs from two pairs of pants are slides of one star, and the vertices of the centre on them
differ by the associator of the centre and by nothing else.

## Main results

* `circleVertex_comp_hom`: a morphism of the centre passes into the vertex of two glued discs.
* `circleVertex_contractLeg`: the vertex of two glued pants.
* `sum_scalarDim_smul_circleVertex_slide`: two glued pants as slides of the star.
* `associator_glued_left`, `associator_glued_right`: the two gluings of one star.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat StringNet TensorNetwork StateSum

noncomputable section

namespace ShortProofs.TuraevViroExtended

section Glue

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A morphism of the centre into the first disc passes into the vertex of the centre. -/
theorem circleVertex_comp_hom {x y w : Center C} (h : y ⟶ x) (u : 𝟙_ (Center C) ⟶ y ⊗ w)
    {A B : C} (R : x.1 ⟶ A) (R₂ : w.1 ⟶ B) (K : C) (g : 𝟙_ C ⟶ y.1 ⊗ w.1) (hg : g = u.f) :
    circleVertex y (h.f ≫ R) (g ≫ y.1 ◁ R₂) K = (g ≫ h.f ▷ w.1) ≫ (R ⊗ₘ loopLeg w R₂ K) := by
  rw [circleVertex_eq_comp_loopLeg y w u (h.f ≫ R) R₂ K g hg, tensorHom_def,
    tensorHom_def R, comp_whiskerRight]
  simp only [Category.assoc]

/-- The mate of a vertex of the centre under a pairing of the centre, as a morphism of it. -/
def contractHom {x y w : Center C} (π : y ⊗ x ⟶ 𝟙_ (Center C))
    (u : 𝟙_ (Center C) ⟶ x ⊗ w) : y ⟶ w :=
  (ρ_ y).inv ≫ y ◁ u ≫ (α_ y x w).inv ≫ π ▷ w ≫ (λ_ w).hom

/-- **Two pants glued along a circle**: with the vertices of the centre of both and the pairing
of the colours of the circle, the vertex is that of the contracted vertex of the centre, with the
loop of the new edge around the discs of the second pants. -/
theorem circleVertex_contractLeg {x y w₁ w₂ : Center C} (π : y ⊗ x ⟶ 𝟙_ (Center C))
    (u₁ : 𝟙_ (Center C) ⟶ x ⊗ w₁) (u₂ : 𝟙_ (Center C) ⟶ y ⊗ w₂) {A B : C} (R₁ : w₁.1 ⟶ A)
    (R₂ : w₂.1 ⟶ B) (K : C) (g₁ : 𝟙_ C ⟶ x.1 ⊗ w₁.1) (hg₁ : g₁ = u₁.f)
    (g₂ : 𝟙_ C ⟶ y.1 ⊗ w₂.1) (hg₂ : g₂ = u₂.f) :
    circleVertex y (contractLeg (A := x.1) (B := y.1) π.f (g₁ ≫ x.1 ◁ R₁)) (g₂ ≫ y.1 ◁ R₂) K =
      (g₂ ≫ (contractHom π u₁).f ▷ w₂.1) ≫ (R₁ ⊗ₘ loopLeg w₂ R₂ K) := by
  have h : contractLeg (A := x.1) (B := y.1) π.f (g₁ ≫ x.1 ◁ R₁) =
      (contractHom π u₁).f ≫ R₁ := by
    refine (contractLeg_comp_whiskerLeft (A := x.1) (B := y.1) π.f g₁ R₁).trans ?_
    subst hg₁
    exact congrArg (· ≫ R₁) (by simp [contractHom, contractLeg]; rfl)
  rw [h]
  exact circleVertex_comp_hom (contractHom π u₁) u₂ R₁ R₂ K g₂ hg₂

omit [RightRigidCategory C] in
/-- A reassociated vertex with a contraction of its last two legs. -/
theorem comp_associator_inv_contract_right {U a b c A X Y Z : C} (g : U ⟶ a ⊗ (b ⊗ c))
    (f₀ : a ⟶ A) (f₁ : b ⟶ X) (f₂ : c ⟶ Y) (T : Y ⟶ Z) :
    ((g ≫ (α_ a b c).inv) ≫ ((f₀ ⊗ₘ f₁) ⊗ₘ f₂)) ≫ (A ⊗ X) ◁ T =
      (g ≫ (f₀ ⊗ₘ (f₁ ⊗ₘ f₂))) ≫ (α_ A X Y).inv ≫ (A ⊗ X) ◁ T := by
  simp only [Category.assoc, associator_inv_naturality_assoc]

omit [RightRigidCategory C] in
/-- A reassociated vertex with a contraction of its two middle legs. -/
theorem comp_associator_inv_contract_middle {U a b c d A X Y Z W : C}
    (g : U ⟶ a ⊗ (b ⊗ (c ⊗ d))) (f₀ : a ⟶ A) (f₁ : b ⟶ X) (f₂ : c ⟶ Y) (f₃ : d ⟶ W)
    (T : X ⊗ Y ⟶ Z) :
    (g ≫ a ◁ (α_ b c d).inv) ≫ (f₀ ⊗ₘ (((f₁ ⊗ₘ f₂) ≫ T) ⊗ₘ f₃)) =
      (g ≫ (f₀ ⊗ₘ (f₁ ⊗ₘ (f₂ ⊗ₘ f₃)))) ≫ A ◁ ((α_ X Y W).inv ≫ T ▷ W) := by
  simp only [← id_tensorHom, ← tensorHom_id, Category.assoc, tensorHom_comp_tensorHom,
    associator_inv_naturality_assoc, Category.id_comp, Category.comp_id]

end Glue

section Associator

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] (hC : IsFusion k C) [Fintype (SimpleClass C)]
  {J K : C} {ι : SimpleClass C → Type*} [∀ κ, Fintype (ι κ)]
  (β : ∀ κ, ι κ → (J ⊗ K ⟶ κ.out)) (β' : ∀ κ, ι κ → (κ.out ⟶ J ⊗ K))
  (h : ∀ κ, IsDualPair (tracePairing (scalarTraceForm k) κ.out (J ⊗ K)) (β' κ) (β κ))

omit [IsAlgClosed k] [RigidCategory C] [PivotalCategoryB C] [Fintype (SimpleClass C)] in
/-- A weighted double sum on the second factor of a vertex comes out. -/
theorem comp_tensorHom_sum {U X X' Y Y' : C} (g : U ⟶ X ⊗ Y) (R : X ⟶ X') {σ : Type*}
    [Fintype σ] {τ : σ → Type*} [∀ s, Fintype (τ s)] (c : σ → k)
    (f : ∀ s, τ s → (Y ⟶ Y')) :
    g ≫ (R ⊗ₘ ∑ s, c s • ∑ t, f s t) = ∑ s, c s • ∑ t, g ≫ (R ⊗ₘ f s t) := by
  simp only [tensorHom_def, whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul,
    Preadditive.comp_sum, Linear.comp_smul]

include hC h

/-- **Two glued pants as slides of the star**: the vertex of the discs `y`, `z₁`, `z₂` with a
loop around the last two is the sum of the slides of the vertex with a loop around each. -/
theorem sum_scalarDim_smul_circleVertex_slide (y z₁ z₂ : Center C)
    (u : 𝟙_ (Center C) ⟶ y ⊗ (z₁ ⊗ z₂)) {A A₁ A₂ : C} (R : y.1 ⟶ A) (R₁ : z₁.1 ⟶ A₁)
    (R₂ : z₂.1 ⟶ A₂) (g : 𝟙_ C ⟶ y.1 ⊗ (z₁.1 ⊗ z₂.1)) (hg : g = u.f) :
    ∑ κ : SimpleClass C, PivotalCategoryB.scalarDim k κ.out • ∑ t,
        (g ≫ (R ⊗ₘ (loopLeg z₁ R₁ κ.out ⊗ₘ loopLeg z₂ R₂ J))) ≫
          A ◁ slideCap A₁ A₂ (β κ t) (β' κ t) =
      circleVertex y R (g ≫ y.1 ◁ (loopLeg z₁ R₁ K ⊗ₘ R₂)) J := by
  refine Eq.trans ?_ (circleVertex_eq_comp_loopLeg y (z₁ ⊗ z₂) u R _ J g hg).symm
  refine Eq.trans ?_ (congrArg (fun X => g ≫ (R ⊗ₘ X))
    (sum_scalarDim_smul_loopLeg_slide k hC z₁ z₂ R₁ R₂ J K β β' h))
  refine Eq.trans ?_ (comp_tensorHom_sum k g R _ _).symm
  refine Finset.sum_congr rfl fun κ _ => congrArg (_ • ·) (Finset.sum_congr rfl fun t _ => ?_)
  simp [tensorHom_def]

/-- **The gluing `(a b) (c d)`**: on the vertex `g` composed with the inverse associator of the
centre it is the sum of the slides of the star with the vertex `g`. -/
theorem associator_glued_left (a b c d : Center C)
    (g : 𝟙_ (Center C) ⟶ a ⊗ (b ⊗ (c ⊗ d))) {A A₁ A₂ A₃ : C} (Ra : a.1 ⟶ A) (Rb : b.1 ⟶ A₁)
    (Rc : c.1 ⟶ A₂) (Rd : d.1 ⟶ A₃) (P : C) (g₀ : 𝟙_ C ⟶ a.1 ⊗ (b.1 ⊗ (c.1 ⊗ d.1)))
    (hg : g₀ = g.f) :
    circleVertex (a ⊗ b) (Ra ⊗ₘ loopLeg b Rb P)
        ((g₀ ≫ (α_ a.1 b.1 (c.1 ⊗ d.1)).inv) ≫ (a.1 ⊗ b.1) ◁ (loopLeg c Rc K ⊗ₘ Rd)) J =
      ∑ κ : SimpleClass C, PivotalCategoryB.scalarDim k κ.out • ∑ t,
        (g₀ ≫ (Ra ⊗ₘ (loopLeg b Rb P ⊗ₘ (loopLeg c Rc κ.out ⊗ₘ loopLeg d Rd J)))) ≫
          (α_ A (P ⊗ (A₁ ⊗ (Pᘁ : C))) _).inv ≫
            (A ⊗ (P ⊗ (A₁ ⊗ (Pᘁ : C)))) ◁ slideCap A₂ A₃ (β κ t) (β' κ t) := by
  refine ((sum_scalarDim_smul_circleVertex_slide k hC β β' h (a ⊗ b) c d
    (g ≫ (α_ a b (c ⊗ d)).inv) _ Rc Rd _ (by simp [hg]; rfl)).symm).trans ?_
  refine Finset.sum_congr rfl fun κ _ => congrArg (_ • ·) (Finset.sum_congr rfl fun t _ => ?_)
  exact comp_associator_inv_contract_right g₀ Ra (loopLeg b Rb P) _ _

/-- **The gluing `a ((b c) d)`**: on the vertex `g` composed with the inverse associator of the
last three colours it is the sum of the slides of the star with the same vertex `g`. -/
theorem associator_glued_right (a b c d : Center C) {A A₁ A₂ : C} {W : C} (Ra : a.1 ⟶ A)
    (Rb : b.1 ⟶ A₁) (Rc : c.1 ⟶ A₂) (Rd : d.1 ⟶ W)
    (g : 𝟙_ C ⟶ a.1 ⊗ (b.1 ⊗ (c.1 ⊗ d.1))) :
    (g ≫ a.1 ◁ (α_ b.1 c.1 d.1).inv) ≫
        (Ra ⊗ₘ (loopLeg (b ⊗ c) (loopLeg b Rb K ⊗ₘ Rc) J ⊗ₘ Rd)) =
      ∑ κ : SimpleClass C, PivotalCategoryB.scalarDim k κ.out • ∑ t,
        (g ≫ (Ra ⊗ₘ (loopLeg b Rb κ.out ⊗ₘ (loopLeg c Rc J ⊗ₘ Rd)))) ≫
          A ◁ ((α_ _ _ W).inv ≫ slideCap A₁ A₂ (β κ t) (β' κ t) ▷ W) := by
  refine Eq.trans ?_ (Finset.sum_congr rfl fun κ _ => congrArg (_ • ·)
    (Finset.sum_congr rfl fun t _ => comp_associator_inv_contract_middle g Ra
      (loopLeg b Rb κ.out) (loopLeg c Rc J) Rd (slideCap A₁ A₂ (β κ t) (β' κ t))))
  refine Eq.trans (congrArg (fun X => (g ≫ a.1 ◁ (α_ b.1 c.1 d.1).inv) ≫ (Ra ⊗ₘ (X ⊗ₘ Rd)))
    (sum_scalarDim_smul_loopLeg_slide k hC b c Rb Rc J K β β' h).symm) ?_
  simp only [tensorHom_def, sum_whiskerRight, MonoidalLinear.smul_whiskerRight, whiskerLeft_sum,
    MonoidalLinear.whiskerLeft_smul, Preadditive.sum_comp, Preadditive.comp_sum,
    Linear.smul_comp, Linear.comp_smul]

end Associator

end ShortProofs.TuraevViroExtended

end
