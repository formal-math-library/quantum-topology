import Canon.Lemmas.StringNet.Thread
import Canon.Lemmas.Pivotal.RigidDuals
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Adding loops respects the relations of the string-net space

The identification `StringNet.negConv` of the strand seen from its other side is natural in the
colour of the strand, and the vertices of the graph with loops depend on the vertices of the
given graph in a way that respects additivity, homogeneity and the slide relation. So adding
loops gives a linear operator on the string-net space.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

section Mate

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The morphism `U ⟶ W'` into a dual `W'` of `W` that corresponds to a pairing
`p : U ⊗ W ⟶ 𝟙` gives back the pairing when it is followed by the evaluation. -/
theorem mate_whiskerRight_comp_evaluation {U W W' : C} [ExactPairing W W'] (p : U ⊗ W ⟶ 𝟙_ C) :
    ((ρ_ U).inv ≫ U ◁ η_ W W' ≫ (α_ U W W').inv ≫ p ▷ W' ≫ (λ_ W').hom) ▷ W ≫ ε_ W W' = p := by
  calc
    _ = 𝟙 _ ⊗≫ U ◁ η_ W W' ▷ W ⊗≫ (p ▷ (W' ⊗ W) ≫ 𝟙_ C ◁ ε_ W W') ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ U ◁ (η_ W W' ▷ W ⊗≫ W ◁ ε_ W W') ⊗≫ p := by
      rw [← whisker_exchange]; monoidal
    _ = p := by
      rw [ExactPairing.evaluation_coevaluation'']; monoidal

end Mate

section NegConv

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The identification `negConv`, followed by the evaluation, is the pairing `negPairing`. -/
theorem negConv_whiskerRight_comp_evaluation (T Z H : C) :
    negConv T Z H ▷ (((Hᘁ : C) ⊗ Z) ⊗ T) ≫ ε_ (((Hᘁ : C) ⊗ Z) ⊗ T) ((((Hᘁ : C) ⊗ Z) ⊗ T)ᘁ : C) =
      negPairing T Z H :=
  mate_whiskerRight_comp_evaluation (negPairing T Z H)

/-- The pairing `negPairing` is dinatural in the colour of the middle strand. -/
theorem negPairing_dinatural (T H : C) {Z Z' : C} (γ : Z ⟶ Z') :
    (((Tᘁ : C) ◁ γᘁ) ▷ H) ▷ (((Hᘁ : C) ⊗ Z) ⊗ T) ≫ negPairing T Z H =
      (((Tᘁ : C) ⊗ (Z'ᘁ : C)) ⊗ H) ◁ (((Hᘁ : C) ◁ γ) ▷ T) ≫ negPairing T Z' H := by
  calc
    _ = 𝟙 _ ⊗≫ (((Tᘁ : C) ◁ γᘁ) ▷ ((H ⊗ (Hᘁ : C)) ⊗ (Z ⊗ T)) ≫
          ((Tᘁ : C) ⊗ (Zᘁ : C)) ◁ (pivotalEvaluation H ▷ (Z ⊗ T))) ⊗≫
          (Tᘁ : C) ◁ ε_ Z (Zᘁ : C) ▷ T ⊗≫ ε_ T (Tᘁ : C) := by
      dsimp only [negPairing]; monoidal
    _ = 𝟙 _ ⊗≫ ((Tᘁ : C) ⊗ (Z'ᘁ : C)) ◁ (pivotalEvaluation H ▷ (Z ⊗ T)) ⊗≫
          (Tᘁ : C) ◁ (γᘁ ▷ Z ≫ ε_ Z (Zᘁ : C)) ▷ T ⊗≫ ε_ T (Tᘁ : C) := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ ((Tᘁ : C) ⊗ (Z'ᘁ : C)) ◁ (pivotalEvaluation H ▷ (Z ⊗ T)) ⊗≫
          (Tᘁ : C) ◁ ((Z'ᘁ : C) ◁ γ ≫ ε_ Z' (Z'ᘁ : C)) ▷ T ⊗≫ ε_ T (Tᘁ : C) := by
      rw [rightAdjointMate_comp_evaluation]
    _ = 𝟙 _ ⊗≫ ((((Tᘁ : C) ⊗ (Z'ᘁ : C)) ⊗ (H ⊗ (Hᘁ : C))) ◁ (γ ▷ T) ≫
          (((Tᘁ : C) ⊗ (Z'ᘁ : C)) ◁ pivotalEvaluation H) ▷ (Z' ⊗ T)) ⊗≫
          (Tᘁ : C) ◁ ε_ Z' (Z'ᘁ : C) ▷ T ⊗≫ ε_ T (Tᘁ : C) := by
      rw [whisker_exchange]; monoidal
    _ = _ := by
      dsimp only [negPairing]; monoidal

/-- The identification `negConv` is natural in the colour of the middle strand. -/
@[reassoc]
theorem negConv_natural (T H : C) {Z Z' : C} (γ : Z ⟶ Z') :
    ((Tᘁ : C) ◁ γᘁ) ▷ H ≫ negConv T Z H =
      negConv T Z' H ≫ (((Hᘁ : C) ◁ γ) ▷ T)ᘁ := by
  apply Pivotal.RigidDuals.eq_of_whiskerRight_comp_evaluation_eq (B := ((Hᘁ : C) ⊗ Z) ⊗ T)
  rw [comp_whiskerRight, Category.assoc, negConv_whiskerRight_comp_evaluation,
    comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation,
    ← whisker_exchange_assoc, negConv_whiskerRight_comp_evaluation, negPairing_dinatural]

end NegConv

section Cast

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {V : Type t}

/-- A morphism between the colours of a strand, whiskered by the colours of the loops around the
ends of the strand, commutes with a change of the names of the two vertices. -/
theorem loop_cast_natural (a : V → C) {Z Z' : C} (γ : Z ⟶ Z') {v v' w w' : V} (hv : v = v')
    (hw : w = w') (h₁ : ((a v)ᘁ ⊗ Z) ⊗ a w = ((a v')ᘁ ⊗ Z) ⊗ a w')
    (h₂ : ((a v)ᘁ ⊗ Z') ⊗ a w = ((a v')ᘁ ⊗ Z') ⊗ a w') :
    eqToHom h₁ ≫ ((a v')ᘁ ◁ γ) ▷ a w' = ((a v)ᘁ ◁ γ) ▷ a w ≫ eqToHom h₂ := by
  subst hv hw
  simp

/-- The dual of a morphism between the colours of a strand, whiskered by the colours of the
loops around the ends of the strand, commutes with a change of the names of the two vertices. -/
theorem loop_dual_cast_natural (a : V → C) {Z Z' : C} (γ : Z ⟶ Z') {v v' w w' : V} (hv : v = v')
    (hw : w = w')
    (h₁ : ((((a v)ᘁ ⊗ Z') ⊗ a w)ᘁ : C) = ((((a v')ᘁ ⊗ Z') ⊗ a w')ᘁ : C))
    (h₂ : ((((a v)ᘁ ⊗ Z) ⊗ a w)ᘁ : C) = ((((a v')ᘁ ⊗ Z) ⊗ a w')ᘁ : C)) :
    eqToHom h₁ ≫ (((a v')ᘁ ◁ γ) ▷ a w')ᘁ = (((a v)ᘁ ◁ γ) ▷ a w)ᘁ ≫ eqToHom h₂ := by
  subst hv hw
  simp

end Cast

section Conv

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  (base : F → D)

/-- The morphism between the colours of the strands with loops that a morphism between the
colours of the strands induces. -/
noncomputable def loopColourMap (a : V → C) {X Y : E → C} (g : ∀ e, X e ⟶ Y e) (e : E) :
    loopColour o a X e ⟶ loopColour o a Y e :=
  ((a (M.vert (posDart M o e)))ᘁ ◁ g e) ▷ a (M.vert ((M.rot⁻¹ * M.flip) (posDart M o e)))

/-- The identification of a dressed leg with a leg of the graph with loops, for the legs that
occur in the slide relation. -/
noncomputable def mixedConvAux (a : V → C) (X Y : E → C) (d : D) :
    ∀ b : Bool, o.1 d = b →
      (((a (M.vert d))ᘁ ⊗ mixed b (X (M.edge d)) (Y (M.edge d))) ⊗
          a (M.vert ((M.rot⁻¹ * M.flip) d)) ⟶
        mixed b (loopColour o a X (M.edge d)) (loopColour o a Y (M.edge d)))
  | true, h => loopConvAux o a X d true h
  | false, h => loopConvAux o a Y d false h

/-- The identification of the dressed legs is compatible with the morphisms towards the source
colour in the slide relation. -/
theorem mixedConvAux_toSource (a : V → C) {X Y : E → C} (g : ∀ e, X e ⟶ Y e) (d : D) :
    ∀ (b : Bool) (h : o.1 d = b),
      mixedConvAux o a X Y d b h ≫ toSource b (loopColourMap o a g (M.edge d)) =
        ((a (M.vert d))ᘁ ◁ toSource b (g (M.edge d))) ▷ a (M.vert ((M.rot⁻¹ * M.flip) d)) ≫
          loopConvAux o a X d b h
  | true, h => by
    change loopConvAux o a X d true h ≫ 𝟙 (loopColour o a X (M.edge d)) =
      ((a (M.vert d))ᘁ ◁ 𝟙 (X (M.edge d))) ▷ a (M.vert ((M.rot⁻¹ * M.flip) d)) ≫
        loopConvAux o a X d true h
    rw [whiskerLeft_id, id_whiskerRight]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  | false, h => by
    change (negConv (a (M.vert d)) (Y (M.edge d)) (a (M.vert ((M.rot⁻¹ * M.flip) d))) ≫
        eqToHom _) ≫ (loopColourMap o a g (M.edge d))ᘁ =
      ((a (M.vert d))ᘁ ◁ (g (M.edge d))ᘁ) ▷ a (M.vert ((M.rot⁻¹ * M.flip) d)) ≫
        negConv (a (M.vert d)) (X (M.edge d)) (a (M.vert ((M.rot⁻¹ * M.flip) d))) ≫ eqToHom _
    rw [negConv_natural_assoc, Category.assoc]
    congr 1
    have hv : M.vert ((M.rot⁻¹ * M.flip) d) = M.vert (posDart M o (M.edge d)) := by
      rw [posDart_edge_of_neg M o h, vert_flip_eq_vert_next]
    have hw : M.vert d = M.vert ((M.rot⁻¹ * M.flip) (posDart M o (M.edge d))) := by
      rw [posDart_edge_of_neg M o h, vert_next_flip]
    exact loop_dual_cast_natural a (g (M.edge d)) hv hw _ _

/-- The identification of the dressed legs is compatible with the morphisms towards the target
colour in the slide relation. -/
theorem mixedConvAux_toTarget (a : V → C) {X Y : E → C} (g : ∀ e, X e ⟶ Y e) (d : D) :
    ∀ (b : Bool) (h : o.1 d = b),
      mixedConvAux o a X Y d b h ≫ toTarget b (loopColourMap o a g (M.edge d)) =
        ((a (M.vert d))ᘁ ◁ toTarget b (g (M.edge d))) ▷ a (M.vert ((M.rot⁻¹ * M.flip) d)) ≫
          loopConvAux o a Y d b h
  | true, h => by
    have hv : M.vert d = M.vert (posDart M o (M.edge d)) := by
      rw [posDart_edge_of_pos M o h]
    have hw : M.vert ((M.rot⁻¹ * M.flip) d) =
        M.vert ((M.rot⁻¹ * M.flip) (posDart M o (M.edge d))) := by
      rw [posDart_edge_of_pos M o h]
    have h₁ : ((a (M.vert d))ᘁ ⊗ X (M.edge d)) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) d)) =
        ((a (M.vert (posDart M o (M.edge d))))ᘁ ⊗ X (M.edge d)) ⊗
          a (M.vert ((M.rot⁻¹ * M.flip) (posDart M o (M.edge d)))) := by
      rw [← hv, ← hw]
    have h₂ : ((a (M.vert d))ᘁ ⊗ Y (M.edge d)) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) d)) =
        ((a (M.vert (posDart M o (M.edge d))))ᘁ ⊗ Y (M.edge d)) ⊗
          a (M.vert ((M.rot⁻¹ * M.flip) (posDart M o (M.edge d)))) := by
      rw [← hv, ← hw]
    exact loop_cast_natural a (g (M.edge d)) hv hw h₁ h₂
  | false, h => by
    change loopConvAux o a Y d false h ≫ 𝟙 ((loopColour o a Y (M.edge d))ᘁ) =
      ((a (M.vert d))ᘁ ◁ 𝟙 ((Y (M.edge d))ᘁ)) ▷ a (M.vert ((M.rot⁻¹ * M.flip) d)) ≫
        loopConvAux o a Y d false h
    rw [whiskerLeft_id, id_whiskerRight]
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The vertex in a face of the graph with loops, for the legs that occur in the slide
relation. -/
noncomputable def mixedVertex (a : V → C)
    (κ : ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ)
    (X Y : E → C) (f : F)
    (ψ : 𝟙_ C ⟶ listObj (fun d => mixed (o.1 d) (X (M.edge d)) (Y (M.edge d)))
      (walk M (base f))) :
    𝟙_ C ⟶ listObj
      (fun d => mixed (o.1 d) (loopColour o a X (M.edge d)) (loopColour o a Y (M.edge d)))
      (walk M (base f)) :=
  dressWord (A := fun d => mixed (o.1 d) (X (M.edge d)) (Y (M.edge d)))
      (P := fun d => (a (M.vert d))ᘁ)
      (S := fun d => a (M.vert ((M.rot⁻¹ * M.flip) d))) (⇑(M.rot⁻¹ * M.flip)) κ
      (Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base f)) (base f)
      (pivotalCoevaluation (a (M.vert (base f))))
      (eqToHom (congrArg (fun x => (a (M.vert x))ᘁ ⊗ a (M.vert (base f)))
          (Function.iterate_minimalPeriod (f := ⇑(M.rot⁻¹ * M.flip)) (x := base f))) ≫
        ε_ (a (M.vert (base f))) ((a (M.vert (base f)))ᘁ)) ψ ≫
    listMap (fun d => mixedConvAux o a X Y d (o.1 d) rfl) (walk M (base f))

/-- A vertex of the graph with loops, when a family of morphisms on the strands has been
absorbed in the vertex at the source end. -/
theorem cornerVertex_toSource (a : V → C)
    (κ : ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ)
    {X Y : E → C} (g : ∀ e, X e ⟶ Y e) (f : F)
    (ψ : 𝟙_ C ⟶ listObj (fun d => mixed (o.1 d) (X (M.edge d)) (Y (M.edge d)))
      (walk M (base f))) :
    cornerVertex o base a κ X f
        (ψ ≫ listMap (fun d => toSource (o.1 d) (g (M.edge d))) (walk M (base f))) =
      mixedVertex o base a κ X Y f ψ ≫
        listMap (fun d => toSource (o.1 d) (loopColourMap o a g (M.edge d)))
          (walk M (base f)) := by
  dsimp only [cornerVertex, cornerDress, mixedVertex]
  rw [dressWord_natural_leg, Category.assoc, Category.assoc, ← listMap_comp, ← listMap_comp]
  congr 2
  funext d
  exact (mixedConvAux_toSource o a g d (o.1 d) rfl).symm

/-- A vertex of the graph with loops, when a family of morphisms on the strands has been
absorbed in the vertex at the target end. -/
theorem cornerVertex_toTarget (a : V → C)
    (κ : ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ)
    {X Y : E → C} (g : ∀ e, X e ⟶ Y e) (f : F)
    (ψ : 𝟙_ C ⟶ listObj (fun d => mixed (o.1 d) (X (M.edge d)) (Y (M.edge d)))
      (walk M (base f))) :
    cornerVertex o base a κ Y f
        (ψ ≫ listMap (fun d => toTarget (o.1 d) (g (M.edge d))) (walk M (base f))) =
      mixedVertex o base a κ X Y f ψ ≫
        listMap (fun d => toTarget (o.1 d) (loopColourMap o a g (M.edge d)))
          (walk M (base f)) := by
  dsimp only [cornerVertex, cornerDress, mixedVertex]
  rw [dressWord_natural_leg, Category.assoc, Category.assoc, ← listMap_comp, ← listMap_comp]
  congr 2
  funext d
  exact (mixedConvAux_toTarget o a g d (o.1 d) rfl).symm

end Conv

section Space

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  (base : F → D)

/-- A vertex of the graph with loops is additive in the vertex of the given graph. -/
theorem cornerVertex_add (a : V → C)
    (κ : ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ)
    (X : E → C) (f : F) (ψ₁ ψ₂ : 𝟙_ C ⟶ boundaryWord M o base X f) :
    cornerVertex o base a κ X f (ψ₁ + ψ₂) =
      cornerVertex o base a κ X f ψ₁ + cornerVertex o base a κ X f ψ₂ := by
  dsimp only [cornerVertex, cornerDress]
  rw [dressWord_add, Preadditive.add_comp]

/-- A vertex of the graph with loops is homogeneous in the vertex of the given graph. -/
theorem cornerVertex_smul (a : V → C)
    (κ : ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ)
    (X : E → C) (f : F) (c : k) (ψ : 𝟙_ C ⟶ boundaryWord M o base X f) :
    cornerVertex o base a κ X f (c • ψ) = c • cornerVertex o base a κ X f ψ := by
  dsimp only [cornerVertex, cornerDress]
  rw [dressWord_smul, Linear.smul_comp]

/-- Adding loops with given corner morphisms respects the slide relation. -/
theorem mk_cornerVertex_slide (a : V → C)
    (κ : ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ)
    {X Y : E → C} (g : ∀ e, X e ⟶ Y e)
    (ψ : ∀ f : F, 𝟙_ C ⟶
      listObj (fun d => mixed (o.1 d) (X (M.edge d)) (Y (M.edge d))) (walk M (base f))) :
    mk k M o base (loopColour o a X) (fun f => cornerVertex o base a κ X f
        (ψ f ≫ listMap (fun d => toSource (o.1 d) (g (M.edge d))) (walk M (base f)))) =
      mk k M o base (loopColour o a Y) (fun f => cornerVertex o base a κ Y f
        (ψ f ≫ listMap (fun d => toTarget (o.1 d) (g (M.edge d))) (walk M (base f)))) := by
  simp only [cornerVertex_toSource, cornerVertex_toTarget]
  exact mk_slide (loopColourMap o a g) (fun f => mixedVertex o base a κ X Y f (ψ f))

end Space

end StringNet
