/-
The pairing of the two sides of a square over an edge.
-/
import Canon.Lemmas.StringNet.EdgeContract
import Canon.Lemmas.StringNet.FaceLetters
import Canon.Lemmas.StringNet.TurnDress
import Canon.Lemmas.TuraevViro.Extended.VerticalPairing

/-!
# The pairing of the two sides of a square

The vertex inside a square over an edge of a surface has four legs.  Vectors for the two sides of
the square are paired by the nested pairing of its four letters, after one of them has been turned
so that the other one meets it, and this is the trace pairing of the strands that they give.

## Main definitions

* `TuraevViro.squareVector`: a vector with four legs, as a vector of a word.

## Main results

* `TuraevViro.whiskerLeft_contractLeg_squareVector`: the vector as a strand that passes another one.
* `TuraevViro.sum_faceDuality_square`: dual bases for the strands are dual bases of the square.
-/

universe w v u t

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet PivotalCategoryB TensorNetwork
  StateSum StringDiagram

namespace TuraevViro

open Cylinder

section Word

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {L : Type t} (g g' : L → C)
  (p : ∀ x, ExactPairing (g x) (g' x))

/-- The nested caps of a word of four letters. -/
theorem wordEval_four (x₁ x₂ x₃ x₄ : L) : wordEval g g' p [x₁, x₂, x₃, x₄] =
    (𝟙 _ ⊗≫ (g' x₄ ⊗ g' x₃ ⊗ g' x₂) ◁ (p x₁).evaluation ▷ (g x₂ ⊗ g x₃ ⊗ g x₄) ⊗≫
      (g' x₄ ⊗ g' x₃) ◁ (p x₂).evaluation ▷ (g x₃ ⊗ g x₄) ⊗≫
        g' x₄ ◁ (p x₃).evaluation ▷ g x₄ ⊗≫ (p x₄).evaluation :
      (g' x₄ ⊗ g' x₃ ⊗ g' x₂ ⊗ g' x₁ ⊗ 𝟙_ C) ⊗ (g x₁ ⊗ g x₂ ⊗ g x₃ ⊗ g x₄ ⊗ 𝟙_ C) ⟶ 𝟙_ C) := by
  change (((𝟙 _ ≫ (g' x₄ ◁ (g' x₃ ◁ (g' x₂ ◁ (λ_ _).inv ≫ (α_ _ _ _).inv) ≫ (α_ _ _ _).inv) ≫
      (α_ _ _ _).inv) ≫ _ ◁ (ρ_ (g' x₁)).hom) ▷ _ ≫ nestCap (p x₁).evaluation
    ((𝟙 _ ≫ (g' x₄ ◁ (g' x₃ ◁ (λ_ _).inv ≫ (α_ _ _ _).inv) ≫ (α_ _ _ _).inv) ≫
      _ ◁ (ρ_ (g' x₂)).hom) ▷ _ ≫ nestCap (p x₂).evaluation
    ((𝟙 _ ≫ (g' x₄ ◁ (λ_ _).inv ≫ (α_ _ _ _).inv) ≫
      _ ◁ (ρ_ (g' x₃)).hom) ▷ _ ≫ nestCap (p x₃).evaluation
    ((𝟙 _ ≫ (λ_ _).inv ≫
      _ ◁ (ρ_ (g' x₄)).hom) ▷ _ ≫ nestCap (p x₄).evaluation (ρ_ (𝟙_ C)).hom)))) :
      (g' x₄ ⊗ g' x₃ ⊗ g' x₂ ⊗ g' x₁ ⊗ 𝟙_ C) ⊗ (g x₁ ⊗ g x₂ ⊗ g x₃ ⊗ g x₄ ⊗ 𝟙_ C) ⟶ 𝟙_ C) = _
  simp only [nestCap]
  monoidal

end Word

section Square

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A vector with four legs at a square, as a vector of the word of the square. -/
def squareVector (b : Bool) (x s z t : C)
    (v : VertexSpace (C := C) [(.inl x, !b), (.inl s, true), (.inl z, b), (.inl t, false)]) :
    𝟙_ C ⟶ signed (!b) x ⊗ (s ⊗ (signed b z ⊗ ((tᘁ : C) ⊗ 𝟙_ C))) :=
  v ≫ ((signedIso x (!b)).inv ⊗ₘ (𝟙 s ⊗ₘ ((signedIso z b).inv ⊗ₘ (ρ_ (tᘁ : C)).inv)))

theorem squareVector_true {x s z t : C} (v : 𝟙_ C ⟶ (xᘁ : C) ⊗ (s ⊗ (z ⊗ (tᘁ : C)))) :
    squareVector true x s z t v = v ≫ (xᘁ : C) ◁ s ◁ z ◁ (ρ_ (tᘁ : C)).inv := by
  change v ≫ (𝟙 (xᘁ : C) ⊗ₘ (𝟙 s ⊗ₘ (𝟙 z ⊗ₘ (ρ_ (tᘁ : C)).inv))) = _
  simp

theorem squareVector_false {x s z t : C} (v : 𝟙_ C ⟶ x ⊗ (s ⊗ ((zᘁ : C) ⊗ (tᘁ : C)))) :
    squareVector false x s z t v = v ≫ x ◁ s ◁ (zᘁ : C) ◁ (ρ_ (tᘁ : C)).inv := by
  change v ≫ (𝟙 x ⊗ₘ (𝟙 s ⊗ₘ (𝟙 (zᘁ : C) ⊗ₘ (ρ_ (tᘁ : C)).inv))) = _
  simp

variable [PivotalCategoryB C]

/-- A vector with four legs, as a vertical strand that passes another strand. -/
theorem whiskerLeft_contractLeg_squareVector (b : Bool) (x s z t : C)
    (v : VertexSpace (C := C) [(.inl x, !b), (.inl s, true), (.inl z, b), (.inl t, false)]) :
    (sᘁ : C) ◁ contractLeg (signedDualityBack b x).evaluation (squareVector b x s z t v) ≫
        (α_ _ _ _).inv ≫ ε_ s _ ▷ _ ≫ (λ_ _).hom ≫ signed b z ◁ (ρ_ (tᘁ : C)).hom =
      (sᘁ : C) ◁ (signedIso x b).hom ≫
        (denote (crossingCoupons C)).map
          ((leftStrands [(.inl s, false), (.inl x, b)]).map (vertexLayer (crossingCoupons C)
              [(.inl x, !b), (.inl s, true), (.inl z, b), (.inl t, false)] v) ≫
            (leftStrands [(.inl s, false)]).map ((rightStrands
              [(.inl s, true), (.inl z, b), (.inl t, false)]).map
                (capRight (crossingCoupons C) (.inl x) b)) ≫
            (rightStrands [(.inl z, b), (.inl t, false)]).map
              (capRight (crossingCoupons C) (.inl s) false)) ≫
          (signedIso z b).inv ▷ (tᘁ : C) := by
  cases b
  · refine Eq.trans ?_ (congrArg (fun t => _ ≫ t ≫ _) (denote_map_vertical (crossingCoupons C)
      (.inl s) (.inl x) (.inl z) (.inl t) false (denote_map_turn_false _).2.2.2 v)).symm
    have key : ∀ v : 𝟙_ C ⟶ x ⊗ (s ⊗ ((zᘁ : C) ⊗ (tᘁ : C))),
        (sᘁ : C) ◁ ((ρ_ _).inv ≫ (xᘁ : C) ◁ (v ≫ (𝟙 x ⊗ₘ (𝟙 s ⊗ₘ (𝟙 (zᘁ : C) ⊗ₘ
          (ρ_ (tᘁ : C)).inv)))) ≫ (α_ _ _ _).inv ≫ ε_ x (xᘁ : C) ▷ _ ≫ (λ_ _).hom) ≫
            (α_ _ _ _).inv ≫ ε_ s _ ▷ _ ≫ (λ_ _).hom ≫ (zᘁ : C) ◁ (ρ_ (tᘁ : C)).hom =
        (sᘁ : C) ◁ 𝟙 (xᘁ : C) ≫ (𝟙 ((sᘁ : C) ⊗ (xᘁ : C)) ⊗≫ ((sᘁ : C) ⊗ (xᘁ : C)) ◁ v ⊗≫
          (sᘁ : C) ◁ ε_ x (xᘁ : C) ▷ (s ⊗ (zᘁ : C) ⊗ (tᘁ : C)) ⊗≫
          ε_ s (sᘁ : C) ▷ ((zᘁ : C) ⊗ (tᘁ : C)) ⊗≫ 𝟙 ((zᘁ : C) ⊗ (tᘁ : C))) ≫
            𝟙 (zᘁ : C) ▷ (tᘁ : C) := fun v => by monoidal
    exact key v
  · refine Eq.trans ?_ (congrArg (fun t => _ ≫ t ≫ _) (denote_map_vertical (crossingCoupons C)
      (.inl s) (.inl x) (.inl z) (.inl t) true (denote_map_capRight_true _) v)).symm
    have key : ∀ v : 𝟙_ C ⟶ (xᘁ : C) ⊗ (s ⊗ (z ⊗ (tᘁ : C))),
        (sᘁ : C) ◁ ((ρ_ _).inv ≫ x ◁ (v ≫ (𝟙 (xᘁ : C) ⊗ₘ (𝟙 s ⊗ₘ (𝟙 z ⊗ₘ
          (ρ_ (tᘁ : C)).inv)))) ≫ (α_ _ _ _).inv ≫ pivotalEvaluation x ▷ _ ≫ (λ_ _).hom) ≫
            (α_ _ _ _).inv ≫ ε_ s _ ▷ _ ≫ (λ_ _).hom ≫ z ◁ (ρ_ (tᘁ : C)).hom =
        (sᘁ : C) ◁ 𝟙 x ≫ (𝟙 ((sᘁ : C) ⊗ x) ⊗≫ ((sᘁ : C) ⊗ x) ◁ v ⊗≫
          (sᘁ : C) ◁ pivotalEvaluation x ▷ (s ⊗ z ⊗ (tᘁ : C)) ⊗≫
          ε_ s (sᘁ : C) ▷ (z ⊗ (tᘁ : C)) ⊗≫ 𝟙 (z ⊗ (tᘁ : C))) ≫ 𝟙 z ▷ (tᘁ : C) :=
      fun v => by monoidal
    exact key v

/-- The leg of a turned vector is joined to a strand on the right. -/
theorem turnEquiv_comp_evaluation {X W : C} (v : 𝟙_ C ⟶ (Xᘁ : C) ⊗ W) :
    (λ_ X).inv ≫ turnEquiv (Xᘁ : C) W v ▷ X ≫ (α_ _ _ _).hom ≫ W ◁ ε_ X (Xᘁ : C) ≫ (ρ_ W).hom =
      contractLeg (pivotalEvaluation X) v := by
  have h₁ : (pivotalIso (Xᘁ : C)).inv = ((pivotalIso X).hom)ᘁ := by
    rw [← cancel_epi (pivotalIso (Xᘁ : C)).hom, Iso.hom_inv_id, pivotalIso_rightDual_hom_eq,
      ← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id]
  rw [turnEquiv_apply, pivotalEvaluation, contractLeg_whiskerRight_comp, pivotalCoevaluation, h₁]
  change _ = _ ≫ Pivotal.bendLeft (Xᘁ : C) ((Xᘁ : C)ᘁ : C) v
  generalize Pivotal.bendLeft (Xᘁ : C) ((Xᘁ : C)ᘁ : C) v = f
  let Y : C := ((Xᘁ : C)ᘁ : C)
  calc
    _ = 𝟙 X ⊗≫ η_ Y (Yᘁ : C) ▷ X ⊗≫ Y ◁ (((pivotalIso X).homᘁ) ▷ X) ⊗≫
          (f ▷ ((Xᘁ : C) ⊗ X) ≫ W ◁ ε_ X (Xᘁ : C)) ⊗≫ 𝟙 W := by
      monoidal
    _ = 𝟙 X ⊗≫ η_ Y (Yᘁ : C) ▷ X ⊗≫ Y ◁ (((pivotalIso X).homᘁ) ▷ X ≫ ε_ X (Xᘁ : C)) ⊗≫ f := by
      rw [← whisker_exchange]
      monoidal
    _ = 𝟙 X ⊗≫ (η_ Y (Yᘁ : C) ▷ X ≫ (Y ⊗ (Yᘁ : C)) ◁ (pivotalIso X).hom) ⊗≫
          Y ◁ ε_ Y (Yᘁ : C) ⊗≫ f := by
      rw [rightAdjointMate_comp_evaluation]
      monoidal
    _ = (pivotalIso X).hom ⊗≫ (η_ Y (Yᘁ : C) ▷ Y ⊗≫ Y ◁ ε_ Y (Yᘁ : C)) ⊗≫ f := by
      rw [← whisker_exchange]
      monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'']
      monoidal

variable {X S Z T : C}

/-- The first of four legs, turned around the vertex to the end. -/
theorem turnList_four (v : 𝟙_ C ⟶ (Xᘁ : C) ⊗ (S ⊗ (Z ⊗ (Tᘁ : C)))) :
    turnList (fun c : C => c) [(Xᘁ : C)] [S, Z, (Tᘁ : C)] rfl rfl
        (v ≫ (Xᘁ : C) ◁ S ◁ Z ◁ (ρ_ (Tᘁ : C)).inv) =
      (turnEquiv (Xᘁ : C) (S ⊗ (Z ⊗ (Tᘁ : C))) v ⊗≫
        𝟙 (S ⊗ (Z ⊗ ((Tᘁ : C) ⊗ ((Xᘁ : C) ⊗ 𝟙_ C)))) : 𝟙_ C ⟶ _) := by
  have h : (v ≫ (Xᘁ : C) ◁ S ◁ Z ◁ (ρ_ (Tᘁ : C)).inv) ≫
      𝟙 _ ≫ ((Xᘁ : C) ◁ (λ_ (S ⊗ (Z ⊗ ((Tᘁ : C) ⊗ 𝟙_ C)))).inv ≫ (α_ _ _ _).inv) =
      v ≫ ((ρ_ (Xᘁ : C)).inv ⊗ₘ (S ◁ Z ◁ (ρ_ (Tᘁ : C)).inv)) := by
    monoidal
  refine (turnList_apply _ _ _ _ _ _).trans ((congrArg (fun t => turnEquiv ((Xᘁ : C) ⊗ 𝟙_ C)
    (S ⊗ (Z ⊗ ((Tᘁ : C) ⊗ 𝟙_ C))) t ≫ _) h).trans ?_)
  rw [turnEquiv_comp_tensorHom]
  change (turnEquiv (Xᘁ : C) (S ⊗ (Z ⊗ (Tᘁ : C))) v ≫
      ((S ◁ Z ◁ (ρ_ (Tᘁ : C)).inv) ⊗ₘ (ρ_ (Xᘁ : C)).inv)) ≫
    ((α_ _ _ _).hom ≫ S ◁ ((α_ _ _ _).hom ≫ Z ◁ ((α_ _ _ _).hom ≫ (Tᘁ : C) ◁ (λ_ _).hom))) ≫ 𝟙 _ = _
  monoidal

/-- The nested pairing of the two sides of a square joins the four pairs of legs. -/
theorem pairing_turnList_four (v : 𝟙_ C ⟶ (Xᘁ : C) ⊗ (S ⊗ (Z ⊗ (Tᘁ : C))))
    (w : 𝟙_ C ⟶ X ⊗ (T ⊗ ((Zᘁ : C) ⊗ (Sᘁ : C)))) :
    (λ_ (𝟙_ C)).inv ≫ (turnList (fun c : C => c) [(Xᘁ : C)] [S, Z, (Tᘁ : C)] rfl rfl
        (v ≫ (Xᘁ : C) ◁ S ◁ Z ◁ (ρ_ (Tᘁ : C)).inv) ⊗ₘ (w ≫ X ◁ T ◁ (Zᘁ : C) ◁ (ρ_ (Sᘁ : C)).inv)) ≫
      wordEval (fun p : Bool × C => signed p.1 p.2) (fun p => signed (!p.1) p.2)
        (fun p => signedDuality p.1 p.2) [(true, X), (true, T), (false, Z), (false, S)] =
      Cylinder.innerPair v w ≫ pivotalEvaluation S := by
  rw [turnList_four, wordEval_four]
  change (λ_ (𝟙_ C)).inv ≫ ((turnEquiv (Xᘁ : C) (S ⊗ (Z ⊗ (Tᘁ : C))) v ⊗≫
        𝟙 (S ⊗ (Z ⊗ ((Tᘁ : C) ⊗ ((Xᘁ : C) ⊗ 𝟙_ C))))) ⊗ₘ
          (w ≫ X ◁ T ◁ (Zᘁ : C) ◁ (ρ_ (Sᘁ : C)).inv)) ≫
      (𝟙 _ ⊗≫ (S ⊗ Z ⊗ (Tᘁ : C)) ◁ ε_ X (Xᘁ : C) ▷ (T ⊗ (Zᘁ : C) ⊗ (Sᘁ : C)) ⊗≫
        (S ⊗ Z) ◁ ε_ T (Tᘁ : C) ▷ ((Zᘁ : C) ⊗ (Sᘁ : C)) ⊗≫
          S ◁ pivotalEvaluation Z ▷ (Sᘁ : C) ⊗≫ pivotalEvaluation S) = _
  have h := turnEquiv_comp_evaluation v
  calc
    _ = w ⊗≫ ((λ_ X).inv ≫ turnEquiv (Xᘁ : C) (S ⊗ (Z ⊗ (Tᘁ : C))) v ▷ X ≫ (α_ _ _ _).hom ≫
          (S ⊗ (Z ⊗ (Tᘁ : C))) ◁ ε_ X (Xᘁ : C) ≫ (ρ_ _).hom) ▷ (T ⊗ (Zᘁ : C) ⊗ (Sᘁ : C)) ⊗≫
        (S ⊗ Z) ◁ ε_ T (Tᘁ : C) ▷ ((Zᘁ : C) ⊗ (Sᘁ : C)) ⊗≫
          S ◁ pivotalEvaluation Z ▷ (Sᘁ : C) ⊗≫ pivotalEvaluation S := by
      rw [tensorHom_def']
      monoidal
    _ = _ := by
      rw [h, contractLeg, Cylinder.innerPair, Cylinder.across]
      monoidal

end Square

section Bases

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsSphericalFusion k C] {D V E F : Type t} [Finite D]
  {M : CombinatorialMapB D V E F} {o : Orientation M} {Y : E → C}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {f : F}

private theorem sum_faceDuality_aux {x s z t : C}
    (hf : faceLetters M o Y base.1 f = [(true, x), (true, t), (false, z), (false, s)])
    {J : Type*} [Fintype J] (v : J → (𝟙_ C ⟶ (xᘁ : C) ⊗ (s ⊗ (z ⊗ (tᘁ : C)))))
    (w : J → (𝟙_ C ⟶ x ⊗ (t ⊗ ((zᘁ : C) ⊗ (sᘁ : C)))))
    (hv : ∀ v₀, ∑ j, endScalar k (innerPair v₀ (w j) ≫ pivotalEvaluation s) • v j = v₀)
    (ξ : J → (𝟙_ C ⟶ boundaryWord M.mirror (mirrorOrientation M o) (mirrorBase M base).1 Y f))
    (hξ : ∀ j, HEq (ξ j) (turnList (fun c : C => c) [(xᘁ : C)] [s, z, (tᘁ : C)] rfl rfl
      (v j ≫ (xᘁ : C) ◁ s ◁ z ◁ (ρ_ (tᘁ : C)).inv)))
    (η : J → (𝟙_ C ⟶ boundaryWord M o base.1 Y f))
    (hη : ∀ j, HEq (η j) (w j ≫ x ◁ t ◁ (zᘁ : C) ◁ (ρ_ (sᘁ : C)).inv))
    (ζ : 𝟙_ C ⟶ boundaryWord M.mirror (mirrorOrientation M o) (mirrorBase M base).1 Y f) :
    ∑ j, faceDuality M o k Y base f ζ (η j) • ξ j = ζ := by
  have hunit := IsFusion.unit_end (k := k) (C := C)
  have key : ∀ {A A' : C} (e : A = A') (f : 𝟙_ C ⟶ A), HEq (f ≫ eqToHom e) f := by
    rintro A A' rfl f
    simp
  have hA : boundaryWord M.mirror (mirrorOrientation M o) (mirrorBase M base).1 Y f =
      s ⊗ (z ⊗ ((tᘁ : C) ⊗ ((xᘁ : C) ⊗ 𝟙_ C))) :=
    (boundaryWord_mirror_eq_letters M o Y base f).trans (by rw [hf]; rfl)
  have hB : boundaryWord M o base.1 Y f = x ⊗ (t ⊗ ((zᘁ : C) ⊗ ((sᘁ : C) ⊗ 𝟙_ C))) :=
    (boundaryWord_eq_letters M o Y base.1 f).trans (by rw [hf]; rfl)
  let e : (𝟙_ C ⟶ (xᘁ : C) ⊗ (s ⊗ (z ⊗ (tᘁ : C)))) →ₗ[k]
      (𝟙_ C ⟶ s ⊗ (z ⊗ ((tᘁ : C) ⊗ ((xᘁ : C) ⊗ 𝟙_ C)))) :=
    { toFun := fun v => turnList (fun c : C => c) [(xᘁ : C)] [s, z, (tᘁ : C)] rfl rfl
        (v ≫ (xᘁ : C) ◁ s ◁ z ◁ (ρ_ (tᘁ : C)).inv)
      map_add' := fun v v' => by
        rw [Preadditive.add_comp]
        exact turnList_add _ _ _ _ _ _ _
      map_smul' := fun c v => by
        rw [Linear.smul_comp]
        exact turnList_smul _ _ _ _ _ _ _ }
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, e v₀ = ζ ≫ eqToHom hA := by
    refine ⟨(turnList (fun c : C => c) [(xᘁ : C)] [s, z, (tᘁ : C)] rfl rfl).symm
      (ζ ≫ eqToHom hA) ≫ (xᘁ : C) ◁ s ◁ z ◁ (ρ_ (tᘁ : C)).hom, ?_⟩
    refine (congrArg (turnList (fun c : C => c) [(xᘁ : C)] [s, z, (tᘁ : C)] rfl rfl) ?_).trans
      (Equiv.apply_symm_apply _ _)
    generalize (turnList (fun c : C => c) [(xᘁ : C)] [s, z, (tᘁ : C)] rfl rfl).symm
      (ζ ≫ eqToHom hA) = u
    change (𝟙_ C ⟶ (xᘁ : C) ⊗ (s ⊗ (z ⊗ ((tᘁ : C) ⊗ 𝟙_ C)))) at u
    simp
  have h₁ : ∀ j, faceDuality M o k Y base f ζ (η j) =
      endScalar k (innerPair v₀ (w j) ≫ pivotalEvaluation s) := fun j => by
    have h := endScalar_smul_id k (id_ne_zero_of_bijective_algebraMap hunit)
      (faceDuality M o k Y base f ζ (η j))
    rw [← h, ← faceDuality_spec, ← pairing_turnList_four]
    refine congrArg (endScalar k) (pairing_congr hB hA ?_ ?_ (hη j))
    · refine (heq_wordDuality_letters M o Y base f).trans ?_
      rw [hf]
      exact HEq.rfl
    · exact (key hA ζ).symm.trans (heq_of_eq hv₀.symm)
  have h₂ : ∀ j, ξ j = e (v j) ≫ eqToHom hA.symm := fun j =>
    eq_of_heq ((hξ j).trans (key _ _).symm)
  refine (Finset.sum_congr rfl fun j _ => congrArg₂ (· • ·) (h₁ j) (h₂ j)).trans ?_
  refine (Finset.sum_congr rfl fun j _ => (Linear.smul_comp _ _ _ _ _ _).symm).trans ?_
  refine (Preadditive.sum_comp _ _ _).symm.trans ?_
  have h₃ := congrArg e (hv v₀)
  rw [map_sum] at h₃
  simp only [map_smul] at h₃
  rw [h₃, hv₀]
  simp

/-- Dual bases for the pairing of the two sides of a vertical 2-cell are dual bases for the pairing
of a face with the same letters. -/
theorem sum_faceDuality_square {b b₁ : Bool} {x x₁ s s₁ z z₁ t t₁ : C} (hb : b = true)
    (hb₁ : b₁ = false) (hx : x₁ = x) (hs : s₁ = t) (hz : z₁ = z) (ht : t₁ = s)
    (hl : [(.inl x₁, !b₁), (.inl s₁, true), (.inl z₁, b₁), (.inl t₁, false)] =
      ([(.inl x, b), (.inl t, true), (.inl z, !b), (.inl s, false)] : List (Cylinder.End C)))
    (hf : faceLetters M o Y base.1 f = [(true, x), (true, t), (false, z), (false, s)])
    {J : Type*} [Fintype J]
    (v : J → VertexSpace (C := C) [(.inl x, !b), (.inl s, true), (.inl z, b), (.inl t, false)])
    (w : J → VertexSpace (C := C)
      [(.inl x₁, !b₁), (.inl s₁, true), (.inl z₁, b₁), (.inl t₁, false)])
    (hv : ∀ v₀, ∑ j, endScalar k ((denote (crossingCoupons C)).map
      (pairAux b x s z t hl v₀ (w j))) • v j = v₀)
    (ξ : J → (𝟙_ C ⟶ boundaryWord M.mirror (mirrorOrientation M o) (mirrorBase M base).1 Y f))
    (hξ : ∀ j, HEq (ξ j) (turnList (fun c : C => c) [signed (!b) x] [s, signed b z, (tᘁ : C)] rfl
      rfl (squareVector b x s z t (v j))))
    (η : J → (𝟙_ C ⟶ boundaryWord M o base.1 Y f))
    (hη : ∀ j, HEq (η j) (squareVector b₁ x₁ s₁ z₁ t₁ (w j)))
    (ζ : 𝟙_ C ⟶ boundaryWord M.mirror (mirrorOrientation M o) (mirrorBase M base).1 Y f) :
    ∑ j, faceDuality M o k Y base f ζ (η j) • ξ j = ζ := by
  subst b b₁ x₁ s₁ z₁ t₁
  refine sum_faceDuality_aux k hf v w (fun v₀ => ?_) ξ (fun j => (hξ j).trans ?_) η
    (fun j => (hη j).trans ?_) ζ
  · exact (Finset.sum_congr rfl fun j _ => congrArg (fun c => endScalar k c • v j)
      (denote_map_pairAux_true v₀ (w j)).symm).trans (hv v₀)
  · exact heq_of_eq (congrArg _ (squareVector_true _))
  · exact heq_of_eq (squareVector_false _)

end Bases

end TuraevViro
