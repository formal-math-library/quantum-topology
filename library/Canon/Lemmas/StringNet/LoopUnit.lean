import Canon.Lemmas.StringNet.LoopCompose
import Canon.Lemmas.TensorCat.PivotalDim

/-!
# Loops coloured by the unit object

A loop coloured by the unit object is invisible: adding loops coloured by the unit object
around all the vertices of a cell decomposition does not change the class of a coloured graph
in the string-net space.

## Main results

* `StringNet.unitDualIso`: the right dual of the unit object is the unit object.
* `StringNet.loops_unit`: the operator that adds loops coloured by the unit object is the
  identity.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

section Thread

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {ι : Type t}

/-- Threading strands coloured by the unit object between the legs of a vertex, with the
unitor in every corner, inserts unit objects on both sides of every leg. -/
theorem thread_unit {A : ι → C} (s : ι → ι) (n : ℕ) (i : ι) :
    thread (A := A) (P := fun _ => 𝟙_ C) (S := fun _ => 𝟙_ C) s (fun _ => (λ_ (𝟙_ C)).inv) n i =
      (λ_ (listObj A (List.iterate s i n))).hom ≫
        listMap (fun j => (λ_ (A j)).inv ≫ (ρ_ (𝟙_ C ⊗ A j)).inv) (List.iterate s i n) ≫
        (ρ_ (listObj (fun j => (𝟙_ C ⊗ A j) ⊗ 𝟙_ C) (List.iterate s i n))).inv := by
  induction n generalizing i with
  | zero =>
    change (ρ_ (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).inv = (λ_ (𝟙_ C)).hom ≫ 𝟙 (𝟙_ C) ≫ (ρ_ (𝟙_ C)).inv
    monoidal
  | succ n ih =>
    change threadStep (λ_ (𝟙_ C)).inv
      (thread (A := A) (P := fun _ => 𝟙_ C) (S := fun _ => 𝟙_ C) s (fun _ => (λ_ (𝟙_ C)).inv) n
        (s i)) = _
    rw [ih]
    change threadStep (λ_ (𝟙_ C)).inv _ = (λ_ (A i ⊗ listObj A (List.iterate s (s i) n))).hom ≫
      (((λ_ (A i)).inv ≫ (ρ_ (𝟙_ C ⊗ A i)).inv) ⊗ₘ
        listMap (fun j => (λ_ (A j)).inv ≫ (ρ_ (𝟙_ C ⊗ A j)).inv) (List.iterate s (s i) n)) ≫
      (ρ_ (((𝟙_ C ⊗ A i) ⊗ 𝟙_ C) ⊗
        listObj (fun j => (𝟙_ C ⊗ A j) ⊗ 𝟙_ C) (List.iterate s (s i) n))).inv
    dsimp only [threadStep, insertCorner]
    rw [tensorHom_def]
    monoidal

/-- A vertex dressed by strands coloured by the unit object, with the unitor in every corner,
is the vertex with unit objects inserted on both sides of every leg. -/
theorem dressWord_unit {A : ι → C} (s : ι → ι) (n : ℕ) (i : ι)
    (ψ : 𝟙_ C ⟶ listObj A (List.iterate s i n)) :
    dressWord (P := fun _ => 𝟙_ C) (S := fun _ => 𝟙_ C) s (fun _ => (λ_ (𝟙_ C)).inv) n i
        (Q := 𝟙_ C) (λ_ (𝟙_ C)).inv (λ_ (𝟙_ C)).hom ψ =
      ψ ≫ listMap (fun j => (λ_ (A j)).inv ≫ (ρ_ (𝟙_ C ⊗ A j)).inv) (List.iterate s i n) := by
  dsimp only [dressWord]
  rw [thread_unit]
  monoidal

end Thread

section Rigid

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The right dual of the unit object that the rigid structure chooses. (Written `(𝟙_ C)ᘁ`,
it would be read as the unit object itself, which Mathlib registers as a right dual of the
unit object.) -/
abbrev unitDual : C :=
  @HasRightDual.rightDual C _ _ (𝟙_ C) (RightRigidCategory.rightDual (𝟙_ C))

/-- The right dual of the unit object is the unit object. -/
def unitDualIso : unitDual C ≅ 𝟙_ C :=
  rightDualIso (inferInstance : ExactPairing (𝟙_ C) (unitDual C)) exactPairingUnit

variable {C}

/-- The evaluation of the unit object is the unitor, up to the identification of the dual of
the unit object with the unit object. -/
theorem unitDualIso_hom_whiskerRight_comp :
    (unitDualIso C).hom ▷ 𝟙_ C ≫ (ρ_ (𝟙_ C)).hom = ε_ (𝟙_ C) (unitDual C) :=
  Pivotal.RigidDuals.rightDualIso_hom_whiskerRight_evaluation
    (inferInstance : ExactPairing (𝟙_ C) (unitDual C)) exactPairingUnit

/-- The coevaluation of the unit object is the unitor, up to the identification of the dual of
the unit object with the unit object. -/
theorem coevaluation_comp_unitDualIso_hom :
    η_ (𝟙_ C) (unitDual C) ≫ 𝟙_ C ◁ (unitDualIso C).hom = (ρ_ (𝟙_ C)).inv := by
  have h := Pivotal.RigidDuals.coevaluation_comp_whiskerLeft_rightDualIso_inv
    (inferInstance : ExactPairing (𝟙_ C) (unitDual C)) exactPairingUnit
  rw [← h, Category.assoc, ← whiskerLeft_comp]
  dsimp only [unitDualIso]
  rw [Iso.inv_hom_id, whiskerLeft_id, Category.comp_id]
  rfl

variable [PivotalCategoryB C]

/-- The pivotal coevaluation of the unit object is the unitor, up to the identification of
the dual of the unit object with the unit object. -/
theorem pivotalCoevaluation_unit :
    pivotalCoevaluation (𝟙_ C) ≫ (unitDualIso C).hom ▷ 𝟙_ C = (ρ_ (𝟙_ C)).inv := by
  have h := PivotalCategoryB.dim_unit (C := C)
  rw [PivotalCategoryB.dim_eq, PivotalCategoryB.leftDualPairing_coevaluation,
    ← unitDualIso_hom_whiskerRight_comp] at h
  rw [← cancel_mono (ρ_ (𝟙_ C)).hom, Iso.inv_hom_id, ← h]
  dsimp only [pivotalCoevaluation]
  simp only [Category.assoc]

/-- The pivotal evaluation of the unit object is the unitor, up to the identification of the
dual of the unit object with the unit object. -/
theorem pivotalEvaluation_unit :
    pivotalEvaluation (𝟙_ C) = (λ_ (unitDual C)).hom ≫ (unitDualIso C).hom := by
  have hz : 𝟙_ C ◁ pivotalCoevaluation (𝟙_ C) ≫ (α_ (𝟙_ C) (unitDual C) (𝟙_ C)).inv ≫
      pivotalEvaluation (𝟙_ C) ▷ 𝟙_ C = (ρ_ (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).inv :=
    @ExactPairing.coevaluation_evaluation' C _ _ _ _ (PivotalCategoryB.leftDualPairing (𝟙_ C))
  have hc : pivotalCoevaluation (𝟙_ C) = (ρ_ (𝟙_ C)).inv ≫ (unitDualIso C).inv ▷ 𝟙_ C := by
    rw [← pivotalCoevaluation_unit, Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id,
      id_whiskerRight, Category.comp_id]
  rw [hc] at hz
  have h1 : (𝟙_ C ◁ (unitDualIso C).inv ≫ pivotalEvaluation (𝟙_ C)) ▷ 𝟙_ C =
      (λ_ (𝟙_ C)).hom ▷ 𝟙_ C := by
    calc
      _ = (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom ≫ 𝟙_ C ◁ (ρ_ (𝟙_ C)).hom ≫
          (𝟙_ C ◁ ((ρ_ (𝟙_ C)).inv ≫ (unitDualIso C).inv ▷ 𝟙_ C) ≫
            (α_ (𝟙_ C) (unitDual C) (𝟙_ C)).inv ≫ pivotalEvaluation (𝟙_ C) ▷ 𝟙_ C) := by
        monoidal
      _ = _ := by
        rw [hz]
        monoidal
  have h2 : 𝟙_ C ◁ (unitDualIso C).inv ≫ pivotalEvaluation (𝟙_ C) = (λ_ (𝟙_ C)).hom := by
    rw [← cancel_mono (ρ_ (𝟙_ C)).inv, rightUnitor_inv_naturality, h1,
      ← rightUnitor_inv_naturality]
  rw [← leftUnitor_naturality, ← h2, ← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id,
    Category.id_comp]

variable (C) in
/-- A strand between two loops coloured by the unit object is the strand itself. -/
def unitLegIso (Z : C) : Z ≅ (unitDual C ⊗ Z) ⊗ 𝟙_ C where
  hom := (λ_ Z).inv ≫ (unitDualIso C).inv ▷ Z ≫ (ρ_ (unitDual C ⊗ Z)).inv
  inv := (ρ_ (unitDual C ⊗ Z)).hom ≫ (unitDualIso C).hom ▷ Z ≫ (λ_ Z).hom
  hom_inv_id := by
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, ← comp_whiskerRight_assoc,
      Iso.inv_hom_id, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
  inv_hom_id := by
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
      Iso.hom_inv_id, id_whiskerRight, Category.id_comp, Iso.hom_inv_id]

omit [PivotalCategoryB C] in
/-- The identification of a strand with the strand between two loops coloured by the unit
object is natural in the strand. -/
theorem unitLegIso_hom_naturality {Z Z' : C} (f : Z ⟶ Z') :
    f ≫ (unitLegIso C Z').hom = (unitLegIso C Z).hom ≫ (unitDual C ◁ f) ▷ 𝟙_ C := by
  dsimp only [unitLegIso]
  rw [Category.assoc, Category.assoc, ← rightUnitor_inv_naturality, ← whisker_exchange_assoc,
    leftUnitor_inv_naturality_assoc]

omit [PivotalCategoryB C] in
/-- The inverse of the identification of a strand with the strand between two loops coloured
by the unit object is natural in the strand. -/
theorem unitLegIso_inv_naturality {Z Z' : C} (f : Z ⟶ Z') :
    (unitDual C ◁ f) ▷ 𝟙_ C ≫ (unitLegIso C Z').inv = (unitLegIso C Z).inv ≫ f := by
  rw [Iso.comp_inv_eq, Category.assoc, unitLegIso_hom_naturality, Iso.inv_hom_id_assoc]

/-- The identification `negConv` of a strand of colour `Zᘁ` between two loops coloured by the
unit object is the dual of the identification of the strand of colour `Z` with the strand
between the loops. -/
theorem unitLegIso_hom_comp_negConv (Z : C) :
    (unitLegIso C (Zᘁ : C)).hom ≫ negConv (𝟙_ C) Z (𝟙_ C) = ((unitLegIso C Z).inv)ᘁ := by
  apply Pivotal.RigidDuals.eq_of_whiskerRight_comp_evaluation_eq (B := (unitDual C ⊗ Z) ⊗ 𝟙_ C)
  rw [comp_whiskerRight, Category.assoc, negConv_whiskerRight_comp_evaluation,
    rightAdjointMate_comp_evaluation, negPairing_eq, pivotalEvaluation_unit,
    ← unitDualIso_hom_whiskerRight_comp]
  dsimp only [unitLegIso]
  calc
    _ = 𝟙 _ ⊗≫ ((unitDualIso C).inv ▷ ((Zᘁ : C) ⊗ ((unitDual C ⊗ Z) ⊗ 𝟙_ C)) ≫
          unitDual C ◁ (𝟙 _ ⊗≫ (Zᘁ : C) ◁ (unitDualIso C).hom ▷ Z ⊗≫ ε_ Z (Zᘁ : C) :
            (Zᘁ : C) ⊗ ((unitDual C ⊗ Z) ⊗ 𝟙_ C) ⟶ 𝟙_ C)) ⊗≫
        (unitDualIso C).hom ▷ 𝟙_ C ≫ (ρ_ (𝟙_ C)).hom := by
      monoidal
    _ = 𝟙 _ ⊗≫ 𝟙_ C ◁ (𝟙 _ ⊗≫ (Zᘁ : C) ◁ (unitDualIso C).hom ▷ Z ⊗≫ ε_ Z (Zᘁ : C) :
            (Zᘁ : C) ⊗ ((unitDual C ⊗ Z) ⊗ 𝟙_ C) ⟶ 𝟙_ C) ⊗≫
        ((unitDualIso C).inv ≫ (unitDualIso C).hom) ▷ 𝟙_ C ≫ (ρ_ (𝟙_ C)).hom := by
      rw [← whisker_exchange]
      monoidal
    _ = _ := by
      rw [Iso.inv_hom_id]
      monoidal

end Rigid

section Loop

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  (base : F → D)

/-- The identification of a leg dressed by loops coloured by the unit object with the leg of
the graph with loops is the identification of the strand with the strand between the
loops. -/
theorem unitLegIso_hom_comp_loopConvAux (X : E → C) (d : D) :
    ∀ (b : Bool) (h : o.1 d = b),
      (unitLegIso C (signed b (X (M.edge d)))).hom ≫
          loopConvAux o (fun _ : V => 𝟙_ C) X d b h =
        signedHom b (unitLegIso C (X (M.edge d)))
  | true, h => by
    dsimp only [loopConvAux, signedHom]
    exact Category.comp_id _
  | false, h => by
    change (unitLegIso C ((X (M.edge d))ᘁ : C)).hom ≫
      negConv (𝟙_ C) (X (M.edge d)) (𝟙_ C) ≫ 𝟙 _ = _
    rw [Category.comp_id]
    exact unitLegIso_hom_comp_negConv (X (M.edge d))

/-- The vertex of a graph after loops coloured by the unit object have been added is the
vertex of the graph, up to the identification of every strand with the strand between the
loops. -/
theorem cornerVertex_unit (X : E → C) (f : F) (ψ : 𝟙_ C ⟶ boundaryWord M o base X f) :
    cornerVertex o base (fun _ : V => 𝟙_ C) (fun _ => η_ (𝟙_ C) (unitDual C)) X f ψ =
      ψ ≫ listMap (fun d => signedHom (o.1 d) (unitLegIso C (X (M.edge d))))
        (walk M (base f)) := by
  have hleg : ∀ d : D, (unitLegIso C (leg M o X d)).hom ≫ loopConv o (fun _ : V => 𝟙_ C) X d =
      signedHom (o.1 d) (unitLegIso C (X (M.edge d))) :=
    fun d => unitLegIso_hom_comp_loopConvAux o X d (o.1 d) rfl
  have hκ : (fun _ : D => η_ (𝟙_ C) (unitDual C) ≫ (𝟙 (𝟙_ C) ⊗ₘ (unitDualIso C).hom)) =
      fun _ => (λ_ (𝟙_ C)).inv := by
    funext _
    rw [id_tensorHom, coevaluation_comp_unitDualIso_hom, unitors_inv_equal]
  have key := dressWord_natural_strand (A := leg M o X) (s := ⇑(M.rot⁻¹ * M.flip))
    (P := fun _ => unitDual C) (S := fun _ => 𝟙_ C) (P₂ := fun _ => 𝟙_ C) (S₂ := fun _ => 𝟙_ C)
    (fun _ => η_ (𝟙_ C) (unitDual C)) (fun _ => (unitDualIso C).hom) (fun _ => 𝟙 (𝟙_ C))
    (Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base f)) (base f) (𝟙 (𝟙_ C))
    (pivotalCoevaluation (𝟙_ C)) (ε_ (𝟙_ C) (unitDual C)) (λ_ (𝟙_ C)).inv (λ_ (𝟙_ C)).hom
    (by rw [tensorHom_id, pivotalCoevaluation_unit, unitors_inv_equal])
    (by rw [tensorHom_id, unitors_equal, unitDualIso_hom_whiskerRight_comp]) ψ
  rw [hκ, dressWord_unit] at key
  have hinv : ∀ d : D, ((unitDualIso C).hom ▷ leg M o X d ⊗ₘ 𝟙 (𝟙_ C)) ≫
      ((unitDualIso C).inv ▷ leg M o X d ⊗ₘ 𝟙 (𝟙_ C)) ≫ loopConv o (fun _ : V => 𝟙_ C) X d =
        loopConv o (fun _ : V => 𝟙_ C) X d := by
    intro d
    rw [tensorHom_comp_tensorHom_assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight,
      Category.comp_id, id_tensorHom_id, Category.id_comp]
  have hstep : ∀ d : D, ((λ_ (leg M o X d)).inv ≫ (ρ_ (𝟙_ C ⊗ leg M o X d)).inv) ≫
      ((unitDualIso C).inv ▷ leg M o X d ⊗ₘ 𝟙 (𝟙_ C)) ≫ loopConv o (fun _ : V => 𝟙_ C) X d =
        signedHom (o.1 d) (unitLegIso C (X (M.edge d))) := by
    intro d
    rw [← hleg d]
    dsimp only [unitLegIso]
    rw [tensorHom_id, Category.assoc, Category.assoc, ← rightUnitor_inv_naturality_assoc,
      Category.assoc]
  dsimp only [cornerVertex, cornerDress]
  rw [eqToHom_refl, Category.id_comp, listMap_congr (fun d _ => (hinv d).symm), listMap_comp,
    ← Category.assoc, key, Category.assoc, ← listMap_comp]
  exact congrArg _ (listMap_congr fun d _ => hstep d)

end Loop

section Space

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D)

/-- Adding loops coloured by the unit object around the vertices does not change the class of
a coloured graph. -/
theorem loops_unit : loops k M o base (fun _ : V => 𝟙_ C) = LinearMap.id := by
  apply hom_ext
  intro X ψ
  rw [LinearMap.id_apply]
  dsimp only [loops, cornerLoops]
  rw [lift_mk, mk_comp_signedHom o base (fun e => unitLegIso C (X e)) ψ]
  exact congrArg (mk k M o base (loopColour o (fun _ : V => 𝟙_ C) X))
    (funext fun f => cornerVertex_unit o base X f (ψ f))

end Space

end StringNet
