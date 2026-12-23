import Canon.Lemmas.Pivotal.Braided

/-!
# Loops around an axis strand

In a braided monoidal category let `g : L ⊗ P ⟶ P ⊗ L` be a morphism that carries a strand
`L` across a strand `P`.

* `Pivotal.leftAxisLoop X P L L' g : X ⊗ P ⟶ X ⊗ P`: the strand `L` starts on the far left,
  crosses the axis `X`, passes `P` through `g`, and returns to the far left across `P` and `X`,
  where it is closed by the left partial trace.  So `L` runs once around the axis `X`, and meets
  `P` at `g`.
* `Pivotal.rightAxisLoop A L P P' g : L ⊗ A ⟶ L ⊗ A`: the mirror image, for an axis `A` on the
  right: the strand `P` runs once around `A` and is closed by the right partial trace.

The lemmas, for arbitrary two-sided duals:

* `Pivotal.leftAxisLoop_coupleLeft`, `Pivotal.rightAxisLoop_coupleRight`: when the loop strand
  is a tensor product `L₁ ⊗ L₂` and `g` is made of `g₁`, for `L₁`, and `g₂`, for `L₂`, the loop
  is the composite of the loops of `g₂` and `g₁`; likewise on the right.
* `Pivotal.leftAxisLoop_id`, `Pivotal.rightAxisLoop_id`: for `L = P` and `g` the identity, the
  loop is the double braiding of the strand with the axis, together with the partial trace of
  the braiding of the strand with itself (a full turn of `P` around the axis).
* `Pivotal.leftAxisLoop_unit`, `Pivotal.rightAxisLoop_unit`: the loop of the unit object
  through the unitors is multiplication by the dimension of the unit object.
* `Pivotal.coupleLeft_coupleRight`, `Pivotal.coupleLeft_coupleRight_id`: the two ways of
  composing crossings, along the loop strand and along the other strand, commute.

These are steps of the proof, inside a modular category, that the kernel of the projective
modular representation is a congruence subgroup (Ng and Schauenburg).
-/

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The morphism whose left partial trace over `L` is `leftAxisLoop`: on `L ⊗ (X ⊗ P)`, the
strand `L` is braided across `X`, then `g` is applied to `L ⊗ P`, then `L` is braided back
across `P` and across `X`. -/
def leftAxisCore (X P L : C) (g : L ⊗ P ⟶ P ⊗ L) : L ⊗ (X ⊗ P) ⟶ L ⊗ (X ⊗ P) :=
  (α_ L X P).inv ≫ (β_ L X).hom ▷ P ≫ (α_ X L P).hom ≫ X ◁ g ≫ X ◁ (β_ P L).hom ≫
    (α_ X L P).inv ≫ (β_ X L).hom ▷ P ≫ (α_ L X P).hom

/-- The endomorphism of `X ⊗ P` in which a strand `L`, closed on the far left with a two-sided
dual `L'`, runs once around the axis `X` and crosses `P` through `g`. -/
def leftAxisLoop (X P L L' : C) [ExactPairing L L'] [ExactPairing L' L] (g : L ⊗ P ⟶ P ⊗ L) :
    X ⊗ P ⟶ X ⊗ P :=
  leftPartialTrace L L' (leftAxisCore X P L g)

/-- The crossing of `L₁ ⊗ L₂` with `P` made of a crossing `g₂` of `L₂` with `P` followed by a
crossing `g₁` of `L₁` with `P`. -/
def coupleLeft {P L₁ L₂ : C} (g₁ : L₁ ⊗ P ⟶ P ⊗ L₁) (g₂ : L₂ ⊗ P ⟶ P ⊗ L₂) :
    (L₁ ⊗ L₂) ⊗ P ⟶ P ⊗ (L₁ ⊗ L₂) :=
  (α_ L₁ L₂ P).hom ≫ L₁ ◁ g₂ ≫ (α_ L₁ P L₂).inv ≫ g₁ ▷ L₂ ≫ (α_ P L₁ L₂).hom

/-- The morphism under the trace for `coupleLeft g₁ g₂`, with the part of the outer strand `L₁`
separated from the two halves of the part of the inner strand `L₂`. -/
theorem leftAxisCore_coupleLeft (X : C) {P L₁ L₂ : C} (g₁ : L₁ ⊗ P ⟶ P ⊗ L₁)
    (g₂ : L₂ ⊗ P ⟶ P ⊗ L₂) :
    (α_ L₁ L₂ (X ⊗ P)).inv ≫ leftAxisCore X P (L₁ ⊗ L₂) (coupleLeft g₁ g₂) ≫
        (α_ L₁ L₂ (X ⊗ P)).hom =
      L₁ ◁ ((α_ L₂ X P).inv ≫ (β_ L₂ X).hom ▷ P ≫ (α_ X L₂ P).hom ≫ X ◁ g₂ ≫
          (α_ X P L₂).inv) ≫
        ((α_ L₁ (X ⊗ P) L₂).inv ≫ leftAxisCore X P L₁ g₁ ▷ L₂ ≫ (α_ L₁ (X ⊗ P) L₂).hom) ≫
        L₁ ◁ (β_ (X ⊗ P) L₂).hom := by
  dsimp only [leftAxisCore, coupleLeft]
  rw [braiding_tensor_left_hom L₁ L₂ X, braiding_tensor_right_hom P L₁ L₂,
    braiding_tensor_right_hom X L₁ L₂, braiding_tensor_left_hom X P L₂]
  calc
    _ = 𝟙 _ ⊗≫ L₁ ◁ (β_ L₂ X).hom ▷ P ⊗≫
          ((β_ L₁ X).hom ▷ (L₂ ⊗ P) ≫ (X ⊗ L₁) ◁ g₂) ⊗≫ X ◁ g₁ ▷ L₂ ⊗≫
          X ◁ (β_ P L₁).hom ▷ L₂ ⊗≫
          ((X ⊗ L₁) ◁ (β_ P L₂).hom ≫ (β_ X L₁).hom ▷ (L₂ ⊗ P)) ⊗≫
          L₁ ◁ (β_ X L₂).hom ▷ P ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ L₁ ◁ (β_ L₂ X).hom ▷ P ⊗≫
          ((L₁ ⊗ X) ◁ g₂ ≫ (β_ L₁ X).hom ▷ (P ⊗ L₂)) ⊗≫ X ◁ g₁ ▷ L₂ ⊗≫
          X ◁ (β_ P L₁).hom ▷ L₂ ⊗≫
          ((β_ X L₁).hom ▷ (P ⊗ L₂) ≫ (L₁ ⊗ X) ◁ (β_ P L₂).hom) ⊗≫
          L₁ ◁ (β_ X L₂).hom ▷ P ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, whisker_exchange (β_ X L₁).hom]
    _ = _ := by
      monoidal

/-- Composition of loops around an axis on the left: the loop of `L₁ ⊗ L₂` through
`coupleLeft g₁ g₂` (closed with the tensor pairings) is the loop of `L₂` through `g₂` followed
by the loop of `L₁` through `g₁`. -/
theorem leftAxisLoop_coupleLeft (X : C) {P : C} (L₁ L₁' L₂ L₂' : C) [ExactPairing L₁ L₁']
    [ExactPairing L₁' L₁] [ExactPairing L₂ L₂'] [ExactPairing L₂' L₂]
    (g₁ : L₁ ⊗ P ⟶ P ⊗ L₁) (g₂ : L₂ ⊗ P ⟶ P ⊗ L₂) :
    leftAxisLoop X P (L₁ ⊗ L₂) (L₂' ⊗ L₁') (coupleLeft g₁ g₂) =
      leftAxisLoop X P L₂ L₂' g₂ ≫ leftAxisLoop X P L₁ L₁' g₁ := by
  have h2 : ((α_ L₂ X P).inv ≫ (β_ L₂ X).hom ▷ P ≫ (α_ X L₂ P).hom ≫ X ◁ g₂ ≫
      (α_ X P L₂).inv) ≫ (β_ (X ⊗ P) L₂).hom = leftAxisCore X P L₂ g₂ := by
    dsimp only [leftAxisCore]
    rw [braiding_tensor_left_hom X P L₂]
    monoidal
  dsimp only [leftAxisLoop]
  rw [leftPartialTrace_tensor, leftAxisCore_coupleLeft, leftPartialTrace_comp_left,
    leftPartialTrace_comp_right, leftPartialTrace_whiskerRight, braiding_naturality_left,
    ← Category.assoc, h2, leftPartialTrace_comp_right]

/-- A full turn around an axis on the left: the loop of `P` itself through the identity of
`P ⊗ P` is the partial trace of the braiding of `P` with itself followed by the double braiding
of `X` and `P`. -/
theorem leftAxisLoop_id (X P P' : C) [ExactPairing P P'] [ExactPairing P' P] :
    leftAxisLoop X P P P' (𝟙 (P ⊗ P)) =
      X ◁ leftPartialTrace P P' (β_ P P).hom ≫ monodromy X P := by
  have h : leftAxisCore X P P (𝟙 (P ⊗ P)) =
      P ◁ (β_ X P).hom ≫ ((α_ P P X).inv ≫ (β_ P P).hom ▷ X ≫ (α_ P P X).hom) ≫
        P ◁ (β_ P X).hom := by
    dsimp only [leftAxisCore]
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, yang_baxter P X P]
    simp only [Category.assoc]
  dsimp only [leftAxisLoop, monodromy]
  rw [h, leftPartialTrace_comp_left, leftPartialTrace_comp_right, leftPartialTrace_whiskerRight,
    ← braiding_naturality_right_assoc]

/-- The morphism whose right partial trace over `P` is `rightAxisLoop`: on `(L ⊗ A) ⊗ P`, the
strand `P` is braided across `A`, then `g` is applied to `L ⊗ P`, then `P` is braided back
across `L` and across `A`. -/
def rightAxisCore (A L P : C) (g : L ⊗ P ⟶ P ⊗ L) : (L ⊗ A) ⊗ P ⟶ (L ⊗ A) ⊗ P :=
  (α_ L A P).hom ≫ L ◁ (β_ A P).hom ≫ (α_ L P A).inv ≫ g ▷ A ≫ (β_ P L).hom ▷ A ≫
    (α_ L P A).hom ≫ L ◁ (β_ P A).hom ≫ (α_ L A P).inv

/-- The endomorphism of `L ⊗ A` in which a strand `P`, closed on the far right with a
two-sided dual `P'`, runs once around the axis `A` and crosses `L` through `g`. -/
def rightAxisLoop (A L P P' : C) [ExactPairing P P'] [ExactPairing P' P] (g : L ⊗ P ⟶ P ⊗ L) :
    L ⊗ A ⟶ L ⊗ A :=
  rightPartialTrace P P' (rightAxisCore A L P g)

/-- The crossing of `L` with `P₁ ⊗ P₂` made of a crossing `g₁` of `L` with `P₁` followed by a
crossing `g₂` of `L` with `P₂`. -/
def coupleRight {L P₁ P₂ : C} (g₁ : L ⊗ P₁ ⟶ P₁ ⊗ L) (g₂ : L ⊗ P₂ ⟶ P₂ ⊗ L) :
    L ⊗ (P₁ ⊗ P₂) ⟶ (P₁ ⊗ P₂) ⊗ L :=
  (α_ L P₁ P₂).inv ≫ g₁ ▷ P₂ ≫ (α_ P₁ L P₂).hom ≫ P₁ ◁ g₂ ≫ (α_ P₁ P₂ L).inv

/-- The morphism under the trace for `coupleRight g₁ g₂`, with the part of the outer strand
`P₂` separated from the two halves of the part of the inner strand `P₁`. -/
theorem rightAxisCore_coupleRight (A : C) {L P₁ P₂ : C} (g₁ : L ⊗ P₁ ⟶ P₁ ⊗ L)
    (g₂ : L ⊗ P₂ ⟶ P₂ ⊗ L) :
    (α_ (L ⊗ A) P₁ P₂).hom ≫ rightAxisCore A L (P₁ ⊗ P₂) (coupleRight g₁ g₂) ≫
        (α_ (L ⊗ A) P₁ P₂).inv =
      ((α_ L A P₁).hom ≫ L ◁ (β_ A P₁).hom ≫ (α_ L P₁ A).inv ≫ g₁ ▷ A ≫
          (α_ P₁ L A).hom) ▷ P₂ ≫
        ((α_ P₁ (L ⊗ A) P₂).hom ≫ P₁ ◁ rightAxisCore A L P₂ g₂ ≫ (α_ P₁ (L ⊗ A) P₂).inv) ≫
        (β_ P₁ (L ⊗ A)).hom ▷ P₂ := by
  dsimp only [rightAxisCore, coupleRight]
  rw [braiding_tensor_right_hom A P₁ P₂, braiding_tensor_left_hom P₁ P₂ L,
    braiding_tensor_left_hom P₁ P₂ A, braiding_tensor_right_hom P₁ L A]
  calc
    _ = 𝟙 _ ⊗≫ L ◁ (β_ A P₁).hom ▷ P₂ ⊗≫
          ((L ⊗ P₁) ◁ (β_ A P₂).hom ≫ g₁ ▷ (P₂ ⊗ A)) ⊗≫ P₁ ◁ g₂ ▷ A ⊗≫
          P₁ ◁ (β_ P₂ L).hom ▷ A ⊗≫
          ((β_ P₁ L).hom ▷ (P₂ ⊗ A) ≫ (L ⊗ P₁) ◁ (β_ P₂ A).hom) ⊗≫
          L ◁ (β_ P₁ A).hom ▷ P₂ ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ L ◁ (β_ A P₁).hom ▷ P₂ ⊗≫
          (g₁ ▷ (A ⊗ P₂) ≫ (P₁ ⊗ L) ◁ (β_ A P₂).hom) ⊗≫ P₁ ◁ g₂ ▷ A ⊗≫
          P₁ ◁ (β_ P₂ L).hom ▷ A ⊗≫
          ((P₁ ⊗ L) ◁ (β_ P₂ A).hom ≫ (β_ P₁ L).hom ▷ (A ⊗ P₂)) ⊗≫
          L ◁ (β_ P₁ A).hom ▷ P₂ ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, ← whisker_exchange (β_ P₁ L).hom]
    _ = _ := by
      monoidal

/-- Composition of loops around an axis on the right: the loop of `P₁ ⊗ P₂` through
`coupleRight g₁ g₂` (closed with the tensor pairings) is the loop of `P₁` through `g₁` followed
by the loop of `P₂` through `g₂`. -/
theorem rightAxisLoop_coupleRight (A : C) {L : C} (P₁ P₁' P₂ P₂' : C) [ExactPairing P₁ P₁']
    [ExactPairing P₁' P₁] [ExactPairing P₂ P₂'] [ExactPairing P₂' P₂]
    (g₁ : L ⊗ P₁ ⟶ P₁ ⊗ L) (g₂ : L ⊗ P₂ ⟶ P₂ ⊗ L) :
    rightAxisLoop A L (P₁ ⊗ P₂) (P₂' ⊗ P₁') (coupleRight g₁ g₂) =
      rightAxisLoop A L P₁ P₁' g₁ ≫ rightAxisLoop A L P₂ P₂' g₂ := by
  have h1 : ((α_ L A P₁).hom ≫ L ◁ (β_ A P₁).hom ≫ (α_ L P₁ A).inv ≫ g₁ ▷ A ≫
      (α_ P₁ L A).hom) ≫ (β_ P₁ (L ⊗ A)).hom = rightAxisCore A L P₁ g₁ := by
    dsimp only [rightAxisCore]
    rw [braiding_tensor_right_hom P₁ L A]
    monoidal
  dsimp only [rightAxisLoop]
  rw [rightPartialTrace_tensor, rightAxisCore_coupleRight, rightPartialTrace_comp_left,
    rightPartialTrace_comp_right, rightPartialTrace_whiskerLeft, braiding_naturality_right,
    ← Category.assoc, h1, rightPartialTrace_comp_right]

/-- A full turn around an axis on the right: the loop of `L` itself through the identity of
`L ⊗ L` is the partial trace of the braiding of `L` with itself followed by the double braiding
of `L` and `A`. -/
theorem rightAxisLoop_id (A L L' : C) [ExactPairing L L'] [ExactPairing L' L] :
    rightAxisLoop A L L L' (𝟙 (L ⊗ L)) =
      rightPartialTrace L L' (β_ L L).hom ▷ A ≫ monodromy L A := by
  have h : rightAxisCore A L L (𝟙 (L ⊗ L)) =
      (β_ L A).hom ▷ L ≫ ((α_ A L L).hom ≫ A ◁ (β_ L L).hom ≫ (α_ A L L).inv) ≫
        (β_ A L).hom ▷ L := by
    have hyb := yang_baxter L A L
    dsimp only [rightAxisCore]
    rw [id_whiskerRight, Category.id_comp]
    calc
      _ = (α_ L A L).hom ≫ (L ◁ (β_ A L).hom ≫ (α_ L L A).inv ≫ (β_ L L).hom ▷ A ≫
            (α_ L L A).hom ≫ L ◁ (β_ L A).hom) ≫ (α_ L A L).inv := by
        simp only [Category.assoc]
      _ = _ := by
        rw [← hyb]; simp
  dsimp only [rightAxisLoop, monodromy]
  rw [h, rightPartialTrace_comp_left, rightPartialTrace_comp_right, rightPartialTrace_whiskerLeft,
    braiding_naturality_left_assoc]

/-- For the unit object as loop strand and the unitors as crossing, the morphism under the left
partial trace is the identity. -/
theorem leftAxisCore_unit (X P : C) :
    leftAxisCore X P (𝟙_ C) ((λ_ P).hom ≫ (ρ_ P).inv) = 𝟙 (𝟙_ C ⊗ (X ⊗ P)) := by
  dsimp only [leftAxisCore]
  rw [braiding_tensorUnit_left, braiding_tensorUnit_right, braiding_tensorUnit_right]
  monoidal

/-- The loop of the unit object around an axis on the left, through the unitors, is the
identity of `X ⊗ P` multiplied by the left dimension of the unit object for its two-sided
dual `D`. -/
theorem leftAxisLoop_unit (X P D : C) [ExactPairing (𝟙_ C) D] [ExactPairing D (𝟙_ C)] :
    leftAxisLoop X P (𝟙_ C) D ((λ_ P).hom ≫ (ρ_ P).inv) =
      (λ_ (X ⊗ P)).inv ≫ leftTrace (𝟙_ C) D (𝟙 (𝟙_ C)) ▷ (X ⊗ P) ≫ (λ_ (X ⊗ P)).hom := by
  dsimp only [leftAxisLoop]
  rw [leftAxisCore_unit]
  dsimp only [leftPartialTrace, leftTrace]
  monoidal

/-- For the unit object as loop strand and the unitors as crossing, the morphism under the
right partial trace is the identity. -/
theorem rightAxisCore_unit (A L : C) :
    rightAxisCore A L (𝟙_ C) ((ρ_ L).hom ≫ (λ_ L).inv) = 𝟙 ((L ⊗ A) ⊗ 𝟙_ C) := by
  dsimp only [rightAxisCore]
  rw [braiding_tensorUnit_left, braiding_tensorUnit_right, braiding_tensorUnit_left]
  monoidal

/-- The loop of the unit object around an axis on the right, through the unitors, is the
identity of `L ⊗ A` multiplied by the right dimension of the unit object for its two-sided
dual `D`. -/
theorem rightAxisLoop_unit (A L D : C) [ExactPairing (𝟙_ C) D] [ExactPairing D (𝟙_ C)] :
    rightAxisLoop A L (𝟙_ C) D ((ρ_ L).hom ≫ (λ_ L).inv) =
      (ρ_ (L ⊗ A)).inv ≫ (L ⊗ A) ◁ rightTrace (𝟙_ C) D (𝟙 (𝟙_ C)) ≫ (ρ_ (L ⊗ A)).hom := by
  dsimp only [rightAxisLoop]
  rw [rightAxisCore_unit]
  dsimp only [rightPartialTrace, rightTrace]
  monoidal

omit [BraidedCategory C] in
/-- Composing crossings along the first strand and along the second strand commute: adding a
strand `V` to `A` (through `t`) after adding a strand `V` to `B` (through `s`) is the same as
adding them in the other order. -/
theorem coupleLeft_coupleRight {V A B : C} (s : A ⊗ V ⟶ V ⊗ A) (t : V ⊗ B ⟶ B ⊗ V)
    (r : A ⊗ B ⟶ B ⊗ A) :
    coupleLeft (V ◁ t ≫ (α_ V B V).inv) (coupleRight s r) =
      coupleRight ((α_ V A V).hom ≫ V ◁ s) (coupleLeft t r) := by
  dsimp only [coupleLeft, coupleRight]
  monoidal

omit [BraidedCategory C] in
/-- Adding a strand `V` on both sides of the identity crossing of `B` with itself, through an
isomorphism `s : B ⊗ V ≅ V ⊗ B` and its inverse, gives the identity crossing of `V ⊗ B` with
itself. -/
theorem coupleLeft_coupleRight_id {V B : C} (s : B ⊗ V ≅ V ⊗ B) :
    coupleLeft (V ◁ s.inv ≫ (α_ V B V).inv) (coupleRight s.hom (𝟙 (B ⊗ B))) =
      𝟙 ((V ⊗ B) ⊗ (V ⊗ B)) := by
  dsimp only [coupleLeft, coupleRight]
  calc
    _ = 𝟙 _ ⊗≫ V ◁ (s.hom ≫ s.inv) ▷ B ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [Iso.hom_inv_id]; monoidal

end Pivotal
