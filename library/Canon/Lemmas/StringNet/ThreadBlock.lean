import Canon.Lemmas.StringNet.ThreadAppend
import Canon.Lemmas.StringNet.BlockMap
import Canon.Lemmas.StringNet.NegBlock

/-!
# Threading along a word of blocks

The sides of a face of a cell decomposition from which vertices of valency two were erased are
the sides of the face before the erasure, taken in blocks of one or two sides. This file compares
the dressed vertex `StringNet.dressWord` along the sides with the dressed vertex along the blocks.

A threading of strands through the legs of a vertex is first written along a list of legs with
a corner morphism for every pair of legs, `StringNet.threadList`. Threading through a word of
blocks is then threading through the blocks, each block taken as one leg, followed by the
insertion of the corner morphism between the two legs of every block of two legs,
`StringNet.blockThread`.

## Main results

* `StringNet.thread_succ_eq_threadList`: a threading along an orbit is a threading along a list.
* `StringNet.threadList_flatMap`: threading through a word of blocks.
* `StringNet.dressWord_flatMap`: a dressed vertex along a word of blocks.
-/

universe v u t t'

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {ι : Type t} {ι' : Type t'}

section ThreadList

variable {A P S : ι → C}

/-- Threading strands between the legs of a vertex indexed by the list `x :: L`, with a corner
morphism `κ x y` between every two consecutive legs `x`, `y`; after the last leg the corner
morphism is taken towards `z`. -/
def threadList (κ : ∀ x y, 𝟙_ C ⟶ S x ⊗ P y) :
    ∀ (x : ι) (L : List ι) (z : ι),
      (P x ⊗ listObj A (x :: L) ⟶ listObj (fun j => (P j ⊗ A j) ⊗ S j) (x :: L) ⊗ P z)
  | x, [], z => threadStep (κ x z) ((ρ_ (P z)).hom ≫ (λ_ (P z)).inv)
  | x, y :: L, z => threadStep (κ x y) (threadList κ y L z)

/-- A thread along successors is the thread of the list of its iterates. -/
theorem thread_succ_eq_threadList (s : ι → ι) (κ : ∀ i, 𝟙_ C ⟶ S i ⊗ P (s i))
    (κ' : ∀ x y, 𝟙_ C ⟶ S x ⊗ P y) (h : ∀ x, κ' x (s x) = κ x) :
    ∀ (n : ℕ) (i : ι), thread (A := A) s κ (n + 1) i =
      threadList κ' i (List.iterate s (s i) n) (s^[n + 1] i)
  | 0, i => by
    show threadStep (κ i) _ = threadStep (κ' i (s i)) _
    rw [h]
    rfl
  | n + 1, i => by
    show threadStep (κ i) (thread s κ (n + 1) (s i)) =
      threadStep (κ' i (s i)) (threadList κ' (s i) (List.iterate s (s (s i)) n) (s^[n + 1] (s i)))
    rw [h, thread_succ_eq_threadList s κ κ' h n (s i)]
    rfl

end ThreadList

section Step

/-- Two steps of threading are one step of threading for the two legs taken as one, followed by
the insertion of the first corner morphism between the two legs. -/
theorem threadStep_threadStep {P A S P₂ A₂ S₂ P' W W' P'' : C} (κ₁ : 𝟙_ C ⟶ S ⊗ P₂)
    (κ₂ : 𝟙_ C ⟶ S₂ ⊗ P') (t : P' ⊗ W ⟶ W' ⊗ P'') :
    threadStep (P := P) (A := A) κ₁ (threadStep (P := P₂) (A := A₂) κ₂ t) =
      P ◁ (α_ A A₂ W).inv ≫ threadStep (P := P) (A := A ⊗ A₂) κ₂ t ≫
        (splitLeg κ₁ P A A₂ S₂ ▷ W') ▷ P'' ≫
        (α_ ((P ⊗ A) ⊗ S) ((P₂ ⊗ A₂) ⊗ S₂) W').hom ▷ P'' := by
  dsimp only [threadStep, insertCorner, splitLeg]
  calc _ = 𝟙 _ ⊗≫ (((P ⊗ A) ◁ κ₁ ▷ A₂) ▷ (𝟙_ C ⊗ W) ≫
          ((P ⊗ A) ⊗ ((S ⊗ P₂) ⊗ A₂)) ◁ (κ₂ ▷ W ⊗≫ S₂ ◁ t)) ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ (((P ⊗ A) ⊗ (𝟙_ C ⊗ A₂)) ◁ (κ₂ ▷ W ⊗≫ S₂ ◁ t) ≫
          ((P ⊗ A) ◁ κ₁ ▷ A₂) ▷ (S₂ ⊗ (W' ⊗ P''))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        monoidal

/-- The corner morphism `κ : 𝟙 ⟶ S ⊗ P₂` inserted between the two legs `A`, `A₂` of a block that
is dressed as one leg by the strands `P` and `S₂`. -/
def insertInner {P A S P₂ A₂ S₂ : C} (κ : 𝟙_ C ⟶ S ⊗ P₂) :
    (P ⊗ (A ⊗ (A₂ ⊗ 𝟙_ C))) ⊗ S₂ ⟶ ((P ⊗ A) ⊗ S) ⊗ (((P₂ ⊗ A₂) ⊗ S₂) ⊗ 𝟙_ C) :=
  𝟙 _ ⊗≫ (P ⊗ A) ◁ κ ▷ (A₂ ⊗ S₂) ⊗≫ 𝟙 _

/-- The corner morphism inserted between the two legs of a block is `StringNet.splitLeg`, up to
the unit objects at the end of the words of legs. -/
theorem insertInner_eq {P A S P₂ A₂ S₂ : C} (κ : 𝟙_ C ⟶ S ⊗ P₂) :
    insertInner (P := P) (A := A) (A₂ := A₂) (S₂ := S₂) κ =
      (P ◁ A ◁ (ρ_ A₂).hom) ▷ S₂ ≫ splitLeg κ P A A₂ S₂ ≫
        ((P ⊗ A) ⊗ S) ◁ (ρ_ ((P₂ ⊗ A₂) ⊗ S₂)).inv := by
  dsimp only [insertInner, splitLeg]
  monoidal

/-- A step of threading through a leg is the step for the leg taken as a block of one leg. -/
theorem threadStep_block_one {P A S P' W W' D D' D'' Pz : C} (κ : 𝟙_ C ⟶ S ⊗ P')
    (T : P' ⊗ W ⟶ D ⊗ Pz) (T' : P' ⊗ W' ⟶ D' ⊗ Pz) (bA : W ⟶ W') (bD : D ⟶ D'') (ℓ : D' ⟶ D'')
    (h : T ≫ bD ▷ Pz = P' ◁ bA ≫ T' ≫ ℓ ▷ Pz) :
    threadStep (P := P) (A := A) κ T ≫
        ((((P ⊗ A) ⊗ S) ◁ (λ_ D).inv ≫ (α_ ((P ⊗ A) ⊗ S) (𝟙_ C) D).inv) ≫
          (𝟙 (((P ⊗ A) ⊗ S) ⊗ 𝟙_ C) ⊗ₘ bD)) ▷ Pz =
      P ◁ ((A ◁ (λ_ W).inv ≫ (α_ A (𝟙_ C) W).inv) ≫ (𝟙 (A ⊗ 𝟙_ C) ⊗ₘ bA)) ≫
        threadStep (P := P) (A := A ⊗ 𝟙_ C) κ T' ≫
        (((P ◁ (ρ_ A).hom) ▷ S ≫ (ρ_ ((P ⊗ A) ⊗ S)).inv) ⊗ₘ ℓ) ▷ Pz := by
  have e1 := threadStep_natural_leg (P := P) (S := S) κ (ρ_ A).inv bA bD T (T' ≫ ℓ ▷ Pz) h.symm
  rw [threadStep_comp] at e1
  have hA : (A ◁ (λ_ W).inv ≫ (α_ A (𝟙_ C) W).inv) ≫ (𝟙 (A ⊗ 𝟙_ C) ⊗ₘ bA) =
      (ρ_ A).inv ⊗ₘ bA := by
    monoidal
  have hD : (((P ⊗ A) ⊗ S) ◁ (λ_ D).inv ≫ (α_ ((P ⊗ A) ⊗ S) (𝟙_ C) D).inv) ≫
        (𝟙 (((P ⊗ A) ⊗ S) ⊗ 𝟙_ C) ⊗ₘ bD) =
      ((P ◁ (ρ_ A).inv) ▷ S ⊗ₘ bD) ≫
        ((P ◁ (ρ_ A).hom) ▷ S ≫ (ρ_ ((P ⊗ A) ⊗ S)).inv) ▷ D'' := by
    monoidal
  rw [hA, hD, comp_whiskerRight, ← Category.assoc, ← e1]
  simp only [Category.assoc]
  congr 2
  monoidal

/-- Two steps of threading through two legs are one step for the two legs taken as a block,
followed by the insertion of the corner morphism between them. -/
theorem threadStep_block_two {P A S P₂ A₂ S₂ P' W W' D D' D'' Pz : C} (κ₁ : 𝟙_ C ⟶ S ⊗ P₂)
    (κ₂ : 𝟙_ C ⟶ S₂ ⊗ P') (T : P' ⊗ W ⟶ D ⊗ Pz) (T' : P' ⊗ W' ⟶ D' ⊗ Pz) (bA : W ⟶ W')
    (bD : D ⟶ D'') (ℓ : D' ⟶ D'') (h : T ≫ bD ▷ Pz = P' ◁ bA ≫ T' ≫ ℓ ▷ Pz) :
    threadStep (P := P) (A := A) κ₁ (threadStep (P := P₂) (A := A₂) κ₂ T) ≫
        ((((P ⊗ A) ⊗ S) ◁ (((P₂ ⊗ A₂) ⊗ S₂) ◁ (λ_ D).inv ≫
              (α_ ((P₂ ⊗ A₂) ⊗ S₂) (𝟙_ C) D).inv) ≫
            (α_ ((P ⊗ A) ⊗ S) (((P₂ ⊗ A₂) ⊗ S₂) ⊗ 𝟙_ C) D).inv) ≫
          (𝟙 (((P ⊗ A) ⊗ S) ⊗ (((P₂ ⊗ A₂) ⊗ S₂) ⊗ 𝟙_ C)) ⊗ₘ bD)) ▷ Pz =
      P ◁ ((A ◁ (A₂ ◁ (λ_ W).inv ≫ (α_ A₂ (𝟙_ C) W).inv) ≫ (α_ A (A₂ ⊗ 𝟙_ C) W).inv) ≫
          (𝟙 (A ⊗ (A₂ ⊗ 𝟙_ C)) ⊗ₘ bA)) ≫
        threadStep (P := P) (A := A ⊗ (A₂ ⊗ 𝟙_ C)) κ₂ T' ≫
        (insertInner κ₁ ⊗ₘ ℓ) ▷ Pz := by
  have e1 := threadStep_natural_leg (P := P₂) (S := S₂) κ₂ (ρ_ A₂).inv bA bD T (T' ≫ ℓ ▷ Pz)
    h.symm
  rw [threadStep_comp] at e1
  have e3 := congrArg (fun t => threadStep (P := P) (A := A) κ₁ t) e1
  rw [threadStep_whiskerLeft_comp, threadStep_comp, threadStep_comp, threadStep_threadStep]
    at e3
  have hD : ((((P ⊗ A) ⊗ S) ◁ (((P₂ ⊗ A₂) ⊗ S₂) ◁ (λ_ D).inv ≫
              (α_ ((P₂ ⊗ A₂) ⊗ S₂) (𝟙_ C) D).inv) ≫
            (α_ ((P ⊗ A) ⊗ S) (((P₂ ⊗ A₂) ⊗ S₂) ⊗ 𝟙_ C) D).inv) ≫
          (𝟙 (((P ⊗ A) ⊗ S) ⊗ (((P₂ ⊗ A₂) ⊗ S₂) ⊗ 𝟙_ C)) ⊗ₘ bD)) ▷ Pz =
      ((α_ ((P ⊗ A) ⊗ S) (((P₂ ⊗ A₂) ⊗ S₂) ⊗ D) Pz).hom ≫
          ((P ⊗ A) ⊗ S) ◁ (((P₂ ◁ (ρ_ A₂).inv) ▷ S₂ ⊗ₘ bD) ▷ Pz) ≫
          (α_ ((P ⊗ A) ⊗ S) (((P₂ ⊗ (A₂ ⊗ 𝟙_ C)) ⊗ S₂) ⊗ D'') Pz).inv) ≫
        (((P ⊗ A) ⊗ S) ◁ (((P₂ ◁ (ρ_ A₂).hom) ▷ S₂ ≫ (ρ_ ((P₂ ⊗ A₂) ⊗ S₂)).inv) ▷ D'') ≫
          (α_ ((P ⊗ A) ⊗ S) (((P₂ ⊗ A₂) ⊗ S₂) ⊗ 𝟙_ C) D'').inv) ▷ Pz := by
    monoidal
  rw [hD, ← Category.assoc, ← e3, tensorHom_def (insertInner κ₁) ℓ]
  dsimp only [splitLeg, insertInner]
  monoidal

end Step

section Block

/-- The sides after the first side of a block of one or two sides. -/
def blockTail (t : ι → ι) (b : Bool) (y : ι) : List ι :=
  bif b then [t y] else []

/-- A block of one side `y`, or of the two sides `y`, `t y`. -/
def blockSides (t : ι → ι) (b : Bool) (y : ι) : List ι :=
  y :: blockTail t b y

/-- The last side of a block. -/
def blockLast (t : ι → ι) (b : Bool) (y : ι) : ι :=
  bif b then t y else y

variable {A P S : ι → C}

/-- The dressed legs of a block out of the block dressed as one leg: the corner morphism is
inserted between the two legs of a block of two legs. -/
def blockThread (t : ι → ι) (κ : ∀ x y, 𝟙_ C ⟶ S x ⊗ P y) :
    ∀ (b : Bool) (y : ι), ((P y ⊗ listObj A (blockSides t b y)) ⊗ S (blockLast t b y) ⟶
      listObj (fun j => (P j ⊗ A j) ⊗ S j) (blockSides t b y))
  | false, y => (P y ◁ (ρ_ (A y)).hom) ▷ S y ≫ (ρ_ ((P y ⊗ A y) ⊗ S y)).inv
  | true, y => insertInner (κ y (t y))


/-- The first block of a threading: the threading through a block followed by further legs is
the step of threading for the block taken as one leg, followed by the insertion of the corner
morphism inside the block. -/
theorem threadList_block_step (t : ι → ι) (κ : ∀ x y, 𝟙_ C ⟶ S x ⊗ P y) (b : Bool) (y r : ι)
    (R : List ι) (z : ι) {W' D' D'' : C} (T' : P r ⊗ W' ⟶ D' ⊗ P z)
    (bA : listObj A (r :: R) ⟶ W')
    (bD : listObj (fun j => (P j ⊗ A j) ⊗ S j) (r :: R) ⟶ D'') (ℓ : D' ⟶ D'')
    (h : threadList κ r R z ≫ bD ▷ P z = P r ◁ bA ≫ T' ≫ ℓ ▷ P z) :
    threadList κ y (blockTail t b y ++ r :: R) z ≫
        ((appIso (fun j => (P j ⊗ A j) ⊗ S j) (blockSides t b y) (r :: R)).hom ≫
          (𝟙 (listObj (fun j => (P j ⊗ A j) ⊗ S j) (blockSides t b y)) ⊗ₘ bD)) ▷ P z =
      P y ◁ ((appIso A (blockSides t b y) (r :: R)).hom ≫
          (𝟙 (listObj A (blockSides t b y)) ⊗ₘ bA)) ≫
        threadStep (P := P y) (A := listObj A (blockSides t b y)) (κ (blockLast t b y) r) T' ≫
        (blockThread t κ b y ⊗ₘ ℓ) ▷ P z := by
  cases b with
  | false => exact threadStep_block_one (κ y r) (threadList κ r R z) T' bA bD ℓ h
  | true =>
    exact threadStep_block_two (κ y (t y)) (κ (t y) r) (threadList κ r R z) T' bA bD ℓ h

/-- The last block of a threading. -/
theorem threadList_block_last (t : ι → ι) (κ : ∀ x y, 𝟙_ C ⟶ S x ⊗ P y) (b : Bool) (y z : ι) :
    threadList κ y (blockTail t b y ++ []) z ≫
        ((appIso (fun j => (P j ⊗ A j) ⊗ S j) (blockSides t b y) []).hom ≫
          (𝟙 (listObj (fun j => (P j ⊗ A j) ⊗ S j) (blockSides t b y)) ⊗ₘ 𝟙 (𝟙_ C))) ▷ P z =
      P y ◁ ((appIso A (blockSides t b y) []).hom ≫
          (𝟙 (listObj A (blockSides t b y)) ⊗ₘ 𝟙 (𝟙_ C))) ≫
        threadStep (P := P y) (A := listObj A (blockSides t b y)) (κ (blockLast t b y) z)
          ((ρ_ (P z)).hom ≫ (λ_ (P z)).inv) ≫
        (blockThread t κ b y ⊗ₘ 𝟙 (𝟙_ C)) ▷ P z := by
  have h : ((ρ_ (P z)).hom ≫ (λ_ (P z)).inv) ≫ 𝟙 (𝟙_ C) ▷ P z =
      P z ◁ 𝟙 (𝟙_ C) ≫ ((ρ_ (P z)).hom ≫ (λ_ (P z)).inv) ≫ 𝟙 (𝟙_ C) ▷ P z := by
    rw [whiskerLeft_id, Category.id_comp]
  cases b with
  | false =>
    exact threadStep_block_one (κ y z) ((ρ_ (P z)).hom ≫ (λ_ (P z)).inv)
      ((ρ_ (P z)).hom ≫ (λ_ (P z)).inv) (𝟙 (𝟙_ C)) (𝟙 (𝟙_ C)) (𝟙 (𝟙_ C)) h
  | true =>
    exact threadStep_block_two (κ y (t y)) (κ (t y) z) ((ρ_ (P z)).hom ≫ (λ_ (P z)).inv)
      ((ρ_ (P z)).hom ≫ (λ_ (P z)).inv) (𝟙 (𝟙_ C)) (𝟙 (𝟙_ C)) (𝟙 (𝟙_ C)) h

/-- **Threading through a word of blocks.** Threading strands through the legs of a word made
of blocks of one or two legs is threading through the blocks, each taken as one leg, followed
by the insertion of the corner morphisms inside the blocks of two legs. -/
theorem threadList_flatMap (t : ι → ι) (m : ι' → Bool) (j : ι' → ι)
    (κ : ∀ x y, 𝟙_ C ⟶ S x ⊗ P y) (z' : ι') :
    ∀ (L' : List ι') (x' : ι'),
      threadList κ (j x')
            (blockTail t (m x') (j x') ++ L'.flatMap fun y' => blockSides t (m y') (j y'))
            (j z') ≫
          blockMap (fun y' => blockSides t (m y') (j y'))
            (fun y' => 𝟙 (listObj (fun i => (P i ⊗ A i) ⊗ S i) (blockSides t (m y') (j y'))))
            (x' :: L') ▷ P (j z') =
        P (j x') ◁ blockMap (fun y' => blockSides t (m y') (j y'))
            (fun y' => 𝟙 (listObj A (blockSides t (m y') (j y')))) (x' :: L') ≫
          threadList (A := fun y' => listObj A (blockSides t (m y') (j y')))
            (P := fun y' => P (j y')) (S := fun y' => S (blockLast t (m y') (j y')))
            (fun x' y' => κ (blockLast t (m x') (j x')) (j y')) x' L' z' ≫
          listMap (fun y' => blockThread t κ (m y') (j y')) (x' :: L') ▷ P (j z')
  | [], x' => threadList_block_last t κ (m x') (j x') (j z')
  | y' :: L', x' =>
    threadList_block_step t κ (m x') (j x') (j y') _ (j z') _ _ _ _
      (threadList_flatMap t m j κ z' L' y')

end Block

section Dress

variable {A P S : ι → C}

/-- A block map is the block map of the identities followed by the tensor product of the
morphisms on the blocks. -/
theorem blockMap_eq_comp_listMap {B : ι' → C} (s : ι' → List ι)
    (g : ∀ x, listObj A (s x) ⟶ B x) (l : List ι') :
    blockMap s g l =
      blockMap (B := fun x => listObj A (s x)) s (fun x => 𝟙 (listObj A (s x))) l ≫
        listMap g l := by
  induction l with
  | nil => exact (Category.id_comp _).symm
  | cons x l ih =>
    rw [blockMap_cons, blockMap_cons, listMap_cons, Category.assoc, tensorHom_comp_tensorHom,
      Category.id_comp, ← ih]

/-- Closures of threadings that agree after morphisms on the legs agree after them. -/
theorem close_comp_eq_of_comp_whiskerRight_eq {P P' Q W W' W'' : C} (cl : 𝟙_ C ⟶ P ⊗ Q)
    (ev : P' ⊗ Q ⟶ 𝟙_ C) {m : P ⟶ W ⊗ P'} {m' : P ⟶ W' ⊗ P'} {w : W ⟶ W''} {w' : W' ⟶ W''}
    (h : m ≫ w ▷ P' = m' ≫ w' ▷ P') : close cl ev m ≫ w = close cl ev m' ≫ w' := by
  rw [← close_comp_whiskerRight, ← close_comp_whiskerRight, h]

/-- A vertex dressed along a word of blocks: the closure of the threading through the legs,
followed by morphisms on the blocks, is the closure of the threading through the blocks, each
taken as one leg, followed by the insertion of the corner morphisms inside the blocks and the
morphisms on the blocks. -/
theorem close_threadList_flatMap (t : ι → ι) (m : ι' → Bool) (j : ι' → ι)
    (κ : ∀ x y, 𝟙_ C ⟶ S x ⊗ P y) {B : ι' → C}
    (G : ∀ y', listObj (fun i => (P i ⊗ A i) ⊗ S i) (blockSides t (m y') (j y')) ⟶ B y')
    (x' : ι') (L' : List ι') (z' : ι') {Q : C} (cl : 𝟙_ C ⟶ P (j x') ⊗ Q)
    (ev : P (j z') ⊗ Q ⟶ 𝟙_ C)
    (ψ : 𝟙_ C ⟶ listObj A (j x' ::
      (blockTail t (m x') (j x') ++ L'.flatMap fun y' => blockSides t (m y') (j y')))) :
    close cl ev ((ρ_ (P (j x'))).inv ≫ P (j x') ◁ ψ ≫
          threadList κ (j x')
            (blockTail t (m x') (j x') ++ L'.flatMap fun y' => blockSides t (m y') (j y'))
            (j z')) ≫
        blockMap (fun y' => blockSides t (m y') (j y')) G (x' :: L') =
      close cl ev ((ρ_ (P (j x'))).inv ≫
          P (j x') ◁ (ψ ≫ blockMap (fun y' => blockSides t (m y') (j y'))
            (fun y' => 𝟙 (listObj A (blockSides t (m y') (j y')))) (x' :: L')) ≫
          threadList (A := fun y' => listObj A (blockSides t (m y') (j y')))
            (P := fun y' => P (j y')) (S := fun y' => S (blockLast t (m y') (j y')))
            (fun x' y' => κ (blockLast t (m x') (j x')) (j y')) x' L' z') ≫
        listMap (fun y' => blockThread t κ (m y') (j y') ≫ G y') (x' :: L') := by
  have key := threadList_flatMap (A := A) t m j κ z' L' x'
  have e1 : blockMap (fun y' => blockSides t (m y') (j y')) G (x' :: L') =
      blockMap (fun y' => blockSides t (m y') (j y'))
          (fun y' => 𝟙 (listObj (fun i => (P i ⊗ A i) ⊗ S i) (blockSides t (m y') (j y'))))
          (x' :: L') ≫ listMap G (x' :: L') :=
    blockMap_eq_comp_listMap _ G _
  have e2 : listMap (fun y' => blockThread (A := A) t κ (m y') (j y') ≫ G y') (x' :: L') =
      listMap (fun y' => blockThread (A := A) t κ (m y') (j y')) (x' :: L') ≫
        listMap G (x' :: L') :=
    listMap_comp _ _ _
  have e3 := close_comp_eq_of_comp_whiskerRight_eq cl ev
    (m := (ρ_ (P (j x'))).inv ≫ P (j x') ◁ ψ ≫
          threadList κ (j x')
            (blockTail t (m x') (j x') ++ L'.flatMap fun y' => blockSides t (m y') (j y'))
            (j z'))
    (m' := (ρ_ (P (j x'))).inv ≫
          P (j x') ◁ (ψ ≫ blockMap (fun y' => blockSides t (m y') (j y'))
            (fun y' => 𝟙 (listObj A (blockSides t (m y') (j y')))) (x' :: L')) ≫
          threadList (A := fun y' => listObj A (blockSides t (m y') (j y')))
            (P := fun y' => P (j y')) (S := fun y' => S (blockLast t (m y') (j y')))
            (fun x' y' => κ (blockLast t (m x') (j x')) (j y')) x' L' z')
    (w := blockMap (fun y' => blockSides t (m y') (j y'))
          (fun y' => 𝟙 (listObj (fun i => (P i ⊗ A i) ⊗ S i) (blockSides t (m y') (j y'))))
          (x' :: L'))
    (w' := listMap (fun y' => blockThread (A := A) t κ (m y') (j y')) (x' :: L'))
    (by
      simp only [Category.assoc]
      refine (congrArg (fun f => (ρ_ (P (j x'))).inv ≫ P (j x') ◁ ψ ≫ f) key).trans ?_
      exact congrArg (fun f => (ρ_ (P (j x'))).inv ≫ f) ((Category.assoc _ _ _).symm.trans
        (congrArg (fun f => f ≫ _) (MonoidalCategory.whiskerLeft_comp _ _ _).symm)))
  rw [e1, e2]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f => f ≫ listMap G (x' :: L')) e3).trans (Category.assoc _ _ _))

/-- The closure of a threading through a word of blocks, when the word is only equal to the
concatenation of the blocks. -/
theorem close_threadList_flatMap_cast (t : ι → ι) (m : ι' → Bool) (j : ι' → ι)
    (κ : ∀ x y, 𝟙_ C ⟶ S x ⊗ P y) {B : ι' → C}
    (G : ∀ y', listObj (fun i => (P i ⊗ A i) ⊗ S i) (blockSides t (m y') (j y')) ⟶ B y')
    (x' : ι') (L' : List ι') (z' : ι') (R : List ι) (z : ι)
    (hR : j x' :: R = (x' :: L').flatMap fun y' => blockSides t (m y') (j y'))
    (hz : z = j z') {Q : C} (cl : 𝟙_ C ⟶ P (j x') ⊗ Q) (ev : P z ⊗ Q ⟶ 𝟙_ C)
    (ψ : 𝟙_ C ⟶ listObj A (j x' :: R)) :
    close cl ev ((ρ_ (P (j x'))).inv ≫ P (j x') ◁ ψ ≫ threadList κ (j x') R z) ≫
        (castIso (fun i => (P i ⊗ A i) ⊗ S i) hR).hom ≫
        blockMap (fun y' => blockSides t (m y') (j y')) G (x' :: L') =
      close cl (eqToHom (by rw [hz]) ≫ ev) ((ρ_ (P (j x'))).inv ≫
          P (j x') ◁ (ψ ≫ (castIso A hR).hom ≫ blockMap (fun y' => blockSides t (m y') (j y'))
            (fun y' => 𝟙 (listObj A (blockSides t (m y') (j y')))) (x' :: L')) ≫
          threadList (A := fun y' => listObj A (blockSides t (m y') (j y')))
            (P := fun y' => P (j y')) (S := fun y' => S (blockLast t (m y') (j y')))
            (fun x' y' => κ (blockLast t (m x') (j x')) (j y')) x' L' z') ≫
        listMap (fun y' => blockThread t κ (m y') (j y') ≫ G y') (x' :: L') := by
  obtain rfl : R = blockTail t (m x') (j x') ++
      L'.flatMap fun y' => blockSides t (m y') (j y') :=
    List.tail_eq_of_cons_eq hR
  subst hz
  have h := close_threadList_flatMap t m j κ G x' L' z' cl ev ψ
  have e1 : (castIso (fun i => (P i ⊗ A i) ⊗ S i) hR).hom ≫
      blockMap (fun y' => blockSides t (m y') (j y')) G (x' :: L') =
        blockMap (fun y' => blockSides t (m y') (j y')) G (x' :: L') :=
    Category.id_comp _
  have e2 : (castIso A hR).hom ≫ blockMap (fun y' => blockSides t (m y') (j y'))
        (fun y' => 𝟙 (listObj A (blockSides t (m y') (j y')))) (x' :: L') =
      blockMap (fun y' => blockSides t (m y') (j y'))
        (fun y' => 𝟙 (listObj A (blockSides t (m y') (j y')))) (x' :: L') :=
    Category.id_comp _
  rw [e1, e2, eqToHom_refl, Category.id_comp]
  exact h

/-- **A dressed vertex along a word of blocks.** If the sides `j x', s (j x'), …` of a vertex
are the concatenation of blocks of one or two sides, indexed by the orbit `x', s' x', …`, then
the dressed vertex, followed by morphisms on the blocks, is the vertex dressed along the blocks,
each taken as one leg, followed by the insertion of the corner morphisms inside the blocks of
two sides and the morphisms on the blocks. -/
theorem dressWord_flatMap (s : ι → ι) (s' : ι' → ι') (m : ι' → Bool) (j : ι' → ι)
    (κ : ∀ i, 𝟙_ C ⟶ S i ⊗ P (s i)) (κ' : ∀ x y, 𝟙_ C ⟶ S x ⊗ P y)
    (hκ : ∀ x, κ' x (s x) = κ x) {B : ι' → C}
    (G : ∀ y', listObj (fun i => (P i ⊗ A i) ⊗ S i) (blockSides s (m y') (j y')) ⟶ B y')
    {n n' : ℕ} (hn' : n' ≠ 0) (x' : ι')
    (hw : List.iterate s (j x') n =
      (List.iterate s' x' n').flatMap fun y' => blockSides s (m y') (j y'))
    (hz : s^[n] (j x') = j (s'^[n'] x')) {Q : C} (cl : 𝟙_ C ⟶ P (j x') ⊗ Q)
    (ev : P (s^[n] (j x')) ⊗ Q ⟶ 𝟙_ C) (ψ : 𝟙_ C ⟶ listObj A (List.iterate s (j x') n)) :
    dressWord s κ n (j x') cl ev ψ ≫ (castIso (fun i => (P i ⊗ A i) ⊗ S i) hw).hom ≫
        blockMap (fun y' => blockSides s (m y') (j y')) G (List.iterate s' x' n') =
      dressWord (A := fun y' => listObj A (blockSides s (m y') (j y')))
          (P := fun y' => P (j y')) (S := fun y' => S (blockLast s (m y') (j y'))) s'
          (fun y' => κ' (blockLast s (m y') (j y')) (j (s' y'))) n' x' cl
          (eqToHom (by rw [hz]) ≫ ev)
          (ψ ≫ (castIso A hw).hom ≫ blockMap (fun y' => blockSides s (m y') (j y'))
            (fun y' => 𝟙 (listObj A (blockSides s (m y') (j y')))) (List.iterate s' x' n')) ≫
        listMap (fun y' => blockThread s κ' (m y') (j y') ≫ G y') (List.iterate s' x' n') := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn'
  cases n with
  | zero => exact absurd hw (by simp [List.iterate, blockSides])
  | succ n =>
    rw [dressWord_eq_close, dressWord_eq_close, thread_succ_eq_threadList s κ κ' hκ,
      thread_succ_eq_threadList s' _ (fun x' y' => κ' (blockLast s (m x') (j x')) (j y'))
        (fun _ => rfl)]
    exact close_threadList_flatMap_cast s m j κ' G x' (List.iterate s' (s' x') n')
      (s'^[n' + 1] x') (List.iterate s (s (j x')) n) (s^[n + 1] (j x')) hw hz cl ev ψ

end Dress

end StringNet
