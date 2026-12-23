import Canon.Lemmas.StringNet.ThreadBlock
import Canon.Lemmas.StringNet.VertexMoveSlide
import Canon.Lemmas.StringNet.ThreadCorner
import Canon.StringNet.Plaquette

/-!
# Loops around the vertices and the erasure of a vertex

When a vertex of valency two is erased from a cell decomposition, a coloured graph dual to the
old decomposition gives a coloured graph dual to the new one (`StringNet.erasedVertexGraph`).
This file compares the loops around the vertices of the two decompositions: adding loops
coloured `a v` around the vertices `v` of the old map and then erasing the vertex is the same as
erasing the vertex and then adding loops coloured `a' v'` around the vertices of the new map,
where `a'` is the restriction of `a`, up to a morphism on every strand of the new graph.

On the strand across the edge made of the two edges at the erased vertex this morphism,
`StringNet.eraseVertexLoopSplit`, puts the loop around the erased vertex back between the two
strands that were made one. With the morphism `StringNet.eraseVertexLoopJoin` in the other
direction, which contracts that loop, it composes to the scalar of the loop.

## Main results

* `StringNet.loopDress_eraseVertex`: the comparison for any legs, from an identity at every side
  of a face of the new map.
* `StringNet.blockThread_comp_legIsoAux`: the identity at a side of a face of the new map.
* `StringNet.cornerVertex_comp_wordIso`: the vertices of the graph with loops, after the vertex
  is erased, are the vertices with loops of the graph with the vertex erased, followed by the
  morphisms `StringNet.eraseVertexLoopSplit` and the duals of `StringNet.eraseVertexLoopJoin`
  on the legs.
* `StringNet.eraseVertexLoopSplit_comp_eraseVertexLoopJoin`: the composite of the two morphisms
  on a strand is a scalar.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

section Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {L L' : Type*}

/-- A block map for two families of blocks that are equal. -/
theorem blockMap_eq_of_sides_eq {A : L → C} {B : L' → C} {s₁ s₂ : L' → List L}
    (hs : ∀ x, s₁ x = s₂ x) (g : ∀ x, listObj A (s₁ x) ⟶ B x) (l : List L') :
    blockMap s₁ g l =
      (castIso A (congrArg (fun s => l.flatMap s) (funext hs))).hom ≫
        blockMap s₂ (fun x => (castIso A (hs x)).inv ≫ g x) l := by
  obtain rfl : s₁ = s₂ := funext hs
  simp

/-- A tensor product of morphisms on the legs of the blocks followed by a block map. -/
theorem listMap_comp_blockMap {A A' : L → C} {B : L' → C} (s : L' → List L)
    (a : ∀ y, A y ⟶ A' y) (g : ∀ x, listObj A' (s x) ⟶ B x) (l : List L') :
    listMap a (l.flatMap s) ≫ blockMap s g l = blockMap s (fun x => listMap a (s x) ≫ g x) l := by
  have h := blockMap_naturality s (fun x => listMap a (s x) ≫ g x) g a (fun x => 𝟙 (B x))
    (fun x => (Category.comp_id _).symm) l
  rw [h, listMap_id, Category.comp_id]

/-- The tensor product of two transport morphisms is a transport morphism. -/
theorem eqToHom_tensorHom_eqToHom {X X' Y Y' : C} (hX : X = X') (hY : Y = Y') :
    eqToHom hX ⊗ₘ eqToHom hY = eqToHom (by rw [hX, hY]) := by
  subst hX
  subst hY
  simp

/-- The coevaluation of an object, transported along equalities of the object and of its
dual, is the coevaluation of the equal object. -/
theorem coevaluation_comp_eqToHom_tensorHom [RightRigidCategory C] {A A' B : C} (hA : A = A')
    (e₁ : (Aᘁ : C) = B) (e₂ : B = (A'ᘁ : C)) :
    (η_ A Aᘁ ≫ A ◁ eqToHom e₁) ≫ (eqToHom hA ⊗ₘ eqToHom e₂) = η_ A' A'ᘁ := by
  subst hA
  subst e₁
  simp

/-- The pivotal coevaluation of an object, transported along an equality of objects, is the
pivotal coevaluation of the equal object. -/
theorem pivotalCoevaluation_comp_eqToHom_tensorHom [RightRigidCategory C] [PivotalCategoryB C]
    {A A' : C} (hA : A = A') (e₁ : (Aᘁ : C) = A'ᘁ) :
    pivotalCoevaluation A ≫ (eqToHom e₁ ⊗ₘ eqToHom hA) = pivotalCoevaluation A' := by
  subst hA
  simp

/-- The evaluations of two equal objects agree after the transports from a common source. -/
theorem eqToHom_comp_evaluation [RightRigidCategory C] {A A' X : C} (hA : A = A')
    (e : X = (A'ᘁ : C) ⊗ A') (e' : X = (Aᘁ : C) ⊗ A) :
    eqToHom e ≫ ε_ A' A'ᘁ = eqToHom e' ≫ ε_ A Aᘁ := by
  subst hA
  rfl

/-- The block identity for a block of one leg. -/
theorem blockIdentity_one {P A S Ad N A' P' S' : C} (conv : (P ⊗ A) ⊗ S ⟶ Ad) (e : Ad = N)
    (e' : A = A') (hp : P = P') (hq : S = S') (R : (P' ⊗ A') ⊗ S' ⟶ N)
    (hR : conv ≫ eqToHom e = eqToHom (by rw [e', hp, hq]) ≫ R) :
    ((P ◁ (ρ_ A).hom) ▷ S ≫ (ρ_ ((P ⊗ A) ⊗ S)).inv) ≫ 𝟙 _ ≫ (conv ⊗ₘ 𝟙 (𝟙_ C)) ≫
        (ρ_ Ad).hom ≫ eqToHom e =
      (P ◁ (𝟙 _ ≫ (ρ_ A).hom ≫ eqToHom e')) ▷ S ≫ ((eqToHom hp ▷ A') ⊗ₘ eqToHom hq) ≫ R := by
  subst e' hp hq
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, id_whiskerRight, id_tensorHom_id]
    at hR ⊢
  rw [← hR, tensorHom_id, rightUnitor_naturality_assoc, Category.assoc, Iso.inv_hom_id_assoc]

/-- The block identity for a block of two legs at the end of the merged strand where it
leaves. -/
theorem blockIdentity_two_pos {T A A' S Z₁ Z₂ L₁ L₂ M₁ M₂ N X' T' S' W' : C}
    (κ : 𝟙_ C ⟶ A ⊗ A') (c₁ : (T ⊗ L₁) ⊗ A = M₁) (c₂ : (A' ⊗ L₂) ⊗ S = M₂)
    (e₁ : M₁ ⊗ M₂ = N) (e₂ : L₁ ⊗ L₂ = X') (hp : T = T') (hq : S = S')
    (e₃ : (T' ⊗ X') ⊗ S' = W') (hL₁ : L₁ = Z₁) (hL₂ : L₂ = Z₂)
    (e₄ : W' = (T ⊗ (Z₁ ⊗ Z₂)) ⊗ S) (e₅ : ((T ⊗ Z₁) ⊗ A) ⊗ ((A' ⊗ Z₂) ⊗ S) = N) :
    insertInner κ ≫ 𝟙 _ ≫ (eqToHom c₁ ⊗ₘ (eqToHom c₂ ⊗ₘ 𝟙 (𝟙_ C))) ≫
        M₁ ◁ (ρ_ M₂).hom ≫ eqToHom e₁ =
      (T ◁ (𝟙 _ ≫ L₁ ◁ (ρ_ L₂).hom ≫ eqToHom e₂)) ▷ S ≫
        ((eqToHom hp ▷ X') ⊗ₘ eqToHom hq) ≫ eqToHom e₃ ≫ eqToHom e₄ ≫
        splitLeg κ T Z₁ Z₂ S ≫ eqToHom e₅ := by
  subst hL₁ hL₂ c₁ c₂ e₁ e₂ hp hq e₃
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, id_whiskerRight,
    id_tensorHom_id]
  rw [insertInner_eq]
  dsimp only [splitLeg]
  monoidal

omit [MonoidalCategory C] in
/-- The block identity for a block of one leg where the strand leaves, in terms of
transports. -/
theorem blockIdentity_one_pos {X₀ X₁ X₂ X₃ X₄ X₅ : C} (h₁ : X₀ = X₁) (h₂ : X₁ = X₅)
    (h₃ : X₀ = X₂) (h₄ : X₂ = X₃) (h₅ : X₃ = X₄) (h₆ : X₄ = X₅) :
    eqToHom h₁ ≫ eqToHom h₂ = eqToHom h₃ ≫ eqToHom h₄ ≫ eqToHom h₅ ≫ 𝟙 X₄ ≫ eqToHom h₆ := by
  subst h₁ h₂ h₄ h₅
  simp

end Generic

section BlockIdentityNeg

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The block identity for a block of one leg where the strand arrives, in terms of
transports. -/
theorem blockIdentity_one_neg {T T' Z Z' H H' X₀ X₁ X₂ X₃ X₄ : C} (hT : T = T') (hZ : Z = Z')
    (hH : H = H') (p : X₀ = ((Tᘁ : C) ⊗ (Zᘁ : C)) ⊗ H) (q : ((((Hᘁ : C) ⊗ Z) ⊗ T)ᘁ : C) = X₁)
    (e : X₁ = (X₃ᘁ : C)) (e' : X₀ = ((T'ᘁ : C) ⊗ (Z'ᘁ : C)) ⊗ H')
    (q' : ((((H'ᘁ : C) ⊗ Z') ⊗ T')ᘁ : C) = (X₂ᘁ : C)) (p'' : X₃ = X₄) (q'' : X₄ = X₂) :
    (eqToHom p ≫ negConv T Z H ≫ eqToHom q) ≫ eqToHom e =
      eqToHom e' ≫ (negConv T' Z' H' ≫ eqToHom q') ≫ (eqToHom p'' ≫ 𝟙 X₄ ≫ eqToHom q'')ᘁ := by
  subst hT hZ hH p'' q'' q
  simp

/-- The block identity for a block of two legs at the end of the merged strand where it
arrives. -/
theorem blockIdentity_two_neg {T Z₂ A Z₁ S L₁ L₂ M₁ M₂ Y₁ Y₂ T' X' S' Ye We A₀ P₀ Z₁₀ Z₂₀ S₀ : C}
    (p₁ : (Tᘁ ⊗ L₁) ⊗ A = ((Tᘁ : C) ⊗ (Z₂ᘁ : C)) ⊗ A)
    (q₁ : ((((Aᘁ : C) ⊗ Z₂) ⊗ T)ᘁ : C) = M₁)
    (p₂ : (Aᘁ ⊗ L₂) ⊗ S = ((Aᘁ : C) ⊗ (Z₁ᘁ : C)) ⊗ S)
    (q₂ : ((((Sᘁ : C) ⊗ Z₁) ⊗ A)ᘁ : C) = M₂)
    (e₁ : M₁ ⊗ M₂ = (Y₁ᘁ : C) ⊗ (Y₂ᘁ : C)) (e₂ : ((Y₂ ⊗ Y₁)ᘁ : C) = (Yeᘁ : C))
    (e₃ : L₁ ⊗ L₂ = (Z₂ᘁ : C) ⊗ (Z₁ᘁ : C)) (e₄ : ((Z₁ ⊗ Z₂)ᘁ : C) = (X'ᘁ : C))
    (hp : (Tᘁ : C) = (T'ᘁ : C)) (hq : S = S')
    (e₅ : ((((S'ᘁ : C) ⊗ X') ⊗ T')ᘁ : C) = (Weᘁ : C))
    (e₆ : Ye = ((P₀ ⊗ Z₁₀) ⊗ A₀) ⊗ (((A₀ᘁ : C) ⊗ Z₂₀) ⊗ S₀))
    (e₇ : (P₀ ⊗ (Z₁₀ ⊗ Z₂₀)) ⊗ S₀ = We)
    (hL₁ : L₁ = (Z₂ᘁ : C)) (hL₂ : L₂ = (Z₁ᘁ : C))
    (hY₁ : Y₁ = ((Aᘁ : C) ⊗ Z₂) ⊗ T) (hY₂ : Y₂ = ((Sᘁ : C) ⊗ Z₁) ⊗ A)
    (hT' : T = T') (hX' : X' = Z₁ ⊗ Z₂) (hA₀ : A = A₀) (hP₀ : P₀ = (Sᘁ : C)) (hZ₁₀ : Z₁ = Z₁₀)
    (hZ₂₀ : Z₂ = Z₂₀) (hS₀ : T = S₀) :
    insertInner (η_ A (Aᘁ : C)) ≫ 𝟙 _ ≫
        ((eqToHom p₁ ≫ negConv T Z₂ A ≫ eqToHom q₁) ⊗ₘ
          ((eqToHom p₂ ≫ negConv A Z₁ S ≫ eqToHom q₂) ⊗ₘ 𝟙 (𝟙_ C))) ≫
        M₁ ◁ (ρ_ M₂).hom ≫ eqToHom e₁ ≫ (rightDualTensorIso Y₂ Y₁).inv ≫ eqToHom e₂ =
      ((Tᘁ : C) ◁ (𝟙 _ ≫ L₁ ◁ (ρ_ L₂).hom ≫ eqToHom e₃ ≫ (rightDualTensorIso Z₁ Z₂).inv ≫
          eqToHom e₄)) ▷ S ≫
        ((eqToHom hp ▷ (X'ᘁ : C)) ⊗ₘ eqToHom hq) ≫ (negConv T' X' S' ≫ eqToHom e₅) ≫
        (eqToHom e₆ ≫ joinLeg (pivotalEvaluation A₀) P₀ Z₁₀ Z₂₀ S₀ ≫ eqToHom e₇)ᘁ := by
  subst hL₁ hL₂ hY₁ hY₂ hT' hX' hA₀ hP₀ hZ₁₀ hZ₂₀ hS₀ q₁ q₂ hq e₆ e₇
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, id_whiskerRight,
    id_tensorHom_id]
  have key := splitLeg_comp_negConv_tensorHom_negConv T Z₁ Z₂ A S
  have h1 : ((Tᘁ ⊗ Z₂ᘁ) ⊗ A) ◁ (ρ_ (((Aᘁ : C) ⊗ (Z₁ᘁ : C)) ⊗ S)).inv ≫
        (negConv T Z₂ A ⊗ₘ (negConv A Z₁ S ⊗ₘ 𝟙 (𝟙_ C))) ≫
        ((((Aᘁ : C) ⊗ Z₂) ⊗ T)ᘁ : C) ◁ (ρ_ ((((Sᘁ : C) ⊗ Z₁) ⊗ A)ᘁ : C)).hom =
      negConv T Z₂ A ⊗ₘ negConv A Z₁ S := by
    rw [tensorHom_comp_whiskerLeft', tensorHom_id, rightUnitor_naturality,
      ← whiskerLeft_comp_tensorHom', ← MonoidalCategory.whiskerLeft_comp_assoc,
      Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  rw [insertInner_eq]
  simp only [Category.assoc]
  rw [reassoc_of% h1, key, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]

end BlockIdentityNeg

section Core

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  (M : CombinatorialMapB D V E F) {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}

/-- The coevaluation of the colour of the loop in the corner of a face after the side `x`, as a
corner morphism towards any side `y` that starts at the vertex of that corner; zero towards the
other sides. -/
noncomputable def pairCorner (a : V → C) (x y : D) :
    𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) x)) ⊗ (a (M.vert y))ᘁ :=
  open Classical in
  if h : M.vert ((M.rot⁻¹ * M.flip) x) = M.vert y then
    η_ (a (M.vert ((M.rot⁻¹ * M.flip) x))) _ ≫ _ ◁ eqToHom (congrArg (fun v => ((a v)ᘁ : C)) h)
  else 0

omit [PivotalCategoryB C] in
/-- Towards the next side of the face, the corner morphism is the coevaluation. -/
theorem pairCorner_self (a : V → C) (x : D) :
    pairCorner M a x ((M.rot⁻¹ * M.flip) x) = η_ (a (M.vert ((M.rot⁻¹ * M.flip) x))) _ := by
  rw [pairCorner, dif_pos rfl, eqToHom_refl, MonoidalCategory.whiskerLeft_id, Category.comp_id]

omit [PivotalCategoryB C] in
/-- Towards a side that starts at the vertex of the corner, the corner morphism is the
coevaluation followed by the transport of the dual colour. -/
theorem pairCorner_of_eq (a : V → C) {x y : D} (h : M.vert ((M.rot⁻¹ * M.flip) x) = M.vert y) :
    pairCorner M a x y =
      η_ (a (M.vert ((M.rot⁻¹ * M.flip) x))) _ ≫
        _ ◁ eqToHom (congrArg (fun v => ((a v)ᘁ : C)) h) := by
  rw [pairCorner, dif_pos h]

/-- The vertex with legs `A y` along the face of the dart `i`, dressed by the loops coloured
`a v` around the vertices `v`. -/
noncomputable def loopDress (a : V → C) (A : D → C) (i : D) (ψ : 𝟙_ C ⟶ listObj A (walk M i)) :
    𝟙_ C ⟶ listObj (fun y => ((a (M.vert y))ᘁ ⊗ A y) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) y)))
      (walk M i) :=
  dressWord (A := A) (P := fun y => (a (M.vert y))ᘁ)
    (S := fun y => a (M.vert ((M.rot⁻¹ * M.flip) y))) (⇑(M.rot⁻¹ * M.flip))
    (fun y => η_ (a (M.vert ((M.rot⁻¹ * M.flip) y))) _)
    (Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) i) i (pivotalCoevaluation (a (M.vert i)))
    (eqToHom (congrArg (fun x => (a (M.vert x))ᘁ ⊗ a (M.vert i))
        (Function.iterate_minimalPeriod (f := ⇑(M.rot⁻¹ * M.flip)) (x := i))) ≫
      ε_ (a (M.vert i)) ((a (M.vert i))ᘁ)) ψ

variable {M}

omit [Preadditive C] in
/-- The vertex of a graph with loops is the vertex dressed by the loops, followed by the
identifications of its legs with the legs of the graph with loops. -/
theorem cornerVertex_eq_loopDress (o : Orientation M) (base : F → D) (a : V → C) (X : E → C)
    (f : F) (ψ : 𝟙_ C ⟶ boundaryWord M o base X f) :
    cornerVertex o base a (fun y => η_ (a (M.vert ((M.rot⁻¹ * M.flip) y))) _) X f ψ =
      loopDress M a (leg M o X) (base f) ψ ≫ listMap (loopConv o a X) (walk M (base f)) :=
  rfl

omit [Preadditive C] in
/-- A dressed vertex along the face of a dart, for two equal darts. -/
theorem loopDress_cast (a : V → C) (A : D → C) {i j : D} (hij : i = j)
    (ψ : 𝟙_ C ⟶ listObj A (walk M i)) :
    loopDress M a A i ψ ≫ (castIso _ (congrArg (walk M) hij)).hom =
      loopDress M a A j (ψ ≫ (castIso A (congrArg (walk M) hij)).hom) := by
  subst hij
  exact (Category.comp_id _).trans (congrArg (loopDress M a A i) (Category.comp_id ψ).symm)

/-- The sides in the old map of a side of the new map are a block of one or two sides. -/
theorem sides_eq_blockSides (b : Bool) (y : D) :
    sides M b y = blockSides (⇑(M.rot⁻¹ * M.flip)) b y := by
  cases b <;> rfl

/-- After the last side of a block comes the first side of the next block. -/
theorem faceStep_blockLast (h : M.IsVertexErasure M' ι d) (y' : D') :
    (M.rot⁻¹ * M.flip) (blockLast (⇑(M.rot⁻¹ * M.flip)) (isMerged M ι d y') (ι y')) =
      ι ((M'.rot⁻¹ * M'.flip) y') := by
  cases hb : isMerged M ι d y' with
  | true => exact (h.faceStep_of_eq y' ((isMerged_eq_true_iff y').1 hb)).symm
  | false =>
    refine (h.faceStep_of_ne y' fun h1 => ?_).symm
    rw [(isMerged_eq_true_iff y').2 h1] at hb
    cases hb

/-- **Loops and the erasure of a vertex, for any legs.** -/
theorem loopDress_eraseVertex (h : M.IsVertexErasure M' ι d) (a : V → C) (a' : V' → C)
    (ha : ∀ x, a' (M'.vert x) = a (M.vert (ι x)))
    {A Ad : D → C} {A' Ad' Bd : D' → C}
    (conv : ∀ y, ((a (M.vert y))ᘁ ⊗ A y) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) y)) ⟶ Ad y)
    (conv' : ∀ y', ((a' (M'.vert y'))ᘁ ⊗ A' y') ⊗ a' (M'.vert ((M'.rot⁻¹ * M'.flip) y')) ⟶
      Ad' y')
    (g : ∀ y', listObj A (sides M (isMerged M ι d y') (ι y')) ⟶ A' y')
    (gd : ∀ y', listObj Ad (sides M (isMerged M ι d y') (ι y')) ⟶ Bd y')
    (Φ : ∀ y', Ad' y' ⟶ Bd y')
    (hΦ : ∀ y' (hp : ((a (M.vert (ι y')))ᘁ : C) = (a' (M'.vert y'))ᘁ)
      (hq : a (M.vert ((M.rot⁻¹ * M.flip)
          (blockLast (⇑(M.rot⁻¹ * M.flip)) (isMerged M ι d y') (ι y')))) =
        a' (M'.vert ((M'.rot⁻¹ * M'.flip) y'))),
      blockThread (A := A) (P := fun y => (a (M.vert y))ᘁ)
          (S := fun y => a (M.vert ((M.rot⁻¹ * M.flip) y))) (⇑(M.rot⁻¹ * M.flip))
          (pairCorner M a) (isMerged M ι d y') (ι y') ≫
        (castIso _ (sides_eq_blockSides (isMerged M ι d y') (ι y'))).inv ≫
        listMap conv (sides M (isMerged M ι d y') (ι y')) ≫ gd y' =
      ((a (M.vert (ι y')))ᘁ ◁
          ((castIso A (sides_eq_blockSides (isMerged M ι d y') (ι y'))).inv ≫ g y')) ▷
          a (M.vert ((M.rot⁻¹ * M.flip)
            (blockLast (⇑(M.rot⁻¹ * M.flip)) (isMerged M ι d y') (ι y')))) ≫
        ((eqToHom hp ▷ A' y') ⊗ₘ eqToHom hq) ≫ conv' y' ≫ Φ y')
    (x' : D') (ψ : 𝟙_ C ⟶ listObj A (walk M (ι x'))) :
    loopDress M a A (ι x') ψ ≫ listMap conv (walk M (ι x')) ≫
        (castIso Ad (walk_eq_flatMap_sides h x')).hom ≫
        blockMap (fun y => sides M (isMerged M ι d y) (ι y)) gd (walk M' x') =
      loopDress M' a' A' x' (ψ ≫ (castIso A (walk_eq_flatMap_sides h x')).hom ≫
          blockMap (fun y => sides M (isMerged M ι d y) (ι y)) g (walk M' x')) ≫
        listMap conv' (walk M' x') ≫ listMap Φ (walk M' x') := by
  have hs : ∀ y' : D', sides M (isMerged M ι d y') (ι y') =
      blockSides (⇑(M.rot⁻¹ * M.flip)) (isMerged M ι d y') (ι y') :=
    fun y' => sides_eq_blockSides _ _
  have hflat : (walk M' x').flatMap (fun y => sides M (isMerged M ι d y) (ι y)) =
      (walk M' x').flatMap
        (fun y' => blockSides (⇑(M.rot⁻¹ * M.flip)) (isMerged M ι d y') (ι y')) :=
    congrArg (fun s => (walk M' x').flatMap s) (funext hs)
  have hw := walk_eq_flatMap_sides h x'
  have hw' := hw.trans hflat
  have hn' : Function.minimalPeriod (⇑(M'.rot⁻¹ * M'.flip)) x' ≠ 0 :=
    (Function.minimalPeriod_pos_of_mem_periodicPts
      ((M'.rot⁻¹ * M'.flip).injective.mem_periodicPts _)).ne'
  have hz : (⇑(M.rot⁻¹ * M.flip))^[Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (ι x')] (ι x') =
      ι ((⇑(M'.rot⁻¹ * M'.flip))^[Function.minimalPeriod (⇑(M'.rot⁻¹ * M'.flip)) x'] x') := by
    rw [Function.iterate_minimalPeriod, Function.iterate_minimalPeriod]
  have hp : ∀ y' : D', ((a (M.vert (ι y')))ᘁ : C) = (a' (M'.vert y'))ᘁ := fun y' => by rw [ha]
  have hq : ∀ y' : D', a (M.vert ((M.rot⁻¹ * M.flip)
        (blockLast (⇑(M.rot⁻¹ * M.flip)) (isMerged M ι d y') (ι y')))) =
      a' (M'.vert ((M'.rot⁻¹ * M'.flip) y')) := fun y' => by
    rw [ha, faceStep_blockLast h]
  -- the left-hand side, as a vertex dressed along the word of blocks
  have e1 : listMap conv (walk M (ι x')) ≫ (castIso Ad hw).hom ≫
        blockMap (fun y => sides M (isMerged M ι d y) (ι y)) gd (walk M' x') =
      (castIso _ hw').hom ≫
        blockMap (fun y' => blockSides (⇑(M.rot⁻¹ * M.flip)) (isMerged M ι d y') (ι y'))
          (fun y' => (castIso _ (hs y')).inv ≫
            listMap conv (sides M (isMerged M ι d y') (ι y')) ≫ gd y') (walk M' x') := by
    rw [← castIso_hom_listMap_assoc, listMap_comp_blockMap,
      blockMap_eq_of_sides_eq hs, castIso_hom_trans_assoc]
  have e2 : (castIso A hw).hom ≫
        blockMap (fun y => sides M (isMerged M ι d y) (ι y)) g (walk M' x') =
      ((castIso A hw').hom ≫
        blockMap (fun y' => blockSides (⇑(M.rot⁻¹ * M.flip)) (isMerged M ι d y') (ι y'))
          (fun y' => 𝟙 _) (walk M' x')) ≫
        listMap (fun y' => (castIso A (hs y')).inv ≫ g y') (walk M' x') := by
    rw [Category.assoc, ← blockMap_eq_comp_listMap, blockMap_eq_of_sides_eq hs,
      castIso_hom_trans_assoc]
  have key := dressWord_flatMap (A := A) (P := fun y => (a (M.vert y))ᘁ)
    (S := fun y => a (M.vert ((M.rot⁻¹ * M.flip) y))) (⇑(M.rot⁻¹ * M.flip))
    (⇑(M'.rot⁻¹ * M'.flip)) (isMerged M ι d) ι
    (fun y => η_ (a (M.vert ((M.rot⁻¹ * M.flip) y))) _) (pairCorner M a) (pairCorner_self M a)
    (fun y' => (castIso _ (hs y')).inv ≫
      listMap conv (sides M (isMerged M ι d y') (ι y')) ≫ gd y') hn' x' hw' hz
    (pivotalCoevaluation (a (M.vert (ι x'))))
    (eqToHom (congrArg (fun x => (a (M.vert x))ᘁ ⊗ a (M.vert (ι x')))
        (Function.iterate_minimalPeriod (f := ⇑(M.rot⁻¹ * M.flip)) (x := ι x'))) ≫
      ε_ (a (M.vert (ι x'))) ((a (M.vert (ι x')))ᘁ)) ψ
  have e3 : (fun y' => blockThread (A := A) (P := fun y => (a (M.vert y))ᘁ)
          (S := fun y => a (M.vert ((M.rot⁻¹ * M.flip) y))) (⇑(M.rot⁻¹ * M.flip))
          (pairCorner M a) (isMerged M ι d y') (ι y') ≫
        (castIso _ (hs y')).inv ≫
        listMap conv (sides M (isMerged M ι d y') (ι y')) ≫ gd y') =
      fun y' => ((a (M.vert (ι y')))ᘁ ◁ ((castIso A (hs y')).inv ≫ g y')) ▷
          a (M.vert ((M.rot⁻¹ * M.flip)
            (blockLast (⇑(M.rot⁻¹ * M.flip)) (isMerged M ι d y') (ι y')))) ≫
        ((eqToHom (hp y') ▷ A' y') ⊗ₘ eqToHom (hq y')) ≫ conv' y' ≫ Φ y' :=
    funext fun y' => hΦ y' (hp y') (hq y')
  have hκ : ∀ j : D', pairCorner M a
        (blockLast (⇑(M.rot⁻¹ * M.flip)) (isMerged M ι d j) (ι j))
        (ι ((M'.rot⁻¹ * M'.flip) j)) ≫
      (eqToHom (hq j) ⊗ₘ eqToHom (hp ((M'.rot⁻¹ * M'.flip) j))) =
        η_ (a' (M'.vert ((M'.rot⁻¹ * M'.flip) j))) _ := fun j => by
    rw [pairCorner_of_eq M a (congrArg M.vert (faceStep_blockLast h j))]
    exact coevaluation_comp_eqToHom_tensorHom (hq j) _ (hp _)
  have hcl : pivotalCoevaluation (a (M.vert (ι x'))) ≫
      (eqToHom (hp x') ⊗ₘ eqToHom (ha x').symm) = pivotalCoevaluation (a' (M'.vert x')) :=
    pivotalCoevaluation_comp_eqToHom_tensorHom (ha x').symm (hp x')
  rw [e1, e2]
  refine key.trans ?_
  rw [e3, listMap_comp, listMap_comp, listMap_comp, ← Category.assoc, ← Category.assoc,
    ← dressWord_natural_leg]
  have hev : (eqToHom (hp ((⇑(M'.rot⁻¹ * M'.flip))^[Function.minimalPeriod
          (⇑(M'.rot⁻¹ * M'.flip)) x'] x')) ⊗ₘ eqToHom (ha x').symm) ≫
        (eqToHom (congrArg (fun x => (a' (M'.vert x))ᘁ ⊗ a' (M'.vert x'))
            (Function.iterate_minimalPeriod (f := ⇑(M'.rot⁻¹ * M'.flip)) (x := x'))) ≫
          ε_ (a' (M'.vert x')) ((a' (M'.vert x'))ᘁ)) =
      eqToHom (by rw [hz]) ≫
        eqToHom (congrArg (fun x => (a (M.vert x))ᘁ ⊗ a (M.vert (ι x')))
          (Function.iterate_minimalPeriod (f := ⇑(M.rot⁻¹ * M.flip)) (x := ι x'))) ≫
        ε_ (a (M.vert (ι x'))) ((a (M.vert (ι x')))ᘁ) := by
    rw [eqToHom_tensorHom_eqToHom, eqToHom_trans_assoc, eqToHom_trans_assoc]
    exact eqToHom_comp_evaluation (ha x').symm _ _
  rw [dressWord_natural_strand (P₂ := fun y' => (a' (M'.vert y'))ᘁ)
    (S₂ := fun y' => a' (M'.vert ((M'.rot⁻¹ * M'.flip) y'))) _ _ (fun y' => eqToHom (hp y'))
    (fun y' => eqToHom (hq y')) _ _ (eqToHom (ha x').symm) _ _
    (pivotalCoevaluation (a' (M'.vert x'))) _ hcl hev]
  have e4 : (fun j => pairCorner M a
        (blockLast (⇑(M.rot⁻¹ * M.flip)) (isMerged M ι d j) (ι j))
        (ι ((M'.rot⁻¹ * M'.flip) j)) ≫
      (eqToHom (hq j) ⊗ₘ eqToHom (hp ((M'.rot⁻¹ * M'.flip) j)))) =
        fun j => η_ (a' (M'.vert ((M'.rot⁻¹ * M'.flip) j))) _ := funext hκ
  rw [e4, Category.assoc ψ]
  rfl

end Core

section Merge

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The strand of a loop separated from the strand across an edge, when the edge is made of
two edges: for the merged edge (`true`) the two strands of `κ` are put between the two colours
`Z`, `Z'` of the strand, by `StringNet.splitLeg`; for any other edge (`false`) nothing is
done. -/
def mergeSplit {A A' : C} (κ : 𝟙_ C ⟶ A ⊗ A') (P Z Z' S : C) :
    ∀ b : Bool, (P ⊗ mergeColour b Z Z') ⊗ (bif b then S else A) ⟶
      mergeColour b ((P ⊗ Z) ⊗ A) ((A' ⊗ Z') ⊗ S)
  | false => 𝟙 _
  | true => splitLeg κ P Z Z' S

/-- The inverse operation to `StringNet.mergeSplit` up to a scalar: for the merged edge the
two strands between the two colours are contracted by the pairing `e`, by
`StringNet.joinLeg`. -/
def mergeJoin {A A' : C} (e : A ⊗ A' ⟶ 𝟙_ C) (P Z Z' S : C) :
    ∀ b : Bool, mergeColour b ((P ⊗ Z) ⊗ A) ((A' ⊗ Z') ⊗ S) ⟶
      (P ⊗ mergeColour b Z Z') ⊗ (bif b then S else A)
  | false => 𝟙 _
  | true => joinLeg e P Z Z' S

/-- Separating by `κ` and contracting by `e` is a scalar when `κ ≫ e` is: the scalar for the
merged edge, and `1` for any other edge. -/
theorem mergeSplit_comp_mergeJoin (k : Type w) [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] {A A' : C} (κ : 𝟙_ C ⟶ A ⊗ A')
    (e : A ⊗ A' ⟶ 𝟙_ C) (c : k) (P Z Z' S : C) :
    ∀ b : Bool, (b = true → κ ≫ e = c • 𝟙 (𝟙_ C)) →
      mergeSplit κ P Z Z' S b ≫ mergeJoin e P Z Z' S b =
        (bif b then c else 1) • 𝟙 ((P ⊗ mergeColour b Z Z') ⊗ (bif b then S else A))
  | false, _ => (Category.id_comp _).trans (one_smul k _).symm
  | true, h => splitLeg_comp_joinLeg_of_comp_eq_smul k κ e c (h rfl) P Z Z' S

end Merge

section Concrete

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

/-- The positive dart of an edge is positive. -/
theorem apply_posDart (M : CombinatorialMapB D V E F) (o : Orientation M) (e : E) :
    o.1 (posDart M o e) = true := by
  unfold posDart
  split_ifs with h1
  · exact h1
  · rw [o.2]
    simpa using h1

omit [Preadditive C] [PivotalCategoryB C] in
/-- The colour of a strand of the graph with a vertex erased and with loops, in terms of the
old map. -/
theorem loopColour_eraseVertexColour_eq (h : M.IsVertexErasure M' ι d) {a : V → C}
    {a' : V' → C} (ha : ∀ x, a' (M'.vert x) = a (M.vert (ι x))) (X : E → C) (e : E') :
    loopColour o' a' (eraseVertexColour M ι d o' X) e =
      ((a (M.vert (ι (posDart M' o' e))))ᘁ ⊗
          mergeColour (isMerged M ι d (posDart M' o' e)) (X (M.edge (ι (posDart M' o' e))))
            (X (M.edge ((M.rot⁻¹ * M.flip) (ι (posDart M' o' e)))))) ⊗
        (bif isMerged M ι d (posDart M' o' e) then
          a (M.vert ((M.rot⁻¹ * M.flip) ((M.rot⁻¹ * M.flip) (ι (posDart M' o' e)))))
        else a (M.vert ((M.rot⁻¹ * M.flip) (ι (posDart M' o' e))))) := by
  unfold loopColour eraseVertexColour
  rw [ha, ha, ← faceStep_blockLast h]
  cases isMerged M ι d (posDart M' o' e) <;> rfl

omit [Preadditive C] [PivotalCategoryB C] in
/-- The colour of a strand of the graph with loops and with a vertex erased, in terms of the
old map. -/
theorem eraseVertexColour_loopColour_eq (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (a : V → C) (X : E → C) (e : E') :
    mergeColour (isMerged M ι d (posDart M' o' e))
        (((a (M.vert (ι (posDart M' o' e))))ᘁ ⊗ X (M.edge (ι (posDart M' o' e)))) ⊗
          a (M.vert ((M.rot⁻¹ * M.flip) (ι (posDart M' o' e)))))
        (((a (M.vert ((M.rot⁻¹ * M.flip) (ι (posDart M' o' e)))))ᘁ ⊗
            X (M.edge ((M.rot⁻¹ * M.flip) (ι (posDart M' o' e))))) ⊗
          a (M.vert ((M.rot⁻¹ * M.flip) ((M.rot⁻¹ * M.flip) (ι (posDart M' o' e)))))) =
      eraseVertexColour M ι d o' (loopColour o a X) e := by
  have hpos : o.1 (ι (posDart M' o' e)) = true := by rw [← ho, apply_posDart]
  unfold eraseVertexColour
  cases hb : isMerged M ι d (posDart M' o' e) with
  | false =>
    show _ = loopColour o a X (M.edge (ι (posDart M' o' e)))
    rw [loopColour, posDart_edge_of_pos M o hpos]
    rfl
  | true =>
    have hpos' : o.1 ((M.rot⁻¹ * M.flip) (ι (posDart M' o' e))) = true := by
      rw [apply_faceStep_of_isMerged h ho hb, apply_posDart]
    show _ ⊗ _ = loopColour o a X (M.edge (ι (posDart M' o' e))) ⊗
      loopColour o a X (M.edge ((M.rot⁻¹ * M.flip) (ι (posDart M' o' e))))
    rw [loopColour, loopColour, posDart_edge_of_pos M o hpos, posDart_edge_of_pos M o hpos']

/-- The morphism from the colour of a strand of the graph with a vertex erased and with loops
to the colour of that strand in the graph with loops and with the vertex erased: on the strand
across the merged edge the loop around the erased vertex is put between the two strands that
were made one, by the coevaluation of its colour; on the other strands the two colours are
equal. -/
noncomputable def eraseVertexLoopSplit (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (a : V → C) (a' : V' → C)
    (ha : ∀ x, a' (M'.vert x) = a (M.vert (ι x))) (X : E → C) (e : E') :
    loopColour o' a' (eraseVertexColour M ι d o' X) e ⟶
      eraseVertexColour M ι d o' (loopColour o a X) e :=
  eqToHom (loopColour_eraseVertexColour_eq h ha X e) ≫
    mergeSplit (η_ (a (M.vert ((M.rot⁻¹ * M.flip) (ι (posDart M' o' e))))) _)
      ((a (M.vert (ι (posDart M' o' e))))ᘁ) (X (M.edge (ι (posDart M' o' e))))
      (X (M.edge ((M.rot⁻¹ * M.flip) (ι (posDart M' o' e)))))
      (a (M.vert ((M.rot⁻¹ * M.flip) ((M.rot⁻¹ * M.flip) (ι (posDart M' o' e))))))
      (isMerged M ι d (posDart M' o' e)) ≫
    eqToHom (eraseVertexColour_loopColour_eq h ho a X e)

/-- The morphism from the colour of a strand of the graph with loops and with a vertex erased
to the colour of that strand in the graph with the vertex erased and with loops: on the strand
across the merged edge the two strands of the loop around the erased vertex, between the two
strands that are made one, are contracted by the pivotal evaluation of its colour. -/
noncomputable def eraseVertexLoopJoin (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (a : V → C) (a' : V' → C)
    (ha : ∀ x, a' (M'.vert x) = a (M.vert (ι x))) (X : E → C) (e : E') :
    eraseVertexColour M ι d o' (loopColour o a X) e ⟶
      loopColour o' a' (eraseVertexColour M ι d o' X) e :=
  eqToHom (eraseVertexColour_loopColour_eq h ho a X e).symm ≫
    mergeJoin (pivotalEvaluation (a (M.vert ((M.rot⁻¹ * M.flip) (ι (posDart M' o' e))))))
      ((a (M.vert (ι (posDart M' o' e))))ᘁ) (X (M.edge (ι (posDart M' o' e))))
      (X (M.edge ((M.rot⁻¹ * M.flip) (ι (posDart M' o' e)))))
      (a (M.vert ((M.rot⁻¹ * M.flip) ((M.rot⁻¹ * M.flip) (ι (posDart M' o' e))))))
      (isMerged M ι d (posDart M' o' e)) ≫
    eqToHom (loopColour_eraseVertexColour_eq h ha X e).symm

omit [Preadditive C] in
/-- The identification `StringNet.loopConv` at a dart of a given sign. -/
theorem loopConv_eq (a : V → C) (X : E → C) (y : D) (c : Bool) (hc : o.1 y = c) :
    loopConv o a X y = eqToHom (by subst hc; rfl) ≫ loopConvAux o a X y c hc ≫
      eqToHom (by subst hc; rfl) := by
  subst hc
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

omit [Preadditive C] in
/-- The identification `StringNet.loopConvAux` at a positive dart is a transport. -/
theorem exists_loopConvAux_true_eq (a : V → C) (X : E → C) {y : D} (hc : o.1 y = true) :
    ∃ p, loopConvAux o a X y true hc = eqToHom p :=
  ⟨by rw [loopColour, posDart_edge_of_pos M o hc]; rfl, rfl⟩

omit [Preadditive C] in
/-- The identification `StringNet.loopConvAux` at a negative dart is `StringNet.negConv`. -/
theorem exists_loopConvAux_false_eq (a : V → C) (X : E → C) {y : D} (hc : o.1 y = false) :
    ∃ q, loopConvAux o a X y false hc =
      negConv (a (M.vert y)) (X (M.edge y)) (a (M.vert ((M.rot⁻¹ * M.flip) y))) ≫ eqToHom q :=
  ⟨by rw [loopColour, posDart_edge_of_neg M o hc, vert_next_flip, vert_flip_eq_vert_next]; rfl,
    rfl⟩

omit [Preadditive C] in
/-- The identification `StringNet.loopConv` at a positive dart is a transport. -/
theorem exists_loopConv_eq_of_pos (a : V → C) (X : E → C) {y : D} (hc : o.1 y = true) :
    ∃ p, loopConv o a X y = eqToHom p := by
  obtain ⟨p, hp⟩ := exists_loopConvAux_true_eq a X hc
  exact ⟨_, (loopConv_eq a X y true hc).trans (by rw [hp, eqToHom_trans, eqToHom_trans])⟩

omit [Preadditive C] in
/-- The identification `StringNet.loopConv` at a negative dart is `StringNet.negConv`. -/
theorem exists_loopConv_eq_of_neg (a : V → C) (X : E → C) {y : D} (hc : o.1 y = false) :
    ∃ p q, loopConv o a X y = eqToHom p ≫
      negConv (a (M.vert y)) (X (M.edge y)) (a (M.vert ((M.rot⁻¹ * M.flip) y))) ≫ eqToHom q := by
  obtain ⟨q, hq⟩ := exists_loopConvAux_false_eq a X hc
  exact ⟨_, _, (loopConv_eq a X y false hc).trans (congrArg (fun f => eqToHom _ ≫ f)
    ((congrArg (fun f => f ≫ eqToHom _) hq).trans ((Category.assoc _ _ _).trans
      (congrArg (fun f => negConv _ _ _ ≫ f) (eqToHom_trans _ _)))))⟩

omit [Preadditive C] [PivotalCategoryB C] in
/-- The morphism `StringNet.eraseVertexLoopSplit` on the edge of a dart, in terms of the
positive dart of the edge. -/
theorem exists_eraseVertexLoopSplit_eq (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (a : V → C) (a' : V' → C)
    (ha : ∀ x, a' (M'.vert x) = a (M.vert (ι x))) (X : E → C) (e : E') (x₀ : D')
    (hx₀ : posDart M' o' e = x₀) (b : Bool) (hb : isMerged M ι d x₀ = b) :
    ∃ p q, eraseVertexLoopSplit h ho a a' ha X e =
      eqToHom p ≫ mergeSplit (η_ (a (M.vert ((M.rot⁻¹ * M.flip) (ι x₀))))
          ((a (M.vert ((M.rot⁻¹ * M.flip) (ι x₀))))ᘁ))
        ((a (M.vert (ι x₀)))ᘁ) (X (M.edge (ι x₀))) (X (M.edge ((M.rot⁻¹ * M.flip) (ι x₀))))
        (a (M.vert ((M.rot⁻¹ * M.flip) ((M.rot⁻¹ * M.flip) (ι x₀))))) b ≫ eqToHom q := by
  subst hx₀
  subst hb
  exact ⟨_, _, rfl⟩

omit [Preadditive C] in
/-- The morphism `StringNet.eraseVertexLoopJoin` on the edge of a dart, in terms of the
positive dart of the edge. -/
theorem exists_eraseVertexLoopJoin_eq (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (a : V → C) (a' : V' → C)
    (ha : ∀ x, a' (M'.vert x) = a (M.vert (ι x))) (X : E → C) (e : E') (x₀ : D')
    (hx₀ : posDart M' o' e = x₀) (b : Bool) (hb : isMerged M ι d x₀ = b) :
    ∃ p q, eraseVertexLoopJoin h ho a a' ha X e =
      eqToHom p ≫ mergeJoin (pivotalEvaluation (a (M.vert ((M.rot⁻¹ * M.flip) (ι x₀)))))
        ((a (M.vert (ι x₀)))ᘁ) (X (M.edge (ι x₀))) (X (M.edge ((M.rot⁻¹ * M.flip) (ι x₀))))
        (a (M.vert ((M.rot⁻¹ * M.flip) ((M.rot⁻¹ * M.flip) (ι x₀))))) b ≫ eqToHom q := by
  subst hx₀
  subst hb
  exact ⟨_, _, rfl⟩

omit [Preadditive C] [PivotalCategoryB C] [RightRigidCategory C] [MonoidalCategory C]
  [Category.{v} C] [Finite D'] in
/-- The side after an end of the merged edge starts at the erased vertex. -/
theorem vert_faceStep_of_isMerged {x : D'} (hx : isMerged M ι d x = true) :
    M.vert ((M.rot⁻¹ * M.flip) (ι x)) = M.vert d := by
  rcases (isMerged_eq_true_iff x).1 hx with h1 | h1
  · rw [h1, vert_next_flip]
  · rw [h1, vert_next_flip, M.vert_rot_eq]

/-- Separating the loop around the erased vertex from the merged strand and contracting it
again is the scalar `c` of the loop coloured `a (M.vert d)`; on the other strands the two
morphisms are inverse to each other. -/
theorem eraseVertexLoopSplit_comp_eraseVertexLoopJoin (k : Type w) [Field k] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (a : V → C) (a' : V' → C)
    (ha : ∀ x, a' (M'.vert x) = a (M.vert (ι x))) (X : E → C) (c : k)
    (hc : η_ (a (M.vert d)) ((a (M.vert d))ᘁ) ≫ pivotalEvaluation (a (M.vert d)) =
      c • 𝟙 (𝟙_ C)) (e : E') :
    eraseVertexLoopSplit h ho a a' ha X e ≫ eraseVertexLoopJoin h ho a a' ha X e =
      (bif isMerged M ι d (posDart M' o' e) then c else 1) • 𝟙 _ := by
  have hc' : isMerged M ι d (posDart M' o' e) = true →
      η_ (a (M.vert ((M.rot⁻¹ * M.flip) (ι (posDart M' o' e)))))
          ((a (M.vert ((M.rot⁻¹ * M.flip) (ι (posDart M' o' e)))))ᘁ) ≫
        pivotalEvaluation (a (M.vert ((M.rot⁻¹ * M.flip) (ι (posDart M' o' e))))) =
      c • 𝟙 (𝟙_ C) := fun hb => by
    rw [vert_faceStep_of_isMerged hb]
    exact hc
  unfold eraseVertexLoopSplit eraseVertexLoopJoin
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [reassoc_of% (mergeSplit_comp_mergeJoin k _ _ c _ _ _ _ _ hc'), Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, eqToHom_trans, eqToHom_refl]

/-- The identity at one side of a face of the map with a vertex erased. -/
theorem blockThread_comp_legIsoAux (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (a : V → C) (a' : V' → C)
    (ha : ∀ x, a' (M'.vert x) = a (M.vert (ι x))) (X : E → C) (y' : D') :
    ∀ (b c : Bool) (hb : isMerged M ι d y' = b) (hc : o'.1 y' = c)
      (hp : ((a (M.vert (ι y')))ᘁ : C) = (a' (M'.vert y'))ᘁ)
      (hq : a (M.vert ((M.rot⁻¹ * M.flip) (blockLast (⇑(M.rot⁻¹ * M.flip)) b (ι y')))) =
        a' (M'.vert ((M'.rot⁻¹ * M'.flip) y'))),
      blockThread (A := leg M o X) (P := fun y => (a (M.vert y))ᘁ)
          (S := fun y => a (M.vert ((M.rot⁻¹ * M.flip) y))) (⇑(M.rot⁻¹ * M.flip))
          (pairCorner M a) b (ι y') ≫
        (castIso _ (sides_eq_blockSides b (ι y'))).inv ≫
        listMap (loopConv o a X) (sides M b (ι y')) ≫
        (legIsoAux h ho (loopColour o a X) y' b c hb hc).hom =
      ((a (M.vert (ι y')))ᘁ ◁ ((castIso (leg M o X) (sides_eq_blockSides b (ι y'))).inv ≫
            (legIsoAux h ho X y' b c hb hc).hom)) ▷
          a (M.vert ((M.rot⁻¹ * M.flip) (blockLast (⇑(M.rot⁻¹ * M.flip)) b (ι y')))) ≫
        ((eqToHom hp ▷ signed c (eraseVertexColour M ι d o' X (M'.edge y'))) ⊗ₘ eqToHom hq) ≫
        loopConvAux o' a' (eraseVertexColour M ι d o' X) y' c hc ≫
        signedMap c (eraseVertexLoopSplit h ho a a' ha X (M'.edge y'))
          (eraseVertexLoopJoin h ho a a' ha X (M'.edge y')) := by
  intro b
  cases b with
  | false =>
    intro c hb hc hp hq
    have e : ∀ Z : E → C, leg M o Z (ι y') =
        signed c (eraseVertexColour M ι d o' Z (M'.edge y')) := fun Z => by
      rw [eraseVertexColour_edge_of_isMerged_eq_false h Z hb, ← hc, ho]
    refine blockIdentity_one (loopConv o a X (ι y')) (e _) (e X) hp hq _ ?_
    cases c with
    | true =>
      obtain ⟨p, q, hex⟩ := exists_eraseVertexLoopSplit_eq h ho a a' ha X (M'.edge y') y'
        (posDart_edge_of_pos M' o' hc) false hb
      obtain ⟨p₁, h₁⟩ := exists_loopConv_eq_of_pos a X (y := ι y') (by rw [← ho, hc])
      obtain ⟨p₂, h₂⟩ := exists_loopConvAux_true_eq a' (eraseVertexColour M ι d o' X) hc
      rw [h₁, h₂]
      show _ = _ ≫ _ ≫ eraseVertexLoopSplit h ho a a' ha X (M'.edge y')
      rw [hex]
      exact blockIdentity_one_pos _ _ _ _ _ _
    | false =>
      obtain ⟨p, q, hco⟩ := exists_eraseVertexLoopJoin_eq h ho a a' ha X (M'.edge y')
        (M'.flip y') (posDart_edge_of_neg M' o' hc) false ((isMerged_flip h y').trans hb)
      obtain ⟨p₁, q₁, h₁⟩ := exists_loopConv_eq_of_neg a X (y := ι y') (by rw [← ho, hc])
      obtain ⟨q₂, h₂⟩ := exists_loopConvAux_false_eq a' (eraseVertexColour M ι d o' X) hc
      rw [h₁, h₂]
      show _ = _ ≫ _ ≫ (eraseVertexLoopJoin h ho a a' ha X (M'.edge y'))ᘁ
      rw [hco]
      exact blockIdentity_one_neg (ha y').symm
        (eraseVertexColour_edge_of_isMerged_eq_false h X hb).symm hq _ _ _ _ _ _ _
  | true =>
    intro c hb hc hp hq
    have hx := (isMerged_eq_true_iff y').1 hb
    have ho1 : o.1 (ι y') = c := by rw [← ho, hc]
    have ho2 : o.1 ((M.rot⁻¹ * M.flip) (ι y')) = c := by
      rw [apply_faceStep_of_isMerged h ho hb, hc]
    cases c with
    | true =>
      obtain ⟨p, q, hex⟩ := exists_eraseVertexLoopSplit_eq h ho a a' ha X (M'.edge y') y'
        (posDart_edge_of_pos M' o' hc) true hb
      obtain ⟨p₁, h₁⟩ := exists_loopConv_eq_of_pos a X ho1
      obtain ⟨p₂, h₂⟩ := exists_loopConv_eq_of_pos a X ho2
      obtain ⟨p₃, h₃⟩ := exists_loopConvAux_true_eq a' (eraseVertexColour M ι d o' X) hc
      have e₁ : ∀ Z : E → C, leg M o Z (ι y') ⊗ leg M o Z ((M.rot⁻¹ * M.flip) (ι y')) =
          signed true (eraseVertexColour M ι d o' Z (M'.edge y')) := fun Z => by
        rw [eraseVertexColour_edge_of_pos Z hb hc, leg, leg, ho1, ho2]
        rfl
      have hL₁ : leg M o X (ι y') = X (M.edge (ι y')) := by
        rw [leg, ho1]
        rfl
      have hL₂ : leg M o X ((M.rot⁻¹ * M.flip) (ι y')) =
          X (M.edge ((M.rot⁻¹ * M.flip) (ι y'))) := by
        rw [leg, ho2]
        rfl
      show insertInner (pairCorner M a (ι y') ((M.rot⁻¹ * M.flip) (ι y'))) ≫ _ ≫
          (loopConv o a X (ι y') ⊗ₘ (loopConv o a X ((M.rot⁻¹ * M.flip) (ι y')) ⊗ₘ
            𝟙 (𝟙_ C))) ≫ _ =
        _ ≫ _ ≫ _ ≫ eraseVertexLoopSplit h ho a a' ha X (M'.edge y')
      rw [pairCorner_self, h₁, h₂, h₃, hex]
      exact blockIdentity_two_pos (η_ (a (M.vert ((M.rot⁻¹ * M.flip) (ι y')))) _) p₁ p₂
        (e₁ _) (e₁ X) hp hq p₃ hL₁ hL₂ p q
    | false =>
      have hf1 : (M.rot⁻¹ * M.flip) (ι y') = M.flip (ι (M'.flip y')) := h.faceStep_eq_flip y' hx
      have hf2 : (M.rot⁻¹ * M.flip) (ι (M'.flip y')) = M.flip (ι y') := by
        have h2 := h.faceStep_eq_flip (M'.flip y') (h.flip_eq_or y' hx)
        rwa [M'.flip_flip] at h2
      have hι : ι (M'.flip y') = M.flip ((M.rot⁻¹ * M.flip) (ι y')) := by
        rw [hf1, M.flip_flip]
      obtain ⟨e₆, e₇, hco⟩ := exists_eraseVertexLoopJoin_eq h ho a a' ha X (M'.edge y')
        (M'.flip y') (posDart_edge_of_neg M' o' hc) true ((isMerged_flip h y').trans hb)
      obtain ⟨p₁, q₁, h₁⟩ := exists_loopConv_eq_of_neg a X ho1
      obtain ⟨p₂, q₂, h₂⟩ := exists_loopConv_eq_of_neg a X ho2
      obtain ⟨e₅, h₃⟩ := exists_loopConvAux_false_eq a' (eraseVertexColour M ι d o' X) hc
      have hL₁ : leg M o X (ι y') = (X (M.edge (ι y')))ᘁ := by
        rw [leg, ho1]
        rfl
      have hL₂ : leg M o X ((M.rot⁻¹ * M.flip) (ι y')) =
          (X (M.edge ((M.rot⁻¹ * M.flip) (ι y'))))ᘁ := by
        rw [leg, ho2]
        rfl
      have hY₁ : loopColour o a X (M.edge (ι y')) =
          ((a (M.vert ((M.rot⁻¹ * M.flip) (ι y'))))ᘁ ⊗ X (M.edge (ι y'))) ⊗
            a (M.vert (ι y')) := by
        rw [loopColour, posDart_edge_of_neg M o ho1, vert_next_flip, vert_flip_eq_vert_next]
      have hY₂ : loopColour o a X (M.edge ((M.rot⁻¹ * M.flip) (ι y'))) =
          ((a (M.vert ((M.rot⁻¹ * M.flip) ((M.rot⁻¹ * M.flip) (ι y')))))ᘁ ⊗
              X (M.edge ((M.rot⁻¹ * M.flip) (ι y')))) ⊗
            a (M.vert ((M.rot⁻¹ * M.flip) (ι y'))) := by
        rw [loopColour, posDart_edge_of_neg M o ho2, vert_next_flip, vert_flip_eq_vert_next]
      have e₁ : leg M o (loopColour o a X) (ι y') ⊗
            leg M o (loopColour o a X) ((M.rot⁻¹ * M.flip) (ι y')) =
          ((loopColour o a X (M.edge (ι y')))ᘁ : C) ⊗
            ((loopColour o a X (M.edge ((M.rot⁻¹ * M.flip) (ι y'))))ᘁ : C) := by
        rw [leg, leg, ho1, ho2]
        rfl
      have e₂ : ((loopColour o a X (M.edge ((M.rot⁻¹ * M.flip) (ι y'))) ⊗
            loopColour o a X (M.edge (ι y')))ᘁ : C) =
          ((eraseVertexColour M ι d o' (loopColour o a X) (M'.edge y'))ᘁ : C) := by
        rw [eraseVertexColour_edge_of_neg h _ hb hc]
      have e₃ : leg M o X (ι y') ⊗ leg M o X ((M.rot⁻¹ * M.flip) (ι y')) =
          ((X (M.edge (ι y')))ᘁ : C) ⊗ ((X (M.edge ((M.rot⁻¹ * M.flip) (ι y'))))ᘁ : C) := by
        rw [hL₁, hL₂]
      have e₄ : ((X (M.edge ((M.rot⁻¹ * M.flip) (ι y'))) ⊗ X (M.edge (ι y')))ᘁ : C) =
          ((eraseVertexColour M ι d o' X (M'.edge y'))ᘁ : C) := by
        rw [eraseVertexColour_edge_of_neg h _ hb hc]
      show insertInner (pairCorner M a (ι y') ((M.rot⁻¹ * M.flip) (ι y'))) ≫ _ ≫
          (loopConv o a X (ι y') ⊗ₘ (loopConv o a X ((M.rot⁻¹ * M.flip) (ι y')) ⊗ₘ
            𝟙 (𝟙_ C))) ≫ _ =
        _ ≫ _ ≫ _ ≫ (eraseVertexLoopJoin h ho a a' ha X (M'.edge y'))ᘁ
      rw [pairCorner_self, h₁, h₂, h₃, hco]
      exact blockIdentity_two_neg p₁ q₁ p₂ q₂ e₁ e₂ e₃ e₄ hp hq e₅ e₆ e₇ hL₁ hL₂ hY₁ hY₂
        (ha y').symm (eraseVertexColour_edge_of_neg h X hb hc)
        (by rw [hι, vert_next_flip])
        (by rw [hι, vert_flip_eq_vert_next])
        (by rw [hι, M.edge_flip_eq])
        (by rw [hf2, M.edge_flip_eq])
        (by rw [hf2, vert_next_flip])

/-- **Loops and the erasure of a vertex.** -/
theorem cornerVertex_comp_wordIso (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (a : V → C) (a' : V' → C) (ha : ∀ x, a' (M'.vert x) = a (M.vert (ι x))) (X : E → C)
    (f' : F') (ψ : 𝟙_ C ⟶ boundaryWord M o base X (M.face (ι (base' f')))) :
    cornerVertex o base a (fun y => η_ (a (M.vert ((M.rot⁻¹ * M.flip) y))) _) X
          (M.face (ι (base' f'))) ψ ≫
        (wordIso h ho hbase (loopColour o a X) f').hom =
      cornerVertex o' base' a' (fun y => η_ (a' (M'.vert ((M'.rot⁻¹ * M'.flip) y))) _)
          (eraseVertexColour M ι d o' X) f' (ψ ≫ (wordIso h ho hbase X f').hom) ≫
        listMap (fun x => signedMap (o'.1 x) (eraseVertexLoopSplit h ho a a' ha X (M'.edge x))
          (eraseVertexLoopJoin h ho a a' ha X (M'.edge x))) (walk M' (base' f')) := by
  have key := loopDress_eraseVertex h a a' ha (loopConv o a X)
    (loopConv o' a' (eraseVertexColour M ι d o' X)) (fun y' => (legIso h ho X y').hom)
    (fun y' => (legIso h ho (loopColour o a X) y').hom)
    (fun x => signedMap (o'.1 x) (eraseVertexLoopSplit h ho a a' ha X (M'.edge x))
      (eraseVertexLoopJoin h ho a a' ha X (M'.edge x)))
    (fun y' hp hq => blockThread_comp_legIsoAux h ho a a' ha X y' _ _ rfl rfl hp hq)
    (base' f') (ψ ≫ (castIso (leg M o X) (congrArg (walk M) (hbase f'))).hom)
  have hwi : ∀ Z : E → C, (wordIso h ho hbase Z f').hom =
      (castIso (leg M o Z) (congrArg (walk M) (hbase f'))).hom ≫
        (castIso (leg M o Z) (walk_eq_flatMap_sides h (base' f'))).hom ≫
        blockMap (fun y => sides M (isMerged M ι d y) (ι y)) (fun y' => (legIso h ho Z y').hom)
          (walk M' (base' f')) := fun Z => by
    rw [wordIso, Iso.trans_hom, blockIso_hom, ← castIso_hom_trans, Category.assoc]
  rw [cornerVertex_eq_loopDress, cornerVertex_eq_loopDress, hwi, hwi]
  simp only [Category.assoc]
  rw [← castIso_hom_listMap_assoc, ← Category.assoc (loopDress _ _ _ _ _),
    loopDress_cast a _ (hbase f')]
  simp only [Category.assoc] at key ⊢
  exact key

end Concrete

end StringNet
