/-
Loops around the vertices and the erasure of a vertex, at the 2-cells of an extended surface.
-/
import Canon.Lemmas.StringNet.ExtendedLoopThread
import Canon.Lemmas.StringNet.ExtendedLoops
import Canon.Lemmas.StringNet.VertexLoops

/-!
# Loops and the erasure of a vertex, at the 2-cells of an extended surface

When a vertex of valency two that is no marked point is erased from a cell decomposition of an
extended surface, every 2-cell keeps its first side and, if it is an embedded disc, its marked
point. This file compares the vertices with loops of the two decompositions, as
`StringNet.cornerVertex_comp_wordIso` does on a closed surface: the loop around the marked point
crosses the strand from the marked point before it is carried through the legs, so only the
threading through the legs changes.

## Main results

* `StringNet.crossClose_thread_flatMap`: a strand laid around a vertex along a word of blocks.
* `StringNet.extendedCornerVertex_comp_wordIso`: the vertices with loops, after the vertex is
  erased.
-/

universe w v u t t'

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous Function

section Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A morphism of the legs before the strand is carried through them may be applied to the
vertex. -/
theorem crossClose_whiskerLeft_comp {P H W W' L P' Q : C} (c : H ⊗ P ⟶ P ⊗ H)
    (cl : 𝟙_ C ⟶ P ⊗ Q) (ev : P' ⊗ Q ⟶ 𝟙_ C) (u : W ⟶ W') (t : P ⊗ W' ⟶ L ⊗ P') (ψ : H ⟶ W) :
    crossClose c cl ev (P ◁ u ≫ t) ψ = crossClose c cl ev t (ψ ≫ u) := by
  have hT : c ≫ P ◁ ψ ≫ P ◁ u ≫ t = c ≫ P ◁ (ψ ≫ u) ≫ t := by
    rw [whiskerLeft_comp, Category.assoc]
  unfold crossClose
  rw [hT]

variable {ι : Type t} {ι' : Type t'} {A P S : ι → C}

/-- A strand laid around a vertex and carried along a word of blocks, when the word is only
equal to the concatenation of the blocks. -/
theorem crossClose_threadList_flatMap (t : ι → ι) (m : ι' → Bool) (j : ι' → ι)
    (κ : ∀ x y, 𝟙_ C ⟶ S x ⊗ P y) {B : ι' → C}
    (G : ∀ y', listObj (fun i => (P i ⊗ A i) ⊗ S i) (blockSides t (m y') (j y')) ⟶ B y')
    (x' : ι') (L' : List ι') (z' : ι') (R : List ι) (z : ι)
    (hR : j x' :: R = (x' :: L').flatMap fun y' => blockSides t (m y') (j y'))
    (hz : z = j z') {H Q : C} (c : H ⊗ P (j x') ⟶ P (j x') ⊗ H) (cl : 𝟙_ C ⟶ P (j x') ⊗ Q)
    (ev : P z ⊗ Q ⟶ 𝟙_ C) (ψ : H ⟶ listObj A (j x' :: R)) :
    crossClose c cl ev (threadList κ (j x') R z) ψ ≫
        (castIso (fun i => (P i ⊗ A i) ⊗ S i) hR).hom ≫
        blockMap (fun y' => blockSides t (m y') (j y')) G (x' :: L') =
      crossClose c cl (eqToHom (by rw [hz]) ≫ ev)
          (threadList (A := fun y' => listObj A (blockSides t (m y') (j y')))
            (P := fun y' => P (j y')) (S := fun y' => S (blockLast t (m y') (j y')))
            (fun x' y' => κ (blockLast t (m x') (j x')) (j y')) x' L' z')
          (ψ ≫ (castIso A hR).hom ≫ blockMap (fun y' => blockSides t (m y') (j y'))
            (fun y' => 𝟙 (listObj A (blockSides t (m y') (j y')))) (x' :: L')) ≫
        listMap (fun y' => blockThread t κ (m y') (j y') ≫ G y') (x' :: L') := by
  obtain rfl : R = blockTail t (m x') (j x') ++
      L'.flatMap fun y' => blockSides t (m y') (j y') :=
    List.tail_eq_of_cons_eq hR
  subst hz
  have key := threadList_flatMap (A := A) t m j κ z' L' x'
  have e1 : (castIso (fun i => (P i ⊗ A i) ⊗ S i) hR).hom ≫
      blockMap (fun y' => blockSides t (m y') (j y')) G (x' :: L') =
        blockMap (fun y' => blockSides t (m y') (j y'))
          (fun y' => 𝟙 (listObj (fun i => (P i ⊗ A i) ⊗ S i) (blockSides t (m y') (j y'))))
          (x' :: L') ≫ listMap G (x' :: L') :=
    (Category.id_comp _).trans (blockMap_eq_comp_listMap _ G _)
  have e2 : (castIso A hR).hom ≫ blockMap (fun y' => blockSides t (m y') (j y'))
        (fun y' => 𝟙 (listObj A (blockSides t (m y') (j y')))) (x' :: L') =
      blockMap (fun y' => blockSides t (m y') (j y'))
        (fun y' => 𝟙 (listObj A (blockSides t (m y') (j y')))) (x' :: L') :=
    Category.id_comp _
  have e3 : crossClose c cl ev
        (threadList κ (j x')
          (blockTail t (m x') (j x') ++ L'.flatMap fun y' => blockSides t (m y') (j y')) (j z') ≫
          blockMap (fun y' => blockSides t (m y') (j y'))
            (fun y' => 𝟙 (listObj (fun i => (P i ⊗ A i) ⊗ S i) (blockSides t (m y') (j y'))))
            (x' :: L') ▷ P (j z')) ψ =
      crossClose c cl ev
        (threadList (A := fun y' => listObj A (blockSides t (m y') (j y')))
            (P := fun y' => P (j y')) (S := fun y' => S (blockLast t (m y') (j y')))
            (fun x' y' => κ (blockLast t (m x') (j x')) (j y')) x' L' z' ≫
          listMap (fun y' => blockThread t κ (m y') (j y')) (x' :: L') ▷ P (j z'))
        (ψ ≫ blockMap (fun y' => blockSides t (m y') (j y'))
            (fun y' => 𝟙 (listObj A (blockSides t (m y') (j y')))) (x' :: L')) := by
    exact (congrArg (fun T => crossClose c cl ev T ψ) key).trans
      (crossClose_whiskerLeft_comp c cl ev _ _ ψ)
  rw [e1, e2, eqToHom_refl, Category.id_comp, listMap_comp]
  refine ((Category.assoc _ _ _).symm.trans ?_).trans (Category.assoc _ _ _)
  exact congrArg (· ≫ listMap G (x' :: L'))
    ((crossClose_comp_whiskerRight c cl ev _ _ ψ).symm.trans
      (e3.trans (crossClose_comp_whiskerRight c cl ev _ _ _)))

/-- **A strand laid around a vertex along a word of blocks.** If the sides of a vertex with an
incoming strand are the concatenation of blocks of one or two sides, the strand laid around it,
followed by morphisms on the blocks, is the strand laid around the vertex with one leg for every
block, followed by the corner morphisms inside the blocks and the morphisms on the blocks. -/
theorem crossClose_thread_flatMap (s : ι → ι) (s' : ι' → ι') (m : ι' → Bool) (j : ι' → ι)
    (κ : ∀ i, 𝟙_ C ⟶ S i ⊗ P (s i)) (κ' : ∀ x y, 𝟙_ C ⟶ S x ⊗ P y)
    (hκ : ∀ x, κ' x (s x) = κ x) {B : ι' → C}
    (G : ∀ y', listObj (fun i => (P i ⊗ A i) ⊗ S i) (blockSides s (m y') (j y')) ⟶ B y')
    {n n' : ℕ} (hn' : n' ≠ 0) (x' : ι')
    (hw : List.iterate s (j x') n =
      (List.iterate s' x' n').flatMap fun y' => blockSides s (m y') (j y'))
    (hz : s^[n] (j x') = j (s'^[n'] x')) {H Q : C} (c : H ⊗ P (j x') ⟶ P (j x') ⊗ H)
    (cl : 𝟙_ C ⟶ P (j x') ⊗ Q) (ev : P (s^[n] (j x')) ⊗ Q ⟶ 𝟙_ C)
    (ψ : H ⟶ listObj A (List.iterate s (j x') n)) :
    crossClose c cl ev (thread s κ n (j x')) ψ ≫
        (castIso (fun i => (P i ⊗ A i) ⊗ S i) hw).hom ≫
        blockMap (fun y' => blockSides s (m y') (j y')) G (List.iterate s' x' n') =
      crossClose c cl (eqToHom (by rw [hz]) ≫ ev)
          (thread (A := fun y' => listObj A (blockSides s (m y') (j y')))
            (P := fun y' => P (j y')) (S := fun y' => S (blockLast s (m y') (j y'))) s'
            (fun y' => κ' (blockLast s (m y') (j y')) (j (s' y'))) n' x')
          (ψ ≫ (castIso A hw).hom ≫ blockMap (fun y' => blockSides s (m y') (j y'))
            (fun y' => 𝟙 (listObj A (blockSides s (m y') (j y')))) (List.iterate s' x' n')) ≫
        listMap (fun y' => blockThread s κ' (m y') (j y') ≫ G y') (List.iterate s' x' n') := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn'
  cases n with
  | zero => exact absurd hw (by simp [List.iterate, blockSides])
  | succ n =>
    rw [thread_succ_eq_threadList s κ κ' hκ,
      thread_succ_eq_threadList s' _ (fun x' y' => κ' (blockLast s (m x') (j x')) (j y'))
        (fun _ => rfl)]
    exact crossClose_threadList_flatMap s m j κ' G x' (List.iterate s' (s' x') n')
      (s'^[n' + 1] x') (List.iterate s (s (j x')) n) (s^[n + 1] (j x')) hw hz c cl ev ψ

/-- A transport of the strand commutes with the crossing of the strand from the marked point. -/
theorem discCross_comp_eqToHom_whiskerRight (y : Option (Center C)) {P P' : C} (h : P = P') :
    discCross y P ≫ eqToHom h ▷ discSource y = discSource y ◁ eqToHom h ≫ discCross y P' :=
  discCross_natural y _

end Generic

section Core

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}

omit [Preadditive C] in
/-- A vertex with loops along the face of a dart, for two equal darts. -/
theorem discLegDress_cast (base : F → D) (base₁ : F → D) (f : F) (hb : base f = base₁ f)
    (a : V → C) (A : D → C) (y : Option (Center C))
    (ψ : discSource y ⟶ listObj A (walk M (base f))) :
    discLegDress base a (fun z => η_ (a (M.vert ((M.rot⁻¹ * M.flip) z))) _) A f y ψ ≫
        (castIso _ (congrArg (walk M) hb)).hom =
      discLegDress base₁ a (fun z => η_ (a (M.vert ((M.rot⁻¹ * M.flip) z))) _) A f y
        (ψ ≫ (castIso A (congrArg (walk M) hb)).hom) := by
  have key : ∀ (i j : D) (hij : i = j) (ψ : discSource y ⟶ listObj A (walk M i)),
      discLegDress (fun _ : F => i) a (fun z => η_ (a (M.vert ((M.rot⁻¹ * M.flip) z))) _) A f y
          ψ ≫ (castIso _ (congrArg (walk M) hij)).hom =
        discLegDress (fun _ : F => j) a (fun z => η_ (a (M.vert ((M.rot⁻¹ * M.flip) z))) _) A f y
          (ψ ≫ (castIso A (congrArg (walk M) hij)).hom) := by
    intro i j hij ψ
    subst hij
    exact (Category.comp_id _).trans (congrArg (discLegDress (fun _ : F => i) a _ A f y)
      (Category.comp_id ψ).symm)
  exact key (base f) (base₁ f) hb ψ

/-- **Loops and the erasure of a vertex at a 2-cell of an extended surface, for any legs.** -/
theorem discLegDress_eraseVertex (h : M.IsVertexErasure M' ι d) (a : V → C) (a' : V' → C)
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
    (base : F → D) (base' : F' → D') (f : F) (f' : F') (y : Option (Center C))
    (hb : base f = ι (base' f'))
    (ψ : discSource y ⟶ listObj A (walk M (base f))) :
    discLegDress base a (fun z => η_ (a (M.vert ((M.rot⁻¹ * M.flip) z))) _) A f y ψ ≫
        listMap conv (walk M (base f)) ≫
        (castIso Ad ((congrArg (walk M) hb).trans (walk_eq_flatMap_sides h (base' f')))).hom ≫
        blockMap (fun y => sides M (isMerged M ι d y) (ι y)) gd (walk M' (base' f')) =
      discLegDress base' a' (fun z => η_ (a' (M'.vert ((M'.rot⁻¹ * M'.flip) z))) _) A' f' y
          (ψ ≫ (castIso A
              ((congrArg (walk M) hb).trans (walk_eq_flatMap_sides h (base' f')))).hom ≫
            blockMap (fun y => sides M (isMerged M ι d y) (ι y)) g (walk M' (base' f'))) ≫
        listMap conv' (walk M' (base' f')) ≫ listMap Φ (walk M' (base' f')) := by
  have hn' : Function.minimalPeriod (⇑(M'.rot⁻¹ * M'.flip)) (base' f') ≠ 0 :=
    (Function.minimalPeriod_pos_of_mem_periodicPts
      ((M'.rot⁻¹ * M'.flip).injective.mem_periodicPts _)).ne'
  have hcast : (castIso Ad ((congrArg (walk M) hb).trans
        (walk_eq_flatMap_sides h (base' f')))).hom =
      (castIso Ad (congrArg (walk M) hb)).hom ≫
        (castIso Ad (walk_eq_flatMap_sides h (base' f'))).hom :=
    (castIso_hom_trans _ _ _).symm
  have hcast' : (castIso A ((congrArg (walk M) hb).trans
        (walk_eq_flatMap_sides h (base' f')))).hom =
      (castIso A (congrArg (walk M) hb)).hom ≫
        (castIso A (walk_eq_flatMap_sides h (base' f'))).hom :=
    (castIso_hom_trans _ _ _).symm
  rw [hcast, hcast', Category.assoc, Category.assoc, ← castIso_hom_listMap_assoc,
    ← Category.assoc (discLegDress _ _ _ _ _ _ _),
    discLegDress_cast base (fun _ : F => ι (base' f')) f hb, ← Category.assoc ψ]
  generalize ψ ≫ (castIso A (congrArg (walk M) hb)).hom = φ
  have hs : ∀ y' : D', sides M (isMerged M ι d y') (ι y') =
      blockSides (⇑(M.rot⁻¹ * M.flip)) (isMerged M ι d y') (ι y') :=
    fun y' => sides_eq_blockSides _ _
  have hflat : (walk M' (base' f')).flatMap (fun y => sides M (isMerged M ι d y) (ι y)) =
      (walk M' (base' f')).flatMap
        (fun y' => blockSides (⇑(M.rot⁻¹ * M.flip)) (isMerged M ι d y') (ι y')) :=
    congrArg (fun s => (walk M' (base' f')).flatMap s) (funext hs)
  have hw := walk_eq_flatMap_sides h (base' f')
  have hw' := hw.trans hflat
  have hz : (⇑(M.rot⁻¹ * M.flip))^[Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (ι (base' f'))]
        (ι (base' f')) =
      ι ((⇑(M'.rot⁻¹ * M'.flip))^[Function.minimalPeriod (⇑(M'.rot⁻¹ * M'.flip)) (base' f')]
        (base' f')) := by
    rw [Function.iterate_minimalPeriod, Function.iterate_minimalPeriod]
  have hp : ∀ y' : D', ((a (M.vert (ι y')))ᘁ : C) = (a' (M'.vert y'))ᘁ := fun y' => by rw [ha]
  have hq : ∀ y' : D', a (M.vert ((M.rot⁻¹ * M.flip)
        (blockLast (⇑(M.rot⁻¹ * M.flip)) (isMerged M ι d y') (ι y')))) =
      a' (M'.vert ((M'.rot⁻¹ * M'.flip) y')) := fun y' => by
    rw [ha, faceStep_blockLast h]
  -- the left-hand side, as a vertex dressed along the word of blocks
  have e1 : listMap conv (walk M (ι (base' f'))) ≫ (castIso Ad hw).hom ≫
        blockMap (fun y => sides M (isMerged M ι d y) (ι y)) gd (walk M' (base' f')) =
      (castIso _ hw').hom ≫
        blockMap (fun y' => blockSides (⇑(M.rot⁻¹ * M.flip)) (isMerged M ι d y') (ι y'))
          (fun y' => (castIso _ (hs y')).inv ≫
            listMap conv (sides M (isMerged M ι d y') (ι y')) ≫ gd y') (walk M' (base' f')) := by
    rw [← castIso_hom_listMap_assoc, listMap_comp_blockMap,
      blockMap_eq_of_sides_eq hs, castIso_hom_trans_assoc]
  have e2 : (castIso A hw).hom ≫
        blockMap (fun y => sides M (isMerged M ι d y) (ι y)) g (walk M' (base' f')) =
      ((castIso A hw').hom ≫
        blockMap (fun y' => blockSides (⇑(M.rot⁻¹ * M.flip)) (isMerged M ι d y') (ι y'))
          (fun y' => 𝟙 _) (walk M' (base' f'))) ≫
        listMap (fun y' => (castIso A (hs y')).inv ≫ g y') (walk M' (base' f')) := by
    rw [Category.assoc, ← blockMap_eq_comp_listMap, blockMap_eq_of_sides_eq hs,
      castIso_hom_trans_assoc]
  have key := crossClose_thread_flatMap (A := A) (P := fun y => (a (M.vert y))ᘁ)
    (S := fun y => a (M.vert ((M.rot⁻¹ * M.flip) y))) (⇑(M.rot⁻¹ * M.flip))
    (⇑(M'.rot⁻¹ * M'.flip)) (isMerged M ι d) ι
    (fun y => η_ (a (M.vert ((M.rot⁻¹ * M.flip) y))) _) (pairCorner M a) (pairCorner_self M a)
    (fun y' => (castIso _ (hs y')).inv ≫
      listMap conv (sides M (isMerged M ι d y') (ι y')) ≫ gd y') hn' (base' f') hw' hz
    (discCross y ((a (M.vert (ι (base' f'))))ᘁ))
    (pivotalCoevaluation (a (M.vert (ι (base' f')))))
    (eqToHom (congrArg (fun x => (a (M.vert x))ᘁ ⊗ a (M.vert (ι (base' f'))))
        (Function.iterate_minimalPeriod (f := ⇑(M.rot⁻¹ * M.flip)) (x := ι (base' f')))) ≫
      ε_ (a (M.vert (ι (base' f')))) ((a (M.vert (ι (base' f'))))ᘁ)) φ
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
  have hcl : pivotalCoevaluation (a (M.vert (ι (base' f')))) ≫
      (eqToHom (hp (base' f')) ⊗ₘ eqToHom (ha (base' f')).symm) =
        pivotalCoevaluation (a' (M'.vert (base' f'))) :=
    pivotalCoevaluation_comp_eqToHom_tensorHom (ha (base' f')).symm (hp (base' f'))
  have hev : (eqToHom (hp ((⇑(M'.rot⁻¹ * M'.flip))^[Function.minimalPeriod
          (⇑(M'.rot⁻¹ * M'.flip)) (base' f')] (base' f'))) ⊗ₘ
            eqToHom (ha (base' f')).symm) ≫
        (eqToHom (congrArg (fun x => (a' (M'.vert x))ᘁ ⊗ a' (M'.vert (base' f')))
            (Function.iterate_minimalPeriod (f := ⇑(M'.rot⁻¹ * M'.flip)) (x := base' f'))) ≫
          ε_ (a' (M'.vert (base' f'))) ((a' (M'.vert (base' f')))ᘁ)) =
      eqToHom (by rw [hz]) ≫
        eqToHom (congrArg (fun x => (a (M.vert x))ᘁ ⊗ a (M.vert (ι (base' f'))))
          (Function.iterate_minimalPeriod (f := ⇑(M.rot⁻¹ * M.flip)) (x := ι (base' f')))) ≫
        ε_ (a (M.vert (ι (base' f')))) ((a (M.vert (ι (base' f'))))ᘁ) := by
    rw [eqToHom_tensorHom_eqToHom, eqToHom_trans_assoc, eqToHom_trans_assoc]
    exact eqToHom_comp_evaluation (ha (base' f')).symm _ _
  have e4 : (fun j => pairCorner M a
        (blockLast (⇑(M.rot⁻¹ * M.flip)) (isMerged M ι d j) (ι j))
        (ι ((M'.rot⁻¹ * M'.flip) j)) ≫
      (eqToHom (hq j) ⊗ₘ eqToHom (hp ((M'.rot⁻¹ * M'.flip) j)))) =
        fun j => η_ (a' (M'.vert ((M'.rot⁻¹ * M'.flip) j))) _ := funext hκ
  simp only [discLegDress]
  rw [e1, e2]
  refine key.trans ?_
  rw [e3, listMap_comp, listMap_comp, listMap_comp, ← Category.assoc, ← Category.assoc]
  refine (congrArg (fun x => (x ≫ _) ≫ _) (crossClose_natural_leg _ _ _
    (thread_natural_leg (A := fun y' => listObj A
        (blockSides (⇑(M.rot⁻¹ * M.flip)) (isMerged M ι d y') (ι y')))
      (B := A') (P := fun y' => (a (M.vert (ι y')))ᘁ)
      (S := fun y' => a (M.vert ((M.rot⁻¹ * M.flip)
        (blockLast (⇑(M.rot⁻¹ * M.flip)) (isMerged M ι d y') (ι y')))))
      _ _ (fun y' => (castIso A (hs y')).inv ≫ g y') _ _) _).symm).trans ?_
  rw [crossClose_natural_strand (eqToHom (hp _)) (eqToHom (hp _)) (eqToHom (ha (base' f')).symm)
    _ (discCross_comp_eqToHom_whiskerRight y _) hcl hev
    (thread_natural_strand (⇑(M'.rot⁻¹ * M'.flip)) _ (fun y' => eqToHom (hp y'))
      (fun y' => eqToHom (hq y')) _ _)]
  rw [e4, Category.assoc φ]

end Core

section Concrete

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

/-- **Loops and the erasure of a vertex at a 2-cell of an extended surface.** The vertex with
loops, after the vertex is erased, is the vertex with loops of the erased vertex followed by the
morphisms that put the loop around the erased vertex between the two merged strands. -/
theorem extendedCornerVertex_comp_wordIso (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (a : V → C) (a' : V' → C) (ha : ∀ x, a' (M'.vert x) = a (M.vert (ι x))) (X : E → C)
    (f' : F') (y : Option (Center C))
    (ψ : discSource y ⟶ boundaryWord M o base X (M.face (ι (base' f')))) :
    extendedCornerVertex o base a (fun z => η_ (a (M.vert ((M.rot⁻¹ * M.flip) z))) _) X
          (M.face (ι (base' f'))) y ψ ≫
        (wordIso h ho hbase (loopColour o a X) f').hom =
      extendedCornerVertex o' base' a' (fun z => η_ (a' (M'.vert ((M'.rot⁻¹ * M'.flip) z))) _)
          (eraseVertexColour M ι d o' X) f' y (ψ ≫ (wordIso h ho hbase X f').hom) ≫
        listMap (fun x => signedMap (o'.1 x) (eraseVertexLoopSplit h ho a a' ha X (M'.edge x))
          (eraseVertexLoopJoin h ho a a' ha X (M'.edge x))) (walk M' (base' f')) := by
  have key := discLegDress_eraseVertex h a a' ha (loopConv o a X)
    (loopConv o' a' (eraseVertexColour M ι d o' X)) (fun y' => (legIso h ho X y').hom)
    (fun y' => (legIso h ho (loopColour o a X) y').hom)
    (fun x => signedMap (o'.1 x) (eraseVertexLoopSplit h ho a a' ha X (M'.edge x))
      (eraseVertexLoopJoin h ho a a' ha X (M'.edge x)))
    (fun y' hp hq => blockThread_comp_legIsoAux h ho a a' ha X y' _ _ rfl rfl hp hq)
    base base' (M.face (ι (base' f'))) f' y (hbase f') ψ
  dsimp only [extendedCornerVertex]
  rw [discCornerDress_eq_discLegDress, discCornerDress_eq_discLegDress]
  simp only [wordIso, Iso.trans_hom, blockIso_hom, Category.assoc]
  exact key

end Concrete

end StringNet
