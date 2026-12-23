/-
The associator of three 2-morphisms of a dicategory object side by side.
-/
import Canon.Lemmas.StatementNotions.Dicategory.Tricategory.CompositionCells
import Canon.Lemmas.StatementNotions.Dicategory.Tricategory.WhiskerAssociators
import Canon.Lemmas.StatementNotions.Dicategory.Tricategory.WhiskerFunctors
import Canon.Lemmas.StatementNotions.Tricategory.InterchangeTriples

/-!
# The associator of three 2-morphisms

Three 2-morphisms of a dicategory object side by side have the same composite for both bracketings,
up to an isomorphism of 2-cells over the associators of 1-morphisms. It is compatible with
3-morphisms, composites and identities.

## Main definitions

* `StatementNotions.HomBicategory.assocPair`: two 2-morphisms with a 1-morphism on their right.
* `StatementNotions.HomBicategory.assocCell`: three 2-morphisms.

## Main results

* `StatementNotions.HomBicategory.corresponds_assocCell_naturality`: 3-morphisms.
* `StatementNotions.HomBicategory.corresponds_assocCell_comp`: composites.
* `StatementNotions.HomBicategory.corresponds_assocCell_id`: identities.
-/

universe u v

noncomputable section

open CategoryTheory Bicategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory FieldTheoryResults.Dicategory

namespace StatementNotions.HomBicategory

attribute [local instance] TwoCell.category

variable {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K} {a b c d : ZeroCell C}

/-- Equal 3-morphisms may be exchanged. -/
theorem Corresponds.congr' {D E D' E' : HomBicategory C a b} {f g : D ⟶ E} {f' g' : D' ⟶ E'}
    {p : f.1 ⟶ f'.1} {q : g.1 ⟶ g'.1} {x x' : f ⟶ g} {y y' : f' ⟶ g'} (k : Corresponds p q x y)
    (hx : x = x') (hy : y = y') : Corresponds p q x' y' :=
  hx ▸ hy ▸ k

/-- Correspondences may be cancelled. -/
theorem Corresponds.of_comp {D E D' E' : HomBicategory C a b} {f g h : D ⟶ E} {f' g' h' : D' ⟶ E'}
    {p : f.1 ⟶ f'.1} {q : g.1 ⟶ g'.1} {r : h.1 ⟶ h'.1} {x : f ⟶ g} {y : f' ⟶ g'} {x' : g ⟶ h}
    {y' : g' ≅ h'} (k : Corresponds p r (x ≫ x') (y ≫ y'.hom)) (k' : Corresponds q r x' y'.hom) :
    Corresponds p q x y := by
  have k₁ : (x.1 ≫ x'.1) ≫ r = p ≫ y.1 ≫ (toCellIso y').hom := k
  have k₂ : x'.1 ≫ r = q ≫ (toCellIso y').hom := k'
  rw [Category.assoc, k₂, ← Category.assoc, ← Category.assoc, cancel_mono] at k₁
  exact k₁

/-- Two 3-morphisms, one above the other, are a 3-morphism. -/
theorem stack_val {D E F : HomBicategory C a b} {f f' : D ⟶ E} {g g' : E ⟶ F} (x : f ⟶ f')
    (y : g ⟶ g') (w) : stack x.1 y.1 w = (x ▷ g ≫ f' ◁ y).1 := by
  have hx := isOver_val x
  have hy := isOver_val y
  refine ((congrArg₂ (· ≫ ·) (whiskerRight_val x g (hx.composable (isOver_id g)))
    (whiskerLeft_val f' y ((isOver_id f').composable hy))).trans ?_).symm
  exact stack_comp _ _ _ (Category.comp_id _) (Category.id_comp _)

/-- Equal morphisms of 2-cells below another one. -/
theorem stack_congr_right {D E F D' E' F' : HomBicategory C a b} {f : D ⟶ E} {f' : D' ⟶ E'}
    {g : E ⟶ F} {g' : E' ⟶ F'} {p : f.1 ⟶ f'.1} {q q' : g.1 ⟶ g'.1} (h : q = q') (w) :
    stack p q (h ▸ w) = stack p q' w := by
  subst h
  rfl

/-- Correspondences along composites may be cancelled. -/
theorem Corresponds.of_trans {D E D' E' D'' E'' : HomBicategory C a b} {f g : D ⟶ E}
    {f' g' : D' ⟶ E'} {f'' g'' : D'' ⟶ E''} {p : f.1 ⟶ f'.1} {q : g.1 ⟶ g'.1} {p' : f'.1 ⟶ f''.1}
    (q' : g'.1 ≅ g''.1) {x : f ⟶ g} {y : f' ⟶ g'} {z : f'' ⟶ g''}
    (k : Corresponds (p ≫ p') (q ≫ q'.hom) x z) (k' : Corresponds p' q'.hom y z) :
    Corresponds p q x y := by
  have k₁ : x.1 ≫ q ≫ q'.hom = (p ≫ p') ≫ z.1 := k
  have k₂ : y.1 ≫ q'.hom = p' ≫ z.1 := k'
  rw [Category.assoc, ← k₂, ← Category.assoc, ← Category.assoc, cancel_mono] at k₁
  exact k₁

variable {D D' D'' : HomBicategory C a b} {F F' F'' : HomBicategory C b c}
  {G G' G'' : HomBicategory C c d}

/-- The associator of two 2-morphisms side by side and a 1-morphism on their right. -/
def assocPair (f : D ⟶ D') (g : F ⟶ F') (G : HomBicategory C c d) :
    (whiskerR (beside f g) G).1 ≅ (beside f (whiskerR g G)).1 :=
  C.dewhiskerR (whiskerR f F).1 (whiskerL D' g).1 G.1
      ((whiskerR f F).2.2.trans (whiskerL D' g).2.1.symm) (composableR (whiskerR f F) G) ≪≫
    stackIso (whiskerAssocR f F G) (whiskerAssocM D' g G)
      ((isOver_whiskerAssocR f F G).composable (isOver_whiskerAssocM D' g G))

/-- It is made of the associators of both. -/
theorem assocPair_hom (f : D ⟶ D') (g : F ⟶ F') (G : HomBicategory C c d) :
    (assocPair f g G).hom = (dewhiskerR (whiskerR f F) (whiskerL D' g) G).hom.1 ≫
      stack (whiskerAssocR f F G).hom (whiskerAssocM D' g G).hom
        ((isOver_whiskerAssocR f F G).composable (isOver_whiskerAssocM D' g G)) := by
  have e : (dewhiskerR (whiskerR f F) (whiskerL D' g) G).hom.1 = (C.dewhiskerR _ _ G.1 _ _).hom :=
    (Category.id_comp _).trans (Category.comp_id _)
  rw [e]
  rfl

/-- It is over the associators of 1-morphisms. -/
theorem isOver_assocPair (f : D ⟶ D') (g : F ⟶ F') (G : HomBicategory C c d) :
    IsOver (assocTight D F G).1.hom (assocTight D' F' G).1.hom (assocPair f g G).hom := by
  rw [assocPair_hom]
  exact ((isOver_val (dewhiskerR (whiskerR f F) (whiskerL D' g) G).hom).comp
    ((isOver_whiskerAssocR f F G).stack (isOver_whiskerAssocM D' g G))).congr (Category.id_comp _)
      (Category.id_comp _)

/-- It corresponds to the associators of both. -/
theorem corresponds_assocPair (f : D ⟶ D') (g : F ⟶ F') (G : HomBicategory C c d) :
    Corresponds (assocPair f g G).hom (stack (whiskerAssocR f F G).hom (whiskerAssocM D' g G).hom
      ((isOver_whiskerAssocR f F G).composable (isOver_whiskerAssocM D' g G)))
      (dewhiskerR (whiskerR f F) (whiskerL D' g) G).hom (𝟙 (beside f (whiskerR g G))) :=
  (assocPair_hom f g G).symm.trans (Category.comp_id _).symm

/-- It is compatible with composites. -/
theorem corresponds_assocPair_comp (f : D ⟶ D') (f' : D' ⟶ D'') (g : F ⟶ F') (g' : F' ⟶ F'')
    (G : HomBicategory C c d) :
    Corresponds (assocPair (f ≫ f') (g ≫ g') G).hom
      (stack (assocPair f g G).hom (assocPair f' g' G).hom
        ((isOver_assocPair f g G).composable (isOver_assocPair f' g' G)))
      (whiskerRMap (interchange (dewhiskerR f f' F) (dewhiskerL D'' g g') (switch f' g)).hom G ≫
        (dewhiskerR (beside f g) (beside f' g') G).hom)
      (interchange (dewhiskerR f f' (hcomp F G))
        ((leftWhisker d D'').map₂Iso (dewhiskerR g g' G) ≪≫
          dewhiskerL D'' (whiskerR g G) (whiskerR g' G)) (switch f' (whiskerR g G))).hom := by
  have e := map_interchange (rightWhisker a G) (dewhiskerR f f' F) (dewhiskerL D'' g g')
    (switch f' g)
  have hf := isOver_whiskerAssocR f F G
  have hf₁ := isOver_whiskerAssocR f F' G
  have hf' := isOver_whiskerAssocR f' F G
  have hf'' := isOver_whiskerAssocR f' F' G
  have hg := isOver_whiskerAssocM D' g G
  have hg₁ := isOver_whiskerAssocM D'' g G
  have hg' := isOver_whiskerAssocM D'' g' G
  have k₁ := (corresponds_assocPair (f ≫ f') (g ≫ g') G).comp
    (corresponds_interchange
      (c := (rightWhisker a G).map₂Iso (dewhiskerR f f' F) ≪≫
        (rightWhisker a G).mapComp (whiskerR f F) (whiskerR f' F))
      (c' := dewhiskerR f f' (hcomp F G))
      (d := (rightWhisker a G).map₂Iso (dewhiskerL D'' g g') ≪≫
        (rightWhisker a G).mapComp (whiskerL D'' g) (whiskerL D'' g'))
      (d' := (leftWhisker d D'').map₂Iso (dewhiskerR g g' G) ≪≫
          dewhiskerL D'' (whiskerR g G) (whiskerR g' G))
      (S := ((rightWhisker a G).mapComp (whiskerR f' F) (whiskerL D'' g)).symm ≪≫
        (rightWhisker a G).map₂Iso (switch f' g) ≪≫
          (rightWhisker a G).mapComp (whiskerL D' g) (whiskerR f' F'))
      (S' := switch f' (whiskerR g G))
      hf hf' (isOver_whiskerAssocR (f ≫ f') F G) hg₁ hg' (isOver_whiskerAssocM D'' (g ≫ g') G)
      hg hf'' (corresponds_whiskerAssocR_comp f f' F G (hf.composable hf'))
      (corresponds_whiskerAssocM_comp D'' g g' G (hg₁.composable hg'))
      (corresponds_switch_right f' g G (hf'.composable hg₁) (hg.composable hf'')))
  have k₂ := ((corresponds_assocPair f g G).whiskerRight
      ((isOver_assocPair f g G).composable (isOver_assocPair f' g' G))
      ((hf.stack hg).composable (isOver_assocPair f' g' G))).comp
    ((corresponds_assocPair f' g' G).whiskerLeft ((hf.stack hg).composable
      (isOver_assocPair f' g' G)) ((hf.stack hg).composable (hf''.stack hg')))
  exact Corresponds.of_comp (y' := Iso.refl _) (k₁.congr' (e.symm.trans (Category.assoc _ _ _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm)) (k₂.congr' rfl (by simp))

/-- An interchange with a 1-morphism on the left, between composites. -/
def switchLeft (D : HomBicategory C a b) (g : F ⟶ F') (h : G ⟶ G') :
    whiskerL D (whiskerR g G) ≫ whiskerL D (whiskerL F' h) ≅
      whiskerL D (whiskerL F h) ≫ whiskerL D (whiskerR g G') :=
  (dewhiskerL D (whiskerR g G) (whiskerL F' h)).symm ≪≫ (leftWhisker d D).map₂Iso (switch g h) ≪≫
    dewhiskerL D (whiskerL F h) (whiskerR g G')

/-- Two interchanges with the last 2-morphism. -/
def switchLast (f : D ⟶ D') (g : F ⟶ F') (h : G ⟶ G') :
    beside f (whiskerR g G) ≫ whiskerL D' (whiskerL F' h) ≅
      whiskerL D (whiskerL F h) ≫ beside f (whiskerR g G') :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (switchLeft D' g h) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (switch f (whiskerL F h)) _ ≪≫ α_ _ _ _

/-- The interchange of two 2-morphisms with the last one is made of two. -/
theorem corresponds_switchLast (f : D ⟶ D') (g : F ⟶ F') (h : G ⟶ G') :
    Corresponds (stack (assocPair f g G).hom (whiskerAssocL D' F' h).hom
        ((isOver_assocPair f g G).composable (isOver_whiskerAssocL D' F' h)))
      (stack (whiskerAssocL D F h).hom (assocPair f g G').hom
        ((isOver_whiskerAssocL D F h).composable (isOver_assocPair f g G')))
      (switch (beside f g) h).hom (switchLast f g h).hom := by
  have e := switch_comp_left (whiskerR f F) (whiskerL D' g) h
  have hp := isOver_assocPair f g G
  have hp' := isOver_assocPair f g G'
  have hf := isOver_whiskerAssocR f F G
  have hf' := isOver_whiskerAssocR f F G'
  have hg := isOver_whiskerAssocM D' g G
  have hg' := isOver_whiskerAssocM D' g G'
  have hh := isOver_whiskerAssocL D F h
  have hh₁ := isOver_whiskerAssocL D' F h
  have hh₂ := isOver_whiskerAssocL D' F' h
  have k₁ := (corresponds_assocPair f g G).whiskerRight (hp.composable hh₂)
    ((hf.stack hg).composable hh₂)
  have k₂ := corresponds_associator _ _ _ (hf.composable hg) (hg.composable hh₂)
    ((hf.stack hg).composable hh₂) (hf.composable (hg.stack hh₂))
  have k₃ := (corresponds_switch_left D' g h (hg.composable hh₂) (hh₁.composable hg')).whiskerLeft
    (hf.composable (hg.stack hh₂)) (hf.composable (hh₁.stack hg'))
  have k₄ := Corresponds.symm (corresponds_associator _ _ _ (hf.composable hh₁)
    (hh₁.composable hg') ((hf.stack hh₁).composable hg') (hf.composable (hh₁.stack hg')))
  have k₅ := (corresponds_switch_middle f F h (hf.composable hh₁)
    (hh.composable hf')).whiskerRight ((hf.stack hh₁).composable hg')
      ((hh.stack hf').composable hg')
  have k₆ := corresponds_associator _ _ _ (hh.composable hf') (hf'.composable hg')
    ((hh.stack hf').composable hg') (hh.composable (hf'.stack hg'))
  have k := k₁.comp (k₂.comp (k₃.comp (k₄.comp (k₅.comp k₆))))
  have k' := (corresponds_assocPair f g G').whiskerLeft (hh.composable hp')
    (hh.composable (hf'.stack hg'))
  exact Corresponds.of_comp (y' := Iso.refl _) (k.congr' e (by
    rw [id_whiskerRight, Category.id_comp]
    exact (Category.comp_id _).symm)) (k'.congr' rfl (by simp))

/-- Two interchanges with the first 2-morphism. -/
def switchFirst (f : D ⟶ D') (g : F ⟶ F') (h : G ⟶ G') :
    whiskerR f (hcomp F G) ≫ whiskerL D' (whiskerR g G) ≫ whiskerL D' (whiskerL F' h) ≅
      (whiskerL D (whiskerR g G) ≫ whiskerL D (whiskerL F' h)) ≫ whiskerR f (hcomp F' G') :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (switch f (whiskerR g G)) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (switch f (whiskerL F' h)) ≪≫ (α_ _ _ _).symm

/-- The inverse of a composite with a 1-morphism on its left, as a morphism of 2-cells. -/
theorem dewhiskerL_inv_val (D : HomBicategory C a b) (g : F ⟶ F') (g' : F' ⟶ F'') (e e') :
    (dewhiskerL D g g').inv.1 = (C.dewhiskerL D.1 g.1 g'.1 e e').inv :=
  ((Category.assoc _ _ _).trans (Category.id_comp _)).trans (Category.comp_id _)

/-- The associator of three 2-morphisms side by side, as an isomorphism of 2-cells. -/
def assocCell (f : D ⟶ D') (g : F ⟶ F') (h : G ⟶ G') :
    (beside (beside f g) h).1 ≅ (beside f (beside g h)).1 :=
  stackIso (assocPair f g G) (whiskerAssocL D' F' h)
      ((isOver_assocPair f g G).composable (isOver_whiskerAssocL D' F' h)) ≪≫
    toCellIso (α_ _ _ _) ≪≫
      stackIso (g' := whiskerL D' (beside g h)) (.refl _)
        (C.dewhiskerL D'.1 (whiskerR g G).1 (whiskerL F' h).1
          ((whiskerR g G).2.2.trans (whiskerL F' h).2.1.symm)
            (composableL D' (whiskerR g G))).symm (by
              rw [Iso.symm_hom, ← dewhiskerL_inv_val]
              exact (isOver_id _).composable (isOver_val _))

/-- It is made of the associators of the first two and of the last 2-morphism. -/
theorem assocCell_hom (f : D ⟶ D') (g : F ⟶ F') (h : G ⟶ G') :
    (assocCell f g h).hom = stack (assocPair f g G).hom (whiskerAssocL D' F' h).hom
        ((isOver_assocPair f g G).composable (isOver_whiskerAssocL D' F' h)) ≫
      ((α_ (whiskerR f (hcomp F G)) (whiskerL D' (whiskerR g G))
        (whiskerL D' (whiskerL F' h))).hom ≫ whiskerR f (hcomp F G) ◁
          (dewhiskerL D' (whiskerR g G) (whiskerL F' h)).inv).1 := by
  exact congrArg (_ ≫ ·) (congrArg ((α_ (whiskerR f (hcomp F G)) (whiskerL D' (whiskerR g G))
    (whiskerL D' (whiskerL F' h))).hom.1 ≫ ·) (stack_congr_right (f := whiskerR f (hcomp F G))
      (dewhiskerL_inv_val _ _ _ _ _).symm ((isOver_id _).composable (isOver_val _))))

/-- It is over the associators of 1-morphisms. -/
theorem isOver_assocCell (f : D ⟶ D') (g : F ⟶ F') (h : G ⟶ G') :
    IsOver (assocTight D F G).1.hom (assocTight D' F' G').1.hom (assocCell f g h).hom := by
  rw [assocCell_hom]
  exact (((isOver_assocPair f g G).stack (isOver_whiskerAssocL D' F' h)).comp (isOver_val _)).congr
    (Category.comp_id _) (Category.comp_id _)

/-- It is made of the associators of the first two and of the last 2-morphism. -/
theorem assocCell_comp_stack (f : D ⟶ D') (g : F ⟶ F') (h : G ⟶ G') (w) :
    (assocCell f g h).hom ≫ stack (𝟙 (whiskerR f (hcomp F G)).1)
        (dewhiskerL D' (whiskerR g G) (whiskerL F' h)).hom.1 w =
      stack (assocPair f g G).hom (whiskerAssocL D' F' h).hom
        ((isOver_assocPair f g G).composable (isOver_whiskerAssocL D' F' h)) ≫
          (α_ (whiskerR f (hcomp F G)) (whiskerL D' (whiskerR g G))
            (whiskerL D' (whiskerL F' h))).hom.1 := by
  rw [← whiskerLeft_val]
  have e : ((α_ (whiskerR f (hcomp F G)) (whiskerL D' (whiskerR g G))
      (whiskerL D' (whiskerL F' h))).hom ≫ whiskerR f (hcomp F G) ◁
        (dewhiskerL D' (whiskerR g G) (whiskerL F' h)).inv) ≫ whiskerR f (hcomp F G) ◁
          (dewhiskerL D' (whiskerR g G) (whiskerL F' h)).hom = (α_ _ _ _).hom := by
    rw [Category.assoc, whiskerLeft_inv_hom, Category.comp_id]
  rw [assocCell_hom]
  exact (Category.assoc _ _ _).trans (congrArg _ (congrArg Subtype.val e))

/-- It is compatible with composites. -/
theorem corresponds_assocCell_comp (f : D ⟶ D') (f' : D' ⟶ D'') (g : F ⟶ F') (g' : F' ⟶ F'')
    (h : G ⟶ G') (h' : G' ⟶ G'') :
    Corresponds (assocCell (f ≫ f') (g ≫ g') (h ≫ h')).hom
      (stack (assocCell f g h).hom (assocCell f' g' h').hom
        ((isOver_assocCell f g h).composable (isOver_assocCell f' g' h')))
      (besideMap (interchange (dewhiskerR f f' F) (dewhiskerL D'' g g') (switch f' g)).hom
          (𝟙 (h ≫ h')) ≫
        (interchange (dewhiskerR (beside f g) (beside f' g') G) (dewhiskerL (hcomp D'' F'') h h')
          (switch (beside f' g') h)).hom)
      (besideMap (𝟙 (f ≫ f'))
          (interchange (dewhiskerR g g' G) (dewhiskerL F'' h h') (switch g' h)).hom ≫
        (interchange (dewhiskerR f f' (hcomp F G)) (dewhiskerL D'' (beside g h) (beside g' h'))
          (switch f' (beside g h))).hom) := by
  have hp := isOver_assocPair f g G
  have hp' := isOver_assocPair f' g' G
  have hp'' := isOver_assocPair f' g' G'
  have hh := isOver_whiskerAssocL D' F' h
  have hh₁ := isOver_whiskerAssocL D'' F'' h
  have hh' := isOver_whiskerAssocL D'' F'' h'
  have k₁ := corresponds_interchange
    (c := (rightWhisker a G).map₂Iso (interchange (dewhiskerR f f' F) (dewhiskerL D'' g g')
      (switch f' g)) ≪≫ dewhiskerR (beside f g) (beside f' g') G)
    (c' := interchange (dewhiskerR f f' (hcomp F G)) ((leftWhisker d D'').map₂Iso
      (dewhiskerR g g' G) ≪≫ dewhiskerL D'' (whiskerR g G) (whiskerR g' G))
        (switch f' (whiskerR g G)))
    (d := dewhiskerL (hcomp D'' F'') h h')
    (d' := (leftWhisker d D'').map₂Iso (dewhiskerL F'' h h') ≪≫
      dewhiskerL D'' (whiskerL F'' h) (whiskerL F'' h'))
    (S := switch (beside f' g') h) (S' := switchLast f' g' h)
    hp hp' (isOver_assocPair (f ≫ f') (g ≫ g') G) hh₁ hh'
    (isOver_whiskerAssocL D'' F'' (h ≫ h')) hh hp'' (corresponds_assocPair_comp f f' g g' G)
    (corresponds_whiskerAssocL_comp D'' F'' h h' (hh₁.composable hh'))
    (corresponds_switchLast f' g' h)
  have k₂ := interchange_interchange (dewhiskerR f f' (hcomp F G)) ((leftWhisker d D'').map₂Iso
      (dewhiskerR g g' G) ≪≫ dewhiskerL D'' (whiskerR g G) (whiskerR g' G))
    ((leftWhisker d D'').map₂Iso (dewhiskerL F'' h h') ≪≫
      dewhiskerL D'' (whiskerL F'' h) (whiskerL F'' h')) (switch f' (whiskerR g G))
    (switchLeft D'' g' h) (switch f' (whiskerL F' h))
  have k₃ := map_interchange (leftWhisker d D'') (dewhiskerR g g' G) (dewhiskerL F'' h h')
    (switch g' h)
  have e₄ : (switch f' (beside g h)).hom ≫ (dewhiskerL D' (whiskerR g G) (whiskerL F' h)).hom ▷
      whiskerR f' (hcomp F' G') = whiskerR f' (hcomp F G) ◁ (dewhiskerL D'' (whiskerR g G)
        (whiskerL F' h)).hom ≫ (switchFirst f' g h).hom := by
    have := switch_comp_right f' (whiskerR g G) (whiskerL F' h)
    simp only [switchFirst, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    rw [reassoc_of% this, Iso.hom_inv_id, Category.comp_id]
  have i := isOver_id (whiskerR f (hcomp F G))
  have i' := isOver_id (whiskerR f' (hcomp F G))
  have i'' := isOver_id (whiskerR f' (hcomp F' G'))
  have l := isOver_val (dewhiskerL D'' (whiskerR g G) (whiskerL F' h)).hom
  have l₁ := isOver_val (dewhiskerL D' (whiskerR g G) (whiskerL F' h)).hom
  have l' := isOver_val (dewhiskerL D'' (whiskerR g' G') (whiskerL F'' h')).hom
  have l'' := isOver_val (dewhiskerL D'' (whiskerR (g ≫ g') G) (whiskerL F'' (h ≫ h'))).hom
  have k₅ := corresponds_interchange (c := dewhiskerR f f' (hcomp F G))
    (c' := dewhiskerR f f' (hcomp F G))
    (d := (leftWhisker d D'').map₂Iso (interchange (dewhiskerR g g' G) (dewhiskerL F'' h h')
      (switch g' h)) ≪≫ dewhiskerL D'' (beside g h) (beside g' h'))
    (d' := interchange ((leftWhisker d D'').map₂Iso (dewhiskerR g g' G) ≪≫ dewhiskerL D''
      (whiskerR g G) (whiskerR g' G)) ((leftWhisker d D'').map₂Iso (dewhiskerL F'' h h') ≪≫
        dewhiskerL D'' (whiskerL F'' h) (whiskerL F'' h')) (switchLeft D'' g' h))
    (S := switch f' (beside g h)) (S' := switchFirst f' g h)
    i i' (isOver_id (whiskerR (f ≫ f') (hcomp F G))) l l' l'' l₁ i''
    ((corresponds_self _).congr rfl (stack_id _).symm rfl)
    ((congrArg _ (stack_val _ _ (l.composable l'))).trans
      (congrArg Subtype.val ((Category.assoc _ _ _).trans k₃)))
    (by
      show _ ≫ stack _ (𝟙 (whiskerR f' (hcomp F' G')) : _ ⟶ _).1 _ =
        stack (𝟙 (whiskerR f' (hcomp F G)) : _ ⟶ _).1 _ _ ≫ _
      rw [stack_val, stack_val, whiskerLeft_id, id_whiskerRight, Category.comp_id,
        Category.id_comp]
      exact congrArg Subtype.val e₄)
  refine (Corresponds.of_trans
    (stackIso (stackIso (Iso.refl _) (toCellIso (dewhiskerL D' (whiskerR g G) (whiskerL F' h)))
      (i.composable l₁)) (stackIso (Iso.refl _) (toCellIso (dewhiskerL D'' (whiskerR g' G')
        (whiskerL F'' h'))) (i''.composable l')) ((i.stack l₁).composable (i''.stack l')))
    ((k₁.trans (congrArg Subtype.val k₂)).congr ?_ ?_ rfl) k₅).congr' ?_ ?_
  · exact (assocCell_comp_stack _ _ _ _).symm
  · refine Eq.trans (congrArg _ (stack_val _ _ ((isOver_val _).composable (isOver_val _))).symm) ?_
    have m := (hp.stack hh).comp (isOver_val (α_ (whiskerR f (hcomp F G)) (whiskerL D'
      (whiskerR g G)) (whiskerL D' (whiskerL F' h))).hom)
    have m' := (hp''.stack hh').comp (isOver_val (α_ (whiskerR f' (hcomp F' G')) (whiskerL D''
      (whiskerR g' G')) (whiskerL D'' (whiskerL F'' h'))).hom)
    exact (stack_comp _ _ (m.composable m') rfl rfl).trans (stack_comp _ ((i.stack l₁).composable
      (i''.stack l')) _ (assocCell_comp_stack f g h (i.composable l₁))
        (assocCell_comp_stack f' g' h' (i''.composable l'))).symm
  · refine (interchange_trans_left _ _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    rw [besideMap, whiskerLMap_id, whiskerLeft_id, Category.comp_id]
    rfl
  · refine (interchange_trans_right _ _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    rw [besideMap, whiskerRMap_id, id_whiskerRight, Category.id_comp]
    rfl

/-- The associator of two 2-morphisms and a 1-morphism is natural. -/
theorem corresponds_assocPair_naturality {f f' : D ⟶ D'} {g g' : F ⟶ F'} (x : f ⟶ f') (y : g ⟶ g')
    (G : HomBicategory C c d) : Corresponds (assocPair f g G).hom (assocPair f' g' G).hom
      (whiskerRMap (besideMap x y) G) (besideMap x (whiskerRMap y G)) := by
  have hf := isOver_whiskerAssocR f F G
  have hf' := isOver_whiskerAssocR f' F G
  have hg := isOver_whiskerAssocM D' g G
  have hg' := isOver_whiskerAssocM D' g' G
  have k₁ := ((corresponds_whiskerAssocR x F G).whiskerRight (hf.composable hg)
    (hf'.composable hg)).comp ((corresponds_whiskerAssocM D' y G).whiskerLeft (hf'.composable hg)
      (hf'.composable hg'))
  have e : whiskerRMap (besideMap x y) G ≫ (dewhiskerR (whiskerR f' F) (whiskerL D' g') G).hom =
      (dewhiskerR (whiskerR f F) (whiskerL D' g) G).hom ≫ whiskerRMap (whiskerRMap x F) G ▷ _ ≫
        _ ◁ whiskerRMap (whiskerLMap D' y) G := by
    rw [besideMap, whiskerRMap_comp, Category.assoc, whiskerRMap_whiskerLeft,
      ← Category.assoc, whiskerRMap_whiskerRight, Category.assoc]
  rw [assocPair_hom, assocPair_hom]
  exact Corresponds.trans (congrArg Subtype.val e) k₁

/-- The associator of three 2-morphisms is natural. -/
theorem corresponds_assocCell_naturality {f f' : D ⟶ D'} {g g' : F ⟶ F'} {h h' : G ⟶ G'}
    (x : f ⟶ f') (y : g ⟶ g') (z : h ⟶ h') :
    Corresponds (assocCell f g h).hom (assocCell f' g' h').hom (besideMap (besideMap x y) z)
      (besideMap x (besideMap y z)) := by
  have hp := isOver_assocPair f g G
  have hp' := isOver_assocPair f' g' G
  have hh := isOver_whiskerAssocL D' F' h
  have hh' := isOver_whiskerAssocL D' F' h'
  have k := ((corresponds_assocPair_naturality x y G).whiskerRight (hp.composable hh)
    (hp'.composable hh)).comp ((corresponds_whiskerAssocL D' F' z).whiskerLeft (hp'.composable hh)
      (hp'.composable hh'))
  have e : whiskerLMap D' (besideMap y z) ≫ (dewhiskerL D' (whiskerR g' G) (whiskerL F' h')).hom =
      (dewhiskerL D' (whiskerR g G) (whiskerL F' h)).hom ≫ whiskerLMap D' (whiskerRMap y G) ▷ _ ≫
        _ ◁ whiskerLMap D' (whiskerLMap F' z) := by
    rw [besideMap, whiskerLMap_comp, Category.assoc, whiskerLMap_whiskerLeft,
      ← Category.assoc, whiskerLMap_whiskerRight, Category.assoc]
  rw [assocCell_hom, assocCell_hom]
  exact k.trans (congrArg Subtype.val (associator_comp_naturality _ _ (whiskerRMap x (hcomp F G))
    _ _ _ e))

/-- Composites of corresponding identities correspond. -/
theorem corresponds_unitPair {D D' : HomBicategory C a b} {p q : D ⟶ D} {p' q' : D' ⟶ D'}
    {φ : D.1 ⟶ D'.1} {P : p.1 ⟶ p'.1} {Q : q.1 ⟶ q'.1} (hP : IsOver φ φ P) (hQ : IsOver φ φ Q)
    {e : p ≅ 𝟙 D} {e' : p' ≅ 𝟙 D'} {i : q ≅ 𝟙 D} {i' : q' ≅ 𝟙 D'}
    (k : Corresponds P (C.id₂.toFunctor.map φ) e.hom e'.hom)
    (k' : Corresponds Q (C.id₂.toFunctor.map φ) i.hom i'.hom) :
    Corresponds (stack P Q (hP.composable hQ)) (C.id₂.toFunctor.map φ) (unitPair e i).hom
      (unitPair e' i').hom :=
  (k.whiskerRight (hP.composable hQ) ((isOver_idMap φ).composable hQ)).comp
    ((corresponds_leftUnitor Q hQ.1 ((isOver_idMap φ).composable hQ)).comp k')

/-- The associator of two identities and a 1-morphism is the identity of the associator. -/
theorem corresponds_assocPair_id (D : HomBicategory C a b) (F : HomBicategory C b c)
    (G : HomBicategory C c d) : Corresponds (g' := 𝟙 (hcomp D (hcomp F G)))
      (assocPair (𝟙 D) (𝟙 F) G).hom (C.id₂.toFunctor.map (assocTight D F G).1.hom)
      (whiskerRMap (unitPair (expandR D F) (expandL D F)).hom G ≫ (expandR (hcomp D F) G).hom)
      (unitPair (expandR D (hcomp F G))
        ((leftWhisker d D).map₂Iso (expandR F G) ≪≫ expandL D (hcomp F G))).hom := by
  have k := (corresponds_assocPair (𝟙 D) (𝟙 F) G).comp (corresponds_unitPair
    (e := (rightWhisker a G).map₂Iso (expandR D F) ≪≫ (rightWhisker a G).mapId (hcomp D F))
    (e' := expandR D (hcomp F G))
    (i := (rightWhisker a G).map₂Iso (expandL D F) ≪≫ (rightWhisker a G).mapId (hcomp D F))
    (i' := (leftWhisker d D).map₂Iso (expandR F G) ≪≫ expandL D (hcomp F G))
    (isOver_whiskerAssocR (𝟙 D) F G) (isOver_whiskerAssocM D (𝟙 F) G)
    (corresponds_whiskerAssocR_id D F G) (corresponds_whiskerAssocM_id D F G))
  exact k.congr' (map_unitPair (rightWhisker a G) (expandR D F) (expandL D F)).symm
    (Category.id_comp _)

/-- The associator of three identities is the identity of the associator. -/
theorem corresponds_assocCell_id (D : HomBicategory C a b) (F : HomBicategory C b c)
    (G : HomBicategory C c d) : Corresponds (g' := 𝟙 (hcomp D (hcomp F G)))
      (assocCell (𝟙 D) (𝟙 F) (𝟙 G)).hom (C.id₂.toFunctor.map (assocTight D F G).1.hom)
      (besideMap (unitPair (expandR D F) (expandL D F)).hom (𝟙 (𝟙 G)) ≫
        (unitPair (expandR (hcomp D F) G) (expandL (hcomp D F) G)).hom)
      (besideMap (𝟙 (𝟙 D)) (unitPair (expandR F G) (expandL F G)).hom ≫
        (unitPair (expandR D (hcomp F G)) (expandL D (hcomp F G))).hom) := by
  have k₁ := corresponds_unitPair
    (e := (rightWhisker a G).map₂Iso (unitPair (expandR D F) (expandL D F)) ≪≫
      expandR (hcomp D F) G)
    (e' := unitPair (expandR D (hcomp F G)) ((leftWhisker d D).map₂Iso (expandR F G) ≪≫
      expandL D (hcomp F G)))
    (i := expandL (hcomp D F) G)
    (i' := (leftWhisker d D).map₂Iso (expandL F G) ≪≫ expandL D (hcomp F G))
    (isOver_assocPair (𝟙 D) (𝟙 F) G) (isOver_whiskerAssocL D F (𝟙 G))
    (corresponds_assocPair_id D F G) (corresponds_whiskerAssocL_id D F G)
  have e₁ := unitPair_trans_right (expandR D (hcomp F G)) ((leftWhisker d D).map₂Iso
    (unitPair (expandR F G) (expandL F G))) (expandL D (hcomp F G))
  have e₂ : (leftWhisker d D).map₂Iso (unitPair (expandR F G) (expandL F G)) ≪≫
      expandL D (hcomp F G) = dewhiskerL D (whiskerR (𝟙 F) G) (whiskerL F (𝟙 G)) ≪≫
        unitPair ((leftWhisker d D).map₂Iso (expandR F G) ≪≫ expandL D (hcomp F G))
          ((leftWhisker d D).map₂Iso (expandL F G) ≪≫ expandL D (hcomp F G)) :=
    Iso.ext (map_unitPair (leftWhisker d D) (expandR F G) (expandL F G))
  have e₃ := unitPair_trans_right (expandR D (hcomp F G)) (dewhiskerL D (whiskerR (𝟙 F) G)
    (whiskerL F (𝟙 G))) (unitPair ((leftWhisker d D).map₂Iso (expandR F G) ≪≫
      expandL D (hcomp F G)) ((leftWhisker d D).map₂Iso (expandL F G) ≪≫ expandL D (hcomp F G)))
  have e₄ := e₁.trans ((congrArg (fun z => (unitPair (expandR D (hcomp F G)) z).hom) e₂).trans
    e₃.symm)
  have e₅ : (α_ (whiskerR (𝟙 D) (hcomp F G)) (whiskerL D (whiskerR (𝟙 F) G)) (whiskerL D
      (whiskerL F (𝟙 G))) ≪≫ whiskerLeftIso _ (dewhiskerL D (whiskerR (𝟙 F) G)
        (whiskerL F (𝟙 G))).symm).hom ≫ besideMap (𝟙 (𝟙 D)) (unitPair (expandR F G)
          (expandL F G)).hom ≫ (unitPair (expandR D (hcomp F G)) (expandL D (hcomp F G))).hom =
      (unitPair (unitPair (expandR D (hcomp F G)) ((leftWhisker d D).map₂Iso (expandR F G) ≪≫
        expandL D (hcomp F G))) ((leftWhisker d D).map₂Iso (expandL F G) ≪≫
          expandL D (hcomp F G))).hom := by
    rw [besideMap, whiskerRMap_id, id_whiskerRight, Category.id_comp]
    refine (congrArg _ e₄).trans (Eq.trans ?_ (unitPair_unitPair _ _ _).symm)
    simp
    rfl
  rw [assocCell_hom]
  refine Eq.trans (congrArg (fun z => Subtype.val z ≫ _) ?_) (Eq.trans k₁
    ((congrArg _ (congrArg Subtype.val e₅.symm)).trans (Category.assoc _ _ _).symm))
  rw [besideMap, whiskerLMap_id, whiskerLeft_id, Category.comp_id]
  exact unitPair_trans_left ((rightWhisker a G).map₂Iso (unitPair (expandR D F) (expandL D F)))
    (expandR (hcomp D F) G) (expandL (hcomp D F) G)

end StatementNotions.HomBicategory
