/-
The unit axioms of the tricategory of a dicategory object, for isomorphisms of 2-cells.
-/
import Canon.Lemmas.StatementNotions.Dicategory.Tricategory.AssociatorIdentities
import Canon.Lemmas.StatementNotions.Dicategory.Tricategory.AssociatorPentagon
import Canon.Lemmas.StatementNotions.Dicategory.Tricategory.CompositionSquares

/-!
# The unit axioms for isomorphisms of 2-cells

The 2-unitors of a dicategory object come from isomorphisms of 2-cells over the associators of
1-morphisms. They satisfy the two unit axioms of a tricategory, because the flip is compatible with
the associators.

## Main definitions

* `StatementNotions.HomBicategory.leftCore`, `StatementNotions.HomBicategory.middleCore`,
  `StatementNotions.HomBicategory.rightCore`: the isomorphisms of 2-cells.

## Main results

* `StatementNotions.HomBicategory.core_prism_left`, `StatementNotions.HomBicategory.core_prism_right`:
  the two unit axioms.
-/

universe u v

noncomputable section

open CategoryTheory Bicategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory FieldTheoryResults.Dicategory

namespace StatementNotions.HomBicategory

open CellClasses

variable {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K} {a b c d : ZeroCell C}

/-! ### Identities beside a 2-morphism -/

section

variable {D E D' E' : HomBicategory C a b} {F H F' H' : HomBicategory C b c}

/-- The identity of an isomorphism of 1-cells, as a square. -/
def Square.one (φ : Tight D D') : Square φ φ (𝟙 D) (𝟙 D') :=
  ⟨C.id₂.toFunctor.map φ.1.hom, isOver_idMap φ.1.hom⟩

/-- The identity on the right of a 2-morphism is removed naturally. -/
theorem Square.besideId {f : D ⟶ E} {f' : D' ⟶ E'} {φ : Tight D D'} {ψ : Tight E E'}
    (p : Square φ ψ f f') (F : HomBicategory C b c) :
    Corresponds (p.beside (Square.refl (𝟙 F))).1 (p.sideR (Tight.refl F)).1
      (HomBicategory.besideId f F).hom (HomBicategory.besideId f' F).hom := by
  have k : Corresponds ((Square.one (Tight.refl F)).sideL ψ).1
      (Square.one (ψ.hcomp (Tight.refl F))).1 (expandL E F).hom (expandL E' F).hom :=
    (sideL_expandL ((Square.one (Tight.refl F)).2.left ψ) (ψ.composable _)).symm
  have r := corresponds_rightUnitor (p.sideR (Tight.refl F)).1 (p.sideR (Tight.refl F)).2.2
    ((p.sideR (Tight.refl F)).2.composable (Square.one (ψ.hcomp (Tight.refl F))).2)
  exact (((p.sideR (Tight.refl F)).whiskerLeft k).comp r).congr
    (besideOver_congr p.2 (Square.one (Tight.refl F)).2 p.2 (Square.refl (𝟙 F)).2 rfl
      (C.id₂.toFunctor.map_id _)) rfl rfl

/-- The identity on the left of a 2-morphism is removed naturally. -/
theorem Square.idBeside {g : F ⟶ H} {g' : F' ⟶ H'} {θ : Tight F F'} {χ : Tight H H'}
    (D : HomBicategory C a b) (q : Square θ χ g g') :
    Corresponds ((Square.refl (𝟙 D)).beside q).1 (q.sideL (Tight.refl D)).1
      (HomBicategory.idBeside D g).hom (HomBicategory.idBeside D g').hom := by
  have k : Corresponds ((Square.one (Tight.refl D)).sideR θ).1
      (Square.one ((Tight.refl D).hcomp θ)).1 (expandR D F).hom (expandR D F').hom :=
    (sideR_expandR ((Square.one (Tight.refl D)).2.right θ) ((Tight.refl D).composable θ)).symm
  have l := corresponds_leftUnitor (q.sideL (Tight.refl D)).1 (q.sideL (Tight.refl D)).2.1
    ((Square.one ((Tight.refl D).hcomp θ)).2.composable (q.sideL (Tight.refl D)).2)
  exact ((Square.whiskerRight k (q.sideL (Tight.refl D))).comp l).congr
    (besideOver_congr (Square.one (Tight.refl D)).2 q.2 (Square.refl (𝟙 D)).2 q.2
      (C.id₂.toFunctor.map_id _) rfl) rfl rfl

end

/-! ### The squares of the 2-unitors -/

section

variable (D : HomBicategory C a b) (F : HomBicategory C b c) (G : HomBicategory C c d)

/-- An identity on the left of two 1-morphisms, as a square. -/
def absorbLeft : Square (assocTight (idOne C a) D F) (Tight.refl _) (whiskerR (leftOne D) F)
    (leftOne (hcomp D F)) :=
  ⟨(idExpandL D F).hom, isOver_idExpandL D F⟩

/-- An identity between two 1-morphisms, as a square. -/
def absorbMiddle : Square (assocTight D (idOne C b) F) (Tight.refl _) (whiskerR (rightOne D) F)
    (whiskerL D (leftOne F)) :=
  ⟨(flip D F).hom, isOver_flip D F⟩

/-- An identity on the right of two 1-morphisms, as a square. -/
def absorbRight : Square (assocTight D F (idOne C c)) (Tight.refl _) (rightOne (hcomp D F))
    (whiskerL D (rightOne F)) :=
  ⟨(idExpandR D F).hom, isOver_idExpandR D F⟩

/-- The flip respects the associators with a 1-morphism on the right. -/
theorem flip_assoc_left :
    ((absorbMiddle D F).sideR (Tight.refl G)).1 ≫ (assocM D (leftOne F) G).1 ≫
        ((absorbLeft F G).sideL (Tight.refl D)).1 =
      (assocR (rightOne D) F G).1 ≫ (absorbMiddle D (hcomp F G)).1 := by
  have := C.identityExpansion.flip_assoc_left D.1 F.1 G.1 (composable D F) (composable F G)
  refine eq_of_isEqUpTo (.trans ?_ ((isEqUpTo_of_agree this).trans (.symm ?_)))
  · exact isEqUpTo_glue (isEqUpTo_refl _) (isEqUpTo_glue (isEqUpTo_refl _) (isEqUpTo_refl _))
  · exact isEqUpTo_glue (isEqUpTo_refl _) (isEqUpTo_refl _)

/-- The flip respects the associators with a 1-morphism on the left. -/
theorem flip_assoc_right :
    ((absorbRight D F).sideR (Tight.refl G)).1 ≫ (assocM D (rightOne F) G).1 ≫
        ((absorbMiddle F G).sideL (Tight.refl D)).1 =
      (absorbMiddle (hcomp D F) G).1 ≫ (assocL D F (leftOne G)).1 := by
  have := C.identityExpansion.flip_assoc_right D.1 F.1 G.1 (composable D F) (composable F G)
  have w : IsEqUpTo (C.t₀.toFunctor.map (C.t₁.toFunctor.map (idExpandR D F).inv))
      (C.s₀.toFunctor.map (𝟙 G.1)) :=
    IsEqUpTo.isoInv (i := C.t₀.toFunctor.mapIso (C.t₁.toFunctor.mapIso (idExpandR D F)))
      (j := C.s₀.toFunctor.mapIso (Iso.refl G.1)) ((absorbRight D F).2.right (Tight.refl G))
  have h : ((absorbRight D F).sideR (Tight.refl G)).1 ≫ sideR (f := whiskerL D (rightOne F))
      (f' := rightOne (hcomp D F)) (idExpandR D F).inv (𝟙 G.1) w = 𝟙 _ :=
    (C.whiskerR.toFunctor.map_comp _ _).symm.trans ((congrArg C.whiskerR.toFunctor.map
      (StrictPullback.hom_ext (idExpandR D F).hom_inv_id (Category.comp_id _))).trans
        (C.whiskerR.toFunctor.map_id _))
  have e : sideR (f := whiskerL D (rightOne F)) (f' := rightOne (hcomp D F)) (idExpandR D F).inv
      (𝟙 G.1) w ≫ (absorbMiddle (hcomp D F) G).1 ≫ (assocL D F (leftOne G)).1 =
        (assocM D (rightOne F) G).1 ≫ ((absorbMiddle F G).sideL (Tight.refl D)).1 := by
    refine eq_of_isEqUpTo (.trans ?_ ((isEqUpTo_of_agree this).trans (.symm ?_)))
    · exact isEqUpTo_glue (isEqUpTo_refl _) (isEqUpTo_glue (isEqUpTo_refl _) (isEqUpTo_refl _))
    · exact isEqUpTo_glue (isEqUpTo_refl _) (isEqUpTo_refl _)
  rw [← e, reassoc_of% h]

end

/-! ### The isomorphisms of the 2-unitors -/

section

variable (D : HomBicategory C a b) (F : HomBicategory C b c) (G : HomBicategory C c d)

/-- The left unitor of `D`, beside `F`, and the left unitor of the composite. -/
def leftCore : (beside (leftOne D) (𝟙 F)).1 ≅ (leftOne (hcomp D F)).1 :=
  toCellIso (besideId (leftOne D) F) ≪≫ idExpandL D F

/-- The right unitor of `D`, beside `F`, and the left unitor of `F`, beside `D`. -/
def middleCore : (beside (rightOne D) (𝟙 F)).1 ≅ (beside (𝟙 D) (leftOne F)).1 :=
  toCellIso (besideId (rightOne D) F) ≪≫ flip D F ≪≫ toCellIso (idBeside D (leftOne F)).symm

/-- The right unitor of the composite and the right unitor of `F`, beside `D`. -/
def rightCore : (rightOne (hcomp D F)).1 ≅ (beside (𝟙 D) (rightOne F)).1 :=
  idExpandR D F ≪≫ toCellIso (idBeside D (rightOne F)).symm

/-- It is a square over an associator and an identity. -/
def leftSquare : Square (assocTight (idOne C a) D F) (Tight.refl (hcomp D F))
    (beside (leftOne D) (𝟙 F)) (leftOne (hcomp D F)) :=
  ⟨(leftCore D F).hom, ((isOver_val (besideId (leftOne D) F).hom).comp (absorbLeft D F).2).congr
    (Category.id_comp _) (Category.id_comp _)⟩

/-- It is a square over an associator and an identity. -/
def middleSquare : Square (assocTight D (idOne C b) F) (Tight.refl (hcomp D F))
    (beside (rightOne D) (𝟙 F)) (beside (𝟙 D) (leftOne F)) :=
  ⟨(middleCore D F).hom, ((isOver_val (besideId (rightOne D) F).hom).comp
    ((absorbMiddle D F).2.comp (isOver_val (idBeside D (leftOne F)).inv))).congr
      ((Category.id_comp _).trans (Category.comp_id _))
      ((Category.id_comp _).trans (Category.comp_id _))⟩

/-- It is a square over an associator and an identity. -/
def rightSquare : Square (assocTight D F (idOne C c)) (Tight.refl (hcomp D F))
    (rightOne (hcomp D F)) (beside (𝟙 D) (rightOne F)) :=
  ⟨(rightCore D F).hom, ((absorbRight D F).2.comp
    (isOver_val (idBeside D (rightOne F)).inv)).congr (Category.comp_id _) (Category.comp_id _)⟩

/-- The identities beside the unitor may be removed. -/
theorem corresponds_leftSquare : Corresponds (leftSquare D F).1 (absorbLeft D F).1
    (besideId (leftOne D) F).hom (𝟙 _) :=
  (Category.comp_id _).symm

/-- The identities beside the unitors may be removed. -/
theorem corresponds_middleSquare : Corresponds (middleSquare D F).1 (absorbMiddle D F).1
    (besideId (rightOne D) F).hom (idBeside D (leftOne F)).hom := by
  show (toCellIso (besideId (rightOne D) F)).hom ≫ _ = ((toCellIso (besideId (rightOne D) F)).hom ≫
    (flip D F).hom ≫ (toCellIso (idBeside D (leftOne F))).inv) ≫
      (toCellIso (idBeside D (leftOne F))).hom
  simp [absorbMiddle]

/-- The identities beside the unitor may be removed. -/
theorem corresponds_rightSquare : Corresponds (rightSquare D F).1 (absorbRight D F).1 (𝟙 _)
    (idBeside D (rightOne F)).hom := by
  show 𝟙 _ ≫ _ = ((idExpandR D F).hom ≫ (toCellIso (idBeside D (rightOne F))).inv) ≫
    (toCellIso (idBeside D (rightOne F))).hom
  simp [absorbRight]

/-- The comparison of two identities side by side with an identity. -/
def besideOne : beside (𝟙 D) (𝟙 F) ≅ 𝟙 (hcomp D F) :=
  (composition C a b c).mapId (D, F)

/-- It removes the identity on the left first. -/
theorem besideOne_hom : (besideOne D F).hom = (idBeside D (𝟙 F)).hom ≫ (expandL D F).hom :=
  (Category.assoc _ _ _).symm

/-- 3-morphisms side by side, as morphisms of 2-cells. -/
theorem besideOver_val {D D' : HomBicategory C a b} {F F' : HomBicategory C b c} {f f' : D ⟶ D'}
    {g g' : F ⟶ F'} (x : f ⟶ f') (y : g ⟶ g') :
    besideOver (φ := Tight.refl D) (ψ := Tight.refl D') (θ := Tight.refl F) (χ := Tight.refl F')
      (isOver_val x) (isOver_val y) = (besideMap x y).1 := by
  have k := Corresponds.besideMap (p := x.1) (p₁ := 𝟙 f'.1) (q := y.1) (q₁ := 𝟙 g'.1) (x := x)
    (y := 𝟙 f') (x' := y) (y' := 𝟙 g') rfl rfl (isOver_val x) (isOver_refl_id f') (isOver_val y)
    (isOver_refl_id g')
  rw [Corresponds, besideOver_id, besideMap.eq_def (𝟙 f'), whiskerRMap_id, whiskerLMap_id,
    id_whiskerRight, whiskerLeft_id, Category.comp_id, Category.comp_id] at k
  exact (k.trans (Category.comp_id _)).symm

/-- The first unit axiom, for squares. -/
theorem square_prism_left :
    ((middleSquare D F).beside (Square.refl (𝟙 G))).1 ≫ (assocBeside (𝟙 D) (leftOne F) (𝟙 G)).1 ≫
        ((Square.refl (𝟙 D)).beside (leftSquare F G)).1 =
      (assocBeside (rightOne D) (𝟙 F) (𝟙 G)).1 ≫
        (besideMap (𝟙 (rightOne D)) (besideOne F G).hom).1 ≫ (middleSquare D (hcomp F G)).1 := by
  have l := (((middleSquare D F).besideId G).comp (Square.whiskerRMap (q := absorbMiddle D F)
    (corresponds_middleSquare D F) (Tight.refl G))).trans
      ((corresponds_assocCell_middle D (leftOne F) G).trans
        ((((leftSquare F G).idBeside D).comp (Square.whiskerLMap (p := leftSquare F G)
          (q := absorbLeft F G) (Tight.refl D) (corresponds_leftSquare F G))).congr rfl rfl
            (idBeside_naturality D (besideId (leftOne F) G).hom).symm))
  have r₂ : Corresponds (besideMap (𝟙 (rightOne D)) (besideOne F G).hom).1 (𝟙 _)
      (besideMap (𝟙 (rightOne D)) (besideId (𝟙 F) G).hom ≫
        besideMap (𝟙 (rightOne D)) (expandR F G).hom ≫ (besideId (rightOne D) (hcomp F G)).hom)
      (besideId (rightOne D) (hcomp F G)).hom := by
    have m : besideMap (𝟙 (rightOne D)) (besideId (𝟙 F) G).hom ≫
        besideMap (𝟙 (rightOne D)) (expandR F G).hom =
          besideMap (𝟙 (rightOne D)) (besideOne F G).hom := by
      rw [besideOne_hom, ← besideId_id]
      simp only [besideMap, whiskerRMap_id, id_whiskerRight, Category.id_comp, whiskerLMap_comp,
        whiskerLeft_comp]
    rw [← Category.assoc, m]
    exact Category.comp_id _
  have r := (corresponds_assocCell_left (rightOne D) F G).trans
    (r₂.trans (corresponds_middleSquare D (hcomp F G)))
  rw [← cancel_mono (toCellIso (idBeside D (leftOne (hcomp F G)))).hom]
  rw [Corresponds, whiskerLMap_id, Category.comp_id] at l
  rw [Category.id_comp] at r
  exact l.symm.trans ((congrArg _ (flip_assoc_left D F G)).trans r)

/-- The second unit axiom, for squares. -/
theorem square_prism_right :
    ((rightSquare D F).beside (Square.refl (𝟙 G))).1 ≫
        (assocBeside (𝟙 D) (rightOne F) (𝟙 G)).1 ≫
          ((Square.refl (𝟙 D)).beside (middleSquare F G)).1 =
      (middleSquare (hcomp D F) G).1 ≫ (besideMap (besideOne D F).inv (𝟙 (leftOne G))).1 ≫
        (assocBeside (𝟙 D) (𝟙 F) (leftOne G)).1 := by
  have l := (((rightSquare D F).besideId G).comp (Square.whiskerRMap (q := absorbRight D F)
    (corresponds_rightSquare D F) (Tight.refl G))).trans
      ((corresponds_assocCell_middle D (rightOne F) G).trans
        ((((middleSquare F G).idBeside D).comp (Square.whiskerLMap (p := middleSquare F G)
          (q := absorbMiddle F G) (Tight.refl D) (corresponds_middleSquare F G))).congr rfl rfl
            (idBeside_naturality D (besideId (rightOne F) G).hom).symm))
  have r₂ : Corresponds (besideMap (besideOne D F).inv (𝟙 (leftOne G))).1 (𝟙 _)
      (idBeside (hcomp D F) (leftOne G)).hom
      (besideMap ((idBeside D (𝟙 F)).hom ≫ (expandL D F).hom) (𝟙 (leftOne G)) ≫
        (idBeside (hcomp D F) (leftOne G)).hom) := by
    have m : besideMap (besideOne D F).inv (𝟙 (leftOne G)) ≫
        besideMap ((idBeside D (𝟙 F)).hom ≫ (expandL D F).hom) (𝟙 (leftOne G)) = 𝟙 _ := by
      have i := (besideOne D F).inv_hom_id
      rw [besideOne_hom] at i
      rw [besideMap, besideMap, whiskerLMap_id, whiskerLeft_id, whiskerLeft_id, Category.comp_id,
        Category.comp_id, ← comp_whiskerRight, ← whiskerRMap_comp, i, whiskerRMap_id,
        id_whiskerRight]
    refine (Category.comp_id _).trans ?_
    refine (congrArg Subtype.val ?_ : (idBeside (hcomp D F) (leftOne G)).hom.1 =
      (besideMap (besideOne D F).inv (𝟙 (leftOne G)) ≫
        besideMap ((idBeside D (𝟙 F)).hom ≫ (expandL D F).hom) (𝟙 (leftOne G)) ≫
          (idBeside (hcomp D F) (leftOne G)).hom).1)
    rw [← Category.assoc, m, Category.id_comp]
  have r := (corresponds_middleSquare (hcomp D F) G).trans
    (r₂.trans (corresponds_assocCell_right D F (leftOne G)))
  rw [← cancel_mono (toCellIso (idBeside D (beside (𝟙 F) (leftOne G)) ≪≫
    whiskerLIso D (idBeside F (leftOne G)))).hom]
  rw [Corresponds, whiskerRMap_id, Category.comp_id] at l
  rw [Category.id_comp] at r
  exact l.symm.trans ((congrArg _ (flip_assoc_right D F G)).trans r)

/-- Two isomorphisms of 2-cells side by side, over isomorphisms of 1-cells. -/
theorem exists_core_beside {D E D' E' : HomBicategory C a b} {F H F' H' : HomBicategory C b c}
    {f : D ⟶ E} {f' : D' ⟶ E'} {g : F ⟶ H} {g' : F' ⟶ H'} {φ : Tight D D'} {ψ : Tight E E'}
    {θ : Tight F F'} {χ : Tight H H'} (p : f.1 ≅ f'.1) (q : g.1 ≅ g'.1)
    (hp : IsOver φ.1.hom ψ.1.hom p.hom) (hq : IsOver θ.1.hom χ.1.hom q.hom) :
    ∃ r, Core.beside (some p) (some q) = some r ∧ r.hom = besideOver hp hq :=
  have w := (hp.right θ).trans (hq.1.map C.s₀.toFunctor).symm
  ⟨besideIso p q w, Core.beside_some p q w, besideIso_hom hp hq w⟩

/-- The first unit axiom, for the cores of the 2-unitors. -/
theorem core_prism_left :
    Core.trans (Core.beside (some (middleCore D F)) (some (Iso.refl (𝟙 G : G ⟶ G).1)))
        (Core.trans (some (assocCell (𝟙 D) (leftOne F) (𝟙 G)))
          (Core.beside (some (Iso.refl (𝟙 D : D ⟶ D).1)) (some (leftCore F G)))) =
      Core.trans (some (assocCell (rightOne D) (𝟙 F) (𝟙 G)))
        (Core.trans (Core.beside (some (Iso.refl (rightOne D).1))
          (some (toCellIso (besideOne F G)))) (some (middleCore D (hcomp F G)))) := by
  obtain ⟨p, e, h⟩ := exists_core_beside (middleCore D F) (Iso.refl _) (middleSquare D F).2
    (Square.refl (𝟙 G)).2
  obtain ⟨q, e', h'⟩ := exists_core_beside (Iso.refl _) (leftCore F G) (Square.refl (𝟙 D)).2
    (leftSquare F G).2
  obtain ⟨r, e'', h''⟩ := exists_core_beside (θ := Tight.refl _) (χ := Tight.refl _) (Iso.refl _)
    (toCellIso (besideOne F G)) (Square.refl (rightOne D)).2 (isOver_val (besideOne F G).hom)
  rw [e, e', e'']
  refine congrArg some (Iso.ext ?_)
  refine Eq.trans ?_ ((square_prism_left D F G).trans ?_)
  · exact congrArg₂ (fun x y => x ≫ _ ≫ y) h h'
  · exact congrArg (_ ≫ · ≫ _) ((besideOver_val _ _).symm.trans h''.symm)

/-- The second unit axiom, for the cores of the 2-unitors. -/
theorem core_prism_right :
    Core.trans (Core.beside (some (rightCore D F)) (some (Iso.refl (𝟙 G : G ⟶ G).1)))
        (Core.trans (some (assocCell (𝟙 D) (rightOne F) (𝟙 G)))
          (Core.beside (some (Iso.refl (𝟙 D : D ⟶ D).1)) (some (middleCore F G)))) =
      Core.trans (some (middleCore (hcomp D F) G))
        (Core.trans (Core.beside (some (toCellIso (besideOne D F).symm))
          (some (Iso.refl (leftOne G).1))) (some (assocCell (𝟙 D) (𝟙 F) (leftOne G)))) := by
  obtain ⟨p, e, h⟩ := exists_core_beside (rightCore D F) (Iso.refl _) (rightSquare D F).2
    (Square.refl (𝟙 G)).2
  obtain ⟨q, e', h'⟩ := exists_core_beside (Iso.refl _) (middleCore F G) (Square.refl (𝟙 D)).2
    (middleSquare F G).2
  obtain ⟨r, e'', h''⟩ := exists_core_beside (φ := Tight.refl _) (ψ := Tight.refl _)
    (toCellIso (besideOne D F).symm) (Iso.refl _) (isOver_val (besideOne D F).inv)
    (Square.refl (leftOne G)).2
  rw [e, e', e'']
  refine congrArg some (Iso.ext ?_)
  refine Eq.trans ?_ ((square_prism_right D F G).trans ?_)
  · exact congrArg₂ (fun x y => x ≫ _ ≫ y) h h'
  · exact congrArg (_ ≫ · ≫ _) ((besideOver_val _ _).symm.trans h''.symm)

end

end StatementNotions.HomBicategory
