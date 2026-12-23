/-
The laws of the 2-unitors of a dicategory object at one 2-morphism.
-/
import Canon.Lemmas.StatementNotions.Dicategory.Tricategory.AssociatorValues
import Canon.Lemmas.StatementNotions.Dicategory.Tricategory.CompositionSquares
import Canon.Lemmas.StatementNotions.Dicategory.Tricategory.SideCells
import Canon.Lemmas.StatementNotions.Tricategory.SideCells

/-!
# The laws of the 2-unitors

A 2-unitor of a dicategory object compares 2-morphisms from a composite of two 1-morphisms with an
identity. It commutes with a 2-morphism in place of the first 1-morphism and with a 2-morphism in
place of the second. Each of the six laws is an axiom of a dicategory object.

## Main definitions

* `StatementNotions.HomBicategory.assocNatR`, `StatementNotions.HomBicategory.assocNatM`,
  `StatementNotions.HomBicategory.assocNatL`: the squares of the associator at one 2-morphism.

## Main results

* `StatementNotions.HomBicategory.commutes_leftSide_whiskerR`,
  `StatementNotions.HomBicategory.commutes_leftSide_whiskerL`: the laws of the left 2-unitor.
* `StatementNotions.HomBicategory.commutes_middleSide_whiskerR`,
  `StatementNotions.HomBicategory.commutes_middleSide_whiskerL`: the laws of the middle 2-unitor.
* `StatementNotions.HomBicategory.commutes_rightSide_whiskerR`,
  `StatementNotions.HomBicategory.commutes_rightSide_whiskerL`: the laws of the right 2-unitor.
-/

universe u v

noncomputable section

open CategoryTheory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory FieldTheoryResults.Dicategory
open CategoryTheory.Bicategory hiding pasteNat idNat
open AlgebraicTricategory (pasteNat)

namespace StatementNotions.HomBicategory

variable {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K} {a b c d : ZeroCell C}

/-- An isomorphism of 2-morphisms is a square on the isomorphism of 2-cells. -/
theorem isTwoCell_some {D E : HomBicategory C a b} {f g : D ⟶ E} (e : f ≅ g) :
    (companions C a b).IsTwoCell e (some (toCellIso e)) := by
  have h : IsOver (Tight.refl D).1.hom (Tight.refl E).1.hom (toCellIso e).hom := isOver_val e.hom
  refine ⟨⟨rfl, h⟩, ?_⟩
  have k := companionCell_naturality (p := Iso.refl f.1) (p' := toCellIso e) (x := 𝟙 f)
    (y := e.hom) (isOver_id f) h rfl
  rw [id_whiskerRight, Category.id_comp] at k
  show ((ρ_ f).hom ≫ e.hom ≫ (λ_ g).inv) ≫ (companionUnit D).hom ▷ g =
    f ◁ (companionUnit E).hom ≫ (companionCell (Tight.refl D) (Tight.refl E) (toCellIso e) h).hom
  have k' := companionCell_id f
  rw [k, reassoc_of% k', ← whisker_exchange]
  simp [Bicategory.idNat]

section

variable {X X' Y Y' Z Z' : HomBicategory C a b} {f : X ⟶ Y} {g : X' ⟶ Y'} {h : Z ⟶ Z'} {k : X ⟶ Z}
  {k' : Y ⟶ Z'} {l : X' ⟶ Z} {l' : Y' ⟶ Z'} {φ : Tight X X'} {ψ : Tight Y Y'} {m : f.1 ≅ g.1}
  {p : k.1 ≅ l.1} {p' : k'.1 ≅ l'.1}

/-- The 3-morphism of a square whose right side is an identity is the one of the companions. -/
theorem sideCell_eq_sideIso (h : IsOver φ.1.hom (𝟙 Z.1) p.hom) :
    sideCell φ p h = (companions C a b).sideIso (φ := φ) (p := some p) ⟨rfl, h⟩ := by
  ext
  apply Subtype.ext
  show _ = (toCellIso (ρ_ k)).inv ≫ (companionBelow k (Tight.refl Z)).hom ≫
    (companionBelow k (Tight.refl Z)).inv ≫ ((toCellIso (ρ_ k)).hom ≫ (toCellIso (λ_ k)).inv) ≫ _
  rw [Iso.hom_inv_id_assoc, Category.assoc, Iso.inv_hom_id_assoc]
  rfl

/-- The law of a modification for squares whose right sides are identities, from an equation between
isomorphisms of 2-cells. -/
theorem commutes_sideCell (hm : IsOver φ.1.hom ψ.1.hom m.hom) (hp : IsOver φ.1.hom (𝟙 Z.1) p.hom)
    (hp' : IsOver ψ.1.hom (𝟙 Z'.1) p'.hom) {e : g ≫ l' ≅ l ≫ h} {n : f ≫ k' ≅ k ≫ h}
    (w : (stackIso m p' (hm.composable hp')).hom ≫ e.hom.1 =
      n.hom.1 ≫ (stackIso p (Iso.refl h.1) (hp.composable (isOver_id h))).hom) :
    Commutes n (pasteNat (companionCell φ ψ m hm) e) (sideCell φ p hp) (sideCell ψ p' hp') := by
  rw [sideCell_eq_sideIso, sideCell_eq_sideIso]
  refine Companions.commutes_sideIso (K := companions C a b) (m := some m) (φ := φ) (ψ := ψ)
    ⟨rfl, hm⟩ _ _ (isTwoCell_some e) (isTwoCell_some n) ?_
  show Core.trans (Core.stack (some m) (some p')) (some (toCellIso e)) =
    Core.trans (some (toCellIso n)) (Core.stack (some p) (some (Iso.refl h.1)))
  rw [Core.stack_some _ _ (hm.composable hp'), Core.stack_some _ _ (hp.composable (isOver_id h))]
  exact congrArg some (Iso.ext w)

end

variable {D D' : HomBicategory C a b} {F F' : HomBicategory C b c} {G G' : HomBicategory C c d}

/-- The square of the associator at a 2-morphism with two 1-morphisms on its right. -/
def assocNatR (h : D ⟶ D') (F : HomBicategory C b c) (G : HomBicategory C c d) :
    whiskerR (whiskerR h F) G ≫ assocOne D' F G ≅ assocOne D F G ≫ whiskerR h (hcomp F G) :=
  companionCell (assocTight D F G) (assocTight D' F G) (whiskerAssocR h F G)
    (isOver_whiskerAssocR h F G)

/-- The square of the associator at a 2-morphism between two 1-morphisms. -/
def assocNatM (D : HomBicategory C a b) (h : F ⟶ F') (G : HomBicategory C c d) :
    whiskerR (whiskerL D h) G ≫ assocOne D F' G ≅ assocOne D F G ≫ whiskerL D (whiskerR h G) :=
  companionCell (assocTight D F G) (assocTight D F' G) (whiskerAssocM D h G)
    (isOver_whiskerAssocM D h G)

/-- The square of the associator at a 2-morphism with two 1-morphisms on its left. -/
def assocNatL (D : HomBicategory C a b) (F : HomBicategory C b c) (h : G ⟶ G') :
    whiskerL (hcomp D F) h ≫ assocOne D F G' ≅ assocOne D F G ≫ whiskerL D (whiskerL F h) :=
  companionCell (assocTight D F G) (assocTight D F G') (whiskerAssocL D F h)
    (isOver_whiskerAssocL D F h)

/-- The left 2-unitor commutes with a 2-morphism in place of the first 1-morphism. -/
theorem commutes_leftSide_whiskerR (f : D ⟶ D') (F : HomBicategory C b c) :
    Commutes (whiskerRNat (passLeft f) F)
      (pasteNat (assocNatM (idOne C a) f F) (passLeft (whiskerR f F))) (leftSide D F)
      (leftSide D' F) := by
  have := C.switchIdentity.passL_whiskerR f.1 F.1 (composableR f F)
  have e : (idOne C a).1 = C.idCell₁ (C.src₀ (C.src₁ f.1)) :=
    congrArg C.idCell₁ (D.2.1.symm.trans (congrArg C.src₀ f.2.1.symm))
  refine commutes_sideCell (isOver_whiskerAssocM _ f F) (isOver_idExpandL D F)
    (isOver_idExpandL D' F) ?_
  show _ = ((toCellIso (dewhiskerR (whiskerL (idOne C a) f) (leftOne D') F)).inv ≫
    (whiskerRMap (passLeft f).hom F).1 ≫ (dewhiskerR (leftOne D) f F).hom.1) ≫ _
  rw [Category.assoc, Iso.eq_inv_comp]
  refine eq_of_isEqUpTo (.trans ?_ ((isEqUpTo_of_agree this).symm.trans (.symm ?_)))
  · refine isEqUpTo_glue (isEqUpTo_dewhiskerR _ _ _ (whiskerL_val _ _ e)
      (congrArg C.leftIdCell f.2.2.symm) rfl) ?_
    refine isEqUpTo_glue ?_ (isEqUpTo_passLeft (whiskerR f F) rfl)
    exact isEqUpTo_stackIso (isEqUpTo_whiskerAssocM _ _ _ e rfl rfl)
      (isEqUpTo_idExpandL _ _ f.2.2.symm rfl)
  · rw [Category.assoc]
    refine isEqUpTo_glue (isEqUpTo_whiskerRMap F (isEqUpTo_passLeft f rfl) rfl) ?_
    refine isEqUpTo_glue
      (isEqUpTo_dewhiskerR _ _ _ (congrArg C.leftIdCell f.2.1.symm) rfl rfl) ?_
    exact isEqUpTo_stackIso (isEqUpTo_idExpandL _ _ f.2.1.symm rfl) (isEqUpTo_refl _)

/-- The left 2-unitor commutes with a 2-morphism in place of the second 1-morphism. -/
theorem commutes_leftSide_whiskerL (D : HomBicategory C a b) (k : F ⟶ F') :
    Commutes (switch (leftOne D) k).symm
      (pasteNat (assocNatL (idOne C a) D k) (passLeft (whiskerL D k))) (leftSide D F)
      (leftSide D F') := by
  have := C.switchIdentity.switch_passL D.1 k.1 (composableL D k)
  have e : (idOne C a).1 = C.idCell₁ (C.src₀ D.1) := congrArg C.idCell₁ D.2.1.symm
  refine commutes_sideCell (isOver_whiskerAssocL _ D k) (isOver_idExpandL D F)
    (isOver_idExpandL D F') ?_
  show _ = (toCellIso (switch (leftOne D) k)).inv ≫ _
  rw [Iso.eq_inv_comp]
  refine eq_of_isEqUpTo (.trans ?_ ((isEqUpTo_of_agree this).trans (.symm ?_)))
  · refine isEqUpTo_glue (isEqUpTo_switch _ _ rfl rfl) ?_
    refine isEqUpTo_glue ?_ (isEqUpTo_passLeft (whiskerL D k) rfl)
    exact isEqUpTo_stackIso (isEqUpTo_whiskerAssocL _ _ _ e rfl rfl)
      (isEqUpTo_idExpandL _ _ rfl k.2.2.symm)
  · exact isEqUpTo_stackIso (isEqUpTo_idExpandL _ _ rfl k.2.1.symm) (isEqUpTo_refl _)

/-- The middle 2-unitor commutes with a 2-morphism in place of the first 1-morphism. -/
theorem commutes_middleSide_whiskerR (f : D ⟶ D') (F : HomBicategory C b c) :
    Commutes (whiskerRNat (passRight f) F)
      (pasteNat (assocNatR f (idOne C b) F) (switch f (leftOne F))) (middleSide D F)
      (middleSide D' F) := by
  have := C.switchIdentity.switch_leftId f.1 F.1 (composableR f F)
  have e : (idOne C b).1 = C.idCell₁ (C.src₀ F.1) := congrArg C.idCell₁ F.2.1.symm
  refine commutes_sideCell (isOver_whiskerAssocR f _ F) (isOver_flip D F) (isOver_flip D' F) ?_
  rw [← Iso.eq_inv_comp]
  refine eq_of_isEqUpTo (.trans (isEqUpTo_switch f (leftOne F) rfl rfl)
    ((isEqUpTo_of_agree this).symm.trans (.symm ?_)))
  refine isEqUpTo_glue ?_ (.trans (isEqUpTo_of_eq (Category.assoc _ _ _)) (isEqUpTo_glue ?_
    (.trans (isEqUpTo_of_eq (Category.assoc _ _ _)) (isEqUpTo_glue ?_ (isEqUpTo_glue ?_ ?_)))))
  · exact isEqUpTo_stackIso_inv (IsEqUpTo.isoInv (i := whiskerAssocR f (idOne C b) F)
      (isEqUpTo_whiskerAssocR _ _ _ rfl e rfl)) (IsEqUpTo.isoInv (i := flip D' F)
        (isEqUpTo_flip _ _ f.2.2.symm rfl))
  · exact IsEqUpTo.isoInv (i := toCellIso (dewhiskerR (whiskerR f (idOne C b)) (rightOne D') F))
      (isEqUpTo_dewhiskerR _ _ _ (whiskerR_val _ _ e) (congrArg C.rightIdCell f.2.2.symm) rfl)
  · exact isEqUpTo_whiskerRMap F (isEqUpTo_passRight f rfl) rfl
  · exact isEqUpTo_dewhiskerR _ _ _ (congrArg C.rightIdCell f.2.1.symm) rfl rfl
  · exact isEqUpTo_stackIso (isEqUpTo_flip _ _ f.2.1.symm rfl) (isEqUpTo_refl _)

/-- The middle 2-unitor commutes with a 2-morphism in place of the second 1-morphism. -/
theorem commutes_middleSide_whiskerL (D : HomBicategory C a b) (k : F ⟶ F') :
    Commutes (switch (rightOne D) k).symm
      (pasteNat (assocNatL D (idOne C b) k) (whiskerLNat D (passLeft k))) (middleSide D F)
      (middleSide D F') := by
  have := C.switchIdentity.switch_rightId D.1 k.1 (composableL D k)
  have e : (idOne C b).1 = C.idCell₁ (C.tgt₀ D.1) := congrArg C.idCell₁ D.2.2.symm
  refine commutes_sideCell (isOver_whiskerAssocL D _ k) (isOver_flip D F) (isOver_flip D F') ?_
  show _ ≫ (toCellIso (whiskerLNat D (passLeft k))).hom =
    (toCellIso (switch (rightOne D) k)).inv ≫ _
  rw [Iso.eq_inv_comp, ← Category.assoc, ← Iso.eq_comp_inv, ← Iso.eq_comp_inv, Category.assoc]
  refine eq_of_isEqUpTo (.trans (isEqUpTo_switch (rightOne D) k rfl rfl)
    ((isEqUpTo_of_agree this).symm.trans (.symm ?_)))
  refine isEqUpTo_glue ?_ (.trans (isEqUpTo_of_eq (Category.assoc _ _ _)) (.trans
    (isEqUpTo_of_eq (Category.assoc _ _ _)) (isEqUpTo_glue ?_ (isEqUpTo_glue ?_
      (isEqUpTo_glue ?_ ?_)))))
  · exact isEqUpTo_stackIso (isEqUpTo_flip _ _ rfl k.2.1.symm) (isEqUpTo_refl _)
  · exact IsEqUpTo.isoInv (i := toCellIso (dewhiskerL D (leftOne F) k))
      (isEqUpTo_dewhiskerL _ _ _ rfl (congrArg C.leftIdCell k.2.1.symm) rfl)
  · exact isEqUpTo_whiskerLMap D (IsEqUpTo.isoInv (i := toCellIso (passLeft k))
      (isEqUpTo_passLeft k rfl)) rfl
  · exact isEqUpTo_dewhiskerL _ _ _ rfl (whiskerL_val _ _ e) (congrArg C.leftIdCell k.2.2.symm)
  · exact isEqUpTo_stackIso_inv (IsEqUpTo.isoInv (i := whiskerAssocL D (idOne C b) k)
      (isEqUpTo_whiskerAssocL _ _ _ rfl e rfl)) (IsEqUpTo.isoInv (i := flip D F')
        (isEqUpTo_flip _ _ rfl k.2.2.symm))

/-- The right 2-unitor commutes with a 2-morphism in place of the first 1-morphism. -/
theorem commutes_rightSide_whiskerR (f : D ⟶ D') (F : HomBicategory C b c) :
    Commutes (passRight (whiskerR f F))
      (pasteNat (assocNatR f F (idOne C c)) (switch f (rightOne F))) (rightSide D F)
      (rightSide D' F) := by
  have := C.switchIdentity.switch_passR f.1 F.1 (composableR f F)
  have e : (idOne C c).1 = C.idCell₁ (C.tgt₀ F.1) := congrArg C.idCell₁ F.2.2.symm
  refine commutes_sideCell (isOver_whiskerAssocR f F _) (isOver_idExpandR D F)
    (isOver_idExpandR D' F) ?_
  rw [← Iso.eq_inv_comp, ← Category.assoc, ← Iso.comp_inv_eq]
  refine eq_of_isEqUpTo (.trans ?_ ((isEqUpTo_of_agree this).trans (.symm ?_)))
  · exact isEqUpTo_glue (isEqUpTo_switch f (rightOne F) rfl rfl) (isEqUpTo_stackIso_inv
      (isEqUpTo_idExpandR_inv _ _ f.2.1.symm rfl) (isEqUpTo_refl _))
  · exact isEqUpTo_glue (isEqUpTo_stackIso_inv (IsEqUpTo.isoInv (i := whiskerAssocR f F (idOne C c))
      (isEqUpTo_whiskerAssocR _ _ _ rfl rfl e)) (isEqUpTo_idExpandR_inv _ _ f.2.2.symm rfl))
        (isEqUpTo_passRight (whiskerR f F) rfl)

/-- The right 2-unitor commutes with a 2-morphism in place of the second 1-morphism. -/
theorem commutes_rightSide_whiskerL (D : HomBicategory C a b) (k : F ⟶ F') :
    Commutes (passRight (whiskerL D k))
      (pasteNat (assocNatM D k (idOne C c)) (whiskerLNat D (passRight k))) (rightSide D F)
      (rightSide D F') := by
  have := C.switchIdentity.passR_whiskerL D.1 k.1 (composableL D k)
  have e : (idOne C c).1 = C.idCell₁ (C.tgt₀ (C.src₁ k.1)) :=
    congrArg C.idCell₁ (F.2.2.symm.trans (congrArg C.tgt₀ k.2.1.symm))
  refine commutes_sideCell (isOver_whiskerAssocM D k _) (isOver_idExpandR D F)
    (isOver_idExpandR D F') ?_
  rw [← Iso.eq_inv_comp, ← Category.assoc, ← Iso.comp_inv_eq]
  show ((toCellIso (dewhiskerL D (whiskerR k (idOne C c)) (rightOne F'))).inv ≫
    (whiskerLMap D (passRight k).hom).1 ≫ (dewhiskerL D (rightOne F) k).hom.1) ≫ _ = _
  rw [Category.assoc, Iso.inv_comp_eq]
  refine eq_of_isEqUpTo (.trans ?_ ((isEqUpTo_of_agree this).trans (.symm ?_)))
  · refine .trans (isEqUpTo_of_eq (Category.assoc _ _ _)) (isEqUpTo_glue
      (isEqUpTo_whiskerLMap D (isEqUpTo_passRight k rfl) rfl) ?_)
    refine isEqUpTo_glue
      (isEqUpTo_dewhiskerL _ _ _ rfl (congrArg C.rightIdCell k.2.1.symm) rfl) ?_
    exact isEqUpTo_stackIso_inv (isEqUpTo_idExpandR_inv _ _ rfl k.2.1.symm) (isEqUpTo_refl _)
  · refine isEqUpTo_glue
      (isEqUpTo_dewhiskerL _ _ _ rfl (whiskerR_val _ _ e) (congrArg C.rightIdCell k.2.2.symm)) ?_
    refine isEqUpTo_glue ?_ (isEqUpTo_passRight (whiskerL D k) rfl)
    exact isEqUpTo_stackIso_inv (IsEqUpTo.isoInv (i := whiskerAssocM D k (idOne C c))
      (isEqUpTo_whiskerAssocM _ _ _ rfl rfl e)) (isEqUpTo_idExpandR_inv _ _ rfl k.2.2.symm)

end StatementNotions.HomBicategory
