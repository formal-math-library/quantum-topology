/-
Laws of classes of 2-morphisms of a dicategory object.
-/
import Canon.StatementNotions.Dicategory.Companions
import Canon.StatementNotions.Dicategory.Identities
import Canon.StatementNotions.HomotopyOneCategory

/-!
# Laws of classes of 2-morphisms

Up to isomorphism, the 2-morphisms of a dicategory object satisfy the laws of a bicategory, with
the companions of the horizontal associator as associators.

## Main results

* `StatementNotions.HomBicategory.homMk_pentagon`, `StatementNotions.HomBicategory.homMk_triangle`:
  coherence of the associator.
* `StatementNotions.HomBicategory.isIso_homMk_leftOne`,
  `StatementNotions.HomBicategory.isIso_homMk_rightOne`: identities are absorbed invertibly.
-/

universe u v

open CategoryTheory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory FieldTheoryResults.Dicategory

namespace StatementNotions.HomBicategory

open CellClasses HomotopyOneCategory

variable {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K} {a b c d : C.C₀.carrier}

/-- Two 2-morphisms with the same ends are isomorphic when they are in one class. -/
theorem nonempty_iso_iff {D E : HomBicategory C a b} {h k : D ⟶ E} :
    Nonempty (h ≅ k) ↔ SameClass C.toCells h.1 k.1 := by
  let := TwoCell.category (C := C.toCells) D.1 E.1
  constructor
  · rintro ⟨e⟩
    exact ⟨⟨e.hom.1, e.inv.1, congrArg Subtype.val e.hom_inv_id,
      congrArg Subtype.val e.inv_hom_id⟩, e.hom.2⟩
  · rintro ⟨e, hs, ht⟩
    exact ⟨TwoCell.isoMk e rfl rfl hs ht⟩

/-- Equality of classes of 2-morphisms. -/
theorem homMk_eq_of_sameClass {D E : HomBicategory C a b} {h k : D ⟶ E}
    (w : SameClass C.toCells h.1 k.1) : homMk h = homMk k :=
  homMk_eq_iff.2 (nonempty_iso_iff.2 w)

/-! ### Companions -/

/-- The companion of an isomorphism is one. -/
theorem isCompanion_companion {D E : HomBicategory C a b} (φ : D.1 ≅ E.1)
    (hs : IsEqToHom (C.s₀.toFunctor.map φ.hom)) (ht : IsEqToHom (C.t₀.toFunctor.map φ.hom)) :
    IsCompanion C.toOperations φ.hom (companion φ hs ht).1 :=
  ⟨(Tight.chosen ⟨φ, hs, ht⟩).2.1, (Tight.chosen ⟨φ, hs, ht⟩).2.2⟩

/-- The companions of an isomorphism and of its inverse compose to an identity. -/
theorem homMk_companion_comp_symm {D E : HomBicategory C a b} (φ : D.1 ≅ E.1)
    (hs : IsEqToHom (C.s₀.toFunctor.map φ.hom)) (ht : IsEqToHom (C.t₀.toFunctor.map φ.hom))
    (hs' : IsEqToHom (C.s₀.toFunctor.map φ.symm.hom))
    (ht' : IsEqToHom (C.t₀.toFunctor.map φ.symm.hom)) :
    homMk (companion φ hs ht) ≫ homMk (companion φ.symm hs' ht') = 𝟙 _ :=
  homMk_eq_of_sameClass (((isCompanion_companion φ hs ht).compV
    (isCompanion_companion φ.symm hs' ht') _).sameClass (isCompanion_id _)
      (by simpa using isEqUpTo_refl _))

/-- The associator is a companion of the horizontal associator. -/
theorem isCompanion_assocOne (D : HomBicategory C a b) (F : HomBicategory C b c)
    (G : HomBicategory C c d) {D' F' G' : C.C₁.carrier} (hD : D.1 = D') (hF : F.1 = F')
    (hG : G.1 = G') (e : C.tgt₀ D' = C.src₀ F') (e' : C.tgt₀ F' = C.src₀ G') :
    IsCompanion C.toOperations (C.hassoc D' F' G' e e').hom (assocOne D F G).1 := by
  subst hD hF hG
  exact isCompanion_companion (D := hcomp (hcomp D F) G) (E := hcomp D (hcomp F G)) _
    (C.hassoc_source ..) (C.hassoc_target ..)

/-! ### Naturality of the associator -/

/-- The associator is natural in its last variable. -/
theorem homMk_whiskerL_assocOne (D : HomBicategory C a b) (F : HomBicategory C b c)
    {G G' : HomBicategory C c d} (h : G ⟶ G') :
    homMk (whiskerL (hcomp D F) h ≫ assocOne D F G') =
      homMk (assocOne D F G ≫ whiskerL D (whiskerL F h)) :=
  homMk_eq_of_sameClass ((joins_whiskerAssocL D.1 F.1 h.1 (composable D F) (composableL F h)
    (Operations.tgt_right (composableL F h)) (composableL (hcomp D F) h)
    (composableL D (whiskerL F h))).sameClass_square
      (isCompanion_assocOne D F G rfl rfl h.2.1.symm _ _)
      (isCompanion_assocOne D F G' rfl rfl h.2.2.symm _ _) _ _)

/-- The associator is natural in its first variable. -/
theorem homMk_whiskerR_assocOne {D D' : HomBicategory C a b} (h : D ⟶ D')
    (F : HomBicategory C b c) (G : HomBicategory C c d) :
    homMk (whiskerR (whiskerR h F) G ≫ assocOne D' F G) =
      homMk (assocOne D F G ≫ whiskerR h (hcomp F G)) :=
  homMk_eq_of_sameClass ((joins_whiskerAssocR h.1 F.1 G.1 (composableR h F) (composable F G)
    (Operations.tgt_left (composableR h F)) (composableR (whiskerR h F) G)
    (composableR h (hcomp F G))).sameClass_square
      (isCompanion_assocOne D F G h.2.1.symm rfl rfl _ _)
      (isCompanion_assocOne D' F G h.2.2.symm rfl rfl _ _) _ _)

/-- The associator is natural in its middle variable. -/
theorem homMk_whiskerM_assocOne (D : HomBicategory C a b) {F F' : HomBicategory C b c} (h : F ⟶ F')
    (G : HomBicategory C c d) :
    homMk (whiskerR (whiskerL D h) G ≫ assocOne D F' G) =
      homMk (assocOne D F G ≫ whiskerL D (whiskerR h G)) :=
  homMk_eq_of_sameClass ((joins_whiskerAssocM D.1 h.1 G.1 (composableL D h) (composableR h G)
    (Operations.tgt_right (composableL D h)) (Operations.tgt_left (composableR h G))
    (composableR (whiskerL D h) G) (composableL D (whiskerR h G))).sameClass_square
      (isCompanion_assocOne D F G rfl h.2.1.symm rfl _ _)
      (isCompanion_assocOne D F' G rfl h.2.2.symm rfl _ _) _ _)

/-! ### Identities -/

/-- Absorbing an identity on the left is natural. -/
theorem homMk_whiskerL_leftOne {D E : HomBicategory C a b} (h : D ⟶ E) :
    homMk (whiskerL (idOne C a) h ≫ leftOne E) = homMk (leftOne D ≫ h) := by
  obtain ⟨D, hD⟩ := D
  obtain ⟨E, hE⟩ := E
  obtain ⟨h, rfl : _ = D, rfl : _ = E⟩ := h
  exact homMk_eq_of_sameClass (sameClass_passL h a _ _ _)

/-- Absorbing an identity on the right is natural. -/
theorem homMk_whiskerR_rightOne {D E : HomBicategory C a b} (h : D ⟶ E) :
    homMk (whiskerR h (idOne C b) ≫ rightOne E) = homMk (rightOne D ≫ h) := by
  obtain ⟨D, hD⟩ := D
  obtain ⟨E, hE⟩ := E
  obtain ⟨h, rfl : _ = D, rfl : _ = E⟩ := h
  exact homMk_eq_of_sameClass
    (sameClass_passR h b (hD.2.trans (C.src₀_idCell₁ b).symm) _ _)

/-- Members of an invertible family of 2-cells are invertible up to isomorphism. -/
theorem isIso_homMk_of_isInvertibleFamily {D E : HomBicategory C a b} {u : C.C₁ ⟶ C.C₂}
    (hu : IsInvertibleFamily C.toTransformations u) (h : D ⟶ E) (x : C.C₁.carrier)
    (e : h.1 = u.toFunctor.obj x) : IsIso (homMk h) := by
  obtain ⟨h, hs, ht⟩ := h
  dsimp only at e
  subst e
  obtain ⟨l, e, e', hl, hl'⟩ := exists_inverse hu x
  exact ⟨homMk ⟨l, e.symm.trans ht, e'.trans hs⟩,
    homMk_eq_of_sameClass (hl.trans (SameClass.of_eq (congrArg C.id₂.toFunctor.obj hs))),
    homMk_eq_of_sameClass (hl'.trans (SameClass.of_eq (congrArg C.id₂.toFunctor.obj ht)))⟩

/-- An identity on the left is absorbed invertibly. -/
instance isIso_homMk_leftOne (D : HomBicategory C a b) : IsIso (homMk (leftOne D)) :=
  isIso_homMk_of_isInvertibleFamily C.leftId_invertible _ D.1 rfl

/-- An identity on the right is absorbed invertibly. -/
instance isIso_homMk_rightOne (D : HomBicategory C a b) : IsIso (homMk (rightOne D)) :=
  isIso_homMk_of_isInvertibleFamily C.rightId_invertible _ D.1 rfl

/-! ### Coherence -/

/-- The pentagon of the associator. -/
theorem homMk_pentagon {e : C.C₀.carrier} (D : HomBicategory C a b) (E : HomBicategory C b c)
    (F : HomBicategory C c d) (G : HomBicategory C d e) :
    homMk (whiskerR (assocOne D E F) G ≫ assocOne D (hcomp E F) G ≫ whiskerL D (assocOne E F G)) =
      homMk (assocOne (hcomp D E) F G ≫ assocOne D E (hcomp F G)) :=
  homMk_eq_of_sameClass (sameClass_pentagon C.pentagon.hassoc_pentagon (composable D E)
    (composable E F) (composable F G) (isCompanion_assocOne D E F rfl rfl rfl _ _)
    (isCompanion_assocOne D (hcomp E F) G rfl rfl rfl _ _)
    (isCompanion_assocOne E F G rfl rfl rfl _ _)
    (isCompanion_assocOne (hcomp D E) F G rfl rfl rfl _ _)
    (isCompanion_assocOne D E (hcomp F G) rfl rfl rfl _ _) (composableR (assocOne D E F) G) _ _ _ _)

/-- The triangle of the associator and the identities. -/
theorem homMk_triangle (D : HomBicategory C a b) (E : HomBicategory C b c) :
    homMk (assocOne D (idOne C b) E ≫ whiskerL D (leftOne E)) = homMk (whiskerR (rightOne D) E) :=
  homMk_eq_of_sameClass (sameClass_triangle D.1 E.1 (composable D (idOne C b))
    (composable (idOne C b) E) (isCompanion_assocOne D (idOne C b) E rfl rfl rfl _ _) _ _
    (composableR (rightOne D) E))

end StatementNotions.HomBicategory
