import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Exponential
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Invariance

/-!
# Composition with levelwise weak equivalences of injectively fibrant diagrams

A levelwise weak equivalence of injectively fibrant diagrams has an inverse up to homotopy, so
composition with it is a weak equivalence of mapping spaces. Hence restriction along the product
of a map with any diagram is a weak equivalence as soon as it is one for corepresentable diagrams.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits

universe u

namespace Canon.mapSpace

variable {J : Type} [SmallCategory J] {W X Y Y' Y'' Z : J ⥤ SSet.{u}}

/-- A homotopy of maps of diagrams gives homotopic maps of mapping spaces. -/
theorem isHomotopic_postcomp {P : J ⥤ SSet.{u}} {f g : Y ⟶ Y'}
    (G : Y ⋙ tensorRight (Δ[1] : SSet.{u}) ⟶ Y')
    (h₀ : ∀ j, SSet.ι₀ ≫ G.app j = f.app j) (h₁ : ∀ j, SSet.ι₁ ≫ G.app j = g.app j) :
    IsHomotopic (mapSpace.postcomp P f) (mapSpace.postcomp P g) := by
  let H : mapSpace P Y ⊗ Δ[1] ⟶ mapSpace P Y' :=
    { app := fun l ↦ ↾fun p ↦
        { app := fun j ↦
            CartesianMonoidalCategory.lift (p.1.app j) (CartesianMonoidalCategory.snd _ _ ≫
                SSet.yonedaEquiv.symm p.2) ≫ G.app j
          naturality := fun i j a ↦ by
            refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨x, u⟩ ↦ ?_
            refine (congrArg (fun y ↦ (G.app j).app m (y, (SSet.yonedaEquiv.symm p.2).app m u))
              (ConcreteCategory.congr_hom (NatTrans.congr_app (p.1.naturality a) m)
                ((x, u) : (P.obj i).obj m × _))).trans ?_
            exact ConcreteCategory.congr_hom (NatTrans.congr_app (G.naturality a) m)
              (((p.1.app i).app m (x, u), (SSet.yonedaEquiv.symm p.2).app m u) :
                (Y.obj i).obj m × _) }
      naturality := fun l l' a ↦ by
        refine ConcreteCategory.hom_ext _ _ fun ⟨φ, t⟩ ↦
          NatTrans.ext (funext fun j ↦ SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
        exact congrArg (fun s ↦ (G.app j).app m (_, s)) (ConcreteCategory.congr_hom
          (NatTrans.congr_app (SSet.yonedaEquiv_symm_naturality_left a.unop t) m) z.2).symm }
  refine IsHomotopic.of_homotopy H ?_ ?_ <;>
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun φ ↦
      NatTrans.ext (funext fun j ↦ SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (h₀ j) m) ((φ.app j).app m z)
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (h₁ j) m) ((φ.app j).app m z)

/-- Composition with maps in one component of a mapping space agree up to homotopy. -/
theorem isHomotopic_postcomp_of_π₀_eq (hY' : IsInjectivelyFibrant Y') {g g' : Y ⟶ Y'}
    (h : SSet.π₀.mk (ofHom g) = SSet.π₀.mk (ofHom g')) :
    IsHomotopic (postcomp W g) (postcomp W g') := by
  obtain ⟨G, h₀, h₁⟩ := exists_homotopy_of_π₀_eq hY' h
  exact isHomotopic_postcomp G h₀ h₁

/-- Composition of two maps is composition with their composite. -/
theorem postcomp_comp (W : J ⥤ SSet.{u}) (g : Y ⟶ Y') (h : Y' ⟶ Y'') :
    postcomp W (g ≫ h) = postcomp W g ≫ postcomp W h :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun φ ↦
    NatTrans.ext (funext fun j ↦ (Category.assoc (φ.app j) _ _).symm)

/-- Composition with an identity. -/
theorem postcomp_id (W Y : J ⥤ SSet.{u}) : postcomp W (𝟙 Y) = 𝟙 _ :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun φ ↦
    NatTrans.ext (funext fun j ↦ Category.comp_id (φ.app j))

/-- Composition with a levelwise weak equivalence of injectively fibrant diagrams is a weak
equivalence of mapping spaces. -/
theorem isWeakEquivalence_postcomp_of_levelwise {g : Y ⟶ Y'} (hg : IsLevelwiseWeakEquivalence g)
    (hY : IsInjectivelyFibrant Y) (hY' : IsInjectivelyFibrant Y') (W : J ⥤ SSet.{u}) :
    IsWeakEquivalence (postcomp W g) := by
  obtain ⟨h, h₁, h₂⟩ := exists_inverse_of_precomp g hY
    (isWeakEquivalence_precomp_of_levelwise hg hY) (isWeakEquivalence_precomp_of_levelwise hg hY')
  refine .of_isHomotopic (g := postcomp W h) ?_ ?_
  · rw [← postcomp_comp, ← postcomp_id]
    exact isHomotopic_postcomp_of_π₀_eq hY h₁
  · rw [← postcomp_comp, ← postcomp_id]
    exact isHomotopic_postcomp_of_π₀_eq hY' h₂

/-- Evaluation at an index respects composition. -/
theorem postcomp_evalUliftCorep (j : J) (g : Y ⟶ Y') :
    postcomp (uliftCorep j) g ≫ (evalUliftCorep j Y').hom = (evalUliftCorep j Y).hom ≫ g.app j :=
  rfl

/-- Evaluation at an index respects composition, at the universe of the index category. -/
theorem postcomp_evalCorep {Y Y' : J ⥤ SSet.{0}} (j : J) (g : Y ⟶ Y') :
    postcomp (corep j) g ≫ (evalCorep j Y').hom = (evalCorep j Y).hom ≫ g.app j :=
  rfl

attribute [local instance] Functor.functorCategoryMonoidalClosed

/-- Composition with the restriction of exponentials corresponds to restriction along the
product. -/
theorem diagramExpIso_postcomp (m : X ⟶ Y) (W Z : J ⥤ SSet.{u}) :
    postcomp W ((MonoidalClosed.pre m).app Z) ≫ (diagramExpIso X W Z).hom =
      (diagramExpIso Y W Z).hom ≫ precomp (m ▷ W) Z := by
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun φ ↦ ?_
  refine (congrArg (fun t ↦ (tensorAssocIso X W (SSet.stdSimplex.obj l.unop)).hom ≫ t)
    (uncurry_pre_app Z φ m)).trans ?_
  refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ _) ?_) (Category.assoc _ _ _))
  exact NatTrans.ext (funext fun j ↦ (associator_naturality_left _ _ _).symm)

/-- Composition with the restriction of exponentials is a weak equivalence exactly when
restriction along the product is one. -/
theorem isWeakEquivalence_postcomp_pre_iff (m : X ⟶ Y) (W Z : J ⥤ SSet.{u}) :
    IsWeakEquivalence (postcomp W ((MonoidalClosed.pre m).app Z)) ↔
      IsWeakEquivalence (precomp (m ▷ W) Z) := by
  rw [← IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_isIso (diagramExpIso X W Z).hom),
    diagramExpIso_postcomp,
    IsWeakEquivalence.comp_iff_right (IsWeakEquivalence.of_isIso (diagramExpIso Y W Z).hom)]

/-- The restriction of exponentials is a weak equivalence at an index exactly when restriction
along the product with the diagram it corepresents is one. -/
theorem isWeakEquivalence_pre_app_iff (m : X ⟶ Y) (Z : J ⥤ SSet.{u}) (j : J) :
    IsWeakEquivalence (((MonoidalClosed.pre m).app Z).app j) ↔
      IsWeakEquivalence (precomp (m ▷ uliftCorep j) Z) := by
  rw [← IsWeakEquivalence.comp_iff_right
    (IsWeakEquivalence.of_isIso (evalUliftCorep j (diagramExp Y Z)).hom), ← postcomp_evalUliftCorep,
    IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_isIso _),
    isWeakEquivalence_postcomp_pre_iff]

/-- Restriction along the product of a map with a diagram is a weak equivalence into an
injectively fibrant diagram as soon as it is one for corepresentable diagrams. -/
theorem isWeakEquivalence_precomp_whiskerRight (hZ : IsInjectivelyFibrant Z) {m : X ⟶ Y}
    (h : ∀ j, IsWeakEquivalence (precomp (m ▷ uliftCorep j) Z)) (W : J ⥤ SSet.{u}) :
    IsWeakEquivalence (precomp (m ▷ W) Z) :=
  (isWeakEquivalence_postcomp_pre_iff m W Z).1 (isWeakEquivalence_postcomp_of_levelwise
    (fun j ↦ (isWeakEquivalence_pre_app_iff m Z j).2 (h j))
    (isInjectivelyFibrant_diagramExp Y hZ) (isInjectivelyFibrant_diagramExp X hZ) W)

/-- At the universe of the index category either corepresented diagram may be used. -/
theorem isWeakEquivalence_precomp_whiskerRight_corep_iff {X Y : J ⥤ SSet.{0}} (m : X ⟶ Y)
    (Z : J ⥤ SSet.{0}) (j : J) :
    IsWeakEquivalence (precomp (m ▷ uliftCorep j) Z) ↔
      IsWeakEquivalence (precomp (m ▷ corep j) Z) := by
  have hi : ∀ W : J ⥤ SSet.{0}, IsIso (precomp (W ◁ (corepIso j).hom) Z) := fun W ↦
    ⟨precomp (W ◁ (corepIso j).inv) Z,
      by rw [← precomp_comp, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, precomp_id],
      by rw [← precomp_comp, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, precomp_id]⟩
  have := hi X
  have := hi Y
  rw [← IsWeakEquivalence.comp_iff_left
      (IsWeakEquivalence.of_isIso (precomp (X ◁ (corepIso j).hom) Z)),
    ← precomp_comp, whisker_exchange, precomp_comp,
    IsWeakEquivalence.comp_iff_right (IsWeakEquivalence.of_isIso _)]

end Canon.mapSpace
