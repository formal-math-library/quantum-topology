import Canon.Lemmas.HigherFusion.Ribbon.Proofs.RigidBraidedNerve
import Canon.Lemmas.HigherFusion.Ribbon.Proofs.SectionNerve
import Canon.Lemmas.Supplements.CobordismAction.Proofs.CellSections

/-!
# Families of graphical calculi are classified by their cells

Let a space `X` have a map to the ∞-groupoid `Brd` of graphical calculi that comes from one diagram
on the boxes with a simplex of `X`.  If this diagram has on cells the values of a functor from the
simplices of `X` to rigid braided categories, then the map is the nerve of this functor, up to
homotopy and the equivalence of `Brd` with the nerve of the category of rigid braided categories.

## Main result

* `Supplements.exists_classifying_brd`
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherFusion CobordismLurie
open CobordismGeneral.FirstVertex (firstVertex firstVertex_naturality isWeakEquivalence_firstVertex)

noncomputable section

namespace Supplements

/-- The simplices of a lifted space are those of the space. -/
def lowerElements (X : SSet.{0}) : (liftSSet.{1} X).Elements ⥤ X.Elements where
  obj x := ⟨x.1, ULift.down x.2⟩
  map f := ⟨f.1, congrArg ULift.down f.2⟩

/-- A square of functors that commutes up to natural transformations gives one of nerves that
commutes up to homotopy. -/
theorem mk_nerveMap_comp_eq {A B C D E : Type 1} [Category.{0} A] [Category.{0} B] [Category.{0} C]
    [Category.{0} D] [Category.{0} E] {T : A ⥤ B} {b : B ⥤ E} {P : A ⥤ C} {c : C ⥤ D} {d : D ⥤ E}
    {S : A ⥤ E} (α : T ⋙ b ⟶ S) (β : P ⋙ c ⋙ d ⟶ S) {W : SSet.{1}} {f : nerve B ⟶ W}
    {g : nerve E ⟶ W} {k : nerve C ⟶ W}
    (hf : HomotopyClass.mk (nerveMap b ≫ g) = HomotopyClass.mk f)
    (hk : HomotopyClass.mk ((nerveMap c ≫ nerveMap d) ≫ g) = HomotopyClass.mk k) :
    HomotopyClass.mk (nerveMap T ≫ f) = HomotopyClass.mk (nerveMap P ≫ k) :=
  (HomotopyClass.mk_comp_congr_right (nerveMap T) hf).symm.trans
    ((HomotopyClass.mk_comp_congr_left ((homotopyClass_nerveMap_eq α).trans
      (homotopyClass_nerveMap_eq β).symm) g).trans
        (HomotopyClass.mk_comp_congr_right (nerveMap P) hk))

/-- Homotopic maps take an object of a category to the same component. -/
theorem mapπ₀_mk_obj_eq {C D E : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} E]
    {c : C ⥤ D} {d : D ⥤ E} {W : SSet.{1}} {g : nerve E ⟶ W} {k : nerve C ⟶ W}
    (hk : HomotopyClass.mk ((nerveMap c ≫ nerveMap d) ≫ g) = HomotopyClass.mk k) (x : C) :
    SSet.mapπ₀ g (SSet.mapπ₀ (nerveMap d) (SSet.π₀.mk (nerveEquiv.symm (c.obj x)))) =
      SSet.π₀.mk (k.app _ (nerveEquiv.symm x)) :=
  (congrArg (fun y => SSet.mapπ₀ g (SSet.mapπ₀ (nerveMap d) (SSet.π₀.mk y)))
    (nerveMap_app_mk₀ c x)).symm.trans
      (congrFun (mapπ₀_eq_of_homotopyClass_mk_eq hk) (SSet.π₀.mk (nerveEquiv.symm x)))

/-- The first vertex map of a vertex. -/
theorem firstVertex_app_mk₀ {X : SSet.{1}} (x : X _⦋0⦌) :
    (firstVertex X).app (op ⦋0⦌) (nerveEquiv.symm (X.elementsMk _ x)) = x :=
  (congrArg (fun θ => X.map (Quiver.Hom.op θ) x) (SimplexCategory.isTerminalZero.hom_ext _
    (𝟙 ⦋0⦌))).trans (X.map_id_apply _ _)

/-- The sections over a vertex are the calculus. -/
theorem mk_simplexSections_eq (x : Brd _⦋0⦌) :
    (SSet.π₀.mk (nerveEquiv.symm (simplexSections.obj (Brd.elementsMk _ x))) :
      SSet.π₀ (nerve (CalculusFamilies ⦋0⦌))) =
      SSet.π₀.mk (nerveEquiv.symm (⟨x.1, x.2⟩ : CalculusFamilies ⦋0⦌)) := by
  have h : constantCalculi ⦋0⦌ = 𝟭 _ := congrArg CalculusFamilies.restrict
    (SimplexCategory.isTerminalZero.hom_ext (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _))
  refine (congrArg (fun T : CalculusFamilies ⦋0⦌ ⥤ CalculusFamilies ⦋0⦌ =>
    (SSet.π₀.mk (nerveEquiv.symm (T.obj (simplexSections.obj (Brd.elementsMk _ x)))) :
      SSet.π₀ (nerve (CalculusFamilies ⦋0⦌)))) h).symm.trans ?_
  exact SSet.π₀.sound (nerve.edgeMk (familySections.value (toFamily (Brd.elementsMk (op ⦋0⦌) x))))

/-- **Families of graphical calculi are classified by their cells.**  There is a weak equivalence
from the nerve of the category of rigid braided monoidal (∞,1)-categories to `Brd` that takes each
of them to its graphical calculus, and such that a map `Φ` from a space `X` to `Brd` that comes from
one diagram `H` is homotopic to the nerve of any functor `T` on the simplices of `X` whose values on
cells are those of `H`. -/
theorem exists_classifying_brd :
    ∃ f : nerve RigidBraided ⟶ Brd, IsWeakEquivalence f ∧
      (∀ C, ∃ Γ : FramedPictureKanExtension C.diagram,
        Nonempty (Γ.G ≅ solidFramings.atVertex 0 1 ⋙ (f.app (op ⦋0⦌) (.mk₀ C)).1)) ∧
      ∀ {X : SSet.{0}} [ModObj smallRotations X] {Φ : liftSSet.{1} X ⟶ Brd}
        {H : (pictureSimplices X).Elements ⥤ SSet.{0}}
        (_ : ∀ {p : SimplexCategory} (x : X.obj (op p)), (Φ.app (op p) (ULift.up x)).1 =
          CategoryOfElements.map (pictureSimplices.ofSimplex x) ⋙ H)
        {T : X.Elements ⥤ RigidBraided}
        (_ : AreEquivalent (Functor.Elements.precomp BoxCell.toPicture.op _ ⋙ H)
          (boxSimplices X ⋙ Functor.uncurry.obj (T ⋙ EquivalenceCategory.forget _))),
        HomotopyClass.mk (nerveMap (lowerElements X ⋙ T) ≫ f) =
          HomotopyClass.mk (firstVertex (liftSSet.{1} X) ≫ Φ) := by
  have := kanComplex_brd
  obtain ⟨g, hg, hg'⟩ := exists_extension_along (isWeakEquivalence_nerveMap_simplexSections.comp
    isWeakEquivalence_nerveMap_calculusValues) (firstVertex Brd)
  choose x Γ e using fun C : RigidBraided =>
    exists_vertex_of_isKMonoidal C.property.1 C.property.2
  obtain ⟨f, hf, hf'⟩ := exists_eq_on_vertices (nerveMap cellValues ≫ g)
    (fun C => x (nerveEquiv C)) fun C => by
      obtain ⟨C, rfl⟩ := nerveEquiv.symm.surjective C
      refine (congrArg (SSet.mapπ₀ g) (mk_cellValues_eq C (e C).some)).trans ?_
      refine (congrArg (fun c => SSet.mapπ₀ g (SSet.mapπ₀ (nerveMap calculusValues) c))
        (mk_simplexSections_eq (x C))).symm.trans ?_
      exact (mapπ₀_mk_obj_eq hg (Brd.elementsMk _ (x C))).trans
        (congrArg SSet.π₀.mk (firstVertex_app_mk₀ (x C)))
  refine ⟨f, (isWeakEquivalence_nerveMap_cellValues.comp (hg'
    (isWeakEquivalence_firstVertex Brd))).of_homotopyClass_eq hf, fun C => ⟨Γ C, ?_⟩, ?_⟩
  · have := hf' (.mk₀ C : ComposableArrows RigidBraided 0)
    exact this ▸ e C
  · intro X _ Φ H hΦ T hT
    obtain ⟨S, ⟨a⟩, ⟨b⟩⟩ := exists_transformations_cellValues hΦ hT
    refine (mk_nerveMap_comp_eq ((Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft (lowerElements X) a) ((Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft (lowerElements X) b) hf hg).trans ?_
    exact congrArg HomotopyClass.mk (firstVertex_naturality Φ)

end Supplements

end
