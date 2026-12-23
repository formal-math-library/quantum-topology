/-
Adjunctions of a dicategory object with unit and counit adjoint on both sides.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.ConjugateLoop
import Canon.Lemmas.StatementNotions.AmbidextrousClasses
import Canon.StatementNotions.Dicategory.Composition
import Canon.StatementNotions.Dicategory.HomotopyTwoCategory

/-!
# Adjunctions with two-sided adjoint unit and counit

In the homotopy 2-category of a dicategory object the classes of 2-cells with one adjoint on both
sides are closed under horizontal composition with 1-cells. So adjunctions with units and counits
of this kind compose.
-/

universe u v

noncomputable section

open CategoryTheory Bicategory FieldTheoryResults BraidedDualizability.ThreeCells

namespace StatementNotions.HomotopyTwoCategory

open HomBicategory HomotopyOneCategory

variable {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K} {a b c : HomotopyTwoCategory C}

/-- The class of a 2-morphism with one adjoint on both sides. -/
abbrev IsAmbidextrous {f g : a ⟶ b} (η : f ⟶ g) : Prop :=
  ambidextrous (HomBicategory C a.cell b.cell) η

/-- Composition with a 1-morphism on the left. -/
theorem IsAmbidextrous.whiskerLeft (f : a ⟶ b) {g h : b ⟶ c} {η : g ⟶ h}
    (hη : IsAmbidextrous η) : IsAmbidextrous (f ◁ η) := by
  obtain ⟨w, rfl⟩ := Quotient.exists_rep η
  have e : 𝟙 f ▷ g ≫ f ◁ homMk w = f ◁ homMk w :=
    (congrArg (· ≫ f ◁ homMk w) (id_whiskerRight f g)).trans (Category.id_comp _)
  exact e ▸ ambidextrous_map ((Prod.sectR f.as (HomBicategory C b.cell c.cell)).toPseudofunctor.comp
    (composition C a.cell b.cell c.cell)) hη

/-- Composition with a 1-morphism on the right. -/
theorem IsAmbidextrous.whiskerRight {f g : a ⟶ b} {η : f ⟶ g} (hη : IsAmbidextrous η)
    (h : b ⟶ c) : IsAmbidextrous (η ▷ h) := by
  obtain ⟨w, rfl⟩ := Quotient.exists_rep η
  have e : homMk w ▷ h ≫ g ◁ 𝟙 h = homMk w ▷ h :=
    (congrArg (homMk w ▷ h ≫ ·) (whiskerLeft_id g h)).trans (Category.comp_id _)
  exact e ▸ ambidextrous_map ((Prod.sectL (HomBicategory C a.cell b.cell) h.as).toPseudofunctor.comp
    (composition C a.cell b.cell c.cell)) hη

/-- Isomorphisms are classes of equivalences. -/
theorem IsAmbidextrous.of_isIso {f g : a ⟶ b} (η : f ⟶ g) [h : IsIso η] : IsAmbidextrous η :=
  @ambidextrous_of_isIso _ _ _ _ η h

/-- Vertical composition. -/
theorem IsAmbidextrous.comp {f g h : a ⟶ b} {η : f ⟶ g} {θ : g ⟶ h} (hη : IsAmbidextrous η)
    (hθ : IsAmbidextrous θ) : IsAmbidextrous (η ≫ θ) :=
  (ambidextrous (HomBicategory C a.cell b.cell)).comp_mem η θ hη hθ

/-- The adjunction has unit and counit with one adjoint on both sides. -/
def HasAmbidextrousCells {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) : Prop :=
  IsAmbidextrous adj.unit ∧ IsAmbidextrous adj.counit

/-- Adjunctions with isomorphic left adjoints. -/
theorem HasAmbidextrousCells.congr {f f' : a ⟶ b} {g g' : b ⟶ a} {adj : f ⊣ g}
    (h : HasAmbidextrousCells adj) (i : f ≅ f') (adj' : f' ⊣ g') : HasAmbidextrousCells adj' := by
  let k := conjugateIsoEquiv adj' adj i
  have hu : adj'.unit = (adj.unit ≫ i.hom ▷ g) ≫ f' ◁ k.inv := by
    rw [← Adjunction.unit_conjugateEquiv adj' adj, Category.assoc, ← whiskerLeft_comp]
    have : conjugateEquiv adj' adj i.hom ≫ k.inv = 𝟙 _ := k.hom_inv_id
    rw [this, whiskerLeft_id, Category.comp_id]
  have hv : g' ◁ i.inv ≫ k.hom ▷ f ≫ adj.counit = adj'.counit := by
    have : k.hom ▷ f ≫ adj.counit = g' ◁ i.hom ≫ adj'.counit :=
      Adjunction.conjugateEquiv_counit adj' adj i.hom
    rw [this, ← Category.assoc, ← whiskerLeft_comp, i.inv_hom_id, whiskerLeft_id, Category.id_comp]
  exact ⟨hu ▸ (h.1.comp (.of_isIso _)).comp (.of_isIso _), hv ▸ .comp (.of_isIso _)
    (.comp (.of_isIso _) h.2)⟩

/-- Composites of adjunctions. -/
theorem HasAmbidextrousCells.comp {f : a ⟶ b} {g : b ⟶ a} {adj : f ⊣ g} {f' : b ⟶ c} {g' : c ⟶ b}
    {adj' : f' ⊣ g'} (h : HasAmbidextrousCells adj) (h' : HasAmbidextrousCells adj') :
    HasAmbidextrousCells (adj.comp adj') :=
  ⟨h.1.comp (.comp (.of_isIso _) (.comp ((h'.1.whiskerRight g).whiskerLeft f)
    (.comp (.of_isIso _) (.of_isIso _)))), .comp (.of_isIso _) (.comp (.of_isIso _)
    (.comp ((h.2.whiskerRight f').whiskerLeft g') (.comp (.of_isIso _) h'.2)))⟩

variable {X Y Z : HomotopyOneCategory (HomotopyTwoCategory C)}

/-- Two classes of 1-morphisms are adjoint, with unit and counit that have one adjoint on both
sides. -/
def AreAdjoint (φ : X ⟶ Y) (ψ : Y ⟶ X) : Prop :=
  ∃ (f : X.as ⟶ Y.as) (g : Y.as ⟶ X.as) (adj : f ⊣ g), HasAmbidextrousCells adj ∧ homMk f = φ ∧
    homMk g = ψ

/-- An isomorphism and its inverse. -/
theorem AreAdjoint.of_iso (i : X ≅ Y) : AreAdjoint i.hom i.inv := by
  obtain ⟨f, g, hf, hg, ⟨u⟩, ⟨v⟩⟩ := exists_equivalence_of_iso i
  obtain ⟨adj, _, _⟩ := exists_adjunction_of_iso u v
  exact ⟨f, g, adj, ⟨.of_isIso _, .of_isIso _⟩, hf, hg⟩

/-- Composites. -/
theorem AreAdjoint.comp {φ : X ⟶ Y} {ψ : Y ⟶ X} (h : AreAdjoint φ ψ) {φ' : Y ⟶ Z} {ψ' : Z ⟶ Y}
    (h' : AreAdjoint φ' ψ') : AreAdjoint (φ ≫ φ') (ψ' ≫ ψ) := by
  obtain ⟨f, g, adj, h, rfl, rfl⟩ := h
  obtain ⟨f', g', adj', h', rfl, rfl⟩ := h'
  exact ⟨f ≫ f', g' ≫ g, adj.comp adj', h.comp h', rfl, rfl⟩

/-- Representatives of adjoint classes are adjoint. -/
theorem AreAdjoint.exists_adjunction {f : a ⟶ b} {g : b ⟶ a} (h : AreAdjoint (homMk f) (homMk g)) :
    ∃ adj : f ⊣ g, HasAmbidextrousCells adj := by
  obtain ⟨f', g', adj, h, hf, hg⟩ := h
  obtain ⟨i⟩ := homMk_eq_iff.1 hf
  obtain ⟨j⟩ := homMk_eq_iff.1 hg
  obtain ⟨adj'⟩ := nonempty_adjunction_of_iso_right (adj.ofIsoLeft i) j
  exact ⟨adj', h.congr i adj'⟩

end StatementNotions.HomotopyTwoCategory
