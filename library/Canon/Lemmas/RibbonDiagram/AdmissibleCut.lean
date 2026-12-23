/-
A closed diagram with an edge coloured in a class is the closure of a diagram cut at such a
colour.
-/
import Canon.Lemmas.CGP.Sweep.Cut
import Canon.Lemmas.RibbonDiagram.Marks

/-!
# Cutting an admissible closed diagram

A diagram that has a row with a colour of a class `I` factors, up to isotopy, through a row whose
first signed colour is in `I`.  If the diagram is closed, the morphism into that row is the cup
followed by a diagram, so the whole diagram is the closure of a diagram with one incoming and one
outgoing end `(V, +)` with `V` in `I`.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace RibbonDiagramB

/-- A morphism from the unit to a product with a left dualisable first factor is the
coevaluation followed by a morphism on the second factor. -/
theorem exists_coevaluation_whiskerLeft_eq {D : Type*} [Category D] [MonoidalCategory D]
    {Y Y' : D} [ExactPairing Y Y'] {Z : D} (a : 𝟙_ D ⟶ Y ⊗ Z) :
    ∃ g : Y' ⟶ Z, η_ Y Y' ≫ Y ◁ g = a := by
  refine ⟨(ρ_ Y').inv ≫ (tensorLeftHomEquiv (𝟙_ D) Y Y' Z).symm a, ?_⟩
  have h := (tensorLeftHomEquiv (𝟙_ D) Y Y' Z).apply_symm_apply a
  generalize (tensorLeftHomEquiv (𝟙_ D) Y Y' Z).symm a = f at h
  subst h
  simp only [tensorLeftHomEquiv, Equiv.coe_fn_mk]
  monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A row of signed colours, as an object of the category of ribbon graphs. -/
abbrev Row.ofRow (X : FreeMonoidalCategory (C × Bool)) : Row C := X

/-- An admissible row is isomorphic to a row that starts with a colour in the class. -/
theorem exists_iso_of_adm {I : ObjectProperty C} :
    ∀ {X : FreeMonoidalCategory (C × Bool)}, Adm I X →
      ∃ (p : C × Bool) (Q : Row C), I p.1 ∧ Nonempty (Row.ofRow X ≅ Row.of p ⊗ Q)
  | FreeMonoidalCategory.of p, h => ⟨p, 𝟙_ (Row C), h, ⟨(ρ_ (Row.of p)).symm⟩⟩
  | FreeMonoidalCategory.unit, h => h.elim
  | FreeMonoidalCategory.tensor X Y, h => by
    rcases h with h | h
    · obtain ⟨p, Q, hp, ⟨e⟩⟩ := exists_iso_of_adm h
      exact ⟨p, Q ⊗ (Row.ofRow Y), hp, ⟨(tensorIso e (Iso.refl (Row.ofRow Y))) ≪≫ α_ _ _ _⟩⟩
    · obtain ⟨p, Q, hp, ⟨e⟩⟩ := exists_iso_of_adm h
      exact ⟨p, Q ⊗ (Row.ofRow X), hp,
        ⟨(β_ (Row.ofRow X) (Row.ofRow Y)) ≪≫ (tensorIso e (Iso.refl (Row.ofRow X))) ≪≫ α_ _ _ _⟩⟩

/-- A diagram with an admissible row factors, up to isotopy, through a row that starts with a
colour in the class. -/
theorem exists_factor_of_hasAdm {I : ObjectProperty C} :
    ∀ {X Y : FreeMonoidalCategory (C × Bool)} (f : RibbonDiagramB C X Y), HasAdm I f →
      ∃ (p : C × Bool) (Q : Row C), I p.1 ∧
        ∃ (a : (Row.ofRow X) ⟶ Row.of p ⊗ Q) (b : Row.of p ⊗ Q ⟶ (Row.ofRow Y)),
          a ≫ b = Row.mk (X := Row.ofRow X) (Y := Row.ofRow Y) f := by
  intro X Y f h
  induction f with
  | comp f g ihf ihg =>
    rcases h with h | h
    · obtain ⟨p, Q, hp, a, b, hab⟩ := ihf h
      exact ⟨p, Q, hp, a, b ≫ Row.mk g,
        (Category.assoc a b _).symm.trans (congrArg (· ≫ Row.mk g) hab)⟩
    · obtain ⟨p, Q, hp, a, b, hab⟩ := ihg h
      exact ⟨p, Q, hp, Row.mk f ≫ a, b,
        (Category.assoc _ a b).trans (congrArg (Row.mk f ≫ ·) hab)⟩
  | @tensor X₁ Y₁ X₂ Y₂ f g ihf ihg =>
    rcases h with h | h
    · obtain ⟨p, Q, hp, a, b, hab⟩ := ihf h
      refine ⟨p, Q ⊗ (Row.ofRow X₂), hp, (a ⊗ₘ 𝟙 (Row.ofRow X₂)) ≫ (α_ _ _ _).hom,
        (α_ _ _ _).inv ≫ (b ⊗ₘ Row.mk (X := Row.ofRow X₂) (Y := Row.ofRow Y₂) g), ?_⟩
      show _ = Row.mk (X := Row.ofRow X₁) (Y := Row.ofRow Y₁) f ⊗ₘ Row.mk (X := Row.ofRow X₂) (Y := Row.ofRow Y₂) g
      rw [Category.assoc, Iso.hom_inv_id_assoc]
      exact (tensorHom_comp_tensorHom a (𝟙 (Row.ofRow X₂)) b _).trans
        (congrArg₂ (fun u v => u ⊗ₘ v) hab (Category.id_comp _))
    · obtain ⟨p, Q, hp, a, b, hab⟩ := ihg h
      refine ⟨p, Q ⊗ (Row.ofRow X₁), hp,
        (𝟙 (Row.ofRow X₁) ⊗ₘ a) ≫ (β_ _ _).hom ≫ (α_ _ _ _).hom,
        (α_ _ _ _).inv ≫ (β_ _ _).inv ≫ (Row.mk (X := Row.ofRow X₁) (Y := Row.ofRow Y₁) f ⊗ₘ b), ?_⟩
      show _ = Row.mk (X := Row.ofRow X₁) (Y := Row.ofRow Y₁) f ⊗ₘ Row.mk (X := Row.ofRow X₂) (Y := Row.ofRow Y₂) g
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      exact (tensorHom_comp_tensorHom (𝟙 (Row.ofRow X₁)) a _ b).trans
        (congrArg₂ (fun u v => u ⊗ₘ v) (Category.id_comp _) hab)
  | _ =>
    rcases h with h | h
    · obtain ⟨p, Q, hp, ⟨e⟩⟩ := exists_iso_of_adm h
      exact ⟨p, Q, hp, e.hom, e.inv ≫ Row.mk _, e.hom_inv_id_assoc _⟩
    · obtain ⟨p, Q, hp, ⟨e⟩⟩ := exists_iso_of_adm h
      exact ⟨p, Q, hp, Row.mk _ ≫ e.hom, e.inv,
        (Category.assoc _ _ _).trans ((congrArg (Row.mk _ ≫ ·) e.hom_inv_id).trans
          (Category.comp_id _))⟩

/-- A closed diagram with an edge coloured in the class is isotopic to the closure of a diagram
with one incoming and one outgoing end `(V, +)` for an object `V` of the class. -/
theorem exists_closure_isotopic_of_hasAdm {I : ObjectProperty C}
    (L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
    (h : HasAdm I L) :
    ∃ (V : C) (_ : I V) (T : RibbonDiagramB C (FreeMonoidalCategory.of (V, true))
        (FreeMonoidalCategory.of (V, true))), IsotopicB (closure T) L := by
  obtain ⟨⟨V, s⟩, Q, hp, a, b, hab⟩ := exists_factor_of_hasAdm L h
  refine ⟨V, hp, ?_⟩
  obtain ⟨W, hW⟩ : ∃ W : Row.pos V ⊗ Row.neg V ⟶ 𝟙_ (Row C),
      η_ (Row.pos V) (Row.neg V) ≫ W = a ≫ b := by
    cases s with
    | true =>
      obtain ⟨g, hg⟩ := exists_coevaluation_whiskerLeft_eq (Y := Row.pos V) (Y' := Row.neg V) a
      exact ⟨Row.pos V ◁ g ≫ b, by rw [← hg, Category.assoc]⟩
    | false =>
      let P' : ExactPairing (Row.neg V) (Row.pos V) :=
        Pivotal.twistedSwap (Row.pos V) (Row.neg V) (Row.twist.app (Row.pos V))
      obtain ⟨g, hg⟩ := @exists_coevaluation_whiskerLeft_eq (Row C) _ _ (Row.neg V) (Row.pos V)
        P' Q a
      obtain ⟨g', hg'⟩ := exists_coevaluation_whiskerLeft_eq (Y := Row.pos V) (Y' := Row.neg V)
        (@ExactPairing.coevaluation _ _ _ (Row.neg V) (Row.pos V) P' ≫
          (β_ (Row.neg V) (Row.pos V)).hom)
      refine ⟨Row.pos V ◁ g' ≫ (β_ (Row.neg V) (Row.pos V)).inv ≫ Row.neg V ◁ g ≫ b, ?_⟩
      rw [reassoc_of% hg', ← hg]
      simp
  obtain ⟨f, hf⟩ := exists_closure_eq (Row.pos V) (Row.neg V)
    (Pivotal.twistedSwap (Row.pos V) (Row.neg V) (Row.twist.app (Row.pos V)))
    (Row.twist.hom.app (Row.pos V)) rfl ((λ_ _).hom ≫ W)
  obtain ⟨T, rfl⟩ := Row.mk_surjective f
  exact ⟨T, Row.isotopic ((hf.trans (by monoidal)).trans (hW.trans hab))⟩

end RibbonDiagramB
