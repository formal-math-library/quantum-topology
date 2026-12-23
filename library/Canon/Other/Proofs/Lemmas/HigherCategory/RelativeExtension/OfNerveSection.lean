import Canon.Other.Proofs.HigherCategory.Quasicategory.Section
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.VertexSlices

/-!
# Sections over small simplicial sets in larger universes

A section over a small simplicial set over a nerve is a total section over its copy in the
universe of the diagram. A section over a small simplicial set mapping injectively into another
gives a section on the simplices in its image, and slices commute with the change of universe.

## Main definitions

* `Canon.RelativeExtension.PartialSection.toNerveSection`
* `Canon.RelativeExtension.PartialSection.ofNerveSection`
* `Canon.RelativeExtension.sliceUp`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

universe u

namespace Canon.RelativeExtension

variable {I : Type} [SmallCategory I] {X₀ Y₀ : SSet.{0}} (p₀ : X₀ ⟶ nerve I)
  {F : I ⥤ SSet.{u}}

/-- The map to the nerve in the universe of the diagram. -/
abbrev upMap : SSet.uliftFunctor.{u, 0}.obj X₀ ⟶ SSet.uliftFunctor.{u, 0}.obj (nerve I) :=
  SSet.uliftFunctor.{u, 0}.map p₀

variable {p₀}

theorem lastHom_overMap {X : SSet.{u}} {p : X ⟶ SSet.uliftFunctor.{u, 0}.obj (nerve I)} {c c' : I}
    (a : c ⟶ c') {m : SimplexCategoryᵒᵖ} (x : (over p c : SSet.{u}).obj m) :
    lastHom ((overMap p a).app m x) = lastHom x ≫ a := by
  show eqToHom _ ≫ (cone x).right.hom ≫ a = _
  exact (Category.assoc _ _ _).symm

namespace PartialSection

/-- A total section, read at each simplex with the identity of its last object. -/
def toNerveSection (Φ : PartialSection (upMap.{u} p₀) F fun {_} _ ↦ True) :
    NerveSection p₀ F where
  app {m} x := Φ.val _ (RelativeExtension.mk (upMap.{u} p₀) (m := m) ⟨x⟩ (𝟙 _)) trivial
  compat {m m'} g x := by
    refine (Φ.val_push (NerveSection.lastHom p₀ g x) _ trivial).symm.trans
      ((Φ.val_congr ?_ _ trivial).trans (Φ.val_map g _ trivial trivial))
    refine (overMap_mk _ _ _).trans (Eq.trans ?_ (map_mk g _ _).symm)
    exact congrArg (RelativeExtension.mk _ _) ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- A total section is determined by the section it gives. -/
theorem val_eq_toNerveSection (Φ : PartialSection (upMap.{u} p₀) F fun {_} _ ↦ True) {c : I}
    {m : SimplexCategoryᵒᵖ} (x : (over (upMap.{u} p₀) c : SSet.{u}).obj m) :
    Φ.val c x trivial = (F.map (lastHom x)).app m (Φ.toNerveSection.app (under x).down) := by
  refine Eq.trans ?_ (Φ.val_push (lastHom x) _ trivial)
  refine Φ.val_congr ?_ _ trivial
  refine (eq_mk x).trans (Eq.trans ?_ (overMap_mk _ _ _).symm)
  exact congrArg (RelativeExtension.mk _ _) (Category.id_comp _).symm

variable (j : Y₀ ⟶ X₀) (s : NerveSection (j ≫ p₀) F)

/-- The value of a section at a simplex in the image, pushed to an object. -/
def valueAt {m : SimplexCategoryᵒᵖ} (σ : (SSet.uliftFunctor.{u, 0}.obj X₀).obj m)
    (w : Y₀.obj m) (hw : j.app m w = σ.down) {c : I}
    (φ : (baseChain (upMap.{u} p₀) σ).obj (Fin.last _) ⟶ c) : (F.obj c).obj m :=
  (F.map (eqToHom (congrArg (fun y ↦ (NerveSection.chain p₀ y).right) hw) ≫ φ)).app m (s.app w)

theorem valueAt_map {m m' : SimplexCategoryᵒᵖ} (g : m ⟶ m')
    (σ : (SSet.uliftFunctor.{u, 0}.obj X₀).obj m) (w : Y₀.obj m) (hw : j.app m w = σ.down)
    (hw' : j.app m' (Y₀.map g w) = ((SSet.uliftFunctor.{u, 0}.obj X₀).map g σ).down) {c : I}
    (φ : (baseChain (upMap.{u} p₀) σ).obj (Fin.last _) ⟶ c) :
    valueAt j s _ _ hw' (restrictHom (upMap.{u} p₀) g σ ≫ φ) =
      (F.obj c).map g (valueAt j s σ w hw φ) := by
  obtain ⟨σ⟩ := σ
  obtain rfl : j.app m w = σ := hw
  refine Eq.trans ?_ (NatTrans.naturality_apply (F.map (eqToHom rfl ≫ φ)) g (s.app w))
  refine Eq.trans ?_ (congrArg ((F.map (eqToHom rfl ≫ φ)).app m') (s.compat g w))
  refine Eq.trans ?_ (congr_arg (fun f ↦ f.app m' (s.app (Y₀.map g w)))
    (F.map_comp (NerveSection.lastHom (j ≫ p₀) g w) (eqToHom rfl ≫ φ)))
  refine congrArg (fun f ↦ (F.map f).app m' (s.app (Y₀.map g w))) ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ) ?_).trans
    (congrArg (_ ≫ ·) (Category.id_comp φ).symm))
  exact eqToHom_trans_assoc _ _ _

variable {j}

/-- The section on the simplices with a property in the image of an injective map. -/
noncomputable def ofNerveSection (hj : ∀ m, Function.Injective (j.app m))
    {S : ∀ {m : SimplexCategoryᵒᵖ}, (SSet.uliftFunctor.{u, 0}.obj X₀).obj m → Prop}
    (hS : ∀ {m : SimplexCategoryᵒᵖ} (σ : (SSet.uliftFunctor.{u, 0}.obj X₀).obj m), S σ →
      ∃ w, j.app m w = σ.down) : PartialSection (upMap.{u} p₀) F S where
  val _ {_} x h := valueAt j s _ _ (hS _ h).choose_spec (lastHom x)
  val_map {c m m'} g x h h' := by
    have key : ∀ w (hw : j.app m' w = _), w = Y₀.map g (hS _ h).choose →
        valueAt j s ((SSet.uliftFunctor.{u, 0}.obj X₀).map g (under x)) w hw
          (restrictHom (upMap.{u} p₀) g (under x) ≫ lastHom x) =
        (F.obj c).map g (valueAt j s _ _ (hS _ h).choose_spec (lastHom x)) := by
      rintro _ hw rfl
      exact valueAt_map j s g _ _ _ hw _
    refine (congrArg (valueAt j s _ _ _) (lastHom_map g x)).trans (key _ _ (hj m' ?_))
    rw [NatTrans.naturality_apply j g, (hS _ h).choose_spec]
    exact (hS _ h').choose_spec
  val_push {c c'} a m x h := by
    refine (congrArg (valueAt j s _ _ _) (lastHom_overMap a x)).trans ?_
    show (F.map (eqToHom _ ≫ lastHom x ≫ a)).app m _ = _
    rw [← Category.assoc, F.map_comp]
    rfl

/-- The section on the image has the given values. -/
theorem ofNerveSection_val (hj : ∀ m, Function.Injective (j.app m))
    {S : ∀ {m : SimplexCategoryᵒᵖ}, (SSet.uliftFunctor.{u, 0}.obj X₀).obj m → Prop}
    (hS : ∀ {m : SimplexCategoryᵒᵖ} (σ : (SSet.uliftFunctor.{u, 0}.obj X₀).obj m), S σ →
      ∃ w, j.app m w = σ.down) {c : I} {m : SimplexCategoryᵒᵖ}
    (x : (over (upMap.{u} p₀) c : SSet.{u}).obj m) (h : S (under x)) (w : Y₀.obj m)
    (hw : j.app m w = (under x).down) :
    (ofNerveSection s hj hS).val c x h = valueAt j s (under x) w hw (lastHom x) := by
  obtain rfl : (hS _ h).choose = w := hj m ((hS _ h).choose_spec.trans hw.symm)
  rfl

end PartialSection

variable (P₀ : X₀ _⦋0⦌ → Prop) (x : X₀ _⦋0⦌)

/-- The slice of a small simplicial set, in the universe of the diagram, as a slice there. -/
def sliceUp : SSet.uliftFunctor.{u, 0}.obj (slice P₀ x : SSet.{0}) ⟶
    (slice (X := SSet.uliftFunctor.{u, 0}.obj X₀) (fun v ↦ P₀ v.down) ⟨x⟩ : SSet.{u}) where
  app _ := ↾fun σ ↦ ⟨⟨⟨σ.down.1.1⟩, congrArg ULift.up σ.down.1.2⟩, fun i ↦ σ.down.2 i⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

instance isIso_sliceUp : IsIso (sliceUp.{u} P₀ x) :=
  have : ∀ m, IsIso ((sliceUp.{u} P₀ x).app m) := fun _ ↦
    (isIso_iff_bijective _).2 ⟨fun _ _ h ↦ ULift.ext _ _ (Subtype.ext (Subtype.ext
      (congrArg (fun z ↦ z.1.1.down) h))), fun σ ↦
      ⟨⟨⟨⟨σ.1.1.down, congrArg ULift.down σ.1.2⟩, fun i ↦ σ.2 i⟩⟩, rfl⟩⟩
  NatIso.isIso_of_isIso_app _

end Canon.RelativeExtension
