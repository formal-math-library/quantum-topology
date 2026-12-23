import Canon.Lemmas.SatakeTheory.Tori.Orbit.Exists

/-!
# New labels under those of a module

The non-empty finite sets under the `n` labels of a module form a category with a terminal object.
It is the fibre of the operators with a set of labels over any operator whose module has `n` labels.

## Main definitions and results

* `SatakeTheory.NewLabels`: the category of sets of labels.
* `SatakeTheory.NewLabels.over`: the operators with labels over a fixed one.
* `SatakeTheory.NewLabels.toFibre`: the isomorphism of the nerve with the fibre.
* `SatakeTheory.NewLabels.toModuleAlone`, `SatakeTheory.NewLabels.toColours`: the colours beside the
  module, or the one for the new labels, are forgotten.
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite InfinityCat LanglandsStatement

noncomputable section

namespace SatakeTheory

/-- The colours beside the module are forgotten. -/
def PlainOperator.toModule (X : PlainOperator.{w}) : X ⟶ PlainOperator.moduleObject X.size :=
  ModuleFibre.forgetColours X.points X.size

/-- A non-empty finite set with a map from `n` labels. -/
structure NewLabels (n : ℕ) : Type w where
  /-- One less than the number of elements. -/
  card : ℕ
  /-- The map of labels. -/
  label : Fin n → Fin (card + 1)

namespace NewLabels

variable {n : ℕ}

/-- A surjection under the labels. -/
@[ext]
structure Hom (X Y : NewLabels.{w} n) where
  /-- The map. -/
  label : Fin (X.card + 1) → Fin (Y.card + 1)
  /-- It is surjective. -/
  surjective : Function.Surjective label
  /-- It is compatible with the labels. -/
  comm : ∀ i, label (X.label i) = Y.label i

instance : Category.{0} (NewLabels.{w} n) where
  Hom := Hom
  id _ := ⟨id, Function.surjective_id, fun _ => rfl⟩
  comp f g := ⟨g.label ∘ f.label, g.surjective.comp f.surjective, fun i =>
    (congrArg g.label (f.comm i)).trans (g.comm i)⟩

/-- A set with one element is terminal. -/
def isTerminal : IsTerminal (⟨0, fun _ => 0⟩ : NewLabels.{w} n) :=
  IsTerminal.ofUniqueHom
    (fun X => (⟨fun _ => 0, fun i => ⟨0, Subsingleton.elim (0 : Fin 1) i⟩, fun _ => rfl⟩ : Hom X _))
    fun _ _ => Hom.ext (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)

/-- The operators with labels over a fixed one. -/
def over (X : PlainOperator.{w}) : NewLabels.{w} X.size ⥤ LabelledOperator.{w} where
  obj Z := ⟨X, Z.card, Z.label⟩
  map {Y Z} g := (⟨𝟙 X, Hom.label g, Hom.surjective g, Hom.comm g⟩ :
    LabelledOperator.Hom ⟨X, Y.card, Y.label⟩ ⟨X, Z.card, Z.label⟩)
  map_comp _ _ := LabelledOperator.Hom.ext (Category.id_comp (𝟙 X)).symm rfl

/-- The colours beside the module are forgotten. -/
def toModuleAlone (X : PlainOperator.{w}) :
    over X ⟶ over (PlainOperator.moduleObject X.size) where
  app Z := ((over X).obj Z).toModuleAlone
  naturality _ _ _ := LabelledOperator.Hom.ext ((Category.id_comp _).trans
    (Category.comp_id X.toModule).symm) rfl

/-- The colour for the new labels is forgotten. -/
def toColours (X : PlainOperator.{w}) : over X ⋙ LabelledOperator.colours ⟶
    (Functor.const (NewLabels.{w} X.size)).obj X.points :=
  Functor.whiskerLeft (over X) (Functor.whiskerRight LabelledOperator.act PlainOperator.colours)

variable {X : PlainOperator.{w}}

instance : (over X).Faithful where
  map_injective h := Hom.ext (congrArg LabelledOperator.Hom.label h)

theorem eq_of_over_comp_eq {J : Type} [Category.{0} J] {G G' : J ⥤ NewLabels.{w} X.size}
    (h : G ⋙ over X = G' ⋙ over X) : G = G' := by
  have ho {a a' : NewLabels.{w} X.size} (h : (over X).obj a = (over X).obj a') : a = a' := by
    obtain ⟨c, l⟩ := a
    obtain ⟨c', l'⟩ := a'
    obtain ⟨-, rfl, h⟩ := LabelledOperator.mk.inj h
    exact congrArg (NewLabels.mk c) (eq_of_heq h)
  refine Functor.hext (fun i => ho (Functor.congr_obj h i)) fun i j f => ?_
  have key {a a' b b' : NewLabels.{w} X.size} (ha : a = a') (hb : b = b') (φ : a ⟶ b) (φ' : a' ⟶ b')
      (h : (over X).map φ ≍ (over X).map φ') : φ ≍ φ' := by
    subst ha hb
    exact heq_of_eq (Hom.ext (congrArg LabelledOperator.Hom.label (eq_of_heq h)))
  exact key (ho (Functor.congr_obj h i)) (ho (Functor.congr_obj h j)) _ _ (Functor.hcongr_hom h f)

theorem exists_over_comp_eq {J : Type} [Category.{0} J] (F : J ⥤ LabelledOperator.{w})
    (h : F ⋙ LabelledOperator.proj = (Functor.const J).obj X) :
    ∃ G : J ⥤ NewLabels.{w} X.size, G ⋙ over X = F := by
  have ho (Z : LabelledOperator.{w}) (h : Z.operator = X) : ∃ a, (over X).obj a = Z := by
    obtain ⟨Z, c, l⟩ := Z
    obtain rfl : Z = X := h
    exact ⟨⟨c, l⟩, rfl⟩
  choose a ha using fun i => ho (F.obj i) (Functor.congr_obj h i)
  have hm {Z Z' : LabelledOperator.{w}} (φ : Z ⟶ Z') {a b : NewLabels.{w} X.size}
      (ha : (over X).obj a = Z) (hb : (over X).obj b = Z') {h₀ : Z.operator = Z'.operator}
      (h : LabelledOperator.proj.map φ = eqToHom h₀) :
      ∃ ψ : a ⟶ b, (over X).map ψ = eqToHom ha ≫ φ ≫ eqToHom hb.symm := by
    subst ha hb
    let φ' : LabelledOperator.Hom ((over X).obj a) ((over X).obj b) := φ
    have h' : φ'.operator = 𝟙 X := h
    refine ⟨⟨φ'.label, φ'.surjective, fun i => (φ'.comm i).trans ?_⟩, ?_⟩
    · rw [h']
      rfl
    · rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      exact LabelledOperator.Hom.ext h'.symm rfl
  have hF {i j : J} (f : i ⟶ j) := hm (F.map f) (ha i) (ha j) ((Functor.congr_hom h f).trans
    ((congrArg (eqToHom _ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)))
  choose g hg using @hF
  refine ⟨⟨a, g, fun i => (over X).map_injective ?_, fun f f' => (over X).map_injective ?_⟩,
    CategoryTheory.Functor.ext ha fun _ _ => hg⟩
  · simp [hg]
  · simp [hg]

variable (X) in
/-- Chains of labels as chains over an operator. -/
def toFibre : nerve (NewLabels.{w} X.size) ⟶
    fibre (nerveMap LabelledOperator.proj.{w}) (nerveEquiv.symm X) :=
  Subcomplex.lift (nerveMap (over X)) (range_le_fibre _ _ _ rfl)

/-- **The chains over an operator are chains of labels.** -/
instance : IsIso (toFibre X) := by
  have h (n) : IsIso ((toFibre X).app n) := (isIso_iff_bijective _).2
    ⟨fun _ _ h => eq_of_over_comp_eq (congrArg Subtype.val h), fun z => by
      obtain ⟨G, hG⟩ := exists_over_comp_eq (X := X) z.1
        (ConcreteCategory.congr_hom (NatTrans.congr_app (fibre_ι_comp _ _) n) z)
      exact ⟨G, Subtype.ext hG⟩⟩
  exact NatIso.isIso_of_isIso_app _

end NewLabels

end SatakeTheory
