import Canon.Lemmas.MainEquivalence.Hecke.MarkedPairs
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LabelColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.RepresentationSheaves
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.SheafColourMaps
import Mathlib.CategoryTheory.PathCategory.Basic

/-!
# Values of words of labels on modules

Sheaves on the tuples of points with a map of their neighbourhoods are colours.  So a word of labels
has a colour, and maps of words give arrows of colours in the opposite direction, over the maps of
their labels.  The colours of words act on modules with labels, where the labels of the module go to
the point `x` of the words.  The values are a functor of the words and of the modules.

## Main definitions and results

* `SatakeTheory.MainEquivalence.pathsOp`: contravariant functors on paths.
* `MainEquivalence.LabelWord.labelSets`, `MainEquivalence.LabelWord.colours`: the labels and the
  colours of words.
* `MainEquivalence.LabelWord.exists_colourValues`: their values.
-/

noncomputable section

universe w u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory Opposite SatakeTheory SatakeTheory.CoarseFunctor
  SatakeTheory.MainEquivalence InfinityCat

open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory

namespace MainEquivalence

variable {V : Type*} [Quiver V] {C D : Type*} [Category* C] [Category* D] {F : V → C}

/-- **Contravariant functors on paths**, from their values on arrows. -/
def pathsOp (f : ∀ {a b : V}, (a ⟶ b) → (F b ⟶ F a)) : (Paths V)ᵒᵖ ⥤ C :=
  Functor.leftOp (Paths.lift { obj a := op (F a), map i := (f i).op })

theorem pathsOp_toPath {f : ∀ {a b : V}, (a ⟶ b) → (F b ⟶ F a)} {a b : V} (i : a ⟶ b) :
    (pathsOp f).map (Quiver.Hom.op (V := Paths V) i.toPath) = f i :=
  congrArg Quiver.Hom.unop (Paths.lift_toPath { obj a := op (F a), map i := (f i).op } i)

/-- Functors on paths lift each other if they do so on arrows. -/
theorem isHomLift_of_toPath {P : C ⥤ D} {S : (Paths V)ᵒᵖ ⥤ C} {T : (Paths V)ᵒᵖ ⥤ D}
    (hS : ∀ a, P.obj (S.obj a) = T.obj a)
    (h : ∀ {a b : V} (i : a ⟶ b), P.IsHomLift (T.map (Quiver.Hom.op (V := Paths V) i.toPath))
      (S.map (Quiver.Hom.op (V := Paths V) i.toPath)))
    {a b : (Paths V)ᵒᵖ} (i : a ⟶ b) : P.IsHomLift (T.map i) (S.map i) := by
  have key {a b : V} (p : Quiver.Path a b) : P.IsHomLift
      (T.map (Quiver.Hom.op (V := Paths V) p)) (S.map (Quiver.Hom.op (V := Paths V) p)) := by
    induction p with
    | nil =>
      rw [show Quiver.Hom.op (V := Paths V) (Quiver.Path.nil : Quiver.Path a a) = 𝟙 _ from rfl,
        T.map_id, S.map_id]
      exact IsHomLift.id (hS _)
    | cons p e hp =>
      have := h e
      rw [show Quiver.Hom.op (V := Paths V) (p.cons e) = Quiver.Hom.op (V := Paths V) e.toPath ≫
        Quiver.Hom.op (V := Paths V) p from rfl, T.map_comp, S.map_comp]
      infer_instance
  exact key i.unop

end MainEquivalence

namespace SheafColours

variable {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}} {S : Type*} [Category* S]
  {𝒜 : S → Type*} [∀ A, Category* (𝒜 A)] [∀ A, MonoidalCategory (𝒜 A)]
  [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜} {Y : (NewLabels.{w} 0)ᵒᵖ ⥤ S}
  {first : NewLabels.union.op ⋙ Y ⟶ (CategoryTheory.Prod.fst _ _).op ⋙ Y}
  {second : NewLabels.union.op ⋙ Y ⟶ (CategoryTheory.Prod.snd _ _).op ⋙ Y}
  (K : SheafColours P F Y first second)

variable {Q Q' : NewLabels.{w} 0} (s : Q ⟶ Q') {φ : Y.obj (op Q') ⟶ Y.obj (op Q)}
  (hφ : Y.map s.op = φ) {A : 𝒜 (Y.obj (op Q))} {A' : 𝒜 (Y.obj (op Q'))}
  (f : (F.map φ).obj A ⟶ A')

/-- The arrow of colours over a map of labels, for a map from the pullback of a sheaf. -/
def arrow : (K.colour Q).obj A ⟶ (K.colour Q').obj A' :=
  (K.restrict s).app A ≫ (K.colour Q').map (by subst hφ; exact f)

theorem isHomLift_arrow : P.IsHomLift (NewLabels.colour.map s) (K.arrow s hφ f) := by
  subst hφ
  have := K.isHomLift_map f
  have := (K.isStronglyCocartesian_restrict s A).toIsHomLift
  have h : P.IsHomLift (NewLabels.colour.map s ≫ 𝟙 _) (K.arrow s rfl f) :=
    inferInstanceAs (P.IsHomLift _ ((K.restrict s).app A ≫ (K.colour Q').map f))
  rwa [Category.comp_id] at h

end SheafColours

end SatakeTheory

namespace MainEquivalence.LabelWord

open NewLabels (forgetMarks actMarked)

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {x : point k ⟶ schemeDeRham X} {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱]

/-- The labels of words. -/
def labelSets (s : ℕ) : (Paths (LabelWord x 𝒱))ᵒᵖ ⥤ NewLabels.{u + 1} s :=
  pathsOp fun i : _ ⟶ _ => Hom.labels s i

theorem labelSets_toPath (s : ℕ) {a b : LabelWord x 𝒱} (i : a ⟶ b) : (labelSets s).map
    (Quiver.Hom.op (V := Paths (LabelWord x 𝒱)) i.toPath) = Hom.labels s i :=
  pathsOp_toPath i

variable [SSet.Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {B : Prestack k} {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{u + 1}}
  (K : SheafColours P (colourPullbacks hm) (labelledSpreads X B) (firstLabels X B)
    (secondLabels X B))

section

variable {Q Q' : NewLabels.{u + 1} 0} (s : Q ⟶ Q')
  {φ : spreadPrestack X B (Labels.{u} Q'.card) ⟶ spreadPrestack X B (Labels.{u} Q.card)}
  (hφ : (labelledSpreads X B).map s.op = φ)
  {A : sheafColours (spreadPrestack X B (Labels.{u} Q.card))}
  {A' : sheafColours (spreadPrestack X B (Labels.{u} Q'.card))}
  (f : (colourPullback φ).obj A ⟶ A')

/-- The arrow of colours over a map of labels, for a map from the pullback of a sheaf on the tuples
of points with a map of their neighbourhoods. -/
def overSpread : (K.colour Q).obj A ⟶ (K.colour Q').obj A' :=
  K.arrow s hφ f

theorem isHomLift_overSpread : P.IsHomLift (NewLabels.colour.map s) (overSpread K s hφ f) := by
  unfold overSpread
  apply K.isHomLift_arrow

end

variable (V : 𝒱ᵒᵖ ⥤ sheafColours B) [V.Monoidal]

/-- **The colours of words.** -/
def colours : (Paths (LabelWord x 𝒱))ᵒᵖ ⥤ 𝒳 :=
  pathsOp (F := fun a => (K.colour ((forgetMarks 0).obj (a.labelSet 0))).obj (a.colour V))
    fun i : _ ⟶ _ => overSpread K ((forgetMarks 0).map (Hom.labels 0 i)) rfl (Hom.colourMap i)

theorem colours_toPath {a b : LabelWord x 𝒱} (i : a ⟶ b) : (colours K V).map
    (Quiver.Hom.op (V := Paths (LabelWord x 𝒱)) i.toPath) =
      overSpread K ((forgetMarks 0).map (Hom.labels 0 i)) rfl (Hom.colourMap i) :=
  pathsOp_toPath i

theorem isHomLift_colours (s : ℕ) {a b : (Paths (LabelWord x 𝒱))ᵒᵖ} (i : a ⟶ b) : P.IsHomLift
    (NewLabels.colour.map ((forgetMarks s).map ((labelSets s).map i))) ((colours K V).map i) := by
  have h₀ (a : LabelWord x 𝒱) :
      P.obj ((K.colour ((forgetMarks 0).obj (a.labelSet 0))).obj (a.colour V)) =
        NewLabels.colour.obj ((forgetMarks s).obj (a.labelSet s)) :=
    K.obj_colour (Q := (forgetMarks 0).obj (a.labelSet 0)) (a.colour V)
  refine isHomLift_of_toPath (S := colours K V)
    (T := labelSets s ⋙ forgetMarks s ⋙ NewLabels.colour) (fun a => h₀ a.unop)
      (fun {a b} i => ?_) i
  rw [colours_toPath, Functor.comp_map, Functor.comp_map, labelSets_toPath]
  exact isHomLift_overSpread K ((forgetMarks 0).map (Hom.labels 0 i)) rfl (Hom.colourMap i)

variable {𝒴 𝒞 : Type*} [Category* 𝒴] [Category* 𝒞] {P' : 𝒴 ⥤ PlainOperator.{u + 1}} {c : 𝒴 ⥤ 𝒳}

/-- **The colours of words have values on modules**, at the point of the words. -/
theorem exists_colourValues (hc : IsColouring P P' c) {s : ℕ} {M : 𝒞 ⥤ 𝒴}
    (hM : ∀ {T T' : 𝒞} (f : T ⟶ T'), P'.IsHomLift (𝟙 (PlainOperator.moduleObject s)) (M.map f)) :
    ∃ N, Nonempty (ColourValues P P' c
      (Functor.whiskerLeft (CategoryTheory.Prod.fst _ 𝒞 ⋙ labelSets s) (actMarked s))
        (CategoryTheory.Prod.fst _ _ ⋙ colours (x := x) K V) (CategoryTheory.Prod.snd _ _ ⋙ M) N) :=
  hc.exists_colourValues _ (fun f => isHomLift_colours K V s f.1) fun f => ⟨𝟙 _,
    (PlainOperator.besideLabels_map_comp_toModule
      (NewLabels.colour.map ((forgetMarks s).map ((labelSets s).map f.1))) s).trans
        (Category.comp_id _).symm, hM f.2⟩

end MainEquivalence.LabelWord

end
