import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ColoursOfWords

/-!
# The colour of a word where all labels are equal

The product of all labels of a word is a label, and maps of words give maps of the products.  The
restriction of the colour of a word to equal labels is the colour of the product of its labels.

## Main definitions and results

* `MainEquivalence.LabelWord.totals`: the products of all labels.
* `MainEquivalence.LabelWord.toTotal`: the arrow from the colour of a word to that of the product.
* `MainEquivalence.LabelWord.isStronglyCocartesian_toTotal`: it is the restriction.
-/

noncomputable section

universe w u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory Opposite SatakeTheory SatakeTheory.CoarseFunctor
  SatakeTheory.MainEquivalence InfinityCat

open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.Tori (entryValue spreadDiagonal_entryValue)

namespace SatakeTheory.SheafColours

variable {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}} {S : Type*} [Category* S]
  {𝒜 : S → Type*} [∀ A, Category* (𝒜 A)] [∀ A, MonoidalCategory (𝒜 A)]
  [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜} {Y : (NewLabels.{w} 0)ᵒᵖ ⥤ S}
  {first : NewLabels.union.op ⋙ Y ⟶ (CategoryTheory.Prod.fst _ _).op ⋙ Y}
  {second : NewLabels.union.op ⋙ Y ⟶ (CategoryTheory.Prod.snd _ _).op ⋙ Y}
  (K : SheafColours P F Y first second) {Q Q' Q'' : NewLabels.{w} 0} {s : Q ⟶ Q'} {s' : Q' ⟶ Q''}
  {φ : Y.obj (op Q') ⟶ Y.obj (op Q)} {φ' : Y.obj (op Q'') ⟶ Y.obj (op Q')}
  {φ'' : Y.obj (op Q'') ⟶ Y.obj (op Q)} {A : 𝒜 (Y.obj (op Q))} {A' : 𝒜 (Y.obj (op Q'))}
  {A'' : 𝒜 (Y.obj (op Q''))}

/-- Composites of arrows of colours. -/
theorem arrow_comp (hφ : Y.map s.op = φ) (hφ' : Y.map s'.op = φ') (hφ'' : Y.map (s ≫ s').op = φ'')
    (w : φ' ≫ φ = φ'') (f : (F.map φ).obj A ⟶ A') (f' : (F.map φ').obj A' ⟶ A'') :
    K.arrow s hφ f ≫ K.arrow s' hφ' f' =
      K.arrow (s ≫ s') hφ'' ((F.comp w).inv.app A ≫ (F.map φ').map f ≫ f') := by
  subst hφ hφ' hφ''
  have h := (K.restrict s').naturality f
  change ((K.restrict s).app A ≫ (K.colour Q').map f) ≫ (K.restrict s').app A' ≫
    (K.colour Q'').map f' = (K.restrict (s ≫ s')).app A ≫ (K.colour Q'').map _
  rw [← K.restrict_comp]
  simp only [Functor.map_comp, Category.assoc, Functor.comp_map] at h ⊢
  rw [reassoc_of% h, ← (K.colour Q'').map_comp_assoc, Iso.hom_inv_id_app]
  simp

/-- Arrows of colours for isomorphisms of sheaves are cocartesian. -/
theorem isStronglyCocartesian_arrow (hφ : Y.map s.op = φ) {f : (F.map φ).obj A ⟶ A'}
    (hf : IsIso f) : P.IsStronglyCocartesian (NewLabels.colour.map s) (K.arrow s hφ f) := by
  subst hφ
  have := K.isHomLift_map f
  have := K.isStronglyCocartesian_restrict s A
  have h : P.IsStronglyCocartesian (NewLabels.colour.map s ≫ 𝟙 _)
    ((K.restrict s).app A ≫ (K.colour Q').map f) := inferInstance
  rwa [Category.comp_id] at h

end SatakeTheory.SheafColours

namespace MainEquivalence.LabelWord

open NewLabels (forgetMarks)

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {x : point k ⟶ schemeDeRham X} {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱]
  [BraidedCategory 𝒱]

/-- The product of all labels of a word. -/
abbrev total (a : LabelWord x 𝒱) : 𝒱ᵒᵖ :=
  a.factors fun _ => 𝟭 𝒱ᵒᵖ

/-- **The products of all labels**, with the maps of words. -/
def totals : (Paths (LabelWord x 𝒱))ᵒᵖ ⥤ 𝒱ᵒᵖ :=
  pathsOp (F := total) fun i : _ ⟶ _ => Hom.mapFactors i fun _ => 𝟭 𝒱ᵒᵖ

section

variable {𝒞 : Type*} [Category* 𝒞] [MonoidalCategory 𝒞] [BraidedCategory 𝒞] (F : 𝒱ᵒᵖ ⥤ 𝒞)

/-- The product of the values of a word maps to the value of the product of its labels. -/
def totalFactors [F.LaxMonoidal] (a : LabelWord x 𝒱) : a.factors (fun _ => F) ⟶ F.obj a.total :=
  a.pullFactors F fun _ => F.leftUnitor.inv

instance isIso_totalFactors [F.Monoidal] (a : LabelWord x 𝒱) : IsIso (a.totalFactors F) := by
  have := isIso_tupleMap F fun j => (F.leftUnitor.inv).app (op (a.labels.2 j))
  unfold totalFactors pullFactors
  infer_instance

/-- Maps of words give maps of the products of their labels. -/
theorem Hom.mapFactors_comp_totalFactors [F.Braided] {a b : LabelWord x 𝒱} (i : a.Hom b) :
    i.mapFactors (fun _ => F) ≫ a.totalFactors F =
      b.totalFactors F ≫ F.map (i.mapFactors fun _ => 𝟭 𝒱ᵒᵖ) :=
  i.mapFactors_comp_pullFactors F fun _ => F.leftUnitor.inv

end

variable {Y B : Prestack k} (V : 𝒱ᵒᵖ ⥤ sheafColours B) [V.Braided]

/-- The product of the values of a word at one point maps to the value of the product. -/
def totalValue (a : LabelWord x 𝒱) (v : Y ⟶ B) :
    a.valuesAt V (fun _ => v) ⟶ (V ⋙ colourPullback v).obj a.total :=
  a.totalFactors (V ⋙ colourPullback v)

/-- The product of the values of a word, pulled back to equal points, maps to the value of the
product of its labels. -/
def pullTotal {Y' : Prestack k} (a : LabelWord x 𝒱) {g : Y ⟶ Y'} {v : Y ⟶ B}
    {v' : Fin (a.length + 1) → (Y' ⟶ B)} (h : ∀ j, g ≫ v' j = v) :
    (colourPullback g).obj (a.valuesAt V v') ⟶ (V ⋙ colourPullback v).obj a.total :=
  inv (pullProduct (h 0) (fun j => h j.succ) _ _) ≫ a.totalValue V v

instance isIso_pullTotal {Y' : Prestack k} (a : LabelWord x 𝒱) {g : Y ⟶ Y'} {v : Y ⟶ B}
    {v' : Fin (a.length + 1) → (Y' ⟶ B)} (h : ∀ j, g ≫ v' j = v) : IsIso (a.pullTotal V h) := by
  unfold pullTotal totalValue
  infer_instance

section Twist

variable (E : sheafColours (Prestack.point k))

/-- Sheaves with a factor from the point. -/
abbrev withFactor (A : sheafColours Y) : sheafColours Y :=
  A ⊗ (colourPullback (toPoint Y)).obj E

/-- Maps from pullbacks of sheaves, with a factor from the point. -/
def mapWithFactor {Y' : Prestack k} {g : Y ⟶ Y'} {A : sheafColours Y'} {A' : sheafColours Y}
    (f : (colourPullback g).obj A ⟶ A') :
    (colourPullback g).obj (withFactor E A) ⟶ withFactor E A' :=
  Functor.OplaxMonoidal.δ (colourPullback g) _ _ ≫
    (f ⊗ₘ eqToHom (colourPullback_obj_of_comp (comp_toPoint g) E).symm)

instance isIso_mapWithFactor {Y' : Prestack k} {g : Y ⟶ Y'} {A : sheafColours Y'}
    {A' : sheafColours Y} (f : (colourPullback g).obj A ⟶ A') [IsIso f] :
    IsIso (mapWithFactor E f) := by
  unfold mapWithFactor
  infer_instance

end Twist

/-- All labels of a word go to one. -/
def allLabels (a : LabelWord x 𝒱) :
    (forgetMarks 0).obj (a.labelSet 0) ⟶ (⟨0, Fin.elim0⟩ : NewLabels.{u + 1} 0) :=
  ⟨fun _ => 0, fun i => ⟨0, Subsingleton.elim (0 : Fin 1) i⟩, fun i => i.elim0⟩

variable [SSet.Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{u + 1}}
  (K : SheafColours P (colourPullbacks hm) (labelledSpreads X B) (firstLabels X B)
    (secondLabels X B))

/-- The colours of the values of labels at one point. -/
def pointColours : 𝒱ᵒᵖ ⥤ 𝒳 :=
  (V ⋙ colourPullback (entryValue X B (⟨0⟩ : Labels.{u} 0))) ⋙ K.colour ⟨0, Fin.elim0⟩

/-- **The colour of a word where all labels are equal** maps to that of the product of the
labels. -/
def toTotal (a : LabelWord x 𝒱) :
    (K.colour ((forgetMarks 0).obj (a.labelSet 0))).obj (a.colour V) ⟶
      (pointColours V K).obj a.total :=
  overSpread K a.allLabels (φ := spreadDiagonal X B fun _ => ⟨0⟩) rfl
    (a.pullTotal V fun _ => spreadDiagonal_entryValue X B _ _)

theorem isStronglyCocartesian_toTotal (a : LabelWord x 𝒱) :
    P.IsStronglyCocartesian (NewLabels.colour.map a.allLabels) (a.toTotal V K) := by
  unfold toTotal overSpread
  exact K.isStronglyCocartesian_arrow _ (a.isIso_pullTotal V _)

section Twist

variable (E : sheafColours (Prestack.point k))

/-- **The colours of words with a factor** from the point. -/
def coloursWith : (Paths (LabelWord x 𝒱))ᵒᵖ ⥤ 𝒳 :=
  pathsOp (F := fun a => (K.colour ((forgetMarks 0).obj (a.labelSet 0))).obj
    (withFactor E (a.colour V))) fun i : _ ⟶ _ =>
      overSpread K ((forgetMarks 0).map (Hom.labels 0 i)) rfl (mapWithFactor E (Hom.colourMap i))

/-- The colours of the values of labels at one point, with a factor from the point. -/
def pointColoursWith : 𝒱ᵒᵖ ⥤ 𝒳 :=
  (V ⋙ colourPullback (entryValue X B (⟨0⟩ : Labels.{u} 0))) ⋙
    tensorRight ((colourPullback (toPoint (spreadPrestack X B (Labels.{u} 0)))).obj E) ⋙
      K.colour ⟨0, Fin.elim0⟩

/-- The colour of a word with a factor from the point, where all labels are equal. -/
def toTotalWith (a : LabelWord x 𝒱) : (coloursWith V K E).obj (op a) ⟶
      (pointColoursWith V K E).obj a.total :=
  overSpread K a.allLabels (φ := spreadDiagonal X B fun _ => ⟨0⟩) rfl
    (mapWithFactor E (a.pullTotal V fun _ => spreadDiagonal_entryValue X B _ _))

theorem isStronglyCocartesian_toTotalWith (a : LabelWord x 𝒱) :
    P.IsStronglyCocartesian (NewLabels.colour.map a.allLabels) (a.toTotalWith V K E) := by
  unfold toTotalWith overSpread
  exact K.isStronglyCocartesian_arrow _ (isIso_mapWithFactor E (a.pullTotal V _))

end Twist

end MainEquivalence.LabelWord

end
