import Canon.Lemmas.MainEquivalence.Reducible.WordMultiples
import Canon.Lemmas.MainEquivalence.Reducible.WordReadings
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordDuality
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordsWithFactor

/-!
# Readings of the objects of words of labels

A functor `S` from a category to sheaves on the stack of local systems has a left adjoint `e`, and
the sheaves of a word of labels and of `D` have a product, whose image under `e` is the object of
the word.  Suppose that the maps from words to an object `T`, as maps from multiples of `e D`, are
exterior maps from `S (e D)` to the products of `S T` with the dual values of the words.  Then they
are the maps from the objects of the words to `T`.  If `S` has a right adjoint and `S (e D)` is a
product of `D`, then the readings of the objects of words are such products, too.

## Main definitions

* `MainEquivalence.LabelWord.dualReading`: the maps from words as maps of sheaves.
* `MainEquivalence.LabelWord.mapMultiples`: the maps from words as maps from objects.

## Main results

* `MainEquivalence.LabelWord.exists_map_multiples`: maps from words are maps from objects.
* `MainEquivalence.LabelWord.exists_iso_multiples`: the readings of the objects are products.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory Opposite SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
  Function

namespace MainEquivalence.LabelWord

variable {k : Type u} [Field k] [CharZero k] {B : Prestack k} {X : Over (Spec (CommRingCat.of k))}
  [IsProper X.hom] {x : point k ⟶ schemeDeRham X} {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱]
  {V : 𝒱 ⥤ sheafColours B} [V.Monoidal] {V' : 𝒱ᵒᵖ ⥤ sheafColours B} [V'.Monoidal]
  (h : DualPairing V V') (L : 𝒱)
  -- the reading of objects
  {𝒞 : Type*} [Category* 𝒞] {e : sheafColours (localSystems X B) ⥤ 𝒞}
  {S : 𝒞 ⥤ sheafColours (localSystems X B)} (adj : e ⊣ S)
  {R : sheafColours (localSystems X B) ⥤ 𝒞} (adjR : S ⊣ R) {W W' : 𝒞 ⥤ 𝒞} (adjW : W ⊣ W')
  -- products with a value at `x`
  (w : W ⋙ S ≅ S ⋙ tensorLeft ((colourPullback (evaluationAt x B)).obj (V.obj L)))
  (s : tensorLeft ((colourPullback (evaluationAt x B)).obj (V.obj L)) ⋙ e ≅ e ⋙ W)
  (hs : ∀ Z, _ ◁ adj.unit.app Z ≫ w.inv.app _ = adj.unit.app _ ≫ S.map (s.hom.app Z))
  (w' : W' ⋙ S ≅ S ⋙ tensorLeft ((colourPullback (evaluationAt x B)).obj (V'.obj (op L))))
  (hw : ∀ {Y T : 𝒞} (g : W.obj Y ⟶ T), S.map (adjW.homEquiv _ _ g) =
    (valueAdjunction x h L).homEquiv _ _ (w.inv.app Y ≫ S.map g) ≫ w'.inv.app T)
  -- the maps from words
  {D : sheafColours (localSystems X B)} {A : WordMaps (LabelWord x 𝒱) (mul L).obj W'}
  (ρ : A.Map (((systemValues x V' L).maps (𝟙 _) (S.obj (e.obj D))).comap S w'.inv))

/-- **Maps from words as maps of sheaves.** -/
def dualReading : A.Map ((sheafMaps h L (S.obj (e.obj D))).comap S w'.inv) :=
  ρ.comp ((dualMap h L _).comap S w'.inv)

variable {a : LabelWord x 𝒱}

theorem bijective_dualReading {T : 𝒞} (hρ : Bijective fun r : A.Hom a T =>
      (colourPullback (prod.fst _ _)).map (adj.unit.app D) ▷ _ ≫ ρ.app r) :
    Bijective fun r : A.Hom a T => a.sheaf V ◁ adj.unit.app D ≫ (dualReading h L w' ρ).app r :=
  (congrArg Bijective (funext fun r => (whiskerLeft_comp_dualMap h L a (adj.unit.app D)
    (ρ.app r)).symm)).mp ((bijective_dualMap h L D a (S.obj T)).comp hρ)

theorem bijective_dualReading_comp {Q : sheafColours (localSystems X B)}
    (hρ : Bijective fun r : A.Hom a (R.obj Q) =>
      ((systemValues x V' L).maps (𝟙 _) (S.obj (e.obj D))).comp (ρ.app r) (adjR.counit.app Q)) :
    Bijective fun r : A.Hom a (R.obj Q) => (dualReading h L w' ρ).app r ≫ adjR.counit.app Q :=
  (congrArg Bijective (funext fun r => (dualMap h L _).app_comp (ρ.app r)
    (adjR.counit.app Q))).mp ((bijective_dualMap h L _ a Q).comp hρ)

include hs in
/-- Products of objects with a value at `x` are read as products of sheaves. -/
theorem unit_mulMultiples (a : LabelWord x 𝒱) :
    (colourPullback (evaluationAt x B)).obj (V.obj L) ◁ adj.unit.app (a.sheaf V ⊗ D) ≫
      w.inv.app _ ≫ S.map (s.inv.app _ ≫ e.map (mulMultiples V D L a).hom) =
    (α_ _ _ _).inv ≫ (multiplyWord x V (𝟭 _) L a.labels.1 a.labels.2 a.crystal).hom ▷ D ≫
      adj.unit.app _ :=
  (unit_comp_map_inv w adj s hs (mulMultiples V D L a).hom).trans (Category.assoc _ _ _)

/-- **Maps from words as maps from objects.** -/
def mapMultiples (φ : A.Map ((sheafMaps h L (S.obj (e.obj D))).comap S w'.inv)) :
    A.Map (WordMaps.ofSheaves e (multiples V D) adjW fun a =>
      s.inv.app _ ≫ e.map (mulMultiples V D L a).hom) :=
  WordMaps.Map.toObjects (K := sheaves V) (D := D) (v := (mul L).obj)
    (adjV := valueAdjunction x h L) (w := w) (σ := w'.inv)
    (τ := fun a => (multiplyWord x V (𝟭 _) L a.labels.1 a.labels.2 a.crystal).hom)
    adj hw (unit_mulMultiples L adj w s hs) φ

include hs hw in
/-- **Maps from words are maps from objects.** -/
theorem exists_map_multiples (hρ : ∀ (a : LabelWord x 𝒱) (T : 𝒞), Bijective fun r : A.Hom a T =>
      (colourPullback (prod.fst _ _)).map (adj.unit.app D) ▷ _ ≫ ρ.app r) :
    ∃ φ : A.Map (WordMaps.ofSheaves e (multiples V D) adjW fun a =>
      s.inv.app _ ≫ e.map (mulMultiples V D L a).hom),
    ∀ a T, Bijective (φ.app (a := a) (T := T)) :=
  ⟨mapMultiples h L adj adjW w s hs w' hw (dualReading h L w' ρ), fun a T =>
    (adj.homEquiv _ _).symm.bijective.comp (bijective_dualReading h L adj w' ρ (hρ a T))⟩

include hs hw in
/-- **Readings of the objects of words.** If the reading of `e D` is the product of `D` with `C`,
then those of the objects of words are products with `C`, compatibly with maps of words and with
products with values at `x`. -/
theorem exists_iso_multiples (hρ : ∀ (a : LabelWord x 𝒱) (T : 𝒞), Bijective fun r : A.Hom a T =>
      (colourPullback (prod.fst _ _)).map (adj.unit.app D) ▷ _ ≫ ρ.app r)
    (hρ' : ∀ (a : LabelWord x 𝒱) (Q : sheafColours (localSystems X B)),
      Bijective fun r : A.Hom a (R.obj Q) =>
        ((systemValues x V' L).maps (𝟙 _) (S.obj (e.obj D))).comp (ρ.app r) (adjR.counit.app Q))
    {C : sheafColours (localSystems X B)} (i : S.obj (e.obj D) ≅ D ⊗ C) :
    ∃ ω : ∀ a, S.obj (e.obj ((multiples V D).obj a)) ≅ (multiples V D).obj a ⊗ C,
      (∀ {a b} (j : a ⟶ b), S.map (e.map ((multiples V D).map j)) ≫ (ω b).hom =
        (ω a).hom ≫ (multiples V D).map j ▷ C) ∧
      ∀ a, S.map (s.inv.app _ ≫ e.map (mulMultiples V D L a).hom) ≫ (ω _).hom =
        w.hom.app _ ≫ _ ◁ (ω a).hom ≫ (α_ _ _ _).inv ≫ (mulMultiples V D L a).hom ▷ C :=
  exists_wordMultiples_of_iso (K := sheaves V) (D := D) (v := (mul L).obj)
    (τ := fun a => (multiplyWord x V (𝟭 _) L a.labels.1 a.labels.2 a.crystal).hom)
    adj adjR (valueAdjunction x h L) adjW w hw (unit_mulMultiples L adj w s hs)
    (dualReading h L w' ρ)
    (fun a T => bijective_dualReading h L adj w' ρ (hρ a T))
    (fun a Q => bijective_dualReading_comp h L adjR w' ρ (hρ' a Q)) i

end MainEquivalence.LabelWord

end
