import Canon.Lemmas.MainEquivalence.Reducible.Proofs.OtherSystemValues
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ReadingLaws
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.SystemColourSteps
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.SystemProducts
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ValueReadings
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordActions

/-!
# Values of words on local systems with points, read at a point

Let words of labels have values on local systems with points, which are products of the colours of
the words with sheaves at the first point. This file shows that their pullbacks to the tuples of
points that begin with `x` are read as the products of the values of the labels with sheaves on
local systems, compatibly with maps of words and with further factors of the first label.

## Main definitions and results

* `MainEquivalence.LabelWord.readValue`: the value of a word, read as a product.
* `MainEquivalence.LabelWord.exists_reading`: these are readings of all words.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral LanglandsSpectral.RankOne MonoidalCategory Opposite SatakeTheory.CoarseFunctor
  SatakeTheory.MainEquivalence
open CategoryTheory.Functor.LaxMonoidal (μ)
open CategoryTheory.Functor.OplaxMonoidal (δ)
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.MainEquivalence.SystemOp (relabel_restrict systemRelabel_comp)
open SatakeTheory.Tori (entryPoint entryValue)

namespace SatakeTheory.MainEquivalence.PointedSpaces.Splitting

open _root_.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {P : PointedSpaces X} {G : Prestack k} (s : P.Splitting G) {x : point k ⟶ schemeDeRham X}
  {𝒱 𝒞 𝒩 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱] [Category* 𝒞] [Category* 𝒩] {U : 𝒱}
  {W : 𝒞 ⥤ 𝒞} {K : ∀ a : LabelWord x 𝒱, 𝒞 ⥤ sheafColours (P.space (a.length + 1))}
  {g : ∀ {a b : LabelWord x 𝒱} (i : a.Hom b), K b ⋙ colourPullback (P.relabel i.labelMap) ⟶ K a}
  {t : ∀ a : LabelWord x 𝒱, K ((LabelWord.mul U).obj a) ⟶ W ⋙ K a}
  {Λ : 𝒩 ⥤ 𝒩} {J : 𝒞 ⥤ 𝒩} {τ : J ⋙ Λ ⟶ W ⋙ J}
  {value : ∀ a : LabelWord x 𝒱, 𝒩 ⥤ sheafColours (prod G (pointTuples X a.length))}
  {valueMap : ∀ {a b : LabelWord x 𝒱} (i : a.Hom b),
    value b ⋙ colourPullback (prod.map (𝟙 G) i.tuples) ⟶ value a}
  {stepValue : ∀ a : LabelWord x 𝒱, value ((LabelWord.mul U).obj a) ⋙
    colourPullback (prod.map (𝟙 G) (𝟙 (pointTuples X a.length))) ⟶ Λ ⋙ value a}

/-- Readings of the values of words at a point, from their laws. -/
def reading (app : ∀ a : LabelWord x 𝒱, K a ⋙ colourPullback (s.atPoint x a.length) ⟶ J ⋙ value a)
    (map_app : ∀ {a b : LabelWord x 𝒱} (i : a.Hom b) (T : 𝒞),
      (eqToHom (obj_obj_eq (s.colourPullback_atPoint i) ((K b).obj T)) ≫
        (colourPullback (s.atPoint x a.length)).map ((g i).app T)) ≫ (app a).app T =
      (colourPullback (prod.map (𝟙 G) i.tuples)).map ((app b).app T) ≫ (valueMap i).app (J.obj T))
    (step_app : ∀ (a : LabelWord x 𝒱) (T : 𝒞),
      (eqToHom (obj_obj_eq (s.colourPullback_atPoint_id a.length)
          ((K ((LabelWord.mul U).obj a)).obj T)) ≫
        (colourPullback (s.atPoint x a.length)).map ((t a).app T)) ≫ (app a).app (W.obj T) =
      (colourPullback (prod.map (𝟙 G) (𝟙 (pointTuples X a.length)))).map
        ((app ((LabelWord.mul U).obj a)).app T) ≫ (stepValue a).app (J.obj T) ≫
          (value a).map (τ.app T)) :
    WordValues.Others.Reading (D := s.wordValues K g t)
      { value := value, valueMap := valueMap, stepValue := stepValue } J τ where
  app := app
  map_app := map_app
  step_app := step_app

end SatakeTheory.MainEquivalence.PointedSpaces.Splitting

namespace MainEquivalence.LabelWord

attribute [local instance] quasicategory_dgAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {B : Prestack k}
  {x : point k ⟶ schemeDeRham X} {z : point k ⟶ tuplesDeRham X (Labels.{u} 0)}
  (hz : ∀ j, z ≫ entryPoint X j = x)
  {s : localSystems X B ⟶ localSystemsWithTuples X B (Labels.{u} 0)}
  (hs : s ≫ forgetTuple X B _ = 𝟙 _) (hs' : s ≫ prod.snd _ _ = toPoint _ ≫ z)
  {𝒱 𝒞 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱] [Category* 𝒞] {V : 𝒱ᵒᵖ ⥤ sheafColours B}
  {S : 𝒞 ⥤ sheafColours (localSystemsWithTuples X B (Labels.{u} 0))}
  {S' : 𝒞 ⥤ sheafColours (localSystems X B)} (γ : S' ≅ S ⋙ colourPullback s)
  {K : ∀ a : LabelWord x 𝒱, 𝒞 ⥤ sheafColours ((systemSpaces X B).space (a.length + 1))}
  (ν : ∀ a : LabelWord x 𝒱, S ⋙ systemRelabel (firstLabel a.length) ⋙
      tensorLeft ((systemRestrict (isCoCartesianFamily_moduleFamilyProj k) X B a.length).obj
        (a.colour V)) ≅ K a)

/-- **The value of a word, read at a point**, is the product of the values of its labels with a
sheaf on local systems. -/
def readValue (a : LabelWord x 𝒱) : K a ⋙ colourPullback ((splitSystems X B).atPoint x a.length) ⟶
    S' ⋙ colourPullback (prod.fst _ (pointTuples X a.length)) ⋙ tensorLeft (a.dualValues V) :=
  Functor.whiskerRight (ν a).inv _ ≫ Functor.whiskerLeft S (systemProduct hz hs hs' V a).hom ≫
    Functor.whiskerRight γ.inv (colourPullback (prod.fst _ _) ⋙ tensorLeft (a.dualValues V))

omit [MonoidalCategory 𝒱] in
theorem readValue_app (a : LabelWord x 𝒱) (T : 𝒞) : (readValue hz hs hs' γ ν a).app T =
    (colourPullback ((splitSystems X B).atPoint x a.length)).map ((ν a).inv.app T) ≫
      (systemProduct hz hs hs' V a).hom.app (S.obj T) ≫
        a.dualValues V ◁ (colourPullback (prod.fst _ (pointTuples X a.length))).map
          (γ.inv.app T) :=
  rfl

omit [MonoidalCategory 𝒱] in
/-- The value of a word, read at a point, as one product of arrows. -/
private theorem readValue_app_eq (a : LabelWord x 𝒱) (T : 𝒞) : (readValue hz hs hs' γ ν a).app T =
    (colourPullback ((splitSystems X B).atPoint x a.length)).map ((ν a).inv.app T) ≫
      δ (colourPullback ((splitSystems X B).atPoint x a.length)) _ _ ≫
        (eqToHom (colourPullback_obj_of_comp rfl (a.colour V)).symm ≫ (a.systemColour V).hom ⊗ₘ
          eqToHom (atPoint_systemRelabel_obj hz hs hs' a.length (S.obj T)) ≫
            (colourPullback (prod.fst _ (pointTuples X a.length))).map (γ.inv.app T)) := by
  rw [readValue_app]
  refine congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))
  rw [← id_tensorHom]
  exact (tensorHom_comp_tensorHom ..).trans (congrArg (· ⊗ₘ _) (Category.comp_id _))

variable [V.Monoidal] {U : 𝒱} {W : 𝒞 ⥤ 𝒞}
  {g : ∀ {a b : LabelWord x 𝒱} (i : a.Hom b),
    K b ⋙ colourPullback ((systemSpaces X B).relabel i.labelMap) ⟶ K a}
  {t : ∀ a : LabelWord x 𝒱, K ((LabelWord.mul U).obj a) ⟶ W ⋙ K a}

/-- Maps of words, under the readings. -/
private theorem map_readValue {a b : LabelWord x 𝒱} (i : a.Hom b) (T : 𝒞)
    {u : (systemRelabel i.labelMap).obj ((K b).obj T) ⟶ (K a).obj T}
    (h : μ (systemRelabel i.labelMap) _ _ ≫ (systemRelabel i.labelMap).map ((ν b).hom.app T) ≫ u =
      (eqToHom (relabel_restrict i.labelMap (b.colour V)).symm ≫
          (systemRestrict _ X B a.length).map i.colourMap ⊗ₘ
        eqToHom (systemRelabel_comp (φ := firstLabel b.length) (χ := i.labelMap)
          (ω := firstLabel a.length) (fun _ => rfl) (S.obj T)).symm) ≫ (ν a).hom.app T) :
    (eqToHom (obj_obj_eq ((splitSystems X B).colourPullback_atPoint i) ((K b).obj T)) ≫
        (colourPullback ((splitSystems X B).atPoint x a.length)).map u) ≫
          (readValue hz hs hs' γ ν a).app T =
      (colourPullback (prod.map (𝟙 (localSystems X B)) i.tuples)).map
          ((readValue hz hs hs' γ ν b).app T) ≫
        (pullProducts (i.pullValues i.tuples_labelPoints)).app (S'.obj T) := by
  obtain ⟨e, _, he⟩ := exists_colourPullback_square ((splitSystems X B).tuples_atPoint i)
  rw [readValue_app_eq, readValue_app_eq, pullProducts_app]
  exact map_reading_obj (A := colourPullback ((splitSystems X B).atPoint x a.length))
    (A' := colourPullback ((splitSystems X B).atPoint x b.length))
    (R := colourPullback ((systemSpaces X B).relabel i.labelMap))
    (F := colourPullback (prod.map (𝟙 (localSystems X B)) i.tuples))
    (Q := systemRestrict _ X B a.length) (H := colourPullback (atSystems x B a.length))
    (K := colourPullback (prod.fst _ (pointTuples X a.length)))
    (K' := colourPullback (prod.fst _ (pointTuples X b.length)))
    e.hom he ((ν a).app T) ((ν b).app T) h (i.map_systemColour V)
    (colourPullback_map_eqToHom rfl i.colourMap) _
    (colourPullback_map_eqToHom (prodMap_id_fst _ i.tuples) (γ.inv.app T)) _ _

/-- The colour of a word takes up a further label. -/
private theorem isIso_colourMul (a : LabelWord x 𝒱) : IsIso (a.colourMul V U) :=
  inferInstanceAs (IsIso (a.valuesMul V U fun j => entryValue X B (⟨j⟩ : Labels.{u} a.length)))

variable (B) in
/-- Restriction at a point is a composite of monoidal functors. -/
private theorem exists_restrictAtPoint (x : point k ⟶ schemeDeRham X) (n : ℕ) :
    ∃ e : colourPullback (atSystems x B n) ⟶
        systemRestrict (isCoCartesianFamily_moduleFamilyProj k) X B n ⋙
          colourPullback ((splitSystems X B).atPoint x n),
      NatTrans.IsMonoidal e ∧ ∀ M, e.app M = eqToHom (colourPullback_obj_of_comp rfl M) :=
  SatakeTheory.MainEquivalence.exists_colourPullback_comp_monoidal rfl

include hz hs hs' in
/-- Sheaves at the first point, at a point, are a composite of monoidal functors. -/
private theorem exists_relabelAtPoint (n : ℕ) :
    ∃ e : systemRelabel (hm := isCoCartesianFamily_moduleFamilyProj k) (X := X) (W := B)
          (firstLabel n) ⋙ colourPullback ((splitSystems X B).atPoint x n) ⟶
        colourPullback s ⋙ colourPullback (prod.fst _ (pointTuples X n)),
      NatTrans.IsMonoidal e ∧ ∀ M, e.app M = eqToHom (atPoint_systemRelabel_obj hz hs hs' n M) :=
  let ⟨e, he, he'⟩ := exists_colourPullback_square (atPoint_comp_relabel hz hs hs' n)
  ⟨e.hom, he, he'⟩

omit [V.Monoidal] in
/-- The value of a word with a further factor, read at a point, as one product of arrows. -/
private theorem readValue_mul_app (a : LabelWord x 𝒱) (T : 𝒞) :
    (readValue hz hs hs' γ ν ((mul U).obj a)).app T =
      (colourPullback ((splitSystems X B).atPoint x a.length)).map
          ((ν ((mul U).obj a)).inv.app T) ≫
        δ (colourPullback ((splitSystems X B).atPoint x a.length))
            ((systemRestrict (isCoCartesianFamily_moduleFamilyProj k) X B a.length).obj
              (((mul U).obj a).colour V))
            ((systemRelabel (firstLabel a.length)).obj (S.obj T)) ≫
          (eqToHom (colourPullback_obj_of_comp rfl (((mul U).obj a).colour V)).symm ≫
              (((mul U).obj a).systemColour V).hom ⊗ₘ
            eqToHom (atPoint_systemRelabel_obj hz hs hs' a.length (S.obj T)) ≫
              (colourPullback (prod.fst _ (pointTuples X a.length))).map (γ.inv.app T)) :=
  readValue_app_eq hz hs hs' γ ν ((mul U).obj a) T

set_option maxHeartbeats 800000 in -- products of arrows under composite functors are compared
/-- A further factor of the first label, under the readings. -/
private theorem step_readValue (a : LabelWord x 𝒱) (T : 𝒞)
    {l : (systemRestrict (isCoCartesianFamily_moduleFamilyProj k) X B 0).obj (pointValue V U) ⊗
      S.obj T ⟶ S.obj (W.obj T)}
    (h : (systemRestrict (isCoCartesianFamily_moduleFamilyProj k) X B a.length).map
          (a.colourMul V U) ▷ _ ≫ (ν ((mul U).obj a)).hom.app T ≫ (t a).app T =
      δ (systemRestrict (isCoCartesianFamily_moduleFamilyProj k) X B a.length) _ _ ▷ _ ≫
        (α_ _ _ _).hom ≫ _ ◁ ((eqToHom (restrict_firstValue a.length _) ⊗ₘ 𝟙 _) ≫
          μ (systemRelabel (firstLabel a.length)) _ _ ≫
            (systemRelabel (firstLabel a.length)).map l) ≫ (ν a).hom.app (W.obj T))
    {j : (colourPullback (evaluationAt x B)).obj (V.obj (op U)) = (colourPullback s).obj
      ((systemRestrict (isCoCartesianFamily_moduleFamilyProj k) X B 0).obj (pointValue V U))}
    {w : (colourPullback (evaluationAt x B)).obj (V.obj (op U)) ⊗ S'.obj T ⟶ S'.obj (W.obj T)}
    (hw : (eqToHom j ⊗ₘ γ.hom.app T) ≫ μ (colourPullback s) _ _ ≫ (colourPullback s).map l =
      w ≫ γ.hom.app (W.obj T)) :
    (colourPullback ((splitSystems X B).atPoint x a.length)).map ((t a).app T) ≫
        (readValue hz hs hs' γ ν a).app (W.obj T) =
      (readValue hz hs hs' γ ν ((mul U).obj a)).app T ≫
        (splitTensor (F := colourPullback (prod.fst (localSystems X B) (pointTuples X a.length)))
          (a.factorValues V U)).app (S'.obj T) ≫ a.dualValues V ◁
            (colourPullback (prod.fst (localSystems X B) (pointTuples X a.length))).map w := by
  obtain ⟨e₀, _, he₀⟩ := exists_restrictAtPoint B x a.length
  obtain ⟨e, _, he⟩ := exists_relabelAtPoint hz hs hs' a.length
  exact step_reading (R₀ := systemRestrict _ X B a.length)
    (A := colourPullback ((splitSystems X B).atPoint x a.length))
    (H := colourPullback (atSystems x B a.length))
    (R := systemRelabel (hm := isCoCartesianFamily_moduleFamilyProj k) (firstLabel a.length))
    (σ := colourPullback s) (F := colourPullback (prod.fst _ (pointTuples X a.length))) (j := j)
    (l := l) (hp := restrict_firstValue a.length _) e₀ he₀ e he (isIso_colourMul a)
    ((ν ((mul U).obj a)).app T) ((ν a).app (W.obj T)) h (systemColour_mul V U a) (γ.app T)
    (γ.app (W.obj T)) hw (readValue_mul_app hz hs hs' γ ν a T)
    (readValue_app_eq hz hs hs' γ ν a (W.obj T))

/-- Squares under a functor that is the identity. -/
private theorem eqToHom_comp_square {ℒ : Type*} [Category* ℒ] {I : ℒ ⥤ ℒ} (hI : I = 𝟭 ℒ)
    {a b c d e : ℒ} {f : a ⟶ b} {q : b ⟶ e} {p : a ⟶ c} {r : c ⟶ d} {s : d ⟶ e}
    (h : f ≫ q = p ≫ r ≫ s) (e₁ : I.obj a = a) (e₂ : I.obj c = c) :
    (eqToHom e₁ ≫ f) ≫ q = I.map p ≫ (eqToHom e₂ ≫ r) ≫ s := by
  subst hI
  simpa using h

/-- A further factor of the first label, as a step of the values. -/
private theorem step_readValue_eq (a : LabelWord x 𝒱) (T : 𝒞)
    {w : (colourPullback (evaluationAt x B)).obj (V.obj (op U)) ⊗ S'.obj T ⟶ S'.obj (W.obj T)}
    (h : (colourPullback ((splitSystems X B).atPoint x a.length)).map ((t a).app T) ≫
        (readValue hz hs hs' γ ν a).app (W.obj T) =
      (readValue hz hs hs' γ ν ((mul U).obj a)).app T ≫
        (splitTensor (F := colourPullback (prod.fst (localSystems X B) (pointTuples X a.length)))
          (a.factorValues V U)).app (S'.obj T) ≫ a.dualValues V ◁
            (colourPullback (prod.fst (localSystems X B) (pointTuples X a.length))).map w) :
    (eqToHom (obj_obj_eq ((splitSystems X B).colourPullback_atPoint_id a.length)
          ((K ((LabelWord.mul U).obj a)).obj T)) ≫
        (colourPullback ((splitSystems X B).atPoint x a.length)).map ((t a).app T)) ≫
          (readValue hz hs hs' γ ν a).app (W.obj T) =
      (colourPullback (prod.map (𝟙 (localSystems X B)) (𝟙 (pointTuples X a.length)))).map
        ((readValue hz hs hs' γ ν ((LabelWord.mul U).obj a)).app T) ≫
          ((systemValues x V U).stepValue a).app (S'.obj T) ≫
            ((systemValues x V U).value a).map w :=
  (eqToHom_comp_square (colourPullback_of_id (prodMap_eq_id rfl)) h _ _).trans
    (congrArg (fun m => _ ≫ m ≫ _) (systemValues_stepValue_app V U a (S'.obj T)).symm)

/-- **Values of words on local systems with points are read at a point** as products of the values
of their labels with sheaves on local systems. -/
theorem exists_reading {w : W ⋙ S' ≅ S' ⋙ tensorLeft ((colourPullback (evaluationAt x B)).obj
      (V.obj (op U)))}
    (hg : ∀ {a b : LabelWord x 𝒱} (i : a.Hom b) (T : 𝒞),
      μ (systemRelabel i.labelMap) _ _ ≫ (systemRelabel i.labelMap).map ((ν b).hom.app T) ≫
          (g i).app T =
        (eqToHom (relabel_restrict i.labelMap (b.colour V)).symm ≫
            (systemRestrict _ X B a.length).map i.colourMap ⊗ₘ
          eqToHom (systemRelabel_comp (φ := firstLabel b.length) (χ := i.labelMap)
            (ω := firstLabel a.length) (fun _ => rfl) (S.obj T)).symm) ≫ (ν a).hom.app T)
    {l : ∀ T : 𝒞, (systemRestrict (isCoCartesianFamily_moduleFamilyProj k) X B 0).obj
      (pointValue V U) ⊗ S.obj T ⟶ S.obj (W.obj T)}
    (ht : ∀ (a : LabelWord x 𝒱) (T : 𝒞),
      (systemRestrict (isCoCartesianFamily_moduleFamilyProj k) X B a.length).map
            (a.colourMul V U) ▷ _ ≫ (ν ((mul U).obj a)).hom.app T ≫ (t a).app T =
        δ (systemRestrict (isCoCartesianFamily_moduleFamilyProj k) X B a.length) _ _ ▷ _ ≫
          (α_ _ _ _).hom ≫ _ ◁ ((eqToHom (restrict_firstValue a.length _) ⊗ₘ 𝟙 _) ≫
            μ (systemRelabel (firstLabel a.length)) _ _ ≫
              (systemRelabel (firstLabel a.length)).map (l T)) ≫ (ν a).hom.app (W.obj T))
    {j : (colourPullback (evaluationAt x B)).obj (V.obj (op U)) = (colourPullback s).obj
      ((systemRestrict (isCoCartesianFamily_moduleFamilyProj k) X B 0).obj (pointValue V U))}
    (hw : ∀ T, (eqToHom j ⊗ₘ γ.hom.app T) ≫ μ (colourPullback s) _ _ ≫
      (colourPullback s).map (l T) = w.inv.app T ≫ γ.hom.app (W.obj T)) :
    ∃ κ : (dualOthers (K := K) (g := g) (t := t) V U).Reading S' w.inv,
      ∀ a, κ.app a = readValue hz hs hs' γ ν a :=
  ⟨(splitSystems X B).reading (J := S') (τ := w.inv) (value := (systemValues x V U).value)
    (valueMap := (systemValues x V U).valueMap) (stepValue := (systemValues x V U).stepValue)
    (fun a => readValue hz hs hs' γ ν a) (fun i T => map_readValue hz hs hs' γ ν i T (hg i T))
    (fun a T => step_readValue_eq hz hs hs' γ ν a T
      (step_readValue hz hs hs' γ ν a T (ht a T) (hw T))), fun _ => rfl⟩

end MainEquivalence.LabelWord

end
