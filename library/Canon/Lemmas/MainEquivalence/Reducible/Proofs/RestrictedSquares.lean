import Canon.Lemmas.MainEquivalence.Reducible.Proofs.RestrictedSplits
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.RestrictedWords

/-!
# Restriction of words and of their maps

Along a map of the labels, words of labels restrict to the words of the restricted labels.  This
commutes with maps of labels and of crystals, with the exchange of neighbouring labels, with labels
that move and with labels that come together.

## Main results

* `SatakeTheory.MainEquivalence.wordMap_comp_restrictWord`: maps of words from squares of values.
* `SatakeTheory.MainEquivalence.restrictWord_naturality`: maps of labels and of crystals.
* `SatakeTheory.MainEquivalence.restrictWord_exchange`: neighbouring labels change places.
* `SatakeTheory.MainEquivalence.restrictWord_move`: a label moves.
* `SatakeTheory.MainEquivalence.restrictWord_join`: two labels come together.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory SatakeTheory.CoarseFunctor Functor.LaxMonoidal
  _root_.MainEquivalence

open SatakeTheory.Tori (entryPoint)

namespace SatakeTheory.MainEquivalence

section General

variable {k : Type u} [Field k] [CharZero k] {Y Y' Y₀ Y₀' T T' : Prestack k} {f : Y₀ ⟶ Y}
  {g : Y ⟶ Y'} {g₀ : Y₀ ⟶ Y₀'} {f' : Y₀' ⟶ Y'} {s : Y ⟶ T} {s₀ : Y₀ ⟶ T} {s' : Y' ⟶ T'}
  {s₀' : Y₀' ⟶ T'} {t : T ⟶ T'}

/-- The product of a square of values with a crystal. -/
private theorem arrowMul_square (w : f ≫ g = g₀ ≫ f') (h : f ≫ s = s₀) (h' : f' ≫ s' = s₀')
    (ht : s ≫ t = g ≫ s') (ht₀ : s₀ ≫ t = g₀ ≫ s₀') {M : sheafColours Y} {M' : sheafColours Y'}
    {M₀ : sheafColours Y₀} {M₀' : sheafColours Y₀'} {r : M₀ ⟶ (colourPullback f).obj M}
    {r' : M₀' ⟶ (colourPullback f').obj M'} {φ : M ⟶ (colourPullback g).obj M'}
    {φ₀ : M₀ ⟶ (colourPullback g₀).obj M₀'}
    (hφ : r ≫ (colourPullback f).map φ ≫ eqToHom (colourPullback_obj_comm w M') =
      φ₀ ≫ (colourPullback g₀).map r') (P : sheafColours T') :
    arrowMul (colourPullback f) r
        (eqToHom (colourPullback_obj_of_comp h ((colourPullback t).obj P))) ≫
      (colourPullback f).map ((φ ⊗ₘ eqToHom (colourPullback_obj_eq ht P)) ≫
        μ (colourPullback g) _ _) ≫
          eqToHom (colourPullback_obj_comm w (M' ⊗ (colourPullback s').obj P)) =
      ((φ₀ ⊗ₘ eqToHom (colourPullback_obj_eq ht₀ P)) ≫ μ (colourPullback g₀) _ _) ≫
        (colourPullback g₀).map
          (arrowMul (colourPullback f') r' (eqToHom (colourPullback_obj_of_comp h' P))) := by
  obtain ⟨e, _, he⟩ := exists_colourPullback_square w
  exact tensor_eqToHom_square (F := colourPullback f) (G := colourPullback g)
    (F' := colourPullback f') (G₀ := colourPullback g₀) (colourPullback_obj_comm w) he hφ
    (colourPullback_obj_eq ht P) (colourPullback_obj_of_comp h ((colourPullback t).obj P))
    (colourPullback_obj_eq ht₀ P) (colourPullback_obj_of_comp h' P)

end General

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {B B₀ : Prestack k} (x : point k ⟶ schemeDeRham X) (b : B₀ ⟶ B) {𝒱 𝒲 : Type*} [Category* 𝒱]
  [Category* 𝒲] (V : 𝒱 ⥤ sheafColours B) (E : 𝒲 ⥤ 𝒱) {n : ℕ}

/-- Restriction of values is natural. -/
theorem restrictedValues_naturality {L L' : 𝒱 × (Fin n → 𝒲)} (g : L ⟶ L') :
    (wordValues x (V ⋙ colourPullback b) E n).map g ≫ restrictedValues x b V E L'.1 L'.2 =
      restrictedValues x b V E L.1 L.2 ≫
        (restrictTuples X b n).map ((wordValues x V E n).map g) :=
  restrictProduct_naturality (prodMap_comp_fixedPoint b x n) (prodMap_comp_universalValue b)
    (V.map g.1) fun j => V.map (E.map (g.2 j))

omit [CharZero k] in
/-- The value at `x` does not depend on the points of a tuple. -/
theorem fst_comp_evaluationAt {m n : ℕ} (f : pointTuples X m ⟶ pointTuples X n) (B : Prestack k) :
    prod.map (𝟙 (localSystems X B)) f ≫ prod.fst _ _ ≫ evaluationAt x B =
      prod.fst _ _ ≫ evaluationAt x B := by
  rw [← Category.assoc, prod.map_fst, Category.comp_id]

section Values

variable [MonoidalCategory 𝒱] [V.Monoidal]

variable {x} in
/-- Restriction of values commutes with labels that move. -/
theorem restrictedValues_move {f : pointTuples X n ⟶ pointTuples X (n + 1)}
    (h₀ : f ≫ entryPoint X ⟨0⟩ = toPoint _ ≫ x)
    (hf : ∀ j : Fin n, f ≫ entryPoint X ⟨j.succ⟩ = entryPoint X ⟨j⟩) (U : 𝒱) (W₀ : 𝒲)
    (W : Fin n → 𝒲) : restrictedValues x b V E (U ⊗ E.obj W₀) W ≫
      (restrictTuples X b n).map (moveValues V E h₀ hf U W₀ W) ≫
        eqToHom (colourPullback_obj_comm (prodMap_square (localSystemsMap X b) f).symm
          ((wordValues x V E (n + 1)).obj (U, Fin.cons W₀ W))) =
      moveValues (V ⋙ colourPullback b) E h₀ hf U W₀ W ≫
        (colourPullback (prod.map (𝟙 (localSystems X B₀)) f)).map
          (restrictedValues x b V E U (Fin.cons W₀ W)) :=
  restrictValues_split V E (v := universalValue X B) (v' := universalValue X B)
    (v₀ := universalValue X B₀) (v₀' := universalValue X B₀)
    (prodMap_square (localSystemsMap X b) f).symm (prodMap_comp_fixedPoint b x n)
    (prodMap_comp_universalValue b) (fst_comp_evaluationAt x f B)
    (prodMap_universalValue_of_point h₀) (fun j => prodMap_universalValue (hf j))
    (fst_comp_evaluationAt x f B₀) (prodMap_universalValue_of_point h₀)
    (fun j => prodMap_universalValue (hf j)) (prodMap_comp_fixedPoint b x (n + 1))
    (prodMap_comp_universalValue b) U W₀ W

/-- Restriction of values commutes with labels that come together. -/
theorem restrictedValues_join [MonoidalCategory 𝒲] [E.Monoidal]
    {f : pointTuples X (n + 1) ⟶ pointTuples X (n + 2)}
    (h₀ : f ≫ entryPoint X ⟨0⟩ = entryPoint X ⟨0⟩)
    (hf : ∀ j : Fin (n + 1), f ≫ entryPoint X ⟨j.succ⟩ = entryPoint X ⟨j⟩) (U : 𝒱) (W₀ : 𝒲)
    (W : Fin (n + 1) → 𝒲) :
    restrictedValues x b V E U (Fin.cons (W₀ ⊗ W 0) fun j => W j.succ) ≫
      (restrictTuples X b (n + 1)).map (joinValues x V E h₀ hf U W₀ W) ≫
        eqToHom (colourPullback_obj_comm (prodMap_square (localSystemsMap X b) f).symm
          ((wordValues x V E (n + 2)).obj (U, Fin.cons W₀ W))) =
      joinValues x (V ⋙ colourPullback b) E h₀ hf U W₀ W ≫
        (colourPullback (prod.map (𝟙 (localSystems X B₀)) f)).map
          (restrictedValues x b V E U (Fin.cons W₀ W)) :=
  restrictValues_splitMoving V E (v := universalValue X B) (v' := universalValue X B)
    (v₀ := universalValue X B₀) (v₀' := universalValue X B₀)
    (prodMap_square (localSystemsMap X b) f).symm (prodMap_comp_fixedPoint b x (n + 1))
    (prodMap_comp_universalValue b) (fst_comp_evaluationAt x f B) (prodMap_universalValue h₀)
    (fun j => prodMap_universalValue (hf j)) (fst_comp_evaluationAt x f B₀)
    (prodMap_universalValue h₀) (fun j => prodMap_universalValue (hf j))
    (prodMap_comp_fixedPoint b x (n + 2)) (prodMap_comp_universalValue b) U W₀ W

end Values

variable [IsProper X.hom]

/-- Restriction of words is natural. -/
theorem restrictWord_naturality {L L' : (𝒱 × (Fin n → 𝒲)) × sheafColours (pointTuples X n)}
    (g : L ⟶ L') :
    (colourPullback (localSystemsMap X b)).map ((labelWords x V E n).map g) ≫
        (restrictWord x b V E L'.1.1 L'.1.2 L'.2).hom =
      (restrictWord x b V E L.1.1 L.1.2 L.2).hom ≫
        (labelWords x (V ⋙ colourPullback b) E n).map g := by
  refine (map_comp_restrictIntegral _ _).trans (Eq.trans ?_ (restrictIntegral_comp_map _ _).symm)
  refine congrArg (restrictIntegral _) ?_
  have key := tensorHom_comp_μ (restrictTuples X b n) (restrictedValues_naturality x b V E g.1)
    (colourPullback_map_eqToHom ((prod.map_snd (localSystemsMap X b)
      (𝟙 (pointTuples X n))).trans (Category.comp_id _)) g.2)
  rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]
  exact key.symm

/-- **Restriction of words commutes with maps of words** if the values do. -/
theorem wordMap_comp_restrictWord {m : ℕ} {f : pointTuples X m ⟶ pointTuples X n} {U U' : 𝒱}
    {W : Fin m → 𝒲} {W' : Fin n → 𝒲} {φ : (wordValues x V E m).obj (U, W) ⟶
      (colourPullback (prod.map (𝟙 (localSystems X B)) f)).obj ((wordValues x V E n).obj (U', W'))}
    {φ₀ : (wordValues x (V ⋙ colourPullback b) E m).obj (U, W) ⟶
      (colourPullback (prod.map (𝟙 (localSystems X B₀)) f)).obj
        ((wordValues x (V ⋙ colourPullback b) E n).obj (U', W'))}
    (h : restrictedValues x b V E U W ≫ (restrictTuples X b m).map φ ≫ eqToHom
      (colourPullback_obj_comm (prodMap_square (localSystemsMap X b) f).symm
        ((wordValues x V E n).obj (U', W'))) =
      φ₀ ≫ (colourPullback (prod.map (𝟙 (localSystems X B₀)) f)).map
        (restrictedValues x b V E U' W')) (P : sheafColours (pointTuples X n)) :
    (colourPullback (localSystemsMap X b)).map (wordMap φ P) ≫
        (restrictWord x b V E U' W' P).hom =
      (restrictWord x b V E U W _).hom ≫ wordMap φ₀ P := by
  refine integralMap_comp_restrictIntegral ?_
  have key := arrowMul_square (w := (prodMap_square (localSystemsMap X b) f).symm)
    ((prod.map_snd (localSystemsMap X b) (𝟙 (pointTuples X m))).trans (Category.comp_id _))
    ((prod.map_snd (localSystemsMap X b) (𝟙 (pointTuples X n))).trans (Category.comp_id _))
    (prod.map_snd (𝟙 (localSystems X B)) f).symm (prod.map_snd (𝟙 (localSystems X B₀)) f).symm h P
  rw [IsIso.eq_inv_comp, Functor.map_inv, ← Category.assoc, ← Category.assoc, IsIso.comp_inv_eq,
    Category.assoc]
  exact key

/-- Restriction of words commutes with the exchange of neighbouring labels. -/
theorem restrictWord_exchange (i : Fin n) {s : pointTuples X (n + 1) ⟶ pointTuples X (n + 1)}
    (hs : ∀ j, s ≫ entryPoint X ⟨j⟩ = entryPoint X ⟨exchangeIndex i j⟩) (U : 𝒱)
    (W : Fin (n + 1) → 𝒲) (P : sheafColours (pointTuples X (n + 1))) :
    (colourPullback (localSystemsMap X b)).map (wordMap (exchangeValues x V E i hs U W) P) ≫
        (restrictWord x b V E U _ P).hom =
      (restrictWord x b V E U W _).hom ≫
        wordMap (exchangeValues x (V ⋙ colourPullback b) E i hs U W) P :=
  wordMap_comp_restrictWord x b V E (restrictedValues_exchange x b V E i hs U W) P

variable [MonoidalCategory 𝒱] [V.Monoidal]

variable {x} in
/-- Restriction of words commutes with labels that move. -/
theorem restrictWord_move {f : pointTuples X n ⟶ pointTuples X (n + 1)}
    (h₀ : f ≫ entryPoint X ⟨0⟩ = toPoint _ ≫ x)
    (hf : ∀ j : Fin n, f ≫ entryPoint X ⟨j.succ⟩ = entryPoint X ⟨j⟩) (U : 𝒱) (W₀ : 𝒲)
    (W : Fin n → 𝒲) (P : sheafColours (pointTuples X (n + 1))) :
    (colourPullback (localSystemsMap X b)).map (wordMap (moveValues V E h₀ hf U W₀ W) P) ≫
        (restrictWord x b V E U _ P).hom =
      (restrictWord x b V E (U ⊗ E.obj W₀) W _).hom ≫
        wordMap (moveValues (V ⋙ colourPullback b) E h₀ hf U W₀ W) P :=
  wordMap_comp_restrictWord x b V E (restrictedValues_move b V E h₀ hf U W₀ W) P

/-- Restriction of words commutes with labels that come together. -/
theorem restrictWord_join [MonoidalCategory 𝒲] [E.Monoidal]
    {f : pointTuples X (n + 1) ⟶ pointTuples X (n + 2)}
    (h₀ : f ≫ entryPoint X ⟨0⟩ = entryPoint X ⟨0⟩)
    (hf : ∀ j : Fin (n + 1), f ≫ entryPoint X ⟨j.succ⟩ = entryPoint X ⟨j⟩) (U : 𝒱) (W₀ : 𝒲)
    (W : Fin (n + 1) → 𝒲) (P : sheafColours (pointTuples X (n + 2))) :
    (colourPullback (localSystemsMap X b)).map (wordMap (joinValues x V E h₀ hf U W₀ W) P) ≫
        (restrictWord x b V E U _ P).hom =
      (restrictWord x b V E U _ _).hom ≫
        wordMap (joinValues x (V ⋙ colourPullback b) E h₀ hf U W₀ W) P :=
  wordMap_comp_restrictWord x b V E (restrictedValues_join x b V E h₀ hf U W₀ W) P

end SatakeTheory.MainEquivalence

end
