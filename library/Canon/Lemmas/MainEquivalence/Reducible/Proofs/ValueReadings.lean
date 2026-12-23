import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ComparedValues
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordComparisons

/-!
# Maps of the values of words on one prestack

The same words may have values on the objects of two categories, on one prestack.  Natural maps of
these values that commute with the maps of words and with a further factor of a word give maps of
the maps from words.

## Main definitions

* `SatakeTheory.MainEquivalence.WordValues.Others.Reading`: natural maps of values.
* `SatakeTheory.MainEquivalence.WordValues.Others.Reading.maps`: their maps of the maps from words.
-/

noncomputable section

universe u

open CategoryTheory Function DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence.WordValues.Others

variable {𝔚 𝒞 𝒩 : Type*} [Quiver 𝔚] [Category* 𝒞] [Category* 𝒩] {v : 𝔚 → 𝔚} {W' : 𝒞 ⥤ 𝒞}
  {k : Type u} [Field k] [CharZero k] {G Y : Prestack k} {D : WordValues 𝔚 v W' G} {Λ' : 𝒩 ⥤ 𝒩}
  (O : D.Others Λ' G) (J : 𝒞 ⥤ 𝒩) (τ : J ⋙ Λ' ⟶ W' ⋙ J)

/-- **Natural maps of the values of words** on one prestack. -/
structure Reading where
  /-- The maps of values. -/
  app (a : 𝔚) : D.value a ⟶ J ⋙ O.value a
  map_app {a b : 𝔚} (i : a ⟶ b) (T : 𝒞) : (D.valueMap i).app T ≫ (app a).app T =
    (colourPullback (prod.map (𝟙 G) (D.tuplesMap i))).map ((app b).app T) ≫
      (O.valueMap i).app (J.obj T)
  step_app (a : 𝔚) (T : 𝒞) : (D.stepValue a).app T ≫ (app a).app (W'.obj T) =
    (colourPullback (prod.map (𝟙 G) (D.stepMap a))).map ((app (v a)).app T) ≫
      (O.stepValue a).app (J.obj T) ≫ (O.value a).map (τ.app T)

namespace Reading

variable {O J τ} (κ : O.Reading J τ) (z : Y ⟶ G) (E : sheafColours Y)

theorem comp_naturality (a : 𝔚) {T T' : 𝒞} (f : T ⟶ T')
    (r : ExteriorHom z E (D.crystal a) ((D.value a).obj T)) :
    (r ≫ (colourPullback (prod.map z (𝟙 (D.tuples a)))).map ((D.value a).map f)) ≫
      (colourPullback (prod.map z (𝟙 (D.tuples a)))).map ((κ.app a).app T') =
    (r ≫ (colourPullback (prod.map z (𝟙 (D.tuples a)))).map ((κ.app a).app T)) ≫
      (colourPullback (prod.map z (𝟙 (D.tuples a)))).map ((O.value a).map (J.map f)) := by
  rw [Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (fun m => r ≫ (colourPullback (prod.map z (𝟙 (D.tuples a)))).map m)
    ((κ.app a).naturality f)

/-- They commute with maps of words. -/
theorem along_valueMap {a b : 𝔚} (i : a ⟶ b) (T : 𝒞)
    (r : ExteriorHom z E (D.crystal b) ((D.value b).obj T)) :
    ExteriorHom.along (D.tuplesMap i) (D.crystalMap i) ((D.valueMap i).app T) r ≫
        (colourPullback (prod.map z (𝟙 (D.tuples a)))).map ((κ.app a).app T) =
      ExteriorHom.along (D.tuplesMap i) (D.crystalMap i) ((O.valueMap i).app (J.obj T))
        (r ≫ (colourPullback (prod.map z (𝟙 (D.tuples b)))).map ((κ.app b).app T)) :=
  (ExteriorHom.along_comp_value _ _ _ _ _).symm.trans
    ((congrArg (fun m => ExteriorHom.along _ _ m r) (κ.map_app i T)).trans
      (ExteriorHom.along_comp_map _ _ _ _ _).symm)

/-- They commute with a further factor. -/
theorem along_stepValue (a : 𝔚) (T : 𝒞)
    (r : ExteriorHom z E (D.crystal (v a)) ((D.value (v a)).obj T)) :
    ExteriorHom.along (D.stepMap a) (D.stepCrystal a) ((D.stepValue a).app T) r ≫
        (colourPullback (prod.map z (𝟙 (D.tuples a)))).map ((κ.app a).app (W'.obj T)) =
      ExteriorHom.along (D.stepMap a) (D.stepCrystal a) ((O.stepValue a).app (J.obj T))
        (r ≫ (colourPullback (prod.map z (𝟙 (D.tuples (v a))))).map ((κ.app (v a)).app T)) ≫
          (colourPullback (prod.map z (𝟙 (D.tuples a)))).map ((O.value a).map (τ.app T)) := by
  refine (ExteriorHom.along_comp_value _ _ _ _ _).symm.trans
    (Eq.trans ?_ (ExteriorHom.along_comp_value _ _ _ _ _))
  refine Eq.trans ?_ (ExteriorHom.along_comp_map _ _ _ _ _).symm
  exact congrArg (fun m => ExteriorHom.along _ _ m r) (κ.step_app a T)

/-- **Maps of values are maps of the maps from words.** -/
def maps : (D.maps z E).Map ((O.toWordValues.maps z E).comap J τ) where
  app {a T} (r : ExteriorHom z E (D.crystal a) ((D.value a).obj T)) :=
    r ≫ (colourPullback (prod.map z (𝟙 (D.tuples a)))).map ((κ.app a).app T)
  app_comp {a T T'} r f := by
    dsimp only [WordMaps.comap, WordValues.maps] at r ⊢
    exact κ.comp_naturality z E a f r
  app_map {a b} i T r := by
    dsimp only [WordMaps.comap, WordValues.maps] at r ⊢
    exact κ.along_valueMap z E i T r
  app_step {a T} r := by
    dsimp only [WordMaps.comap, WordValues.maps] at r ⊢
    exact κ.along_stepValue z E a T r

end Reading

end SatakeTheory.MainEquivalence.WordValues.Others

end
