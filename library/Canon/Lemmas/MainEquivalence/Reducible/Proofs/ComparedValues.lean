import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordValues

/-!
# Comparisons of the values of words

Words may have values on two prestacks.  A comparison over a third one consists of natural maps of
these values that commute with the maps of words and with a further factor of a word.  It gives a
natural map of the maps from words, and natural bijections where it is an isomorphism.

## Main definitions

* `SatakeTheory.MainEquivalence.WordValues.Others`: values of the same words on another prestack.
* `SatakeTheory.MainEquivalence.WordValues.Others.Comparison`: comparisons, with `Comparison.map` and
  `Comparison.toIso`.
-/

noncomputable section

universe u

open CategoryTheory Function MonoidalCategory Functor.LaxMonoidal DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {G H Y T T' : Prestack k}

/-- The two ways to restrict along maps of the two factors. -/
theorem pullback_map_comm (z : Y ⟶ G) (f : T ⟶ T') :
    colourPullback (prod.map z (𝟙 T')) ⋙ colourPullback (prod.map (𝟙 Y) f) =
      colourPullback (prod.map (𝟙 G) f) ⋙ colourPullback (prod.map z (𝟙 T)) :=
  (colourPullback_of_comp (by simp [prod.map_map])).trans (colourPullback_comp rfl)

namespace ExteriorHom

variable {z : Y ⟶ H} {z' : Y ⟶ G} {E : sheafColours Y} {P : sheafColours T} {P' : sheafColours T'}
  {M : sheafColours (prod H T)} {M' : sheafColours (prod H T')} {N : sheafColours (prod G T)}
  {N' : sheafColours (prod G T')}

/-- Comparisons of values that commute with maps of the second factor. -/
theorem along_comp (f : T ⟶ T') (p : P ⟶ (colourPullback f).obj P')
    {m : (colourPullback (prod.map (𝟙 H) f)).obj M' ⟶ M}
    {n : (colourPullback (prod.map (𝟙 G) f)).obj N' ⟶ N}
    {h : (colourPullback (prod.map z (𝟙 T))).obj M ⟶ (colourPullback (prod.map z' (𝟙 T))).obj N}
    {h' : (colourPullback (prod.map z (𝟙 T'))).obj M' ⟶
      (colourPullback (prod.map z' (𝟙 T'))).obj N'}
    (w : squareArrow (pullback_map_comm z f) (𝟙 _) ≫ (colourPullback _).map m ≫ h =
      squareArrow (pullback_map_comm z' f) h' ≫ (colourPullback _).map n)
    (r : ExteriorHom z E P' M') : along f p m r ≫ h = along f p n (r ≫ h') := by
  have h₁ : squareArrow (pullback_map_comm z' f) (r ≫ h') =
      (colourPullback _).map r ≫ squareArrow (pullback_map_comm z' f) h' := by
    simp [squareArrow]
  have h₂ : squareArrow (pullback_map_comm z f) r =
      (colourPullback _).map r ≫ squareArrow (pullback_map_comm z f) (𝟙 _) := by
    simp [squareArrow]
  rw [along, along, h₁, h₂, Category.assoc, Category.assoc, Category.assoc, Category.assoc, w]

end ExteriorHom

namespace WordValues

variable {𝔚 𝒞 𝒩 : Type*} [Quiver 𝔚] [Category* 𝒞] [Category* 𝒩] {v : 𝔚 → 𝔚} {W' : 𝒞 ⥤ 𝒞}

/-- **Values of the same words on another prestack.** -/
structure Others (D : WordValues 𝔚 v W' G) (Λ' : 𝒩 ⥤ 𝒩) (H : Prestack k) where
  /-- The value of a word. -/
  value (a : 𝔚) : 𝒩 ⥤ sheafColours (prod H (D.tuples a))
  /-- A map of words as a map of values. -/
  valueMap {a b : 𝔚} (i : a ⟶ b) :
    value b ⋙ colourPullback (prod.map (𝟙 H) (D.tuplesMap i)) ⟶ value a
  /-- A further factor acts first. -/
  stepValue (a : 𝔚) :
    value (v a) ⋙ colourPullback (prod.map (𝟙 H) (D.stepMap a)) ⟶ Λ' ⋙ value a

variable {D : WordValues 𝔚 v W' G} {Λ' : 𝒩 ⥤ 𝒩}

/-- The words with these values. -/
abbrev Others.toWordValues (O : D.Others Λ' H) : WordValues 𝔚 v Λ' H where
  tuples := D.tuples
  crystal := D.crystal
  value := O.value
  tuplesMap := D.tuplesMap
  crystalMap := D.crystalMap
  valueMap := O.valueMap
  stepMap := D.stepMap
  stepCrystal := D.stepCrystal
  stepValue := O.stepValue

/-- **Comparisons of the values of words** on two prestacks, over a third one: natural maps that
commute with the maps of words and with a further factor. -/
structure Others.Comparison (O : D.Others Λ' H) (J : 𝒞 ⥤ 𝒩) (τ : J ⋙ Λ' ⟶ W' ⋙ J) (z : Y ⟶ H)
    (z' : Y ⟶ G) where
  /-- The maps of values. -/
  app (a : 𝔚) (T : 𝒞) : (colourPullback (prod.map z (𝟙 (D.tuples a)))).obj
    ((O.value a).obj (J.obj T)) ⟶ (colourPullback (prod.map z' (𝟙 _))).obj ((D.value a).obj T)
  naturality (a : 𝔚) {T T' : 𝒞} (f : T ⟶ T') :
    (colourPullback _).map ((O.value a).map (J.map f)) ≫ app a T' =
      app a T ≫ (colourPullback _).map ((D.value a).map f)
  map_app {a b : 𝔚} (i : a ⟶ b) (T : 𝒞) :
    squareArrow (pullback_map_comm z (D.tuplesMap i)) (𝟙 _) ≫
        (colourPullback _).map ((O.valueMap i).app (J.obj T)) ≫ app a T =
      squareArrow (pullback_map_comm z' (D.tuplesMap i)) (app b T) ≫
        (colourPullback _).map ((D.valueMap i).app T)
  step_app (a : 𝔚) (T : 𝒞) :
    squareArrow (pullback_map_comm z (D.stepMap a)) (𝟙 _) ≫
        (colourPullback _).map ((O.stepValue a).app (J.obj T)) ≫
          (colourPullback _).map ((O.value a).map (τ.app T)) ≫ app a (W'.obj T) =
      squareArrow (pullback_map_comm z' (D.stepMap a)) (app (v a) T) ≫
        (colourPullback _).map ((D.stepValue a).app T)

variable {O : D.Others Λ' H} {J : 𝒞 ⥤ 𝒩} {τ : J ⋙ Λ' ⟶ W' ⋙ J} {z : Y ⟶ H} {z' : Y ⟶ G}

namespace Others.Comparison

variable (c : O.Comparison J τ z z') {E : sheafColours Y}

/-- They commute with maps of words. -/
theorem along_valueMap {a b : 𝔚} (i : a ⟶ b) (T : 𝒞)
    (r : ExteriorHom z E (D.crystal b) ((O.value b).obj (J.obj T))) :
    ExteriorHom.along (D.tuplesMap i) (D.crystalMap i) ((O.valueMap i).app (J.obj T)) r ≫
      c.app a T = ExteriorHom.along (D.tuplesMap i) (D.crystalMap i) ((D.valueMap i).app T)
        (r ≫ c.app b T) := by
  refine ExteriorHom.along_comp (D.tuplesMap i) (D.crystalMap i)
    (m := (O.valueMap i).app (J.obj T)) (n := (D.valueMap i).app T) (h := c.app a T)
    (h' := c.app b T) ?_ r
  exact c.map_app i T

/-- They commute with a further factor. -/
theorem along_stepValue (a : 𝔚) (T : 𝒞)
    (r : ExteriorHom z E (D.crystal (v a)) ((O.value (v a)).obj (J.obj T))) :
    (ExteriorHom.along (D.stepMap a) (D.stepCrystal a) ((O.stepValue a).app (J.obj T)) r ≫
        (colourPullback (prod.map z (𝟙 (D.tuples a)))).map ((O.value a).map (τ.app T))) ≫
      c.app a (W'.obj T) = ExteriorHom.along (D.stepMap a) (D.stepCrystal a)
        ((D.stepValue a).app T) (r ≫ c.app (v a) T) := by
  refine (Category.assoc _ _ _).trans (ExteriorHom.along_comp (D.stepMap a) (D.stepCrystal a)
    (m := (O.stepValue a).app (J.obj T)) (n := (D.stepValue a).app T)
    (h := (colourPullback (prod.map z (𝟙 (D.tuples a)))).map ((O.value a).map (τ.app T)) ≫
      c.app a (W'.obj T)) (h' := c.app (v a) T) ?_ r)
  exact c.step_app a T

/-- They are natural. -/
theorem comp_naturality (a : 𝔚) {T T' : 𝒞} (f : T ⟶ T')
    (r : ExteriorHom z E (D.crystal a) ((O.value a).obj (J.obj T))) :
    (r ≫ (colourPullback (prod.map z (𝟙 (D.tuples a)))).map ((O.value a).map (J.map f))) ≫
      c.app a T' = (r ≫ c.app a T) ≫
        (colourPullback (prod.map z' (𝟙 (D.tuples a)))).map ((D.value a).map f) := by
  rw [Category.assoc, c.naturality, Category.assoc]

variable (E) in
/-- **Comparisons are natural maps** of the maps from words. -/
def map : ((O.toWordValues.maps z E).comap J τ).Map (D.maps z' E) where
  app {a T} (r : ExteriorHom z E (D.crystal a) ((O.value a).obj (J.obj T))) := r ≫ c.app a T
  app_comp {a T T'} r f := by
    dsimp only [WordMaps.comap, maps] at r ⊢
    exact c.comp_naturality a f r
  app_map {a b} i T r := by
    dsimp only [WordMaps.comap, maps] at r ⊢
    exact c.along_valueMap i T r
  app_step {a T} r := by
    dsimp only [WordMaps.comap, maps] at r ⊢
    exact c.along_stepValue a T r

theorem bijective_comp (a : 𝔚) (T : 𝒞) [IsIso (c.app a T)] :
    Bijective fun r : ExteriorHom z E (D.crystal a) ((O.value a).obj (J.obj T)) => r ≫ c.app a T :=
  (asIso (c.app a T)).homToEquiv.bijective

/-- **Isomorphisms of values** give natural bijections. -/
def toIso {𝒪 : ℕ → ObjectProperty 𝒞} {ℰ : ℕ → 𝔚 → Prop}
    (hc : ∀ {d : ℕ} {a : 𝔚}, ℰ d a → ∀ {T : 𝒞}, 𝒪 d T → IsIso (c.app a T)) :
    ((O.toWordValues.maps z E).comap J τ).Iso (D.maps z' E) 𝒪 ℰ :=
  (c.map E).toIso fun {_ a} h {T} hT =>
    have := hc h hT
    c.bijective_comp a T

end Others.Comparison

end WordValues

end SatakeTheory.MainEquivalence
