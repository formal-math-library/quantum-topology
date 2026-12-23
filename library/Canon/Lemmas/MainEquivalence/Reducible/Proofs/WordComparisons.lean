import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.SymmetricSheaves
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordValues

/-!
# Comparisons of values of words

Restrictions of maps from exterior products along maps of the second factor compose.  So families of
values of words on one prestack can be compared along maps of tuples, of crystals and of values that
are compatible with maps of words and further factors.  A comparison restricts the maps from words,
and it is bijective on them if its maps of crystals are universal and those of values isomorphisms.

See more: Mac Lane, *Categories for the working mathematician*, III.1.

## Main definitions

* `SatakeTheory.MainEquivalence.corestrictArrow`: restriction of arrows from a value of a functor.
* `SatakeTheory.MainEquivalence.WordValues.Comparison`: comparisons.
* `SatakeTheory.MainEquivalence.WordValues.Comparison.maps`: their maps.

## Main results

* `SatakeTheory.MainEquivalence.ExteriorHom.along_along`: restrictions compose.
* `SatakeTheory.MainEquivalence.WordValues.Comparison.bijective_maps`: universal crystals.
-/

noncomputable section

universe u

open CategoryTheory Function MonoidalCategory Functor.LaxMonoidal DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

section Squares

variable {S₁ S₂ S₃ Z₁ Z₂ Z₃ : Type*} [Category* S₁] [Category* S₂] [Category* S₃] [Category* Z₁]
  [Category* Z₂] [Category* Z₃] {s : S₁ ⥤ Z₁} {t : S₂ ⥤ Z₂} {r : S₃ ⥤ Z₃} {C₁ : S₂ ⥤ S₁}
  {C₂ : S₃ ⥤ S₂} {C : S₃ ⥤ S₁} {D₁ : Z₂ ⥤ Z₁} {D₂ : Z₃ ⥤ Z₂} {D : Z₃ ⥤ Z₁}

/-- Squares of arrows can be pasted. -/
theorem squareArrow_comp_restrictArrow (w₁ : C₁ ⋙ s = t ⋙ D₁) (w₂ : C₂ ⋙ t = r ⋙ D₂)
    (hC : C₂ ⋙ C₁ = C) (hD : D₂ ⋙ D₁ = D) (w : C ⋙ s = r ⋙ D) {V₁ : S₁} {V₂ : S₂} {V₃ : S₃}
    (η₁ : V₁ ⟶ C₁.obj V₂) (η₂ : V₂ ⟶ C₂.obj V₃) :
    squareArrow w₁ η₁ ≫ restrictArrow D₁ hD (squareArrow w₂ η₂) =
      squareArrow w (η₁ ≫ restrictArrow C₁ hC η₂) := by
  subst hC hD
  have h := Functor.congr_hom w₁ η₂
  simp only [Functor.comp_map] at h
  simp [squareArrow, restrictArrow, eqToHom_map, h]

/-- The case of equalities of objects. -/
theorem eqToHom_comp_restrictArrow {W : Type*} [Category* W] {q₁ : W ⥤ Z₁} {q₂ : W ⥤ Z₂}
    {q₃ : W ⥤ Z₃} (h₁ : q₂ ⋙ D₁ = q₁) (h₂ : q₃ ⋙ D₂ = q₂) (hD : D₂ ⋙ D₁ = D) (h : q₃ ⋙ D = q₁)
    (y : W) : eqToHom (Functor.congr_obj h₁ y).symm ≫
      restrictArrow D₁ hD (eqToHom (Functor.congr_obj h₂ y).symm) =
        eqToHom (Functor.congr_obj h y).symm := by
  subst hD h₂ h₁
  simp [restrictArrow]

/-- The restriction of an arrow `s F ⟶ G` along a functor. -/
def corestrictArrow (σ : S₂ ⥤ S₁) {s : S₃ ⥤ S₂} {j : S₃ ⥤ S₁} (h : s ⋙ σ = j) {F : S₃} {G : S₂}
    (η : s.obj F ⟶ G) : j.obj F ⟶ σ.obj G :=
  eqToHom (Functor.congr_obj h F).symm ≫ σ.map η

/-- Two restrictions of an arrow with maps of its values are one. -/
theorem comp_squareArrow_squareArrow {F₁ : S₁ ⥤ Z₁} {F₂ : S₂ ⥤ Z₂} {F₃ : S₃ ⥤ Z₃}
    (w₁ : F₂ ⋙ D₁ = C₁ ⋙ F₁) (w₂ : F₃ ⋙ D₂ = C₂ ⋙ F₂) (hC : C₂ ⋙ C₁ = C) (hD : D₂ ⋙ D₁ = D)
    (w : F₃ ⋙ D = C ⋙ F₁) {c₁ : Z₁} {c₂ : Z₂} {c₃ : Z₃} (x : c₁ ⟶ D₁.obj c₂) (x' : c₂ ⟶ D₂.obj c₃)
    {M₁ : S₁} {M₂ : S₂} {M₃ : S₃} (r : c₃ ⟶ F₃.obj M₃) (m' : C₂.obj M₃ ⟶ M₂)
    (m : C₁.obj M₂ ⟶ M₁) :
    x ≫ squareArrow w₁ (x' ≫ squareArrow w₂ r ≫ F₂.map m') ≫ F₁.map m =
      (x ≫ restrictArrow D₁ hD x') ≫ squareArrow w r ≫
        F₁.map (corestrictArrow C₁ hC m' ≫ m) := by
  subst hC hD
  have h := Functor.congr_hom w₁ m'
  simp only [Functor.comp_map] at h
  simp [squareArrow, restrictArrow, corestrictArrow, eqToHom_map, h]

end Squares

section Exterior

variable {k : Type u} [Field k] [CharZero k]

section Cover

variable {W T₁ T₂ T₃ P₁ P₂ P₃ : Prestack k} {y : sheafColours W} {q₁ : P₁ ⟶ W} {q₂ : P₂ ⟶ W}
  {q₃ : P₃ ⟶ W} {s₁ : P₁ ⟶ T₁} {s₂ : P₂ ⟶ T₂} {s₃ : P₃ ⟶ T₃} {c₁ : T₁ ⟶ T₂} {c₂ : T₂ ⟶ T₃}
  {c : T₁ ⟶ T₃} {d₁ : P₁ ⟶ P₂} {d₂ : P₂ ⟶ P₃} {d : P₁ ⟶ P₃} {V₁ : sheafColours T₁}
  {V₂ : sheafColours T₂} {V₃ : sheafColours T₃}

/-- Exterior products of a sheaf with a composite. -/
theorem coverArrow_comp (hq₁ : d₁ ≫ q₂ = q₁) (hs₁ : s₁ ≫ c₁ = d₁ ≫ s₂) (hq₂ : d₂ ≫ q₃ = q₂)
    (hs₂ : s₂ ≫ c₂ = d₂ ≫ s₃) (hd : d₁ ≫ d₂ = d) (hc : c₁ ≫ c₂ = c) (hq : d ≫ q₃ = q₁)
    (hs : s₁ ≫ c = d ≫ s₃) (η₁ : V₁ ⟶ (colourPullback c₁).obj V₂)
    (η₂ : V₂ ⟶ (colourPullback c₂).obj V₃) :
    coverArrow y η₁ hq₁ hs₁ ≫ restrictArrow (colourPullback d₁) (colourPullback_of_comp hd)
        (coverArrow y η₂ hq₂ hs₂) =
      coverArrow y (η₁ ≫ restrictArrow (colourPullback c₁) (colourPullback_of_comp hc) η₂)
        hq hs := by
  rw [coverArrow, coverArrow, coverArrow, tensorHom_μ_restrictArrow hd,
    squareArrow_comp_restrictArrow _ _ (colourPullback_of_comp hc) (colourPullback_of_comp hd)
      ((colourPullback_of_comp hs).trans (colourPullback_comp rfl)),
    eqToHom_comp_restrictArrow (colourPullback_of_comp hq₁) (colourPullback_of_comp hq₂)
      (colourPullback_of_comp hd) (colourPullback_of_comp hq)]

end Cover

namespace ExteriorHom

variable {G Y T T' T'' : Prestack k} {z : Y ⟶ G} {E : sheafColours Y} {P : sheafColours T}
  {P' : sheafColours T'} {P'' : sheafColours T''} {M : sheafColours (prod G T)}
  {M' : sheafColours (prod G T')} {M'' : sheafColours (prod G T'')}

/-- The form of a restriction. -/
theorem along_eq (f : T ⟶ T') (p : P ⟶ (colourPullback f).obj P')
    (m : (colourPullback (prod.map (𝟙 G) f)).obj M' ⟶ M) (r : ExteriorHom z E P' M')
    (h : prod.map (𝟙 Y) f ≫ prod.map z (𝟙 T') = prod.map z (𝟙 T) ≫ prod.map (𝟙 G) f) :
    along f p m r = coverArrow E p ((prod.map_fst _ _).trans (Category.comp_id _))
      (prod.map_snd (𝟙 Y) f).symm ≫ squareArrow ((colourPullback_of_comp h).trans
        (colourPullback_comp rfl)) r ≫ (colourPullback (prod.map z (𝟙 T))).map m :=
  rfl

/-- Two restrictions along maps of the second factor are one. -/
theorem along_along {f : T ⟶ T'} {f' : T' ⟶ T''} {g : T ⟶ T''} (hg : f ≫ f' = g)
    (p : P ⟶ (colourPullback f).obj P') (p' : P' ⟶ (colourPullback f').obj P'')
    (m : (colourPullback (prod.map (𝟙 G) f)).obj M' ⟶ M)
    (m' : (colourPullback (prod.map (𝟙 G) f')).obj M'' ⟶ M') (r : ExteriorHom z E P'' M'') :
    along f p m (along f' p' m' r) =
      along g (p ≫ restrictArrow (colourPullback f) (colourPullback_of_comp hg) p')
        (corestrictArrow (colourPullback (prod.map (𝟙 G) f))
          (colourPullback_of_comp (prodMap_of_comp G hg)) m' ≫ m) r := by
  have w {T T' : Prestack k} (g : T ⟶ T') :
      prod.map (𝟙 Y) g ≫ prod.map z (𝟙 T') = prod.map z (𝟙 T) ≫ prod.map (𝟙 G) g := by
    simp [prod.map_map]
  have h₁ := (comp_squareArrow_squareArrow
    ((colourPullback_of_comp (w f)).trans (colourPullback_comp rfl))
    ((colourPullback_of_comp (w f')).trans (colourPullback_comp rfl))
    (colourPullback_of_comp (prodMap_of_comp G hg))
    (colourPullback_of_comp (prodMap_of_comp Y hg))
    ((colourPullback_of_comp (w g)).trans (colourPullback_comp rfl))
    (coverArrow E p ((prod.map_fst _ _).trans (Category.comp_id _)) (prod.map_snd (𝟙 Y) f).symm)
    (coverArrow E p' ((prod.map_fst _ _).trans (Category.comp_id _)) (prod.map_snd (𝟙 Y) f').symm)
    r m' m)
  have h := coverArrow_comp (y := E) ((prod.map_fst _ _).trans (Category.comp_id _))
    (prod.map_snd (𝟙 Y) f).symm ((prod.map_fst _ _).trans (Category.comp_id _))
    (prod.map_snd (𝟙 Y) f').symm (prodMap_of_comp Y hg) hg
    ((prod.map_fst _ _).trans (Category.comp_id _)) (prod.map_snd (𝟙 Y) g).symm p p'
  rw [along_eq g _ _ _ (w g), ← h]
  exact h₁

/-- Restriction of an arrow with a map of its values. -/
theorem along_comp_map (f : T ⟶ T') (p : P ⟶ (colourPullback f).obj P')
    {N : sheafColours (prod G T')} (m : (colourPullback (prod.map (𝟙 G) f)).obj N ⟶ M)
    (r : ExteriorHom z E P' M') (φ : M' ⟶ N) :
    along f p m (r ≫ (colourPullback (prod.map z (𝟙 T'))).map φ) =
      along f p ((colourPullback (prod.map (𝟙 G) f)).map φ ≫ m) r := by
  have w : prod.map (𝟙 Y) f ≫ prod.map z (𝟙 T') = prod.map z (𝟙 T) ≫ prod.map (𝟙 G) f := by
    simp [prod.map_map]
  rw [along_eq f _ _ _ w, along_eq f _ _ _ w, squareArrow_comp, Functor.map_comp, Category.assoc]

/-- Maps of the values of a restriction. -/
theorem along_comp_value (f : T ⟶ T') (p : P ⟶ (colourPullback f).obj P')
    {N : sheafColours (prod G T)} (m : (colourPullback (prod.map (𝟙 G) f)).obj M' ⟶ M)
    (r : ExteriorHom z E P' M') (φ : M ⟶ N) :
    along f p (m ≫ φ) r = along f p m r ≫ (colourPullback (prod.map z (𝟙 T))).map φ := by
  have w : prod.map (𝟙 Y) f ≫ prod.map z (𝟙 T') = prod.map z (𝟙 T) ≫ prod.map (𝟙 G) f := by
    simp [prod.map_map]
  rw [along_eq f _ _ _ w, along_eq f _ _ _ w, Functor.map_comp, Category.assoc, Category.assoc]

/-- Restriction along a universal arrow is bijective. -/
theorem bijective_along {f : T ⟶ T'} (hf : IsUniversallyLeftAdjointable f)
    (hf' : SSet.leftFibrations (Hom.points f)) {p : P ⟶ (colourPullback f).obj P'}
    (hp : (colourPullback f).IsUniversalArrowTo p)
    (m : (colourPullback (prod.map (𝟙 G) f)).obj M' ⟶ M) [IsIso m] :
    Bijective fun r : ExteriorHom z E P' M' => along f p m r := by
  have w : prod.map (𝟙 Y) f ≫ prod.map z (𝟙 T') = prod.map z (𝟙 T) ≫ prod.map (𝟙 G) f := by
    simp [prod.map_map]
  have sq : IsPullback (Hom.points (prod.snd Y T)) (Hom.points (prod.map (𝟙 Y) f)) (Hom.points f)
      (Hom.points (prod.snd Y T')) := by
    have h₀ : IsIso (prod.lift (prod.fst Y T') (prod.snd Y T')) := by
      rw [show prod.lift (prod.fst Y T') (prod.snd Y T') = 𝟙 _ from prod.hom_ext
        ((prod.lift_fst _ _).trans (Category.id_comp _).symm)
        ((prod.lift_snd _ _).trans (Category.id_comp _).symm)]
      infer_instance
    obtain ⟨d, h₁, h₂, h⟩ := exists_coverMap h₀ f
    obtain rfl : d = prod.map (𝟙 Y) f := prod.hom_ext
      (h₁.trans ((prod.map_fst _ _).trans (Category.comp_id _)).symm)
      (h₂.symm.trans (prod.map_snd _ _).symm)
    exact h
  have hu := isUniversalArrowTo_coverArrow ((prod.map_fst (𝟙 Y) f).trans (Category.comp_id _))
    (prod.map_snd (𝟙 Y) f).symm hf hf' sq hp E ((colourPullback (prod.map z (𝟙 T'))).obj M')
  refine (congrArg Bijective (funext fun r => ?_)).mp
    (((colourPullback (prod.map z (𝟙 T))).mapIso (asIso m)).homToEquiv.bijective.comp
      ((eqToIso (Functor.congr_obj ((colourPullback_of_comp w).trans
        (colourPullback_comp rfl)) M')).homToEquiv.bijective.comp hu))
  rw [along_eq f _ _ _ w, squareArrow]
  simp [Iso.homToEquiv]

end ExteriorHom

end Exterior

namespace WordValues

variable {𝔚 𝒞 : Type*} [Quiver 𝔚] [Category* 𝒞] {v : 𝔚 → 𝔚} {W' : 𝒞 ⥤ 𝒞} {k : Type u} [Field k]
  [CharZero k] {G : Prestack k}

/-- **Comparisons of values of words**: maps of tuples, crystals and values that are compatible with
maps of words and further factors. -/
structure Comparison (D D' : WordValues 𝔚 v W' G) where
  /-- The maps of tuples. -/
  tuples (a : 𝔚) : D.tuples a ⟶ D'.tuples a
  /-- The maps of crystals. -/
  crystal (a : 𝔚) : D.crystal a ⟶ (colourPullback (tuples a)).obj (D'.crystal a)
  /-- The maps of values. -/
  value (a : 𝔚) : D'.value a ⋙ colourPullback (prod.map (𝟙 G) (tuples a)) ⟶ D.value a
  tuples_map {a b : 𝔚} (i : a ⟶ b) : D.tuplesMap i ≫ tuples b = tuples a ≫ D'.tuplesMap i
  crystal_map {a b : 𝔚} (i : a ⟶ b) : D.crystalMap i ≫ restrictArrow
      (colourPullback (D.tuplesMap i)) (colourPullback_of_comp (tuples_map i)) (crystal b) =
    crystal a ≫ restrictArrow (colourPullback (tuples a)) (colourPullback_of_comp rfl)
      (D'.crystalMap i)
  value_map {a b : 𝔚} (i : a ⟶ b) (T : 𝒞) :
    corestrictArrow (colourPullback (prod.map (𝟙 G) (D.tuplesMap i)))
        (colourPullback_of_comp (prodMap_of_comp G (tuples_map i))) ((value b).app T) ≫
          (D.valueMap i).app T =
      corestrictArrow (colourPullback (prod.map (𝟙 G) (tuples a)))
        (colourPullback_of_comp (prodMap_of_comp G rfl)) ((D'.valueMap i).app T) ≫
          (value a).app T
  tuples_step (a : 𝔚) : D.stepMap a ≫ tuples (v a) = tuples a ≫ D'.stepMap a
  crystal_step (a : 𝔚) : D.stepCrystal a ≫ restrictArrow
      (colourPullback (D.stepMap a)) (colourPullback_of_comp (tuples_step a)) (crystal (v a)) =
    crystal a ≫ restrictArrow (colourPullback (tuples a)) (colourPullback_of_comp rfl)
      (D'.stepCrystal a)
  value_step (a : 𝔚) (T : 𝒞) :
    corestrictArrow (colourPullback (prod.map (𝟙 G) (D.stepMap a)))
        (colourPullback_of_comp (prodMap_of_comp G (tuples_step a))) ((value (v a)).app T) ≫
          (D.stepValue a).app T =
      corestrictArrow (colourPullback (prod.map (𝟙 G) (tuples a)))
        (colourPullback_of_comp (prodMap_of_comp G rfl)) ((D'.stepValue a).app T) ≫
          (value a).app (W'.obj T)

namespace Comparison

variable {D D' : WordValues 𝔚 v W' G} (R : D.Comparison D') {Y : Prestack k}

/-- **Comparisons restrict maps from exterior products.** -/
def maps (z : Y ⟶ G) (E : sheafColours Y) : (D'.maps z E).Map (D.maps z E) where
  app {a T} r := ExteriorHom.along (R.tuples a) (R.crystal a) ((R.value a).app T) r
  app_comp {a T T'} r f := by
    refine (ExteriorHom.along_comp_map _ _ _ _ _).trans ?_
    refine (congrArg (fun m => ExteriorHom.along _ _ m r) ((R.value a).naturality f)).trans ?_
    exact ExteriorHom.along_comp_value _ _ _ _ _
  app_map {a b} i T r := by
    refine (ExteriorHom.along_along rfl _ _ _ _ _).trans (Eq.trans ?_
      (ExteriorHom.along_along (R.tuples_map i) _ _ _ _ _).symm)
    rw [R.crystal_map, R.value_map]
  app_step {a T} r := by
    refine (ExteriorHom.along_along rfl _ _ _ _ _).trans (Eq.trans ?_
      (ExteriorHom.along_along (R.tuples_step a) _ _ _ _ _).symm)
    rw [R.crystal_step, R.value_step]

/-- They are bijective if the maps of crystals are universal. -/
theorem bijective_maps (z : Y ⟶ G) (E : sheafColours Y) {a : 𝔚}
    (h : IsUniversallyLeftAdjointable (R.tuples a))
    (h' : SSet.leftFibrations (Hom.points (R.tuples a)))
    (hp : (colourPullback (R.tuples a)).IsUniversalArrowTo (R.crystal a)) (T : 𝒞)
    [IsIso ((R.value a).app T)] : Bijective ((R.maps z E).app (a := a) (T := T)) :=
  ExteriorHom.bijective_along h h' hp _

end Comparison

end WordValues

end SatakeTheory.MainEquivalence
