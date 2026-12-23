import Canon.Lemmas.MainEquivalence.Reducible.Proofs.FullTuples
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ValueReadings
import Canon.Lemmas.MainEquivalence.Reducible.WordReadings

/-!
# Maps between the values of words on two prestacks

Words have values on the products of two prestacks with tuples of points.  Let maps from exterior
products to the values on the first one, at all tuples, be sent to such maps on the second one.
Then so are the maps to the values at the tuples that begin with the fixed point `x`, and they are
determined in the same way.

## Main results

* `SatakeTheory.MainEquivalence.PointedSpaces.Splitting.exists_reading`: the maps.
* `SatakeTheory.MainEquivalence.PointedSpaces.Splitting.bijective_whiskerRight_comp`,
  `SatakeTheory.MainEquivalence.PointedSpaces.Splitting.bijective_comp_map`: when they are bijective
  after a map of sheaves or of values.
-/

noncomputable section

universe u

open CategoryTheory Function MonoidalCategory AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral SatakeTheory.CoarseFunctor
  Functor.LaxMonoidal
open MainEquivalence (LabelWord)

namespace SatakeTheory.MainEquivalence

section

variable {k : Type u} [Field k] [CharZero k] {W Z T Y P : Prestack k} {p : Z ⟶ W} {t : Z ⟶ T}
  {c : Y ⟶ T} {q : P ⟶ W} {s : P ⟶ Y} {d : P ⟶ Z} {V : sheafColours Y} {S : sheafColours T}
  (η : V ⟶ (colourPullback c).obj S) {y y' : sheafColours W}

/-- The exterior products with an arrow are natural in the sheaf. -/
theorem whiskerRight_comp_coverArrow (hq : d ≫ p = q) (hs : s ≫ c = d ≫ t) (w : y' ⟶ y) :
    (colourPullback q).map w ▷ _ ≫ coverArrow y η hq hs =
      coverArrow y' η hq hs ≫ (colourPullback d).map ((colourPullback p).map w ▷ _) := by
  have h := Functor.congr_hom (colourPullback_of_comp hq).symm w
  simp only [Functor.comp_map] at h
  rw [coverArrow, coverArrow, Category.assoc, ← μ_natural_left]
  simp only [← tensorHom_id, tensorHom_comp_tensorHom_assoc, h, Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.id_comp, Category.comp_id]

end

namespace PointedSpaces.Splitting

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {x : point k ⟶ schemeDeRham X} [∀ n, (colourPullback (prependPoint x n)).IsRightAdjoint]

section

variable {S : PointedSpaces X} {G : Prestack k} (s : S.Splitting G) {𝒱 : Type*}
  {E E' : sheafColours G} {a : LabelWord x 𝒱}

/-- Restriction is natural in the sheaf. -/
theorem whiskerRight_comp_restrictTo (u : E' ⟶ E) {M : sheafColours (S.space (a.length + 1))}
    (r : s.fullProduct E a ⟶ M) :
    (colourPullback (prod.fst G (pointTuples X a.length))).map u ▷ _ ≫ s.restrictTo E a r =
      s.restrictTo E' a ((colourPullback (s.base (a.length + 1))).map u ▷ _ ≫ r) := by
  rw [restrictTo, restrictTo, reassoc_of% whiskerRight_comp_coverArrow, Functor.map_comp_assoc]

end

variable (hx : IsUniversallyLeftAdjointable x) (hx' : SSet.leftFibrations (Hom.points x))
  {𝒱 𝒞 𝒩 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱] [Category* 𝒞] [Category* 𝒩] {V : 𝒱}
  {W' : 𝒞 ⥤ 𝒞} {Λ' : 𝒩 ⥤ 𝒩}
  -- values on two prestacks
  {S S' : PointedSpaces X} {G G' : Prestack k} (s : S.Splitting G) (s' : S'.Splitting G')
  (K : ∀ a : LabelWord x 𝒱, 𝒞 ⥤ sheafColours (S.space (a.length + 1)))
  (g : ∀ {a b : LabelWord x 𝒱} (i : a.Hom b), K b ⋙ colourPullback (S.relabel i.labelMap) ⟶ K a)
  (t : ∀ a : LabelWord x 𝒱, K ((LabelWord.mul V).obj a) ⟶ W' ⋙ K a)
  (K' : ∀ a : LabelWord x 𝒱, 𝒞 ⥤ sheafColours (S'.space (a.length + 1)))
  (g' : ∀ {a b : LabelWord x 𝒱} (i : a.Hom b),
    K' b ⋙ colourPullback (S'.relabel i.labelMap) ⟶ K' a)
  (t' : ∀ a : LabelWord x 𝒱, K' ((LabelWord.mul V).obj a) ⟶ W' ⋙ K' a)
  {O : (s'.wordValues K' g' t').Others Λ' G'} {J : 𝒞 ⥤ 𝒩} {τ : J ⋙ Λ' ⟶ W' ⋙ J}
  (κ : O.Reading J τ) {E : sheafColours G} {E' : sheafColours G'}
  (Θ : (s.fullMaps K g t E).Map (s'.fullMaps K' g' t' E'))

include hx hx' in
/-- **Maps between values at all tuples** are maps between the values of words. -/
theorem exists_reading : ∃ ρ : ((s.wordValues K g t).maps (𝟙 G) E).Map
      ((O.toWordValues.maps (𝟙 G') E').comap J τ),
    ∀ {a : LabelWord x 𝒱} {T : 𝒞} (r : (s.fullMaps K g t E).Hom a T),
      ρ.app ((s.restrictFull K g t E).app r) =
        (κ.maps (𝟙 G') E').app ((s'.restrictFull K' g' t' E').app (Θ.app r)) :=
  (s.restrictFull K g t E).exists_factor (fun _ _ => s.bijective_restrictFull K g t E hx hx')
    ((Θ.comp (s'.restrictFull K' g' t' E')).comp (κ.maps (𝟙 G') E'))

section

variable {K g t K' g' t' κ Θ} {ρ : ((s.wordValues K g t).maps (𝟙 G) E).Map
      ((O.toWordValues.maps (𝟙 G') E').comap J τ)}
  (hρ : ∀ {a : LabelWord x 𝒱} {T : 𝒞} (r : (s.fullMaps K g t E).Hom a T),
      ρ.app ((s.restrictFull K g t E).app r) =
        (κ.maps (𝟙 G') E').app ((s'.restrictFull K' g' t' E').app (Θ.app r)))

include hx hx' hρ

/-- They are bijective after a map of sheaves if this is so at all tuples. -/
theorem bijective_whiskerRight_comp {B : sheafColours G'} (u : B ⟶ E') {a : LabelWord x 𝒱} {T : 𝒞}
    (hκ : IsIso ((κ.app a).app T)) (h : Bijective fun r : (s.fullMaps K g t E).Hom a T =>
      (colourPullback (s'.base (a.length + 1))).map u ▷ _ ≫ Θ.app r) :
    Bijective fun r : ((s.wordValues K g t).maps (𝟙 G) E).Hom a T =>
      (colourPullback (prod.fst G' (pointTuples X a.length))).map u ▷ _ ≫ ρ.app r := by
  have h₁ := isUniversallyLeftAdjointable_prependPoint hx hx' a.length
  let i := (colourPullback (prod.map (𝟙 G') (𝟙 (pointTuples X a.length)))).mapIso
    (@asIso _ _ _ _ ((κ.app a).app T) hκ)
  refine (Bijective.of_comp_iff _ (s.bijective_restrictFull K g t E hx hx')).1 ?_
  refine (congrArg Bijective (funext fun r => ?_)).mp
    (i.homToEquiv.bijective.comp ((s'.bijective_restrictTo B h₁.1 h₁.2).comp h))
  have h₂ := s'.whiskerRight_comp_restrictTo u (Θ.app r)
  exact (congrArg (· ≫ i.hom) h₂.symm).trans ((Category.assoc _ _ _).trans (congrArg
    ((colourPullback (prod.fst G' (pointTuples X a.length))).map u ▷ _ ≫ ·) (hρ r).symm))

/-- They are bijective after a map of values if this is so at all tuples. -/
theorem bijective_comp_map {a : LabelWord x 𝒱} {T : 𝒞} {Q : 𝒩} (q : J.obj T ⟶ Q)
    {Z : sheafColours (S'.space (a.length + 1))} (ν : (K' a).obj T ⟶ Z)
    (z : (colourPullback (s'.atPoint x a.length)).obj Z ≅ (O.value a).obj Q)
    (hz : (κ.app a).app T ≫ (O.value a).map q =
      (colourPullback (s'.atPoint x a.length)).map ν ≫ z.hom)
    (h : Bijective fun r : (s.fullMaps K g t E).Hom a T => Θ.app r ≫ ν) :
    Bijective fun r : ((s.wordValues K g t).maps (𝟙 G) E).Hom a T =>
      (O.toWordValues.maps (𝟙 G') E').comp (ρ.app r) q := by
  have h₁ := isUniversallyLeftAdjointable_prependPoint hx hx' a.length
  let F := colourPullback (prod.map (𝟙 G') (𝟙 (pointTuples X a.length)))
  refine (Bijective.of_comp_iff _ (s.bijective_restrictFull K g t E hx hx')).1 ?_
  refine (congrArg Bijective (funext fun r => ?_)).mp
    ((F.mapIso z).homToEquiv.bijective.comp ((s'.bijective_restrictTo E' h₁.1 h₁.2).comp h))
  have h₂ := s'.restrictTo_comp E' (Θ.app r) ν
  have h₃ := (F.map_comp _ _).symm.trans ((congrArg F.map hz).trans (F.map_comp _ _))
  refine (congrArg (· ≫ F.map z.hom) h₂).trans ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (s'.restrictTo E' a (Θ.app r) ≫ ·) h₃.symm).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ F.map ((O.value a).map q)) (hρ r).symm)

end

end PointedSpaces.Splitting

end SatakeTheory.MainEquivalence

end
