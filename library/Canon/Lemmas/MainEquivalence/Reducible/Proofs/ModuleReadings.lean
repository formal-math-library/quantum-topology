import Canon.Lemmas.MainEquivalence.Reducible.Proofs.FullReadings
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordsUnderFunctors

/-!
# Values of words as modules, read on another prestack

Words have modules with labels as values, over two prestacks.  Let maps from exterior products to
the values over the first one, at all tuples of points, be sent to such maps over the second one,
and let the values over the second one be compared with other values of the words.  Then maps to the
values over the first one, at the tuples that begin with the fixed point, are sent to maps to these
other values.

## Main results

* `SatakeTheory.MainEquivalence.BundleRead.WordModules.exists_reading`: the maps, and when they are
  bijective after a map of sheaves or of values.
-/

noncomputable section

universe u

open CategoryTheory Function MonoidalCategory AlgebraicGeometry DerivedGeometry InfinityCat
  DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral SatakeTheory.CoarseFunctor
open MainEquivalence (LabelWord)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {x : Prestack.point k ⟶ schemeDeRham X}
  [∀ n, (colourPullback (prependPoint x n)).IsRightAdjoint]
  (hx : IsUniversallyLeftAdjointable x) (hx' : SSet.leftFibrations (Hom.points x))
  {𝒱 𝒞 𝒩 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱] [Category* 𝒞] [Category* 𝒩] {V : 𝒱}
  {W' : 𝒞 ⥤ 𝒞} {Λ' : 𝒩 ⥤ 𝒩}
  -- values over a prestack
  {S : PointedSpaces X} {G : Prestack k} {s : S.Splitting G} {𝒴 : Type*} [Category* 𝒴]
  {P : 𝒴 ⥤ HeckeActionOperad.{u + 1}} {ℰ ℳ : ℕ → Type*} [∀ n, Category* (ℰ n)]
  {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}} [∀ n, Category* (ℳ n)] {I : ∀ n, ℳ n ⥤ sheafColours (S.space n)}
  {T : BundleRead S P Z I} {D : T.WordModules x V W'}
  -- values over another prestack
  {S' : PointedSpaces X} {G' : Prestack k} {s' : S'.Splitting G'} {𝒴' : Type*} [Category* 𝒴']
  {P' : 𝒴' ⥤ HeckeActionOperad.{u + 1}} {ℰ' ℳ' : ℕ → Type*} [∀ n, Category* (ℰ' n)]
  {Z' : ∀ n, ℰ' n ⥤ FinPtd.{u + 1}} [∀ n, Category* (ℳ' n)]
  {I' : ∀ n, ℳ' n ⥤ sheafColours (S'.space n)} {T' : BundleRead S' P' Z' I'}
  {D' : T'.WordModules x V W'} {O : (D'.values s').Others Λ' G'}
  {D₀ : WordValues (LabelWord x 𝒱) (LabelWord.mul V).obj Λ' G'} (h₀ : O.toWordValues = D₀)
  {J : 𝒞 ⥤ 𝒩} {τ : J ⋙ Λ' ⟶ W' ⋙ J} (κ : O.Reading J τ) {E : sheafColours G}
  {E' : sheafColours G'} (Θ : (D.fullMaps s E).Map (D'.fullMaps s' E'))

include hx hx' h₀ in
/-- **Maps to values at all tuples** are maps to the values of words.  They are bijective after a
map `u` of sheaves, or after maps `q` of values, if this is so at all tuples. -/
theorem BundleRead.WordModules.exists_reading (hκ : ∀ a T, IsIso ((κ.app a).app T))
    {B : sheafColours G'} (u : B ⟶ E')
    (h₁ : ∀ (a : LabelWord x 𝒱) (T : 𝒞), Bijective fun r : (D.fullMaps s E).Hom a T =>
      (colourPullback (s'.base (a.length + 1))).map u ▷ _ ≫ Θ.app r)
    {R : 𝒩 → 𝒞} (q : ∀ Q, J.obj (R Q) ⟶ Q)
    (h₂ : ∀ (a : LabelWord x 𝒱) (Q : 𝒩), ∃ (N : sheafColours (S'.space (a.length + 1)))
      (ν : (I' (a.length + 1)).obj ((D'.obj a).obj (R Q)) ⟶ N)
      (z : (colourPullback (s'.atPoint x a.length)).obj N ≅ (O.value a).obj Q),
      (κ.app a).app (R Q) ≫ (O.value a).map (q Q) =
        (colourPullback (s'.atPoint x a.length)).map ν ≫ z.hom ∧
      Bijective fun r : (D.fullMaps s E).Hom a (R Q) => Θ.app r ≫ ν) :
    ∃ ρ : ((D.values s).maps (𝟙 G) E).Map ((D₀.maps (𝟙 G') E').comap J τ),
      (∀ (a : LabelWord x 𝒱) (T : 𝒞), Bijective fun r : ((D.values s).maps (𝟙 G) E).Hom a T =>
        (colourPullback (prod.fst G' (D₀.tuples a))).map u ▷ _ ≫ ρ.app r) ∧
      ∀ (a : LabelWord x 𝒱) (Q : 𝒩), Bijective fun r : ((D.values s).maps (𝟙 G) E).Hom a (R Q) =>
        (D₀.maps (𝟙 G') E').comp (ρ.app r) (q Q) := by
  subst h₀
  obtain ⟨ρ, hρ⟩ := PointedSpaces.Splitting.exists_reading hx hx' s s' _ _ _ _ _ _ κ Θ
  refine ⟨ρ, fun a T => PointedSpaces.Splitting.bijective_whiskerRight_comp hx hx' s s' hρ u
    (hκ a T) (h₁ a T), fun a Q => ?_⟩
  obtain ⟨N, ν, z, hz, hν⟩ := h₂ a Q
  exact PointedSpaces.Splitting.bijective_comp_map hx hx' s s' hρ (q Q) ν z hz hν

end SatakeTheory.MainEquivalence

end
