import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.CoefficientDegrees
import Canon.Lemmas.MainEquivalence.TStructure.HomologicalKernel
import Canon.Lemmas.MainEquivalence.Whittaker.Proofs.KilledAt

/-!
# Exactness up to the crystals without coefficient

The coefficients of half-twisted crystals at a changed bundle need not be known to keep triangles.
Their cohomology vanishes with that of a homological functor, and this is enough: if a coefficient
is exact at the values of `W` and of `V ⋙ W`, up to one shift, then `V` is exact up to the crystals
whose values under `W` have no coefficient.

## Main results

* `SatakeTheory.MainEquivalence.RegluedRoot.isTExactUpTo`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement
  SatakeTheory.CoarseFunctor Triangulated

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} {L : StackLine (bunStack X (hopfGroup k H))}
  {C : DiscCover X} {P : OffPoint (hopfGroup k H) C} [Algebra.Smooth k P.algebra]
  {A : CommAlgCat.{u} k} {f : P.algebra ⟶ A} {g : C.meet.obj (.op A) ⟶ hopfGroup k H}

namespace RegluedRoot

variable (c : RegluedRoot L P f g) [Algebra.Smooth k ((squareRootGerbe L).p.obj c.point)] (ψ : A)

/-- The coefficients of the translates are the translates of the coefficients. -/
theorem nonempty_coefficient_shift_iso (F : StableHomotopy (isStableCategory_halfTwisted L))
    (n : ℤ) : Nonempty ((c.coefficient ψ).obj (F⟦n⟧) ≅ ((c.coefficient ψ).obj F)⟦n⟧) := by
  obtain ⟨i⟩ := Joint.nonempty_chartComplex_shift_iso c.point ((ofHalfTwisted L).obj F) n
  let T := Joint.exponentialTwist (k := k) (c.hom.map.hom ψ) ⋙
    Joint.directImage (f ≫ c.hom.map).hom
  exact ⟨(Joint.chartComplex c.point ⋙ T).mapIso (((ofHalfTwisted L).commShiftIso n).app F) ≪≫
    T.mapIso i ≪≫ (T.commShiftIso n).app _⟩

variable {c ψ} {t : TStructure (StableHomotopy (isStableCategory_halfTwisted L))} {a : ℤ}
  {V W : StableHomotopy (isStableCategory_halfTwisted L) ⥤
    StableHomotopy (isStableCategory_halfTwisted L)} [V.CommShift ℤ] [W.CommShift ℤ]

/-- Exact coefficients keep all bounds, up to the shift. -/
theorem isLE_isGE_coefficient (hV : IsTExact t DerivedCategory.TStructure.t
      (V ⋙ c.coefficient ψ ⋙ shiftFunctor _ a))
    (F : StableHomotopy (isStableCategory_halfTwisted L)) (n : ℤ) :
    (t.IsLE F n → ((c.coefficient ψ).obj (V.obj F)).IsLE (n + a)) ∧
      (t.IsGE F n → ((c.coefficient ψ).obj (V.obj F)).IsGE (n + a)) := by
  obtain ⟨i⟩ := c.nonempty_coefficient_shift_iso ψ (V.obj F) n
  let s : TStructure (DerivedCategory (ModuleCat.{u} (differentialOperators k P.algebra))) :=
    DerivedCategory.TStructure.t
  have e : (shiftFunctor _ a).obj ((c.coefficient ψ).obj (V.obj (F⟦n⟧))) ≅
      ((c.coefficient ψ).obj (V.obj F))⟦n + a⟧ :=
    (shiftFunctor _ a).mapIso ((c.coefficient ψ).mapIso ((V.commShiftIso n).app F) ≪≫ i) ≪≫
      ((shiftFunctorAdd' _ n a (n + a) rfl).app _).symm
  refine ⟨fun hF => ?_, fun hF => ?_⟩
  · have h : s.IsLE ((shiftFunctor _ a).obj ((c.coefficient ψ).obj (V.obj (F⟦n⟧)))) 0 :=
      hV.isLE _ (t.isLE_shift F n n 0 (by lia))
    exact (s.isLE_shift_iff _ (n + a) (n + a) 0 (by lia)).1 (s.isLE_of_iso e 0)
  · have h : s.IsGE ((shiftFunctor _ a).obj ((c.coefficient ψ).obj (V.obj (F⟦n⟧)))) 0 :=
      hV.isGE _ (t.isGE_shift F n n 0 (by lia))
    exact (s.isGE_shift_iff _ (n + a) (n + a) 0 (by lia)).1 (s.isGE_of_iso e 0)

/-- **Exactness up to the crystals without coefficient.** -/
theorem isTExactUpTo [W.IsTriangulated]
    (hW : IsTExact t DerivedCategory.TStructure.t (W ⋙ c.coefficient ψ ⋙ shiftFunctor _ a))
    (hV : IsTExact t DerivedCategory.TStructure.t
      ((V ⋙ W) ⋙ c.coefficient ψ ⋙ shiftFunctor _ a)) :
    IsTExactUpTo t (fun T => IsZero ((c.coefficient ψ).obj (W.obj T))) V := by
  obtain ⟨K, _, hK⟩ := Joint.exists_isHomological_coefficient c.point (f ≫ c.hom.map).hom
    (c.hom.map.hom ψ)
  have hK' (F) (m : ℤ) : IsZero ((W ⋙ ofHalfTwisted L ⋙ K).obj (F⟦m⟧)) ↔
      IsZero ((DerivedCategory.homologyFunctor _ m).obj ((c.coefficient ψ).obj (W.obj F))) :=
    (K.mapIso (((W ⋙ ofHalfTwisted L).commShiftIso m).app F)).isZero_iff.trans (hK _ m)
  have h := isTExactUpTo_of_isHomological (t := t) (H := W ⋙ ofHalfTwisted L ⋙ K) (a := a) (V := V)
    (fun F n m hF h => (hK' F m).2 (by
      have := (isLE_isGE_coefficient hW F n).1 hF
      exact DerivedCategory.isZero_of_isLE _ (n + a) m h))
    (fun F n m hF h => (hK' F m).2 (by
      have := (isLE_isGE_coefficient hW F n).2 hF
      exact DerivedCategory.isZero_of_isGE _ (n + a) m h))
    (fun F n m hF h => (hK' _ m).2 (by
      have : ((c.coefficient ψ).obj (W.obj (V.obj F))).IsLE (n + a) :=
        (isLE_isGE_coefficient hV F n).1 hF
      exact DerivedCategory.isZero_of_isLE _ (n + a) m h))
    (fun F n m hF h => (hK' _ m).2 (by
      have : ((c.coefficient ψ).obj (W.obj (V.obj F))).IsGE (n + a) :=
        (isLE_isGE_coefficient hV F n).2 hF
      exact DerivedCategory.isZero_of_isGE _ (n + a) m h))
  exact ⟨fun F n hF => DerivedCategory.isZero_of_homology fun m => (hK' _ m).1 (h.truncGT F n hF m),
    fun F n hF => DerivedCategory.isZero_of_homology fun m => (hK' _ m).1 (h.truncLT F n hF m)⟩

end RegluedRoot

end SatakeTheory.MainEquivalence

end
