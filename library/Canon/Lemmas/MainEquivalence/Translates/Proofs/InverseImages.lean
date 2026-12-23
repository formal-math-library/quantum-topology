import Canon.Lemmas.MainEquivalence.Comparison.Proofs.FactorFunctors
import Canon.Lemmas.MainEquivalence.Translates.Proofs.TranslatedCrystals

/-!
# Values on inverse images and their translates

A Langlands functor and its left adjoint `e` are given, and a map `q` of the stack of local systems.
Suppose that the direct image along `q` kills the values at the crystals that vanish over the
bundles with a trivial line along a character.  Then there are no maps from the vacuum object to
translates of values of `e` at inverse images along `q`, if the line of the torsor along the
character is not trivial.

## Main results

* `SatakeTheory.MainEquivalence.LanglandsDatum.eq_zero_of_translation`: the maps are zero.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry HopfAlgebra
  LanglandsStatement SatakeTheory.CoarseFunctor
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open SatakeTheory.OneLabel (ZeroOver)
open SatakeTheory.Tori (lineClassAlong)

namespace SatakeTheory.MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H Hd Λ : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing Hd] [HopfAlgebra k Hd]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ}
  {Pd : Pinning k Hd (Module.Dual ℤ Λ)} {D : LanglandsDatum X P Pd}
  {F : Over (Spec (CommRingCat.of k))} [GrpObj F] {j : F ⟶ hopfGroup k H} [IsMonHom j]

/-- **No maps from the vacuum object to translates of inverse images.** -/
theorem LanglandsDatum.eq_zero_of_translation (hG : IsReductive k H)
    (hj : SchemeTorsor.IsCentralPoint j) (χ : hopfGroup k H ⟶ multiplicativeGroup k) [IsMonHom χ]
    {ξ : SchemeTorsor F X} (hξ : lineClassAlong (j ≫ χ) ξ ≠ 1) (e') {Y : Prestack k} {q : D.LS ⟶ Y}
    {R : D.Sheaves ⥤ StableHomotopy (Prestack.isStableCategory_qcoh Y)} (adj : hoPull q ⊣ R)
    (hR : ∀ Z : D.Crystals, ZeroOver {a | lineClassAlong χ
      (BunPoint.torsor (SquareRootPoint.point (L := D.L) a)) = 1} ((ofHalfTwisted D.L).obj Z) →
        IsZero (R.obj (D.functor.obj Z))) {E} {i : ℤ}
    (f : D.vacuum⟦i⟧ ⟶ (translation hj ξ e').obj (D.e.obj ((hoPull q).obj E))) : f = 0 := by
  have h (E Z) (hZ : ZeroOver {a | lineClassAlong χ
      (BunPoint.torsor (SquareRootPoint.point (L := D.L) a)) = 1} ((ofHalfTwisted D.L).obj Z))
      (g : D.e.obj ((hoPull q).obj E) ⟶ Z) : g = 0 := by
    have h₁ (a b : E ⟶ R.obj (D.functor.obj Z)) : a = b := (hR Z hZ).eq_of_tgt _ _
    have h₂ (a b : (hoPull q).obj E ⟶ D.functor.obj Z) : a = b :=
      (adj.homEquiv _ _).injective (h₁ _ _)
    exact (D.adj.homEquiv _ _).injective (h₂ _ _)
  -- the vacuum object is a value at an inverse image
  obtain ⟨_, -⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := Prestack.isStableCategory_qcoh Y) (hD := Prestack.isStableCategory_qcoh D.LS)
    (Prestack.preservesSmallColimits_underlyingPullback_field q)
  obtain ⟨_, -⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_halfTwisted D.L) (hD := Prestack.isStableCategory_qcoh D.LS)
    D.preservesSmallColimits
  let := D.adj.leftAdjointCommShift ℤ
  let a : D.e.obj ((hoPull q).obj ((unitObject Y)⟦i⟧)) ≅ D.vacuum⟦i⟧ :=
    D.e.mapIso (((hoPull q).commShiftIso i).app _ ≪≫
      (shiftFunctor _ i).mapIso (eqToIso (hoPull_obj_unitObject q))) ≪≫ (D.e.commShiftIso i).app _
  exact eq_zero_of_lineClassAlong_ne_one hG hj χ hξ e' (fun a ha => ha)
    (fun Z hZ g => (cancel_epi a.hom).1 ((h _ Z hZ (a.hom ≫ g)).trans comp_zero.symm)) (h E) f

end SatakeTheory.MainEquivalence

end
