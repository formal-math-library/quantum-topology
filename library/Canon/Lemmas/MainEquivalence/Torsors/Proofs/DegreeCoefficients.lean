import Canon.Lemmas.MainEquivalence.Covectors.Proofs.TruncatedCrystals
import Canon.Lemmas.MainEquivalence.Vacuum.Proofs.ChartCoefficient

/-!
# Coefficients of crystals in one degree

On a chart with weighted coordinates the coefficient of a crystal with modules in one degree is the
Koszul complex of the module. So the coefficients of the truncations of a half-twisted crystal are
the Koszul complexes of its modules.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.nonempty_homology_coefficient_equiv_of_isZero`
* `SatakeTheory.MainEquivalence.isZero_homology_coefficient_truncGELE_iff`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack Limits Triangulated
  LanglandsStatement SatakeTheory.CoarseFunctor.Joint
open DerivedGeometry.Prestack (isStableCategory_qcoh)

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : ClassicalPrestack k} {w a : X.obj} [Algebra.Smooth k (X.p.obj w)]
  [Algebra.Smooth k (X.p.obj a)] {n : ℕ} {c : CoordinateSystem k (X.p.obj w) (Fin n)}
  (W : c.differentialFrame.WeightedCoordinates k)

/-- **The coefficient of a crystal** with modules in one degree on the chart. -/
theorem nonempty_homology_coefficient_equiv_of_isZero {g : w ⟶ a}
    (hg : Function.Surjective (X.p.map g).hom)
    (hker : RingHom.ker (X.p.map g).hom.toRingHom = Ideal.span (W.coord '' {i | W.weight i ≤ 0}))
    {F : StableHomotopy (isStableCategory_qcoh X.deRham)} {j : ℤ}
    (hF : ∀ i ≠ j, IsZero ((chartModule w).obj (F⟦i⟧)))
    {M : ModuleCat.{u} (differentialOperators k (X.p.obj w))}
    (m : (chartModule w).obj (F⟦j⟧) ≅ M) (i : ℤ) :
    Nonempty ((DerivedCategory.homologyFunctor (ModuleCat.{u} (differentialOperators k k)) i).obj
      ((coefficient a (Algebra.ofId k _)
        (-∑ j, W.value j • (X.p.map g).hom (W.coord j))).obj F) ≃+
      (weightedKoszul W M).homology
        (i - j - (Finset.univ.filter fun j => 0 < W.weight j).card)) := by
  let T := restrictedCoefficient (X.p.map g).hom (-∑ j, W.value j • (X.p.map g).hom (W.coord j))
  have : T.IsTriangulated := by
    have : (exponentialTwist (k := k)
        (-∑ j, W.value j • (X.p.map g).hom (W.coord j))).IsTriangulated := by
      delta exponentialTwist
      infer_instance
    infer_instance
  obtain ⟨b⟩ := nonempty_chartComplex_iso g
  let Y := (chartComplex w).obj F
  have hY (i) (hi : i ≠ j) : IsZero ((DerivedCategory.homologyFunctor _ i).obj Y) :=
    (nonempty_chartModule_shift_iso w F i).some.isZero_iff.1 (hF i hi)
  have h₁ : Y.IsGE j := (DerivedCategory.isGE_iff _ _).2 fun i hi ↦ hY i hi.ne
  have h₂ : Y.IsLE j := (DerivedCategory.isLE_iff _ _).2 fun i hi ↦ hY i hi.ne'
  obtain ⟨M', ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE Y j
  obtain ⟨u⟩ := nonempty_chartModule_shift_iso w F j
  let u' : M' ≅ M := ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ j).app M').symm ≪≫
    (DerivedCategory.homologyFunctor _ j).mapIso e.symm ≪≫ u.symm ≪≫ m
  let e' : Y⟦j⟧ ≅ (DerivedCategory.singleFunctor _ 0).obj M := (shiftFunctor _ j).mapIso e ≪≫
    ((DerivedCategory.singleFunctors _).shiftIso j 0 j (add_zero j)).app M' ≪≫
      (DerivedCategory.singleFunctor _ 0).mapIso u'
  obtain ⟨r⟩ := DerivedCategory.nonempty_homology_obj_shift_iso T Y (add_sub_cancel j i)
  obtain ⟨v⟩ := nonempty_homology_directImage_equiv W hg hker M (i - j)
  exact ⟨((DerivedCategory.homologyFunctor _ i).mapIso ((exponentialTwist _ ⋙
    directImage (Algebra.ofId k _)).mapIso (b.symm.app F)) ≪≫ r.symm ≪≫
      (DerivedCategory.homologyFunctor _ _).mapIso (T.mapIso e')).toLinearEquiv.toAddEquiv.trans v⟩

end SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : ClassicalPrestack k} {L : StackLine X}
  {t : TStructure (StableHomotopy (isStableCategory_halfTwisted L))}
  (ht : IsReadOn t fun w => ofHalfTwisted L ⋙ chartHomology w)
  {w : (squareRootGerbe L).obj} [hw : Algebra.Smooth k ((squareRootGerbe L).p.obj w)]
  (hwl : (squareRootGerbe L).HasInfinitesimalLifting w)
  (N : StableHomotopy (isStableCategory_halfTwisted L)) (j : ℤ)

include ht hwl

/-- The module of a half-twisted crystal in one degree. -/
theorem nonempty_chartModule_truncGELE_iso :
    Nonempty ((chartModule w).obj (((ofHalfTwisted L).obj ((t.truncGELE j j).obj N))⟦j⟧) ≅
      (chartModule w).obj (((ofHalfTwisted L).obj N)⟦j⟧)) := by
  have h₁ := (ConcreteCategory.isIso_iff_bijective ((chartModule w).map
      (((ofHalfTwisted L).map ((t.truncLEι j).app N))⟦j⟧' ))).2
    (bijective_chartModule_map hwl (ht.isIso_map_truncLEι N le_rfl ⟨w, hw, hwl⟩))
  have h₂ := (ConcreteCategory.isIso_iff_bijective ((chartModule w).map
      (((ofHalfTwisted L).map ((t.truncGEπ j).app ((t.truncLE j).obj N)))⟦j⟧' ))).2
    (bijective_chartModule_map hwl (ht.isIso_map_truncGEπ _ le_rfl ⟨w, hw, hwl⟩))
  exact ⟨(@asIso _ _ _ _ _ h₂).symm ≪≫ @asIso _ _ _ _ _ h₁⟩

/-- In the other degrees there is no module. -/
theorem isZero_chartModule_truncGELE {i : ℤ} (hi : i ≠ j) :
    IsZero ((chartModule w).obj (((ofHalfTwisted L).obj ((t.truncGELE j j).obj N))⟦i⟧)) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  obtain hi | hi := hi.lt_or_gt
  · exact subsingleton_chartModule hwl ((ht.ge_iff j _).1 (t.isGE_truncGE_obj _ j j le_rfl).ge
      ⟨w, hw, hwl⟩ i hi)
  · exact subsingleton_chartModule hwl ((ht.le_iff j _).1
      (inferInstance : t.IsLE ((t.truncGELE j j).obj N) j).le ⟨w, hw, hwl⟩ i hi)

/-- **The coefficient of a half-twisted crystal in one degree** is the Koszul complex of its
module. -/
theorem isZero_homology_coefficient_truncGELE_iff {a : SquareRootPoint L}
    [Algebra.Smooth k ((squareRootGerbe L).p.obj a)] {n : ℕ}
    {c : CoordinateSystem k ((squareRootGerbe L).p.obj w) (Fin n)}
    {W : c.differentialFrame.WeightedCoordinates k} {g : w ⟶ a}
    (hg : Function.Surjective ((squareRootGerbe L).p.map g).hom)
    (hker : RingHom.ker ((squareRootGerbe L).p.map g).hom.toRingHom =
      Ideal.span (W.coord '' {i | W.weight i ≤ 0})) {χ : (squareRootGerbe L).p.obj a}
    (hχ : -∑ i, W.value i • ((squareRootGerbe L).p.map g).hom (W.coord i) = χ) {m : ℕ}
    (hm : (Finset.univ.filter fun i ↦ 0 < W.weight i).card = m) (i : ℤ) :
    IsZero ((DerivedCategory.homologyFunctor _ (j + m + i)).obj
      ((coefficient a (Algebra.ofId k _) χ).obj
        ((ofHalfTwisted L).obj ((t.truncGELE j j).obj N)))) ↔
    (weightedKoszul W ((chartModule w).obj (((ofHalfTwisted L).obj N)⟦j⟧))).ExactAt i := by
  subst hχ
  obtain ⟨e⟩ := nonempty_chartModule_truncGELE_iso ht hwl N j
  obtain ⟨φ⟩ := nonempty_homology_coefficient_equiv_of_isZero W hg hker
    (fun i hi ↦ isZero_chartModule_truncGELE ht hwl N j hi) e (j + m + i)
  rw [show j + m + i - j - (Finset.univ.filter fun i ↦ 0 < W.weight i).card = i by omega] at φ
  rw [HomologicalComplex.exactAt_iff_isZero_homology, ModuleCat.isZero_iff_subsingleton,
    ModuleCat.isZero_iff_subsingleton]
  exact φ.toEquiv.subsingleton_congr

end SatakeTheory.MainEquivalence
