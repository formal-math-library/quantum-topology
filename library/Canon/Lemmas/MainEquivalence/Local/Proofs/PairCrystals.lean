import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ZeroOver
import Canon.Lemmas.MainEquivalence.Local.DiagonalObjects
import Canon.Lemmas.MainEquivalence.Local.Proofs.DiagonalScalars
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.UnitMaps

/-!
# Crystals on pairs of points

A sheaf on the local Hecke spaces over two labels has a crystal at the trivial chains, that is on
the pairs of points of the curve.  Let the sheaf be supported on the diagonal of the labels, with
the second shift of the unit on chains as its value there.  Then the maps from the structure sheaf
to this crystal form a line.

## Main definition and results

* `SatakeTheory.MainEquivalence.coordTuples`: pairs of points are the points of the square.
* `SatakeTheory.MainEquivalence.zeroOver_trivialCrystalHo`: pairs of disjoint points.
* `SatakeTheory.MainEquivalence.isShift_trivialCrystalHo`: pairs of equal points.
* `SatakeTheory.MainEquivalence.exists_eq_comp_sectionScalar_trivialCrystalHo`: maps from the
  structure sheaf.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial AlgebraicGeometry LanglandsStatement SSet LanglandsTheory
  DerivedGeometry InfinityCat LanglandsSpectral FactorisationOperad
open ClassicalLanglands hiding schemePrestack
open AlgebraicGeometry.BeilinsonDrinfeld (power coord tuple coord_comp coord_tuple power_hom_ext
  powerMap coord_comp_powerMap)
open DerivedGeometry.ClassicalPrestack (ofFunctor ofFunctorMap dmodPullback)
open DerivedGeometry.Prestack (structureSheaf isStableCategory_qcoh)
open LanglandsTheory.CrystalPoint (schemePrestack)
open LanglandsTheory.UnitAssociative (steps)
open Kashiwara (CutOut zeroCrystals)
open SatakeTheory.LocalHecke
open SatakeTheory.OneLabel (ZeroOver mem_zeroCrystals_iff)

namespace SatakeTheory

/-- An exact functor commutes with the second shift on objects. -/
theorem IsExactFunctor.nonempty_shiftTwoIso {C D : Type*} [Category* C] [Category* D]
    [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] {G : C ⥤ D} (hG : IsExactFunctor G)
    (A : C) : Nonempty (G.obj (A⟦(2 : ℤ)⟧) ≅ (G.obj A)⟦(2 : ℤ)⟧) := by
  obtain ⟨s₁⟩ := hG.nonempty_shiftIso A
  obtain ⟨s₂⟩ := hG.nonempty_shiftIso (A⟦(1 : ℤ)⟧)
  exact ⟨G.mapIso ((shiftFunctorAdd' C (1 : ℤ) 1 2 rfl).app A) ≪≫ s₂ ≪≫
    (shiftFunctor _ (1 : ℤ)).mapIso s₁ ≪≫ ((shiftFunctorAdd' D (1 : ℤ) 1 2 rfl).app _).symm⟩

namespace MainEquivalence

/-- Pullback keeps the structure sheaf. -/
theorem nonempty_map_dmodPullback_structureSheaf_iso {k : Type u} [Field k] [CharZero k]
    {P Z : ClassicalPrestack k} (p : Z.toBasedCategory ⥤ᵇ P.toBasedCategory) :
    Nonempty ((StableHomotopy.map (isStableCategory_qcoh P.deRham) (isStableCategory_qcoh Z.deRham)
      (dmodPullback p)).obj (hoObj (structureSheaf P.deRham)) ≅ hoObj (structureSheaf Z.deRham)) :=
  ⟨eqToIso (congrArg hoObj (Prestack.underlyingPullback_structureSheaf
    (ClassicalPrestack.deRhamMap p)))⟩

/-- Pullbacks of second shifts of the structure sheaf are such shifts. -/
theorem isShift_hoPullback {k : Type u} [Field k] [CharZero k] {P Z : ClassicalPrestack k}
    {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    {G : D ⥤ StableHomotopy (isStableCategory_qcoh P.deRham)} (hG : IsExactFunctor G) {A B : D}
    (e : B ≅ A⟦(2 : ℤ)⟧) (i : G.obj A ≅ hoObj (structureSheaf P.deRham))
    {M : StableHomotopy (isStableCategory_qcoh P.deRham)} (j : G.obj B ≅ M)
    (p : Z.toBasedCategory ⥤ᵇ P.toBasedCategory) :
    IsShift (Prestack.QCoh Z.deRham) 2 (structureSheaf _) ((hoPullback p).obj M).as.as := by
  let F := StableHomotopy.map (isStableCategory_qcoh P.deRham) (isStableCategory_qcoh Z.deRham)
    (dmodPullback p)
  have hF : IsExactFunctor F := StableHomotopy.isExactFunctor_map.{u, u + 1}
    (Prestack.preservesSmallColimits_underlyingPullback_field _)
  obtain ⟨s⟩ := (hG.comp hF).nonempty_shiftTwoIso A
  obtain ⟨i'⟩ := nonempty_map_dmodPullback_structureSheaf_iso p
  let a := (shiftFunctor _ (2 : ℤ)).mapIso (i'.symm ≪≫ F.mapIso i.symm) ≪≫ s.symm ≪≫
    F.mapIso (G.mapIso e.symm ≪≫ j)
  let := suspensionHasShift (isStableCategory_qcoh Z.deRham)
  exact (isShift_iff (suspensionShiftIso (isStableCategory_qcoh Z.deRham))
    (isStableCategory_qcoh Z.deRham) 2 _ _).2 ⟨a⟩

section Tuples

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (n : ℕ)

/-- The coordinates of a point of a power of a curve, as a tuple of points that may meet. -/
def coordTuples : (Scheme.schemePoints (CommRingCat.of k)).obj
    (power X (ULift.{u} (Fin (n + 1)))) ⟶
      colourTuples X (FactorisationColour.whole.{u + 1} n true) where
  app A := ↾fun y : testScheme A ⟶ power X _ =>
    ⟨fun i => coord y ⟨i⟩, fun _ _ h => (h trivial).elim⟩
  naturality A _ f := ConcreteCategory.hom_ext _ _ fun (y : testScheme A ⟶ power X _) =>
    Subtype.ext (funext fun i => coord_comp (testHom f) y ⟨i⟩)

/-- These tuples are the points of the power. -/
theorem isIso_coordTuples : IsIso (coordTuples X n) :=
  (NatTrans.isIso_iff_isIso_app _).2 fun _ => (isIso_iff_bijective _).2
    ⟨fun _ _ h => power_hom_ext fun i => congrFun (congrArg Subtype.val h) i.down, fun x =>
      ⟨tuple fun i => x.1 i.down, Subtype.ext (funext fun _ => coord_tuple _ _)⟩⟩

variable {X}

/-- A point of the diagonal of two labels, as a tuple of one label. -/
@[reducible] def diagonalTuples (hij : (ULift.up 0 : ULift.{u} (Fin 2)) ≠ ULift.up 1) :
    (schemePrestack (power X {l // l ≠ ULift.up.{u} (1 : Fin 2)})).toBasedCategory ⥤ᵇ
      (ofFunctor (colourTuples X oneLabel)).toBasedCategory :=
  ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map (powerMap X
    fun _ : ULift.{u} (Fin 1) => (⟨⟨0⟩, hij⟩ : {l // l ≠ ULift.up.{u} (1 : Fin 2)})) ≫
      coordTuples X 0)

/-- The colour of the merged labels. -/
theorem mergeLabels_index : InfinityCat.positionMap toFinPtd (mergeLabels.{u + 1} 1) (0 : Fin 1) =
    some (0 : Fin 1) := rfl

/-- Pairs of equal points come from one point. -/
theorem diagonalPoints_comp_coordTuples (hij : (ULift.up 0 : ULift.{u} (Fin 2)) ≠ ULift.up 1) :
    (diagonalPoints hij).comp (ofFunctorMap (coordTuples X 1)) =
      (diagonalTuples hij).comp
        (ofFunctorMap (restrictTuples X (toInputIdentity mergeLabels_index))) := by
  have key (l : Fin 2) : mergeLabel hij (ULift.up.{u} l) = ⟨⟨0⟩, hij⟩ := by
    fin_cases l
    exacts [mergeLabel_left hij, mergeLabel_right hij]
  have h : (Scheme.schemePoints (CommRingCat.of k)).map (powerDiagonal X hij) ≫ coordTuples X 1 =
      ((Scheme.schemePoints (CommRingCat.of k)).map (powerMap X
        fun _ : ULift.{u} (Fin 1) => (⟨⟨0⟩, hij⟩ : {l // l ≠ ULift.up.{u} (1 : Fin 2)})) ≫
          coordTuples X 0) ≫ restrictTuples X (toInputIdentity mergeLabels_index) :=
    NatTrans.ext (funext fun A => ConcreteCategory.hom_ext _ _ fun y => Subtype.ext
      (funext fun l => ((coord_comp_powerMap _ _ _).trans (congrArg (coord y) (key l))).trans
        (coord_comp_powerMap (fun _ => ⟨⟨0⟩, hij⟩) y (ULift.up.{u} (0 : Fin 1))).symm))
  exact congrArg ofFunctorMap h

/-- Pullback to the diagonal of two labels. -/
theorem hoPullback_coordTuples_diagonalPoints [CharZero k]
    (hij : (ULift.up 0 : ULift.{u} (Fin 2)) ≠ ULift.up 1) :
    hoPullback (ofFunctorMap (coordTuples X 1)) ⋙ hoPullback (diagonalPoints hij) =
      hoPullback (ofFunctorMap (restrictTuples X (toInputIdentity mergeLabels_index))) ⋙
        hoPullback (diagonalTuples hij) :=
  (LanglandsTheory.hoPullback_comp _ _).trans ((congrArg (fun F => hoPullback F)
    (diagonalPoints_comp_coordTuples hij)).trans (LanglandsTheory.hoPullback_comp _ _).symm)

end Tuples

/-- **Maps from the structure sheaf of the pairs of points of a curve** to a crystal that vanishes
over pairs of disjoint points, and that is its second shift on the diagonal, differ by scalars. -/
theorem exists_eq_comp_sectionScalar_of_zeroOver {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    (hij : (ULift.up 0 : ULift.{u} (Fin 2)) ≠ ULift.up 1)
    {E M : StableHomotopy (isStableCategory_qcoh (ofFunctor (colourTuples X twoLabels)).deRham)}
    (hE : Nonempty (E ≅ hoObj (structureSheaf _))) (hM : ZeroOver {z | LiesOffGraphs
      (fun _ : PUnit.{1} => (z.2.1 (0 : Fin 2)).left) (𝟙 _) (z.2.1 (1 : Fin 2)).left} M)
    (hM' : IsShift (Prestack.QCoh (schemePrestack (power X
      {l // l ≠ ULift.up.{u} (1 : Fin 2)})).deRham) 2 (structureSheaf _) ((hoPullback
        (diagonalPoints hij)).obj ((hoPullback (ofFunctorMap (coordTuples X 1))).obj M)).as.as)
    {a : E ⟶ M} (ha : a ≠ 0) (b : E ⟶ M) : ∃ c : k, b = a ≫ sectionScalar M c := by
  have := isIso_coordTuples X 1
  let Φ := StableHomotopy.map (isStableCategory_qcoh (ofFunctor (colourTuples X twoLabels)).deRham)
    (isStableCategory_qcoh _) (dmodPullback (ofFunctorMap (coordTuples X 1)))
  have hΦ : Φ.IsEquivalence := isEquivalence_hoPullback_ofFunctorMap (asIso (coordTuples X 1))
  have hcut : CutOut (schemePrestack (power X (ULift.{u} (Fin 2))))
      {z | coord z.2 (ULift.up 0) = coord z.2 (ULift.up 1)}
      {z | LiesOffGraphs (fun _ : PUnit.{1} => (coord z.2 (ULift.up.{u} (0 : Fin 2))).left) (𝟙 _)
        (coord z.2 (ULift.up.{u} (1 : Fin 2))).left} :=
    cutOut_agree (fun φ => (coord_comp _ _ _).symm.trans (congrArg (coord · _) φ.2))
      fun φ => (coord_comp _ _ _).symm.trans (congrArg (coord · _) φ.2)
  have hT : (Φ.obj M).as.as ∈ zeroCrystals (schemePrestack (power X (ULift.{u} (Fin 2))))
      {z | LiesOffGraphs (fun _ : PUnit.{1} => (coord z.2 (ULift.up.{u} (0 : Fin 2))).left) (𝟙 _)
        (coord z.2 (ULift.up.{u} (1 : Fin 2))).left} :=
    mem_zeroCrystals_iff.2 ((zeroOver_pullback_iff (G := ofFunctorMap (coordTuples X 1))).2
      fun y hy n => hM y hy.1 n)
  obtain ⟨i⟩ := hE
  obtain ⟨i'⟩ := nonempty_map_dmodPullback_structureSheaf_iso (ofFunctorMap (coordTuples X 1))
  obtain ⟨c, hc⟩ := exists_eq_comp_sectionScalar hij hcut ⟨Φ.mapIso i ≪≫ i'⟩ hT hM' (a := Φ.map a)
    (fun h => ha (Φ.map_injective (h.trans (Φ.map_zero _ _).symm))) (Φ.map b)
  exact ⟨c, Φ.map_injective (hc.trans ((congrArg (Φ.map a ≫ ·)
    (map_underlyingPullback_sectionScalar _ M c).symm).trans (Φ.map_comp a _).symm))⟩

attribute [local instance] Tori.flat_hopfGroup Tori.locallyOfFinitePresentation_hopfGroup

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  {hH : HopfAlgebra.IsReductive k H}
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]

/-- At the trivial chains a unit is the structure sheaf. -/
theorem nonempty_iso_of_isChainUnit {Y : FactorisationOperad.{u + 1}} {r : Fin Y.index.card}
    {A : StableHomotopy (isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X) Y)}
    (hA : IsChainUnit hL hH ((colourCrystal hL hH Y r).app _ A.as.as)) :
    Nonempty ((trivialCrystalHo hL hH Y r).obj A ≅ hoObj (structureSheaf _)) :=
  Prestack.sheafClass_eq_iff.1 ((Prestack.pullbackClass_sheafClass _ _).symm.trans
    (hA.pullbackClass_eq.trans (Prestack.sheafClass_structureSheaf _).symm))

variable (hq : IsCoCartesianFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)))
  {N : StableHomotopy (isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X) (single twoLabels))}
  (hN : IsDiagonal (fun {Y Z} => sheafTransport hq (Y := Y) (Z := Z)) N)

include hN

/-- At the trivial chains, a sheaf supported on the diagonal of two labels vanishes over pairs of
disjoint points. -/
theorem zeroOver_trivialCrystalHo : ZeroOver {z | LiesOffGraphs
    (fun _ : PUnit.{1} => (z.2.1 (0 : Fin 2)).left) (𝟙 _) (z.2.1 (1 : Fin 2)).left}
      ((trivialCrystalHo hL hH (single twoLabels) (0 : Fin 1)).obj N) := by
  have hf := restrictsTo_separateLabels.{u + 1} 1
  obtain ⟨s, hs, hsu, -, -, -, hlift⟩ := hf.exists_tuple X
  obtain ⟨i⟩ := nonempty_trivialCrystalHo_iso hL hH hq hs hsu hf.toIsUnaryMap N
  have h₀ := ((isExactFunctor_trivialCrystalHo hL hH _ s).isZero (hN hf (show (0 : Fin 2) ≠ 1 by
    decide))).of_iso i.symm
  have hs' : InfinityCat.positionMap toFinPtd (separateLabels.{u + 1} 1) (0 : Fin 1) = some s := hs
  have h₁ := (zeroOver_pullback_iff (O := Set.univ)
    (G := ofFunctorMap (restrictTuples X (toInputIdentity hs')))
    (N := (trivialCrystalHo hL hH (single twoLabels) (0 : Fin 1)).obj N)).1
      (isZero_iff_zeroOver_univ.1 h₀)
  have key : ∀ i j : Fin 2, i ≠ j → i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by decide
  refine fun y hy n => h₁ y ⟨trivial, ?_⟩ n
  obtain ⟨z, hz⟩ := hlift (ClassicalPrestack.classicalPointAt y).2 (fun i j h => congrArg _ h)
    fun i j h => by
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := key i j h
      exacts [hy, fun t i e => hy t i (by simpa using e.symm)]
  exact ⟨⟨_, z⟩, Sigma.ext rfl (heq_of_eq hz)⟩

omit hN in
/-- **At the trivial chains**, let the value of a sheaf on the diagonal of two labels be the second
shift of the unit on chains.  Then on the diagonal of the square of the curve its crystal is the
second shift of the structure sheaf. -/
theorem isShift_trivialCrystalHo {A : StableHomotopy (isStableCategory_fibreQCat
      (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X) (steps 1))}
    (hA : IsChainUnit hL hH ((colourCrystal hL hH (steps 1) (0 : Fin 1)).app _ A.as.as))
    (e : (sheafTransport hq (mergeLabels 1)).obj N ≅ A⟦(2 : ℤ)⟧)
    (hij : (ULift.up 0 : ULift.{u} (Fin 2)) ≠ ULift.up 1) :
    IsShift (Prestack.QCoh (schemePrestack (power X {l // l ≠ ULift.up.{u} (1 : Fin 2)})).deRham) 2
      (structureSheaf _) ((hoPullback (diagonalPoints hij)).obj
        ((hoPullback (ofFunctorMap (coordTuples X 1))).obj
          ((trivialCrystalHo hL hH (single twoLabels) (0 : Fin 1)).obj N))).as.as := by
  obtain ⟨i₁⟩ := nonempty_trivialCrystalHo_iso hL hH hq (s := (0 : Fin 1)) mergeLabels_index
    (fun _ => Subsingleton.elim (α := Fin 1) _ _) restrictsTo_mergeLabels_one.toIsUnaryMap N
  obtain ⟨i₂⟩ := nonempty_iso_of_isChainUnit hA
  have h := isShift_hoPullback (isExactFunctor_trivialCrystalHo hL hH (steps 1) (0 : Fin 1)) e i₂ i₁
    (diagonalTuples hij)
  have h' := CategoryTheory.Functor.congr_obj (hoPullback_coordTuples_diagonalPoints (X := X) hij)
    ((trivialCrystalHo hL hH (single twoLabels) (0 : Fin 1)).obj N)
  exact (congrArg (fun M : HoCrystals _ => IsShift _ 2 (structureSheaf _) M.as.as) h').mpr h

/-- **Maps from the structure sheaf at the trivial chains** to a sheaf on the diagonal whose value
is the second shift of the unit on chains are multiples of one map. -/
theorem exists_eq_comp_sectionScalar_trivialCrystalHo {A : StableHomotopy
      (isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X) (steps 1))}
    (hA : IsChainUnit hL hH ((colourCrystal hL hH (steps 1) (0 : Fin 1)).app _ A.as.as))
    (e : (sheafTransport hq (mergeLabels 1)).obj N ≅ A⟦(2 : ℤ)⟧) {E : StableHomotopy
      (isStableCategory_qcoh (ofFunctor (colourTuples X ((single twoLabels).colour
        (0 : Fin 1)))).deRham)} (hE : Nonempty (E ≅ hoObj (structureSheaf _)))
    {a : E ⟶ (trivialCrystalHo hL hH (single twoLabels) (0 : Fin 1)).obj N} (ha : a ≠ 0)
    (b : E ⟶ (trivialCrystalHo hL hH (single twoLabels) (0 : Fin 1)).obj N) :
    ∃ c : k, b = a ≫ sectionScalar _ c :=
  exists_eq_comp_sectionScalar_of_zeroOver (by simp) hE (zeroOver_trivialCrystalHo hq hN)
    (isShift_trivialCrystalHo hq hA e _) ha b

end MainEquivalence

end SatakeTheory

end
