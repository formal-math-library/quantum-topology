import Canon.Lemmas.MainEquivalence.Crystals.Proofs.Contraction
import Canon.Lemmas.MainEquivalence.LineImages.Proofs.LineCharts
import Canon.Lemmas.MainEquivalence.LocallyClosed.Proofs.Immersions
import Canon.Lemmas.MainEquivalence.ProjectiveLine.Proofs.LineComplement

/-!
# The part of a crystal at infinity

The inverse image to a completed line of a crystal on the spectrum of the ground field has a part at
infinity.  This part has the universal arrow to the inverse image.  The rest vanishes at infinity
and agrees with the inverse image on the affine line.

## Main definitions

* `SatakeTheory.MainEquivalence.finalPoints`: the functor with one point over every algebra.
* `SatakeTheory.MainEquivalence.baseCrystals`: crystals on it.
* `SatakeTheory.MainEquivalence.CompletedLine.atInfinity`: restriction to infinity.

## Main results

* `SatakeTheory.MainEquivalence.CompletedLine.isLeftAdjoint_inverse_schemeChart`: restrictions to the
  affine lines have right adjoints.
* `SatakeTheory.MainEquivalence.CompletedLine.exists_infinityTriangle`: the part at infinity.
-/

noncomputable section

universe u

open CategoryTheory Limits Polynomial Pretriangulated DerivedGeometry
open AlgebraicGeometry (Scheme)
open DerivedGeometry.ClassicalPrestack (ofFunctor ofFunctorMap)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open LanglandsTheory.Kashiwara (avoiding)
open SatakeTheory.CoarseFunctor.Joint
open SatakeTheory.OneLabel (ZeroOver)

namespace SatakeTheory.MainEquivalence

section Point

variable {k : Type u} [Field k]

variable (k) in
/-- The functor with one point over every algebra, as the spectrum of the ground field. -/
abbrev finalPoints : CommAlgCat.{u} k ⥤ Type u :=
  (Scheme.schemePoints (CommRingCat.of k)).obj (spec k k)

instance subsingleton_finalPoints (R : CommAlgCat.{u} k) : Subsingleton ((finalPoints k).obj R) :=
  ⟨fun x y => by
    obtain ⟨a, rfl⟩ := exists_specMap (k := k) (C := R) (x : spec k R ⟶ spec k k)
    obtain ⟨b, rfl⟩ := exists_specMap (k := k) (C := R) (y : spec k R ⟶ spec k k)
    exact congrArg specMap (Subsingleton.elim a b)⟩

theorem toFinalPoints_ext {Φ : CommAlgCat.{u} k ⥤ Type u} (f g : Φ ⟶ finalPoints k) : f = g := by
  ext R x
  exact Subsingleton.elim (f.app R x) (g.app R x)

/-- The map to the functor with one point. -/
def toFinalPoints (Φ : CommAlgCat.{u} k ⥤ Type u) : Φ ⟶ finalPoints k where
  app R := ↾fun _ => specMap (Algebra.ofId k R)
  naturality R R' f := by
    ext x
    exact Subsingleton.elim (α := (finalPoints k).obj R') _ _

variable (k) in
/-- The point over an algebra. -/
def finalPoint : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ
    (ofFunctor (finalPoints k)).toBasedCategory where
  obj := fun R : CommAlgCat.{u} k => ⟨R, specMap (Algebra.ofId k R)⟩
  map := fun {_ R' : CommAlgCat.{u} k} f =>
    ⟨f, Subsingleton.elim (α := (finalPoints k).obj R') _ _⟩
  w := rfl

variable [CharZero k]

variable (k) in
/-- Crystals on the spectrum of the ground field, as crystals on a functor of points. -/
abbrev baseCrystals : StableHomotopy (isStableCategory_qcoh (ClassicalPrestack.base k).deRham) ⥤
    AffineCrystals k k :=
  pullbackCrystals (timesFunctorProj (ClassicalPrestack.base k) (finalPoints k))

variable (k) in
theorem isEquivalence_baseCrystals :
    (baseCrystals k).IsEquivalence ∧ (pullbackCrystals (finalPoint k)).IsEquivalence := by
  have h₁ : baseCrystals k ⋙ pullbackCrystals (finalPoint k) = 𝟭 _ :=
    (pullbackCrystals_comp (K := BasedFunctor.id _) rfl).trans (pullbackCrystals_eq_id rfl)
  have h₂ : pullbackCrystals (finalPoint k) ⋙ baseCrystals k = 𝟭 _ := by
    refine (pullbackCrystals_comp (K := BasedFunctor.id _) ?_).trans (pullbackCrystals_eq_id rfl)
    exact elements_functor_ext ((BasedFunctor.comp (timesFunctorProj (ClassicalPrestack.base k)
      (finalPoints k)) (finalPoint k)).w.trans (BasedFunctor.id _).w.symm) fun y =>
        Sigma.ext rfl (heq_of_eq (Subsingleton.elim (α := (finalPoints k).obj y.1) _ _))
  let e := CategoryTheory.Equivalence.mk _ _ (eqToIso h₁.symm) (eqToIso h₂)
  exact ⟨e.isEquivalence_functor, e.isEquivalence_inverse⟩

end Point

namespace CompletedLine

attribute [local instance] CoarseFunctor.commShiftHoPull

variable {k : Type u} [Field k] [CharZero k] (L : CompletedLine k)

/-- A crystal vanishes at a section exactly when its values there have no homology. -/
theorem isZero_lineSection_iff {X : ClassicalPrestack k} (i : Fin 2)
    (t : (X.p ⋙ forget (CommAlgCat.{u} k)).sections)
    {M : StableHomotopy (isStableCategory_qcoh (timesFunctor X L.points).deRham)} :
    IsZero ((pullbackCrystals (L.lineSection i t)).obj M) ↔ ZeroOver (L.atSection i t) M := by
  refine isZero_iff_zeroOver_univ.trans ((zeroOver_pullback_iff (O := Set.univ)).trans ?_)
  have h : Set.univ ∩ Set.range (L.lineSection i t).obj = L.atSection i t := by
    rw [Set.univ_inter]
    refine Set.ext fun z => ⟨?_, fun hz => ⟨z.1, Sigma.ext rfl (heq_of_eq (Eq.symm hz))⟩⟩
    rintro ⟨x, rfl⟩
    rfl
  rw [h]

/-- Inverse image to a completed line, followed by restriction to an affine line. -/
theorem inverse_comp_schemeChart (i : Fin 2) :
    inverse (toFinalPoints L.points) ⋙ inverse (L.schemeChart i) =
      inverse (pointsMap (specMap CAlgHom)) :=
  (inverse_comp _ _).symm.trans (congrArg inverse (toFinalPoints_ext _ _))

/-- The restriction of crystals to the point at infinity. -/
abbrev atInfinity : Crystals L.points ⥤
    StableHomotopy (isStableCategory_qcoh (ClassicalPrestack.base k).deRham) :=
  pullbackCrystals (L.lineSection 1 (zeroSection (ClassicalPrestack.base k)))

/-- Inverse image to a completed line, followed by restriction to infinity. -/
theorem inverse_comp_atInfinity : inverse (toFinalPoints L.points) ⋙ L.atInfinity =
    pullbackCrystals (finalPoint k) :=
  pullbackCrystals_comp (G := ofFunctorMap (toFinalPoints L.points)) (elements_functor_ext rfl
    fun R : CommAlgCat.{u} k => Sigma.ext rfl (heq_of_eq
      (Subsingleton.elim (α := (finalPoints k).obj R) _ _)))

/-- Inverse images of crystals on functors of points, as those on products with the point. -/
theorem inverse_eq_hoPullback {Φ Ψ : CommAlgCat.{u} k ⥤ Type u} (j : Φ ⟶ Ψ) : inverse j =
    LanglandsTheory.hoPullback (timesFunctorIncl (ClassicalPrestack.base k) j) :=
  rfl

/-- Restriction to an affine line has a right adjoint. -/
theorem isLeftAdjoint_inverse_schemeChart (i : Fin 2) :
    (inverse (L.schemeChart i)).IsLeftAdjoint := by
  obtain ⟨j, hij⟩ : ∃ j, i ≠ j := ⟨i + 1, by simp⟩
  have : (inverse (L.chart i)).IsLeftAdjoint := by
    rw [inverse_eq_hoPullback]
    exact isLeftAdjoint_hoPullback_of_open (L.cutOut_atSection j _) (L.coversLocus_chart hij)
      fun a b _ => L.bijective_chart_map i a b
  have := isEquivalence_inverse_specFunction_X k
  rw [schemeChart, inverse_comp]
  infer_instance

/-- The crystals that vanish on the affine line. -/
theorem isZero_schemeChart_iff {M : Crystals L.points} :
    IsZero ((inverse (L.schemeChart 0)).obj M) ↔
      ZeroOver (avoiding (timesFunctor (ClassicalPrestack.base k) L.points)
        (L.atSection 1 (zeroSection (ClassicalPrestack.base k)))) M := by
  have := isEquivalence_inverse_specFunction_X k
  let P := inverse (specFunction (k := k) (X : k[X]))
  rw [schemeChart, inverse_comp]
  refine Iff.trans ⟨fun hM => IsZero.of_full_of_faithful_of_isZero P _ hM,
    fun hM => P.map_isZero hM⟩ ?_
  rw [inverse_eq_hoPullback]
  exact isZero_hoPullback_iff_of_open (L.cutOut_atSection 1 _) (L.coversLocus_chart (by simp))
    fun a b _ => L.bijective_chart_map 0 a b

/-- Maps to a crystal that vanishes at infinity are seen on the affine line. -/
theorem bijective_inverse_schemeChart_map {M N : Crystals L.points}
    (hN : IsZero (L.atInfinity.obj N)) :
    Function.Bijective ((inverse (L.schemeChart 0)).map : (M ⟶ N) → _) := by
  have := isEquivalence_inverse_specFunction_X k
  rw [schemeChart, inverse_comp]
  refine (Functor.FullyFaithful.map_bijective (.ofFullyFaithful
    (inverse (specFunction (k := k) (X : k[X])))) _ _).comp ?_
  rw [inverse_eq_hoPullback]
  exact bijective_hoPullback_map_of_open (L.cutOut_atSection 1 _) (L.coversLocus_chart (by simp))
    (fun a b _ => L.bijective_chart_map 0 a b) ((L.isZero_lineSection_iff 1 _).1 hN)

/-- **The part at infinity of an inverse image** has the universal arrow to it.  The rest vanishes
at infinity, and on the affine line it is the inverse image. -/
theorem exists_infinityTriangle (V : AffineCrystals k k) :
    ∃ (A J : Crystals L.points) (a : A ⟶ (inverse (toFinalPoints L.points)).obj V)
      (b : (inverse (toFinalPoints L.points)).obj V ⟶ J) (d : J ⟶ A⟦(1 : ℤ)⟧),
      Triangle.mk a b d ∈ distTriang _ ∧
        (inverse (toFinalPoints L.points)).IsUniversalArrowTo a ∧ IsZero (L.atInfinity.obj J) ∧
          IsIso ((inverse (L.chart 0)).map b) := by
  have : (inverse (L.schemeChart 0)).IsTriangulated := CoarseFunctor.isTriangulated_hoPull _
  have : L.atInfinity.IsTriangulated := CoarseFunctor.isTriangulated_hoPull _
  obtain ⟨A, J, a, b, d, hT, hA, hJ⟩ := exists_partTriangle (X := ofFunctor L.points)
    (L.cutOut_atSection 1 (zeroSection (ClassicalPrestack.base k)))
      ((inverse (toFinalPoints L.points)).obj V)
  have hJ' : IsZero (L.atInfinity.obj J) := (L.isZero_lineSection_iff 1 _).2 hJ
  have hA' : IsZero ((inverse (L.schemeChart 0)).obj A) := L.isZero_schemeChart_iff.2 hA
  have hi : (inverse (toFinalPoints L.points) ⋙ L.atInfinity).FullyFaithful := by
    rw [inverse_comp_atInfinity]
    have := (isEquivalence_baseCrystals k).2
    exact .ofFullyFaithful _
  have hj : (inverse (toFinalPoints L.points) ⋙ inverse (L.schemeChart 0)).FullyFaithful := by
    rw [inverse_comp_schemeChart]
    have h := bijective_inverse_specMap_C (k := k) (R := k)
    have : (inverse (pointsMap (specMap (CAlgHom (R := k) (A := k))))).Full :=
      ⟨fun {X Y} => (h X Y).2⟩
    have : (inverse (pointsMap (specMap (CAlgHom (R := k) (A := k))))).Faithful :=
      ⟨fun {X Y} => @(h X Y).1⟩
    exact .ofFullyFaithful _
  have hb : IsIso ((inverse (specFunction (k := k) (X : k[X]))).map
      ((inverse (L.chart 0)).map b)) := by
    have hb' : IsIso ((inverse (L.schemeChart 0)).map b) := (Triangle.isZero₁_iff_isIso₂ _
      ((inverse (L.schemeChart 0)).map_distinguished _ hT)).1 hA'
    rw [schemeChart, inverse_comp] at hb'
    exact hb'
  have := isEquivalence_inverse_specFunction_X k
  refine ⟨A, J, a, b, d, hT, (Functor.isComplement_of_parts _ _ hi hj hT hA' hJ' (fun G => ?_)
    fun G => L.bijective_inverse_schemeChart_map hJ').1, hJ',
      isIso_of_reflects_iso _ (inverse (specFunction (k := k) (X : k[X])))⟩
  exact (L.coversLocus_lineSection 1 (zeroSection
    (ClassicalPrestack.base k))).bijective_hoPullback_map
      (fun a b _ => L.bijective_lineSection_map 1 _ a b) (L.cutOut_atSection 1 _)
        (OneLabel.mem_zeroCrystals_iff.2 hA)

end CompletedLine

end SatakeTheory.MainEquivalence

end
