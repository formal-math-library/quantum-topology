import Canon.Lemmas.MainEquivalence.Kunneth.DegreeZero
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.OperatorVanishing
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.CoherentCompact

/-!
# Injective D-modules generate

Complexes of modules over the differential operators of a smooth algebra with coordinates are built
from injective modules, since these operators have finite injective dimension.  So complexes of
D-modules on a smooth scheme are built from those to which D-modules map in degree zero only: we
extend injective modules from the members of a finite affine cover.

Original citation: Hotta, Takeuchi, Tanisaki, D-modules, perverse sheaves, and representation theory.
See more: Etingof, Introduction to algebraic D-modules, Exercise 1.2(3).

## Main results

* `MainEquivalence.prop_of_family`: complexes are built from those extended from a finite cover.
* `MainEquivalence.prop_of_injective_differentialOperators`: modules over differential operators.
* `MainEquivalence.prop_of_mapsInDegreeZero`: complexes of D-modules.
-/

universe w v u v₁ v₂ u₁ u₂

noncomputable section

open CategoryTheory Category Limits Pretriangulated DerivedCategory
open CategoryTheory.Triangulated

namespace MainEquivalence

section Family

variable {T : Type u₁} [Category.{v₁} T] [Preadditive T] [HasShift T ℤ] [HasZeroObject T]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
  {ι : Type*} {B : ι → Type u₂} [∀ i, Category.{v₂} (B i)] [∀ i, Preadditive (B i)]
  [∀ i, HasShift (B i) ℤ] [∀ i, HasZeroObject (B i)]
  [∀ i, ∀ n : ℤ, (shiftFunctor (B i) n).Additive] [∀ i, Pretriangulated (B i)]
  {l : ∀ i, T ⥤ B i} [∀ i, (l i).CommShift ℤ] [∀ i, (l i).IsTriangulated]
  {r : ∀ i, B i ⥤ T} (adj : ∀ i, l i ⊣ r i) [∀ i, (r i).Full] [∀ i, (r i).Faithful]
  (hcover : ∀ M, (∀ i, IsZero ((l i).obj M)) → IsZero M)
  (hcomm : ∀ i j M, IsZero ((l j).obj M) → IsZero ((l j).obj ((r i).obj ((l i).obj M))))

include adj hcover hcomm in
/-- **A finite cover builds objects** from those extended from its members. -/
theorem prop_of_family [Finite ι] (P : ObjectProperty T) [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] (hP : ∀ i b, P ((r i).obj b)) (M : T) : P M := by
  suffices main : ∀ (t : List ι) (N : T), (∀ k, k ∉ t → IsZero ((l k).obj N)) → P N by
    have := Fintype.ofFinite ι
    exact main Finset.univ.toList M fun k hk => absurd (by simp) hk
  intro t
  induction t with
  | nil => exact fun N hN => P.prop_of_isZero (hcover _ fun k => hN k List.not_mem_nil)
  | cons i t ih =>
    intro N hN
    obtain ⟨F, a, δ, hF, hF₀⟩ := exists_fibre_triangle (adj i) N
    refine P.ext_of_isTriangulatedClosed₂ _ hF (ih F fun k hk => ?_) (hP i _)
    rcases eq_or_ne k i with rfl | hki
    · exact hF₀
    · have hk' : IsZero ((l k).obj N) := hN k (by simp [hk, hki])
      exact Triangle.isZero₁_of_isZero₂₃ _ ((l k).map_distinguished _ hF) hk' (hcomm i k _ hk')

end Family

/-- A right adjoint keeps the property to be mapped to in degree zero only. -/
theorem MapsInDegreeZero.of_adjunction {C D : Type*} [Category* C] [Category* D] [Preadditive C]
    [Preadditive D] [HasShift C ℤ] [HasShift D ℤ] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    [R.CommShift ℤ] [R.PreservesZeroMorphisms] {M : C} {N : D} (h : MapsInDegreeZero (L.obj M) N) :
    MapsInDegreeZero M (R.obj N) := fun n hn f => by
  have h' := ((adj.homEquiv _ _).symm_apply_eq).1 (h n hn ((adj.homEquiv _ _).symm
    (f ≫ (R.commShiftIso n).inv.app N)))
  rw [adj.homEquiv_unit, R.map_zero, comp_zero] at h'
  exact (cancel_mono ((R.commShiftIso n).inv.app N)).1 (h'.trans zero_comp.symm)

section Injective

variable {A : Type u} [Category.{v} A] [Abelian A] [EnoughInjectives A] [HasDerivedCategory.{w} A]

/-- Objects of finite injective dimension are built from injective ones. -/
theorem prop_single_of_hasInjectiveDimensionLT (P : ObjectProperty (DerivedCategory A))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (hP : ∀ I : A, Injective I → P ((singleFunctor A 0).obj I)) (n : ℕ) (M : A)
    (hM : HasInjectiveDimensionLT M n) : P ((singleFunctor A 0).obj M) := by
  induction n generalizing M with
  | zero =>
    exact P.prop_of_isZero (Functor.map_isZero _ ((hasInjectiveDimensionLT_zero_iff_isZero M).1 hM))
  | succ n ih =>
    obtain - | n := n
    · exact hP M (injective_iff_hasInjectiveDimensionLT_one.2 hM)
    have hS : (ShortComplex.mk _ _ (cokernel.condition (Injective.ι M))).ShortExact :=
      { exact := ShortComplex.exact_cokernel _ }
    exact P.ext_of_isTriangulatedClosed₁ _ hS.singleTriangle_distinguished
      (hP _ inferInstance) (ih _ (hS.hasInjectiveDimensionLT_X₃ (n + 1) inferInstance hM))

/-- Objects have maps to shifts of injective objects in degree zero only. -/
theorem mapsInDegreeZero_of_injective {M I : A} [Injective I] :
    MapsInDegreeZero ((singleFunctor A 0).obj M) ((singleFunctor A 0).obj I) := fun n hn f => by
  let e := ((singleFunctors A).shiftIso n (-n) 0 (by lia)).app I
  refine (cancel_mono e.hom).1 (Eq.trans ?_ zero_comp.symm)
  rcases lt_or_gt_of_ne hn with h | h
  · exact TStructure.t.zero_of_isLE_of_isGE _ 0 (-n) (by lia) inferInstance inferInstance
  · refine (SatakeTheory.CoarseFunctor.subsingleton_hom_of_hasInjectiveDimensionLT 1 (a := 0)
      (b := -n) (by lia) _ _ fun j => ?_).elim _ _
    rcases eq_or_ne j (-n) with rfl | hj
    · exact injective_iff_hasInjectiveDimensionLT_one.1
        (Injective.of_iso ((singleFunctorCompHomologyFunctorIso A (-n)).app I).symm ‹_›)
    · have : IsZero ((homologyFunctor A j).obj ((singleFunctor A (-n)).obj I)) :=
        (lt_or_gt_of_ne hj).elim (fun h => isZero_of_isGE _ (-n) j h)
          fun h => isZero_of_isLE _ (-n) j h
      exact injective_iff_hasInjectiveDimensionLT_one.1 this.injective

end Injective

open DerivedGeometry SatakeTheory SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k]

section Operators

variable {B : Type u} [CommRing B] [Algebra k B] [Algebra.Smooth k B] {d : ℕ}
  (c : CoordinateSystem k B (Fin d))

include c

/-- Modules over differential operators have finite injective dimension. -/
theorem hasInjectiveDimensionLT_differentialOperators
    (M : ModuleCat.{u} (differentialOperators k B)) : HasInjectiveDimensionLT M (d + 2) := by
  have : IsRegularRing B := (Algebra.smooth_iff_isRegularRing k B).1 inferInstance
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  have := c.isNoetherianRing_differentialOperators.1
  exact hasInjectiveDimensionLT_of_quotient (d + 1) M fun I i hi =>
    have : HasProjectiveDimensionLT (ModuleCat.of _ (differentialOperators k B ⧸ I)) (d + 2) :=
      DifferentialFrame.hasProjectiveDimensionLT c.isCoordinate_differentialFrame
        (fun _ _ => inferInstance) (fun P _ => c.height_add_ringKrullDim_quotient_mvPolynomial P) _
    HasProjectiveDimensionLT.subsingleton _ (d + 2) i hi _

/-- **Injective modules over differential operators build all complexes.** -/
theorem prop_of_injective_differentialOperators
    [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k B))]
    (P : ObjectProperty (DerivedCategory (ModuleCat.{u} (differentialOperators k B))))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    [∀ J : Type u, P.IsClosedUnderColimitsOfShape (Discrete J)]
    (hP : ∀ I, Injective I → P ((singleFunctor _ 0).obj I)) (K) : P K :=
  CompactLocalizing.prop_of_compact_generators P
    (fun _ : PUnit.{u + 1} => (singleFunctor _ 0).obj (ModuleCat.of _ (differentialOperators k B)))
    (fun _ n => finitelySupported_free_shift n)
    (fun _ => prop_single_of_hasInjectiveDimensionLT P hP (d + 2) _
      (hasInjectiveDimensionLT_differentialOperators c _))
    (fun _ hX => isZero_of_free_shift (hX PUnit.unit)) K

end Operators

section Scheme

open AlgebraicGeometry Opposite DerivedGeometry.SmoothCrystals ClassicalLanglands

attribute [local instance] sectionsAlgebra

variable {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [X.left.IsSeparated]
  [IsNoetherian X.left] [HasDerivedCategory.{w} (DModule X)]

/-- **Complexes of D-modules are built** from those to which D-modules map in degree zero only. -/
theorem prop_of_mapsInDegreeZero (P : ObjectProperty (DerivedCategory (DModule X)))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    [∀ J : Type u, P.IsClosedUnderColimitsOfShape (Discrete J)]
    (hP : ∀ N, (∀ M : DModule X, MapsInDegreeZero ((singleFunctor _ 0).obj M) N) → P N) (K) :
    P K := by
  choose U hxU hU n c using exists_isAffineOpen_coordinateSystem (X := X)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (U x : Set X.left))
    (fun x => (U x).isOpen) fun x _ => Set.mem_iUnion.2 ⟨x, hxU x⟩
  have := fun i : t => (DerivedCategory.nonempty_hasDerivedCategory.{u}
    (ModuleCat.{u} (differentialOperators k Γ(X.left, U i)))).some
  have hcover (x : X.left) : ∃ i : t, x ∈ U i := by
    obtain ⟨y, hy, hx⟩ : ∃ y ∈ t, x ∈ (U y : Set X.left) := by simpa using ht (Set.mem_univ x)
    exact ⟨⟨y, hy⟩, hx⟩
  let hW (i : t) := hU i
  have (i : t) := isIso_mapDerived_counit (openSectionsAdjunction (hW i))
  have (i : t) : (extendSections (hW i)).mapDerivedCategory.Full :=
    (openSectionsAdjunction (hW i)).mapDerived.fullyFaithfulROfIsIsoCounit.full
  have (i : t) : (extendSections (hW i)).mapDerivedCategory.Faithful :=
    (openSectionsAdjunction (hW i)).mapDerived.fullyFaithfulROfIsIsoCounit.faithful
  have key (N : DerivedCategory (DModule X)) (i : t) :
      IsZero ((openSections (hW i)).mapDerivedCategory.obj N) ↔
        (((openSections (hW i)).mapHomologicalComplex _).obj (Q.objPreimage N)).Acyclic :=
    ((openSections (hW i)).mapDerivedCategory.mapIso (Q.objObjPreimageIso N)).isZero_iff.symm.trans
      (isZero_mapDerivedCategory_iff _ _)
  refine prop_of_family (fun i => (openSectionsAdjunction (hW i)).mapDerived)
    (fun N hN => ?_) (fun i j N hN => ?_) P (fun i b => ?_) K
  · exact ((isZero_Q_obj_iff_exactAt _).2 (acyclic_of_openSections hW hcover fun i =>
      (key N i).1 (hN i))).of_iso (Q.objObjPreimageIso N).symm
  · let L := (openSections (hW i)).mapHomologicalComplex (ComplexShape.up ℤ)
    let R := (extendSections (hW i)).mapHomologicalComplex (ComplexShape.up ℤ)
    let e : (extendSections (hW i)).mapDerivedCategory.obj
        ((openSections (hW i)).mapDerivedCategory.obj N) ≅
          Q.obj (R.obj (L.obj (Q.objPreimage N))) :=
      (extendSections (hW i)).mapDerivedCategory.mapIso
        ((openSections (hW i)).mapDerivedCategory.mapIso (Q.objObjPreimageIso N).symm ≪≫
          (openSections (hW i)).mapDerivedCategoryFactors.app _) ≪≫
        (extendSections (hW i)).mapDerivedCategoryFactors.app _
    exact ((isZero_mapDerivedCategory_iff (openSections (hW j)) (R.obj (L.obj _))).2
      (acyclic_openSections_extendSections (hW i) (hW j) ((key N j).1 hN))).of_iso
        ((openSections (hW j)).mapDerivedCategory.mapIso e)
  · let F := (extendSections (hW i)).mapDerivedCategory
    let adj := (openSectionsAdjunction (hW i)).mapDerived
    have hF (J : Type u) : PreservesColimitsOfShape (Discrete J) F :=
      have := preservesColimitsOfShape_extendSections (hW i) J
      preservesColimitsOfShape_mapDerivedCategory (extendSections (hW i)) J
    have (J : Type u) : (P.inverseImage F).IsClosedUnderColimitsOfShape (Discrete J) :=
      ⟨fun N ⟨p⟩ => P.prop_of_isColimit (isColimitOfPreserves F p.isColimit)
        fun j => p.prop_diag_obj j⟩
    have := ClassicalLanglands.smooth_sections (k := k) (hW i)
    refine prop_of_injective_differentialOperators (c i).some (P.inverseImage F)
      (fun I hI => hP _ fun M => .of_adjunction adj fun n hn g => (cancel_epi (((openSections
        (hW i)).mapDerivedCategorySingleFunctor 0).app M).inv).1
          ((mapsInDegreeZero_of_injective n hn _).trans comp_zero.symm)) b

end Scheme

end MainEquivalence
