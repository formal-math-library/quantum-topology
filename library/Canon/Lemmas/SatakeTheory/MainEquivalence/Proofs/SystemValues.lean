/-
Values of quasi-coherent sheaves at torsors with connection.
-/
import Canon.Lemmas.InfinityCat.NerveHoFunctor
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.FunctionValues
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.SystemMap
import Canon.Lemmas.SatakeTheory.Unique.ResolvedLifts

/-!
# Values of sheaves at torsors with connection

A quasi-coherent sheaf on the stack of local systems has a value at each torsor with connection over
an ordinary algebra, a module over this algebra, and maps of torsors give semilinear maps.

## Main definitions

* `SatakeTheory.MainEquivalence.resolvedSystems`: the dg points which torsors with connection give.
* `SatakeTheory.MainEquivalence.systemValue`: the values of a sheaf.
* `SatakeTheory.MainEquivalence.systemValueMap`: the values of a map of sheaves.
* `SatakeTheory.MainEquivalence.systemSection`: the values of a section.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits Opposite ClassicalLanglands
  LanglandsStatement DerivedGeometry DerivedGeometry.Prestack InfinityCat SSet
  SatakeTheory.CoarseFunctor
open SSet.Truncated (HomotopyCategory)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {BG : Prestack k} (φ : SystemMap H X BG)

/-- The dg points which torsors with connection give, over the resolutions of their algebras. -/
def resolvedSystems :
    nerve (⊤ : ObjectProperty (LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))))
      ).FullSubcategory ⟶ (dgPoints (localSystems X BG) : SSet.{u + 1}) :=
  (exists_isResolvedLift (Over.w φ)).choose

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
theorem isResolvedLift_resolvedSystems :
    IsResolvedLift (nerveMap (propertyAlgebras ⊤)) φ.left (resolvedSystems φ) :=
  (exists_isResolvedLift (Over.w φ)).choose_spec

variable {A C E : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}

variable (A) in
/-- The dg point which a torsor with connection gives. -/
def systemPoint : (dgPoints (localSystems X BG) : SSet.{u + 1}) _⦋0⦌ :=
  (resolvedSystems φ).app (op ⦋0⦌) (nerveEquiv.symm ⟨A, trivial⟩)

variable (A) in
omit [IsAlgClosed k] [Algebra.FiniteType k H] in
theorem isOverResolution_systemPoint :
    IsOverResolution (systemPoint φ A) A.toBunPoint.algebra :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (isResolvedLift_resolvedSystems φ).1 (op ⦋0⦌))
    _).trans (congrArg ((resolvedPoints k).app _) (ComposableArrows.ext₀ rfl))

/-- The map of dg points which a map of torsors with connection gives. -/
def systemEdge (m : A ⟶ C) : Edge (systemPoint φ A) (systemPoint φ C) :=
  (nerve.edgeMk (ObjectProperty.homMk m : (⟨A, trivial⟩ : (⊤ : ObjectProperty _).FullSubcategory) ⟶
    ⟨C, trivial⟩)).map (resolvedSystems φ)

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
theorem algebra_systemEdge (m : A ⟶ C) :
    (dgPoints.algebra _).app (op ⦋1⦌) (systemEdge φ m).edge =
      (resolvedPoints k).app (op ⦋1⦌) (nerve.edgeMk m.toBunHom.map).edge :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (isResolvedLift_resolvedSystems φ).1 (op ⦋1⦌))
    _).trans (congrArg ((resolvedPoints k).app _) (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm))

variable (K : StableHomotopy (isStableCategory_qcoh (localSystems X BG)))

/-- The values of a sheaf at the dg points which torsors with connection give. -/
def systemSheafValues :
    LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))) ⥤ RingModule k :=
  (⊤ : ObjectProperty _).lift (𝟭 _) (fun _ => trivial) ⋙ nerveHoFunctor (resolvedSystems φ) ⋙
    (sheafValues _).obj K

variable (A) in
/-- The ring of the value is the algebra of the torsor. -/
def systemRing : ((systemSheafValues φ K).obj A).ring ≃+* A.toBunPoint.algebra :=
  resolvedRing K (isOverResolution_systemPoint φ A)

variable {K} in
omit [IsAlgClosed k] [Algebra.FiniteType k H] in
theorem map_systemRing_symm (m : A ⟶ C) (r : A.toBunPoint.algebra) :
    ((systemSheafValues φ K).map m).ring.hom ((systemRing φ A K).symm r) =
      (systemRing φ C K).symm (m.toBunHom.map.hom r) :=
  ((RingEquiv.symm_apply_eq _).2 ((resolvedRing_sheafValueMap K (isOverResolution_systemPoint φ A)
    (isOverResolution_systemPoint φ C) (systemEdge φ m) (algebra_systemEdge φ m) _).trans
      (congrArg m.toBunHom.map.hom (RingEquiv.apply_symm_apply _ r))).symm).symm

/-- **The value of a sheaf at a torsor with connection**, a module over the algebra of the
torsor. -/
def systemValue : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))) ⥤ RingModule k where
  obj A := ⟨A.toBunPoint.algebra, (ModuleCat.restrictScalars
    (systemRing φ A K).symm.toRingHom).obj ((systemSheafValues φ K).obj A).module⟩
  map m := ⟨m.toBunHom.map, ((systemSheafValues φ K).map m).map, fun r x =>
    (RingModule.Hom.map_smul ((systemSheafValues φ K).map m) _ x).trans
      (congrArg (· • _) (map_systemRing_symm φ m r))⟩
  map_id A := RingModule.Hom.ext rfl
    (congrArg RingModule.Hom.map ((systemSheafValues φ K).map_id A) :)
  map_comp m n := RingModule.Hom.ext rfl
    (congrArg RingModule.Hom.map ((systemSheafValues φ K).map_comp m n) :)

variable {K} {K' : StableHomotopy (isStableCategory_qcoh (localSystems X BG))}

/-- The values of a map of sheaves at the dg points. -/
def systemSheafValuesMap (x : K ⟶ K') : systemSheafValues φ K ⟶ systemSheafValues φ K' :=
  Functor.whiskerLeft _ (Functor.whiskerLeft _ ((sheafValues _).map x))

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
theorem systemSheafValuesMap_comp (x : K ⟶ K') (m : A ⟶ C) :
    ((systemSheafValuesMap φ x).app C).map.comp ((systemSheafValues φ K).map m).map =
      ((systemSheafValues φ K').map m).map.comp ((systemSheafValuesMap φ x).app A).map :=
  congrArg RingModule.Hom.map ((systemSheafValuesMap φ x).naturality m)

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
theorem systemSheafValuesMap_ring (x : K ⟶ K') (r : A.toBunPoint.algebra) :
    ((systemSheafValuesMap φ x).app A).ring.hom ((systemRing φ A K).symm r) =
      (systemRing φ A K').symm r := by
  obtain ⟨e, he⟩ := exists_ring_map_eq x (systemPoint φ A)
  have h : ((systemSheafValuesMap φ x).app A).ring = eqToHom e := he
  rw [h]
  refine ((RingEquiv.symm_apply_eq _).2 ?_).symm
  have := resolvedRing_eqToHom (isOverResolution_systemPoint φ A)
    (isOverResolution_systemPoint φ A) e ((systemRing φ A K).symm r)
  exact (this.trans (RingEquiv.apply_symm_apply (systemRing φ A K) r)).symm

/-- **The values of a map of sheaves**, natural in the torsor and linear over its algebra. -/
def systemValueMap (x : K ⟶ K') : systemValue φ K ⟶ systemValue φ K' where
  app A := ⟨𝟙 _, ((systemSheafValuesMap φ x).app A).map, fun r a =>
    (RingModule.Hom.map_smul ((systemSheafValuesMap φ x).app A) _ a).trans
      (congrArg (· • _) (systemSheafValuesMap_ring φ x r))⟩
  naturality _ _ m := RingModule.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
    (systemSheafValuesMap_comp φ x m)

variable (A) in
/-- **The value of a section** at a torsor with connection. -/
def systemSection (x : unitObject (localSystems X BG) ⟶ K) : ((systemValue φ K).obj A).module :=
  sectionValue K (systemPoint φ A) x

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- Values of sections are natural in the torsor. -/
theorem systemValue_map_systemSection (x : unitObject (localSystems X BG) ⟶ K) (m : A ⟶ C) :
    ((systemValue φ K).map m).map (systemSection φ A x) = systemSection φ C x :=
  sheafValueMap_sectionValue K (systemEdge φ m) x

end SatakeTheory.MainEquivalence
