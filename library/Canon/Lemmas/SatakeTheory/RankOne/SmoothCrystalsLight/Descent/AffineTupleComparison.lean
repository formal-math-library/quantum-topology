import Canon.Lemmas.DerivedGeometry.DGModule.SingletonTuples
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassicalEmbed.QuasiCoherent.AffineResolution
import Canon.Lemmas.SatakeTheory.RankOne.SmoothCrystalsLight.Descent.AffineCrystalValues

/-!
# Crystals on an affine open as fibres of sections

Over an affine open of a smooth separated scheme, the global sections of the crystal of a K-flat
complex at a classical point of finite type are the fibre of the sections over the open, naturally
in the point and the complex.  The file rests on the kernel-cheap values of
`SmoothCrystalsLight.Descent.AffineCrystalValues`.

## Main results

* `SatakeTheory.SmoothCrystalsLight.exists_fibreTupleIso`.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite InfinityCat DerivedGeometry.Koszul
open AlgebraicGeometry.Scheme (KFlatTuple)

namespace SatakeTheory.RankOne.SmoothCrystalsLight

section SectionsTuple

open _root_.DerivedGeometry _root_.AlgebraicGeometry.Scheme
  _root_.AlgebraicGeometry.Scheme.KFlatTuple

variable {k : Type u} [CommRing k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}

attribute [local instance] functionsAlgebraStructure

/-- With one position in the source, global sections send homogeneous sections to the value of the
map. -/
theorem sectionsTupleMap_toFun_eq {A B : KFlatTuple P} [Subsingleton (Fin A.arity)] (f : A ⟶ B)
    {j : Fin B.arity} {a : Fin A.arity} (hi : f.index a = some j)
    (x : ∀ i, ((sectionsTuple A).obj i).Homog)
    (y : ∀ i, GradedSection (A.complex i).obj ⊤) (hy : homogSection (x a) = y a) {d : ℤ}
    (hd : (x a).degree = d) :
    ((sectionsTupleMap f).maps j).toFun x =
      DirectSum.of (fun n : ℤ => (sectionsComplex (B.complex j).obj ⊤).X (-n)) d
        (topValue f j y (-d)) := by
  subst hd
  have h : Koszul.fibre (sectionsTupleMap f).indexHom j = {a} := by
    ext b
    simp only [Finset.mem_singleton]
    refine ⟨fun _ => Subsingleton.elim _ _, fun h => ?_⟩
    subst h
    exact mem_fibre.2 hi
  have hD : ∑ b ∈ Koszul.fibre (sectionsTupleMap f).indexHom j, (x b).degree = (x a).degree := by
    rw [h, Finset.sum_singleton]
  have key : ∀ D, D = (x a).degree →
      sectionsValue f.base (f.map j) x D =
      DirectSum.of (fun n : ℤ => (sectionsComplex (B.complex j).obj ⊤).X (-n)) (x a).degree
        (topValue f j y (-(x a).degree)) := by
    rintro D rfl
    exact congrArg (DirectSum.of _ _) (congrArg (fun t => (f.map j).app ⊤ t _)
      (funext fun b => by
        obtain rfl := Subsingleton.elim b.1 a
        exact hy))
  exact key _ hD

end SectionsTuple

section AffineTuples

open _root_.DerivedGeometry

variable {k : Type u} [CommRing k] {C : Type (u+1)} [Category.{u} C]
  (G : C ⥤ KFlatTuple (qcsSchemes k)) (b : C ⥤ CommAlgCat.{u} k × FinPtd.{u + 1})
  (h : G ⋙ KFlatTuple.proj = b ⋙ (affineSchemes k).prod (𝟭 FinPtd.{u + 1}))

/-- The map of algebras to the tuples over the given algebras. -/
theorem affineTuplesIso_algHom (c : C) :
    ((affineTuplesIso G b h).hom.app c).algHom = (affineTuplesAlgebras G b h).inv.app c :=
  (ModuleTuple.exists_changeIso ((G ⋙ KFlatTuple.globalSections (qcsSchemes k)).obj c)
    ((affineTuplesAlgebras G b h).app c)
    (Functor.congr_obj (affineTuples_positions G b h) c)).choose_spec.2.1

/-- The map of positions to the tuples over the given algebras. -/
theorem affineTuplesIso_indexHom (c : C) :
    ((affineTuplesIso G b h).hom.app c).indexHom =
      eqToHom (Functor.congr_obj (affineTuples_positions G b h) c).symm :=
  (ModuleTuple.exists_changeIso ((G ⋙ KFlatTuple.globalSections (qcsSchemes k)).obj c)
    ((affineTuplesAlgebras G b h).app c)
    (Functor.congr_obj (affineTuples_positions G b h) c)).choose_spec.2.2.2

end AffineTuples

section Crystals

open _root_.DerivedGeometry SatakeTheory.RankOne.DerivedGeometry _root_.DerivedGeometry.SmoothCrystals
  SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra SmoothCrystals.functionsModule
    Scheme.functionsAlgebraStructure

variable {k : Type u} [Field k] [CharZero k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}
  [∀ X : P.FullSubcategory, Smooth X.obj.hom] [∀ X : P.FullSubcategory, IsSeparated X.obj.hom]
  {X : P.FullSubcategory} {W : X.obj.left.Opens} (hW : IsAffineOpen W)
  [Algebra.Smooth k Γ(X.obj.left, W)]

/-- The points with a complex, as classical points landing in the open with the complex. -/
abbrev landsInPairs : (finiteTypePoints k Γ(X.obj.left, W)).FullSubcategory ×
      (isKFlatDModuleComplex X.obj).FullSubcategory ⥤
    ReductionPoint X.obj × (isKFlatDModuleComplex X.obj).FullSubcategory :=
  (toLandsIn hW ⋙ (ReductionPoint.landsIn W).ι).prod (𝟭 _)

/-- The lifted points with the sections over the open. -/
abbrev liftedPointPairs : (finiteTypePoints k Γ(X.obj.left, W)).FullSubcategory ×
      (isKFlatDModuleComplex X.obj).FullSubcategory ⥤
    ClassicalPoint k Γ(X.obj.left, W) ×
      CochainComplex (ModuleCat.{u} (differentialOperators k Γ(X.obj.left, W))) ℤ :=
  (liftedPoints hW).prod (openSectionsComplex hW)

/-- The points with the sections over the open. -/
abbrev openPointPairs : (finiteTypePoints k Γ(X.obj.left, W)).FullSubcategory ×
      (isKFlatDModuleComplex X.obj).FullSubcategory ⥤
    ClassicalPoint k Γ(X.obj.left, W) ×
      CochainComplex (ModuleCat.{u} (differentialOperators k Γ(X.obj.left, W))) ℤ :=
  (finiteTypePoints k Γ(X.obj.left, W)).ι.prod (openSectionsComplex hW)

variable (x : (finiteTypePoints k Γ(X.obj.left, W)).FullSubcategory ×
  (isKFlatDModuleComplex X.obj).FullSubcategory)

/-- The fibre at the lifted point is the sections of the inverse image. -/
def liftedTupleApp :
    (liftedPointPairs hW ⋙ fibreTuple k Γ(X.obj.left, W)).obj x ≅
      ((landsInPairs hW ⋙ ReductionPoint.crystalTuple X) ⋙
        KFlatTuple.globalSections (qcsSchemes k)).obj x :=
  ModuleTuple.ofComplexTupleIso
    (A := (liftedPoint hW x.1).alg)
    (B := Scheme.functionsAlgebra ((algSpec (CommRingCat.of k)).obj (op x.1.obj.alg)))
    (L := fibreComplex (liftedPoint hW x.1) ((openSectionsComplex hW).obj x.2))
    (L' := pulledComplex (liftedPoint hW x.1) (liftMap hW x.1) x.2)
    (CommAlgCat.isoMk (pointFunctions (liftedPoint hW x.1)))
    (pointSections hW (liftedPoint hW x.1) (liftMap hW x.1) (top_le_preimage_liftMap hW x.1)
      (appLE_liftMap hW x.1) x.2)
    (fun i j t => pointSections_d hW _ _ _ _ x.2 i j t)
    (bijective_pointSections hW _ _ _ _ x.2)

omit [CharZero k] in
/-- The values at the position. -/
theorem topValue_crystalMap_liftMap_at
    {x y : (finiteTypePoints k Γ(X.obj.left, W)).FullSubcategory ×
      (isKFlatDModuleComplex X.obj).FullSubcategory} (f : x ⟶ y) (a : Fin 1) (m : ℤ)
    (t : (fibreComplex (liftedPoint hW x.1) ((openSectionsComplex hW).obj x.2)).X m) :
    KFlatTuple.topValue (CrystalPoint.crystalMap ((ReductionPoint.crystalPoint X).map
        (((toLandsIn hW ⋙ (ReductionPoint.landsIn W).ι).map f.1, f.2) :
          ((((toLandsIn hW).obj x.1).obj, x.2) : ReductionPoint X.obj × _) ⟶
            (((toLandsIn hW).obj y.1).obj, y.2))))
        a
        (fun _ => ⟨m, pointSections hW (liftedPoint hW x.1) (liftMap hW x.1)
          (top_le_preimage_liftMap hW x.1) (appLE_liftMap hW x.1) x.2 m t⟩) m =
      pointSections hW (liftedPoint hW y.1) (liftMap hW y.1)
        (top_le_preimage_liftMap hW y.1) (appLE_liftMap hW y.1) y.2 m
        (SmoothCrystals.fibreMap ((liftedPoints hW).map f.1) ((openSectionsComplex hW).map f.2) m
          t) := by
  match a with
  | ⟨0, _⟩ => exact topValue_crystalMap_liftMap hW f m t

omit [CharZero k] in
/-- A homogeneous element of the module of a complex is in one degree. -/
theorem exists_val_eq_of {A : CommAlgCat.{u} k} {L : CochainComplex (ModuleCat.{u} A) ℤ}
    (u : (DGModule.ofComplex k L).Homog) :
    ∃ y : L.X (-u.degree), u.val = DirectSum.of (fun n : ℤ => L.X (-n)) u.degree y := by
  obtain ⟨y, hy⟩ := u.mem
  exact ⟨y, hy.symm⟩

variable {x} in
/-- The values of the crystal of a map on multiples of pulled back sections. -/
theorem sectionsTupleMap_crystalTuple_toFun
    {y : (finiteTypePoints k Γ(X.obj.left, W)).FullSubcategory ×
      (isKFlatDModuleComplex X.obj).FullSubcategory} (f : x ⟶ y) (d : ℤ)
    (t : (fibreComplex (liftedPoint hW x.1) ((openSectionsComplex hW).obj x.2)).X (-d))
    (w : ∀ i, ((KFlatTuple.sectionsTuple
      ((ReductionPoint.crystalTuple X).obj ((landsInPairs hW).obj x))).obj i).Homog)
    (a : Fin 1) (hd : (w a).degree = d)
    (hv : (w a).val = DirectSum.of (fun n : ℤ =>
      (pulledComplex (liftedPoint hW x.1) (liftMap hW x.1) x.2).X (-n)) d
      (pointSections hW (liftedPoint hW x.1) (liftMap hW x.1) (top_le_preimage_liftMap hW x.1)
        (appLE_liftMap hW x.1) x.2 (-d) t)) :
    ((KFlatTuple.sectionsTupleMap
        ((ReductionPoint.crystalTuple X).map ((landsInPairs hW).map f))).maps a).toFun w =
      DirectSum.of (fun n : ℤ =>
        (pulledComplex (liftedPoint hW y.1) (liftMap hW y.1) y.2).X (-n)) d
        (pointSections hW (liftedPoint hW y.1) (liftMap hW y.1) (top_le_preimage_liftMap hW y.1)
          (appLE_liftMap hW y.1) y.2 (-d)
          (SmoothCrystals.fibreMap ((liftedPoints hW).map f.1) ((openSectionsComplex hW).map f.2)
            (-d) t)) := by
  have : Subsingleton (Fin ((ReductionPoint.crystalTuple X).obj ((landsInPairs hW).obj x)).arity) :=
    inferInstanceAs (Subsingleton (Fin 1))
  have hi := congrFun (CrystalPoint.crystalMap_index
    ((ReductionPoint.crystalPoint X).map ((landsInPairs hW).map f))) a
  refine (sectionsTupleMap_toFun_eq
    ((ReductionPoint.crystalTuple X).map ((landsInPairs hW).map f)) (a := a)
    (j := a) hi w
    (fun _ => ⟨-d, pointSections hW (liftedPoint hW x.1) (liftMap hW x.1)
      (top_le_preimage_liftMap hW x.1) (appLE_liftMap hW x.1) x.2 (-d) t⟩)
    (Scheme.homogSection_eq (w a) _ hd hv) hd).trans ?_
  exact congrArg (DirectSum.of _ d) (topValue_crystalMap_liftMap_at hW f a (-d) t)

variable {x} in
/-- Both composites have the same values, at a given element. -/
theorem liftedValue_aux
    {y : (finiteTypePoints k Γ(X.obj.left, W)).FullSubcategory ×
      (isKFlatDModuleComplex X.obj).FullSubcategory} (f : x ⟶ y)
    (v : ∀ b,
      ((fibreTupleObj ((liftedPoint hW x.1, (openSectionsComplex hW).obj x.2))).obj b).Homog)
    (w : ∀ i, ((KFlatTuple.sectionsTuple
      ((ReductionPoint.crystalTuple X).obj ((landsInPairs hW).obj x))).obj i).Homog)
    (a : Fin 1) (hd : (w a).degree = (v a).degree)
    (hv : (w a).val = DGModule.sumMap (pointFunctions (liftedPoint hW x.1)).toAlgHom
      (pointSections hW (liftedPoint hW x.1) (liftMap hW x.1) (top_le_preimage_liftMap hW x.1)
        (appLE_liftMap hW x.1) x.2) (v a).val)
    (t : (fibreComplex (liftedPoint hW x.1) ((openSectionsComplex hW).obj x.2)).X
      (-(v a).degree))
    (ht : (v a).val = DirectSum.of (fun n : ℤ =>
      (fibreComplex (liftedPoint hW x.1) ((openSectionsComplex hW).obj x.2)).X (-n)) _ t) :
    DGModule.sumMap (pointFunctions (liftedPoint hW y.1)).toAlgHom
        (pointSections hW (liftedPoint hW y.1) (liftMap hW y.1) (top_le_preimage_liftMap hW y.1)
          (appLE_liftMap hW y.1) y.2)
        (DGModule.sumMap ((liftedPoints hW).map f.1).toAlgHom
          (SmoothCrystals.fibreMap ((liftedPoints hW).map f.1) ((openSectionsComplex hW).map f.2))
          (v a).val) =
      ((KFlatTuple.sectionsTupleMap
        ((ReductionPoint.crystalTuple X).map ((landsInPairs hW).map f))).maps a).toFun
          w := by
  refine Eq.trans ?_ (sectionsTupleMap_crystalTuple_toFun hW f _ t w a hd ?_).symm
  · exact ((congrArg (DGModule.sumMap _ _) ((congrArg (DGModule.sumMap _ _) ht).trans
      (DGModule.sumMap_of _ _ _ t))).trans (DGModule.sumMap_of _ _ _ _))
  · refine hv.trans ?_
    exact (congrArg (DGModule.sumMap _ _) ht).trans (DGModule.sumMap_of _ _ _ t)

variable {x} in
/-- Both composites have the same values. -/
theorem liftedValue_eq
    {y : (finiteTypePoints k Γ(X.obj.left, W)).FullSubcategory ×
      (isKFlatDModuleComplex X.obj).FullSubcategory} (f : x ⟶ y) (a : Fin 1)
    (v : ∀ b,
      ((fibreTupleObj ((liftedPoint hW x.1, (openSectionsComplex hW).obj x.2))).obj b).Homog) :
    ((liftedTupleApp hW y).hom.maps a).toFun
        (MultilinearMap.values ((liftedPointPairs hW ⋙
          fibreTuple k Γ(X.obj.left, W)).map f).maps v) =
      ((KFlatTuple.sectionsTupleMap
        ((ReductionPoint.crystalTuple X).map ((landsInPairs hW).map f))).maps a).toFun
          (MultilinearMap.values (liftedTupleApp hW x).hom.maps v) := by
  exact liftedValue_aux hW f v (MultilinearMap.values (liftedTupleApp hW x).hom.maps v) a
    ((Finset.sum_congr (ModuleTuple.fibre_id (n := FinPtd.of.{u} 1) a) fun _ _ => rfl).trans
      (Finset.sum_singleton _ _))
    rfl _ (exists_val_eq_of (v a)).choose_spec

variable {x} in
/-- The maps are natural. -/
theorem liftedTupleApp_naturality
    {y : (finiteTypePoints k Γ(X.obj.left, W)).FullSubcategory ×
      (isKFlatDModuleComplex X.obj).FullSubcategory} (f : x ⟶ y) :
    (liftedPointPairs hW ⋙ fibreTuple k Γ(X.obj.left, W)).map f ≫
        (liftedTupleApp hW y).hom =
      (liftedTupleApp hW x).hom ≫ ((landsInPairs hW ⋙ ReductionPoint.crystalTuple X) ⋙
        KFlatTuple.globalSections (qcsSchemes k)).map f := by
  let F := (ReductionPoint.crystalPoint X).map ((landsInPairs hW).map f)
  refine ModuleTuple.Hom.ext ?_ ?_ fun a v => ?_
  · refine Eq.trans ?_ (congrArg
      (fun b => (degreeZeroAlgebras k).map
          (CommAlgCat.isoMk (pointFunctions (liftedPoint hW x.1))).hom ≫
        (degreeZeroAlgebras k).map (CommAlgCat.ofHom (Scheme.functionsMap b)))
      (CrystalPoint.crystalMap_base F)).symm
    refine (((degreeZeroAlgebras k).map_comp _ _).symm.trans ?_).trans
      ((degreeZeroAlgebras k).map_comp _ _)
    refine congrArg (degreeZeroAlgebras k).map ?_
    exact (affineFunctionsIso k).hom.naturality (CommAlgCat.ofHom f.1.hom.toAlgHom)
  · exact ((Category.comp_id _).trans (CrystalPoint.crystalMap_index F).symm).trans
      (Category.id_comp _).symm
  have : Subsingleton (Fin
      ((liftedPointPairs hW ⋙ fibreTuple k Γ(X.obj.left, W)).obj
        x).index.card) := inferInstanceAs (Subsingleton (Fin 1))
  refine (ModuleTuple.comp_maps_toFun _ _ a v).trans (Eq.trans ?_
    (ModuleTuple.comp_maps_toFun _ _ a v).symm)
  exact liftedValue_eq hW f a v

omit [Algebra.Smooth k Γ(X.obj.left, W)] in
/-- The crystals at the points of the open lie over the algebras of the points. -/
theorem landsInPairs_crystalTuple_proj :
    (landsInPairs hW ⋙ ReductionPoint.crystalTuple X) ⋙ KFlatTuple.proj =
      (landsInPairs hW ⋙ ReductionPoint.crystalBase X) ⋙
        (affineSchemes k).prod (𝟭 FinPtd.{u + 1}) :=
  (Functor.assoc (landsInPairs hW) (ReductionPoint.crystalTuple X) KFlatTuple.proj).trans
    ((congrArg (landsInPairs hW ⋙ ·) (ReductionPoint.crystalTuple_proj X)).trans
      (Functor.assoc (landsInPairs hW) (ReductionPoint.crystalBase X) _).symm)

/-- The tuples of the crystals at the points of the open, over the algebras of the points. -/
abbrev affineCrystalTuples : (finiteTypePoints k Γ(X.obj.left, W)).FullSubcategory ×
    (isKFlatDModuleComplex X.obj).FullSubcategory ⥤ ModuleTuple.{u} k :=
  affineTuples (landsInPairs hW ⋙ ReductionPoint.crystalTuple X)
    (landsInPairs hW ⋙ ReductionPoint.crystalBase X) (landsInPairs_crystalTuple_proj hW)

/-- **The fibres at the points are the tuples of the crystals**, by an isomorphism that is the
identity on the algebras and the positions. -/
theorem exists_fibreTupleIso :
    ∃ e : openPointPairs hW ⋙ fibreTuple k Γ(X.obj.left, W) ≅ affineCrystalTuples hW,
      ∀ x, (e.hom.app x).algHom = 𝟙 ((degreeZeroAlgebras k).obj x.1.obj.alg) ∧
        (e.hom.app x).indexHom = 𝟙 (FinPtd.of.{u} 1) := by
  refine ⟨Functor.isoWhiskerRight
      (NatIso.ofComponents (fun z => Iso.prod ((liftedPointsIso hW).app z.1) (Iso.refl _))
          fun f => Prod.ext ((liftedPointsIso hW).hom.naturality f.1)
            ((Category.comp_id _).trans (Category.id_comp _).symm) :
        openPointPairs hW ≅ liftedPointPairs hW)
      (fibreTuple k Γ(X.obj.left, W)) ≪≫
    NatIso.ofComponents (liftedTupleApp hW) (fun f => liftedTupleApp_naturality hW f) ≪≫
      affineTuplesIso _ _ _, fun x => ⟨?_,
    (Category.id_comp _).trans ((Category.id_comp _).trans (affineTuplesIso_indexHom _ _ _ x))⟩⟩
  refine Eq.trans (congrArg (fun t => (degreeZeroAlgebras k).map
    (CommAlgCat.ofHom (AlgHom.id k x.1.obj.alg)) ≫
      (degreeZeroAlgebras k).map (CommAlgCat.isoMk (pointFunctions (liftedPoint hW x.1))).hom ≫ t)
    (affineTuplesIso_algHom (landsInPairs hW ⋙ ReductionPoint.crystalTuple X)
      (landsInPairs hW ⋙ ReductionPoint.crystalBase X) (landsInPairs_crystalTuple_proj hW) x)) ?_
  refine ((congrArg (· ≫ (degreeZeroAlgebras k).map
      (CommAlgCat.isoMk (pointFunctions (liftedPoint hW x.1))).hom ≫
        (affineTuplesAlgebras (landsInPairs hW ⋙ ReductionPoint.crystalTuple X)
          (landsInPairs hW ⋙ ReductionPoint.crystalBase X)
          (landsInPairs_crystalTuple_proj hW)).inv.app x)
      ((degreeZeroAlgebras k).map_id x.1.obj.alg)).trans (Category.id_comp _)).trans ?_
  refine (congrArg (· ≫ (affineTuplesAlgebras (landsInPairs hW ⋙ ReductionPoint.crystalTuple X)
    (landsInPairs hW ⋙ ReductionPoint.crystalBase X)
    (landsInPairs_crystalTuple_proj hW)).inv.app x)
      (((affineTuplesAlgebras_hom_app _ _ (landsInPairs_crystalTuple_proj hW) x).trans
        (Category.comp_id _)).symm)).trans ?_
  exact Iso.hom_inv_id_app _ x

end Crystals

end SatakeTheory.RankOne.SmoothCrystalsLight

end
