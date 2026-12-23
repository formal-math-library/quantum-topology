import Canon.Lemmas.InfinityCat.StableSections.SectionsOverValues
import Canon.Lemmas.InfinityCat.TensorExchange
import Canon.Lemmas.SatakeTheory.RankOne.SmoothCrystalsLight.Descent.CrystalPullbackQuasiIso
import Canon.Lemmas.SatakeTheory.RankOne.SmoothCrystalsLight.Descent.ExtendedCartesian

/-!
# Crystals of complexes as sections over the classical points of a scheme

The crystals of K-flat complexes of D-modules at the lifts of classical points form coCartesian
sections of modules over the resolved algebras of the points.  Quasi-isomorphisms become
invertible morphisms of sections, and a complex supported in an affine open has Cartesian values
along restriction to the points in it.  Composites of functors to crystal points are evaluated by
lemmas about variable functors, so that the category of tuples of D-modules is not unfolded.

## Main definitions and results

* `SatakeTheory.SmoothCrystalsLight.crystalPointSections`, with `crystalPointSections_family`;
* `SatakeTheory.SmoothCrystalsLight.isInvertibleEdge_crystalPointSections`;
* `SatakeTheory.SmoothCrystalsLight.isCartesianEdge_crystalPointSections`.
-/

universe u

open CategoryTheory Opposite Simplicial AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry
  InfinityCat SSet MonoidalCategory CartesianMonoidalCategory InfinityCat.MarkedPair
open SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals (CrystalPoint qcQuasiIso fromKFlat)

noncomputable section

namespace SatakeTheory.RankOne.SmoothCrystalsLight

open _root_.DerivedGeometry SatakeTheory.RankOne.DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry.ReductionPoint
  SatakeTheory.RankOne.SmoothCrystalsLight.ReductionPoint

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

section

open _root_.DerivedGeometry.SmoothCrystals

variable {k : Type u} [CommRing k] {P Q : ObjectProperty (Over (Spec (CommRingCat.of k)))}

/-- A point on the value of a composite functor is one on the value of the second functor. -/
theorem mk_comp_obj {A B : Type*} [Category A] [Category B] (G : A ⥤ B) (H : B ⥤ DModuleTuple P)
    (x : A) (S : Q.FullSubcategory) (p : S.obj ⟶ ((G ⋙ H).obj x).base.obj) :
    (⟨(G ⋙ H).obj x, S, p⟩ : CrystalPoint P Q) = ⟨H.obj (G.obj x), S, p⟩ :=
  rfl

variable [Algebra ℚ k] [∀ X : P.FullSubcategory, Smooth X.obj.hom]
  [∀ X : P.FullSubcategory, IsSeparated X.obj.hom]

/-- Crystals send quasi-isomorphisms at a fixed point to tuples of quasi-isomorphisms, for points
equal to single complexes at that point. -/
theorem verticalQuasiIso_map_of_eq {Y : P.FullSubcategory} {S : Q.FullSubcategory}
    {p : S.obj ⟶ Y.obj} {K L : (isKFlatDModuleComplex Y.obj).FullSubcategory} (φ : K ⟶ L)
    (hφ : QuasiIso ((underlyingKFlat Y.obj).map φ).hom) {z w : CrystalPoint P Q}
    (ez : z = ⟨(DModuleTuple.single Y).obj K, S, p⟩)
    (ew : w = ⟨(DModuleTuple.single Y).obj L, S, p⟩)
    (F : z ⟶ w) (ht : HEq F.tuple ((DModuleTuple.single Y).map φ)) (hs : HEq F.source (𝟙 S.obj)) :
    Scheme.KFlatTuple.verticalQuasiIso Q ((CrystalPoint.crystalTuples P Q).map F) := by
  subst ez ew
  exact verticalQuasiIso_crystalTuples_map φ hφ F (eq_of_heq ht) (eq_of_heq hs)

end

/-- A map is strongly coCartesian under a functor equal to a composite when it is under the
composite. -/
theorem isStronglyCocartesian_of_eq_comp {A B C D : Type*} [Category A] [Category B] [Category C]
    [Category D] {T : A ⥤ C} {G : A ⥤ B} {H : B ⥤ C} (e : T = G ⋙ H) (p : C ⥤ D) {a b : A}
    (f : a ⟶ b) (h : p.IsStronglyCocartesian (p.map (H.map (G.map f))) (H.map (G.map f))) :
    p.IsStronglyCocartesian (p.map (T.map f)) (T.map f) := by
  subst e
  exact h

/-- Membership of the value of a functor equal to a composite in a class of maps. -/
theorem map_mem_of_eq_comp {A B C : Type*} [Category A] [Category B] [Category C] {T : A ⥤ C}
    {G : A ⥤ B} {H : B ⥤ C} (e : T = G ⋙ H) (W : MorphismProperty C) {a b : A} (f : a ⟶ b)
    (h : W (H.map (G.map f))) : W (T.map f) := by
  subst e
  exact h

variable {k : Type u} [Field k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}
  (X : P.FullSubcategory)

/-- The constant chain of one object is an identity. -/
theorem const_mk₀_app_one {C : Type (u + 1)} [Category.{u} C] (a : C) {B : SSet.{u + 1}}
    (e : B _⦋1⦌) :
    (SSet.const (ComposableArrows.mk₀ a) : B ⟶ nerve C).app (op ⦋1⦌) e =
      ComposableArrows.mk₁ (𝟙 a) :=
  ComposableArrows.ext₁ rfl rfl (by
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    rfl)

/-- A map in each of two categories, as an edge of the nerve of their product. -/
theorem nerveProdMap_app_edge {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D] {a a' : C}
    (g : a ⟶ a') {b b' : D} (φ : b ⟶ b') :
    (nerveProdMap C D).app (op ⦋1⦌) (ComposableArrows.mk₁ g, ComposableArrows.mk₁ φ) =
      ComposableArrows.mk₁ ((g, φ) : ((a, b) : C × D) ⟶ (a', b')) :=
  ComposableArrows.ext₁ rfl rfl (by
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact Prod.ext rfl rfl)

variable [CharZero k] [∀ X : P.FullSubcategory, Smooth X.obj.hom]
  [∀ X : P.FullSubcategory, IsSeparated X.obj.hom]

omit [CharZero k] in
/-- The map of tuples at a classical point with a complex is that of the single complex. -/
theorem crystalPoint_map_tuple
    {x y : ReductionPoint X.obj × (isKFlatDModuleComplex X.obj).FullSubcategory} (f : x ⟶ y) :
    ((crystalPoint X).map f).tuple = (DModuleTuple.single X).map f.2 :=
  IndexedCrystalPoint.functorMk_map_tuple (CategoryTheory.Prod.snd _ _ ⋙ DModuleTuple.single X)
    (CategoryTheory.Prod.fst _ _ ⋙ ReductionPoint.forget X.obj) (S := affineSchemes k) (fun x =>
      ReductionPoint.lift x.1)
    (fun g => crystalPoint_close X g) f

omit [CharZero k] in
/-- The point of tuples of a classical point with a complex is the single complex at the lift. -/
theorem crystalPoint_obj (z : ReductionPoint X.obj)
    (K : (isKFlatDModuleComplex X.obj).FullSubcategory) :
    (crystalPoint X).obj (z, K) =
      ⟨(DModuleTuple.single X).obj K, ((affineSchemes k).obj z.1.obj).unop,
        ReductionPoint.lift z⟩ :=
  (show (crystalPoint X).obj (z, K) =
      ⟨(CategoryTheory.Prod.snd (ReductionPoint X.obj) _ ⋙ DModuleTuple.single X).obj (z, K),
        ((affineSchemes k).obj z.1.obj).unop, ReductionPoint.lift z⟩ from rfl).trans
    (mk_comp_obj (CategoryTheory.Prod.snd (ReductionPoint X.obj) _) (DModuleTuple.single X)
      (z, K) _ _)

/-- The tuples of complexes at classical points are the crystals at their points of tuples. -/
theorem crystalTuple_eq :
    crystalTuple X = crystalPoint X ⋙ CrystalPoint.crystalTuples P (qcsSchemes k) :=
  rfl

/-- The modules of complexes at points are single modules. -/
theorem crystalFamily_pairs_toNFin :
    (nerveProdMap (ReductionPoint X.obj)
      (isKFlatDModuleComplex X.obj).FullSubcategory ≫ crystalFamily X) ≫ moduleFamilyToNFin k =
      SSet.const (NFin.pt.{u + 1} 1) := by
  have h := congrArg (fun G => nerveProdMap (ReductionPoint X.obj)
      (isKFlatDModuleComplex X.obj).FullSubcategory ≫ G ≫ snd _ _)
    (affineFamily_proj (crystalTuple X) (crystalBase X) (crystalTuple_proj X))
  simp only [moduleFamilyProj, Category.assoc, lift_snd, whiskerRight_snd] at h
  rw [Category.assoc]
  refine h.trans ?_
  ext d x
  exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

/-- The modules of complexes at points, among single modules. -/
def crystalModules : nerve (ReductionPoint X.obj) ⊗
      nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶
    (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) : SSet.{u + 1}) :=
  Subcomplex.lift (nerveProdMap (ReductionPoint X.obj)
      (isKFlatDModuleComplex X.obj).FullSubcategory ≫ crystalFamily X)
    (range_le_fibre _ _ _ (crystalFamily_pairs_toNFin X))

/-- They lie over the resolved algebras of the points. -/
theorem crystalModules_proj :
    crystalModules X ≫ moduleOneProj k = fst _ _ ≫ nerveMap (ReductionPoint.forget X.obj) ≫
      resolvedPoints k := by
  have h := congrArg (fun G => nerveProdMap (ReductionPoint X.obj)
      (isKFlatDModuleComplex X.obj).FullSubcategory ≫ G)
    (affineFamily_toAlgebra (crystalTuple X) (crystalBase X) (crystalTuple_proj X))
  rw [moduleOneProj, crystalModules, Subcomplex.lift_ι_assoc, Category.assoc]
  exact h.trans rfl

/-- The values of the single modules, as families of modules. -/
theorem crystalModules_app_ι {d : SimplexCategoryᵒᵖ} (x : (nerve (ReductionPoint X.obj) ⊗
      nerve (isKFlatDModuleComplex X.obj).FullSubcategory : SSet.{u + 1}).obj d) :
    (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1)).ι.app d
        ((crystalModules X).app d x) = (crystalFamily X).app d
      ((nerveProdMap (ReductionPoint X.obj)
        (isKFlatDModuleComplex X.obj).FullSubcategory).app d x) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (Subcomplex.lift_ι
    (nerveProdMap (ReductionPoint X.obj)
      (isKFlatDModuleComplex X.obj).FullSubcategory ≫ crystalFamily X)
    (range_le_fibre _ _ _ (crystalFamily_pairs_toNFin X))) d) x
  rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply] at h
  exact h

/-- Maps of points give coCartesian edges. -/
theorem isCoCartesianEdge_crystalModules (e : (nerve (ReductionPoint X.obj) : SSet.{u + 1}) _⦋1⦌)
    (y : (nerve (isKFlatDModuleComplex X.obj).FullSubcategory : SSet.{u + 1}) _⦋0⦌) :
    IsCoCartesianEdge (moduleOneProj k)
      ((CartesianMonoidalCategory.lift (𝟙 _) (SSet.const y) ≫ crystalModules X).app _ e) := by
  refine IsCoCartesianEdge.of_isPullback isPullback_moduleOneProj ?_
  obtain ⟨K, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨z, w, g, rfl⟩ := ComposableArrows.mk₁_surjective e
  let f : ((z, K) : ReductionPoint X.obj × _) ⟶ (w, K) := (g, 𝟙 K)
  have he : (nerveProdMap (ReductionPoint X.obj)
        (isKFlatDModuleComplex X.obj).FullSubcategory).app (op ⦋1⦌) (ComposableArrows.mk₁ g,
      (SSet.const (nerveEquiv.symm K) : nerve (ReductionPoint X.obj) ⟶ _).app _
        (ComposableArrows.mk₁ g)) = ComposableArrows.mk₁ f := by
    refine (congrArg (fun c => (nerveProdMap (ReductionPoint X.obj)
        (isKFlatDModuleComplex X.obj).FullSubcategory).app (op ⦋1⦌) (ComposableArrows.mk₁ g, c))
      (?_ : _ = ComposableArrows.mk₁ (𝟙 K))).trans (nerveProdMap_app_edge g (𝟙 K))
    exact const_mk₀_app_one K _
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, crystalModules_app_ι]
  refine Eq.mpr (congrArg (fun x => IsCoCartesianEdge (moduleFamilyProj k)
    ((crystalFamily X).app (op ⦋1⦌) x)) he) ?_
  have ht : ((crystalPoint X).map f).tuple = 𝟙 ((DModuleTuple.single X).obj K) :=
    (crystalPoint_map_tuple X f).trans ((DModuleTuple.single X).map_id K)
  have : (Scheme.KFlatTuple.proj.{u} (P := qcsSchemes k)).IsStronglyCocartesian
      ((Scheme.KFlatTuple.proj.{u} (P := qcsSchemes k)).map ((crystalTuple X).map f))
      ((crystalTuple X).map f) :=
    isStronglyCocartesian_of_eq_comp (crystalTuple_eq X) Scheme.KFlatTuple.proj f
      (CrystalPoint.isStronglyCocartesian_crystalTuples_map ((crystalPoint X).map f) (by
      let p := Scheme.KFlatTuple.proj.{u} (P := P)
      have h : p.IsStronglyCocartesian (p.map (DModuleTuple.forget.map
          (𝟙 ((DModuleTuple.single X).obj K))))
          (DModuleTuple.forget.map (𝟙 ((DModuleTuple.single X).obj K))) := by
        rw [CategoryTheory.Functor.map_id]
        infer_instance
      exact ht ▸ h))
  exact isCoCartesianEdge_affineFamily_of_isStronglyCocartesian (crystalTuple X) (crystalBase X)
    (crystalTuple_proj X) f

/-- The crystals, as a map to the sections, with their family. -/
theorem exists_crystalPointSections :
    ∃ Ψ : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶
        sectionsOver (moduleOneProj k) (nerveMap (ReductionPoint.forget X.obj) ≫ resolvedPoints k),
      nerve (ReductionPoint X.obj) ◁ Ψ ≫ sectionsAt.family (moduleOneProj k)
        (fst (nerve (ReductionPoint X.obj)) Δ[0] ≫ nerveMap (ReductionPoint.forget X.obj) ≫
          resolvedPoints k)
        (stdSimplex.obj₀Equiv.symm 0) = crystalModules X :=
  sectionsAt.exists_lift _ ((crystalModules_proj X).trans (by rw [sectionsAt.base, lift_fst_assoc,
    Category.id_comp])) fun y e => isCoCartesianEdge_crystalModules X e y

/-- **The crystals of K-flat complexes, as sections over the classical points.** -/
def crystalPointSections : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶
    sectionsOver (moduleOneProj k) (nerveMap (ReductionPoint.forget X.obj) ≫ resolvedPoints k) :=
  (exists_crystalPointSections X).choose

/-- Their family is that of the crystals. -/
theorem crystalPointSections_family :
    nerve (ReductionPoint X.obj) ◁ crystalPointSections X ≫ sectionsAt.family (moduleOneProj k)
      (fst (nerve (ReductionPoint X.obj)) Δ[0] ≫ nerveMap (ReductionPoint.forget X.obj) ≫
        resolvedPoints k)
      (stdSimplex.obj₀Equiv.symm 0) = crystalModules X :=
  (exists_crystalPointSections X).choose_spec

/-- The family of a crystal among families of modules. -/
theorem crystalPointSections_sectionFamily :
    nerve (ReductionPoint X.obj) ◁ crystalPointSections X ≫
      MarkedPair.sectionFamily (moduleOneProj k)
      (fst (nerve (ReductionPoint X.obj)) Δ[0] ≫ nerveMap (ReductionPoint.forget X.obj) ≫
        resolvedPoints k)
      (stdSimplex.obj₀Equiv.symm 0) ≫ (InfinityCat.fibre (moduleFamilyToNFin k)
        (NFin.pt.{u + 1} 1)).ι =
      nerveProdMap (ReductionPoint X.obj) (isKFlatDModuleComplex X.obj).FullSubcategory ≫
        crystalFamily X :=
  (congrArg (fun G => G ≫ (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1)).ι)
    (crystalPointSections_family X)).trans (Subcomplex.lift_ι _ _)

/-- The value of a crystal is its family. -/
theorem crystalPointSections_value
    (y : (nerve (isKFlatDModuleComplex X.obj).FullSubcategory : SSet.{u + 1}) _⦋0⦌) :
    sectionsAt.value (moduleOneProj k)
      (fst (nerve (ReductionPoint X.obj)) Δ[0] ≫ nerveMap (ReductionPoint.forget X.obj) ≫
        resolvedPoints k)
      (stdSimplex.obj₀Equiv.symm 0) ((crystalPointSections X).app _ y) =
        CartesianMonoidalCategory.lift (𝟙 _) (SSet.const y) ≫ crystalModules X := by
  rw [← crystalPointSections_family, lift_whiskerLeft_assoc, const_comp]

/-- **Quasi-isomorphisms give invertible morphisms of sections.** -/
theorem isInvertibleEdge_crystalPointSections
    (e : (nerve (isKFlatDModuleComplex X.obj).FullSubcategory : SSet.{u + 1}) _⦋1⦌)
    (he : nerveEdges ((qcQuasiIso X.obj).inverseImage (fromKFlat X.obj)) e) :
    (sectionsOver (moduleOneProj k) (nerveMap (ReductionPoint.forget X.obj) ≫
      resolvedPoints k)).IsInvertibleEdge
      ((crystalPointSections X).app _ e) := by
  have := quasicategory_dgAlgebra k
  have hq : InnerFibration (moduleOneProj k) :=
    ((isCoCartesianFibration_moduleFamilyProj k).of_isPullback isPullback_moduleOneProj).1
  have := quasicategory_sectionsOver (q := moduleOneProj k) hq
    (nerveMap (ReductionPoint.forget X.obj) ≫ resolvedPoints k)
  obtain ⟨K, L, φ, rfl⟩ := ComposableArrows.mk₁_surjective e
  refine (isInvertibleEdge_iff_edge ((nerve.edgeMk φ).map (crystalPointSections X))).1
    (isInvertibleEdge_sectionsOver hq _ fun c => ?_)
  obtain ⟨z, rfl⟩ := nerveEquiv.symm.surjective c
  have := quasicategory_fibre (moduleOneProj k)
    ((nerveMap (ReductionPoint.forget X.obj) ≫ resolvedPoints k).app _ (nerveEquiv.symm z))
  refine (isInvertibleEdge_iff_edge _).2 ?_
  suffices hco : IsCoCartesianEdge (moduleOneProj k)
      (((nerve.edgeMk φ).map (crystalPointSections X)).map (sectionsOverValue (moduleOneProj k)
        (nerveMap (ReductionPoint.forget X.obj) ≫ resolvedPoints k) (nerveEquiv.symm z))).edge.1 by
    obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_fibre _ hco
    exact ⟨I.ofEq rfl⟩
  have hval : ((((nerve.edgeMk φ).map (crystalPointSections X)).map (sectionsOverValue
      (moduleOneProj k) (nerveMap (ReductionPoint.forget X.obj) ≫ resolvedPoints k)
      (nerveEquiv.symm z))).edge).1 =
      (crystalModules X).app (op ⦋1⦌) (ComposableArrows.mk₁ (𝟙 z), ComposableArrows.mk₁ φ) := by
    have hc : (SSet.const (nerveEquiv.symm z : (nerve (ReductionPoint X.obj)) _⦋0⦌) :
        nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶ nerve (ReductionPoint X.obj)).app
          (op ⦋1⦌) (ComposableArrows.mk₁ φ) = ComposableArrows.mk₁ (𝟙 z) :=
      const_mk₀_app_one z _
    rw [← hc, ← crystalPointSections_family]
    rfl
  refine IsCoCartesianEdge.of_isPullback isPullback_moduleOneProj ?_
  rw [hval, crystalModules_app_ι, nerveProdMap_app_edge]
  let f : ((z, K) : ReductionPoint X.obj × _) ⟶ (z, L) := (𝟙 z, φ)
  have : IsIso ((crystalBase X).map f) :=
    (isIso_prod_iff (CommAlgCat.{u} k) FinPtd.{u + 1}).2
      ⟨inferInstanceAs (IsIso ((ReductionPoint.forget X.obj).map (𝟙 z))),
      inferInstanceAs (IsIso (𝟙 (FinPtd.of.{u + 1} 1)))⟩
  have : Quasicategory InfinityCat.NFin.{u + 1} :=
    inferInstanceAs (Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k ⊗ InfinityCat.NFin.{u + 1} : SSet.{u + 1}) :=
    InfinityCat.quasicategory_tensorObj _ _
  exact isCoCartesianEdge_of_isInvertibleEdge (innerFibration_moduleFamilyProj k)
    (SSet.Edge.mk' ((crystalFamily X).app (op ⦋1⦌) (ComposableArrows.mk₁ f)))
    (isInvertibleEdge_affineFamily (crystalTuple X) (crystalBase X) (crystalTuple_proj X) f
      (map_mem_of_eq_comp (crystalTuple_eq X) (Scheme.KFlatTuple.verticalQuasiIso (qcsSchemes k)) f
        (verticalQuasiIso_map_of_eq (S := ((affineSchemes k).obj z.1.obj).unop)
          (p := ReductionPoint.lift z) φ
          (quasiIso_underlyingKFlat_map φ he) (crystalPoint_obj X z K) (crystalPoint_obj X z L)
          ((crystalPoint X).map f) (heq_of_eq (crystalPoint_map_tuple X f))
          (heq_of_eq ((algSpec (CommRingCat.of k)).map_id (op z.1.obj))))))

/-- **Supported complexes have Cartesian values along restriction to the points in the open.** -/
theorem isCartesianEdge_crystalPointSections {W : X.obj.left.Opens} (hW : IsAffineOpen W)
    (K : (isKFlatDModuleComplex X.obj).FullSubcategory)
    (hK : ∀ n, IsAffineOpen.IsSupported W (((forgetActionComplex X.obj).obj K.obj).X n))
    {z : ReductionPoint X.obj} {N : (landsIn W).FullSubcategory}
    {η : z ⟶ (landsIn W).ι.obj N} (hη : (landsIn W).ι.IsUniversalArrowTo η) :
    SSet.IsCartesianEdge (moduleOneProj k)
      ((sectionsAt.value (moduleOneProj k)
        (fst (nerve (ReductionPoint X.obj)) Δ[0] ≫ nerveMap (ReductionPoint.forget X.obj) ≫
          resolvedPoints k)
        (stdSimplex.obj₀Equiv.symm 0)
        ((crystalPointSections X).app _ (ComposableArrows.mk₀ K))).app _
          (ComposableArrows.mk₁ η)) := by
  rw [crystalPointSections_value]
  refine isCartesianEdge_moduleOneProj_of_val ?_
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply]
  refine Eq.mpr (congrArg (SSet.IsCartesianEdge (moduleFamilyProj k))
    (crystalModules_app_ι X _)) ?_
  refine Eq.mpr (congrArg (fun x => SSet.IsCartesianEdge (moduleFamilyProj k)
    ((crystalFamily X).app (op ⦋1⦌) x))
      ((congrArg (fun c => (nerveProdMap (ReductionPoint X.obj)
        (isKFlatDModuleComplex X.obj).FullSubcategory).app (op ⦋1⦌) (ComposableArrows.mk₁ η, c))
        (const_mk₀_app_one (B := nerve (ReductionPoint X.obj)) K (ComposableArrows.mk₁ η))).trans
          (nerveProdMap_app_edge η (𝟙 K)))) ?_
  exact isCartesianEdge_crystalFamily X hW K hK hη

end SatakeTheory.RankOne.SmoothCrystalsLight

end
