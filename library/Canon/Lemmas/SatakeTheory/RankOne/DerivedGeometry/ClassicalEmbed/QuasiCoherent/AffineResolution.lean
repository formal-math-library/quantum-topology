import Canon.Lemmas.ClassicalLanglands.KFlatFamily.Fibre
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.QuasiCoherent.AffineFamily
import Canon.Lemmas.DerivedGeometry.DG.OneModuleDiagram
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassicalEmbed.QuasiCoherent.UniversalResolution

/-!
# Semifree resolutions of complexes on a spectrum

Global sections and semifree replacement take K-flat complexes on the spectrum of an algebra to
semifree modules over the semifree resolution of the algebra, with a natural quasi-isomorphism to
the sections.

## Main definitions and results

* `DerivedGeometry.affineComplexes R`: the complexes, as tuples;
* `DerivedGeometry.affineResolution R`: the functor, with `affineFamily_affineComplexes`;
* `DerivedGeometry.toAffineSections`: the natural map, with
  `quasiIsomorphisms_toAffineSections` and `toAffineSections_naturality`.
-/

universe u

open CategoryTheory Opposite Simplicial AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry
  InfinityCat SSet DerivedGeometry.Koszul

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

attribute [local instance] Scheme.functionsAlgebraStructure

section Tuples

variable {C : Type (u + 1)} [Category.{u} C] {k : Type u} [CommRing k]
  (G : C ⥤ Scheme.KFlatTuple (qcsSchemes k)) (b : C ⥤ CommAlgCat.{u} k × FinPtd.{u + 1})
  (h : G ⋙ Scheme.KFlatTuple.proj = b ⋙ (affineSchemes k).prod (𝟭 FinPtd.{u + 1})) (c : C)

/-- The algebra and positions of the map back to the global sections. -/
theorem affineTuplesIso_inv_app :
    ((affineTuplesIso G b h).inv.app c).algHom = (affineTuplesAlgebras G b h).hom.app c ∧
      ((affineTuplesIso G b h).inv.app c).indexHom =
        eqToHom (Functor.congr_obj (affineTuples_positions G b h) c) :=
  have s := (ModuleTuple.exists_changeIso
    ((G ⋙ Scheme.KFlatTuple.globalSections (qcsSchemes k)).obj c)
    ((affineTuplesAlgebras G b h).app c)
    (Functor.congr_obj (affineTuples_positions G b h) c)).choose_spec
  ⟨s.1, s.2.2.1⟩

/-- The identification of the algebras is that of the functions on spectra. -/
theorem affineTuplesAlgebras_hom_app :
    (affineTuplesAlgebras G b h).hom.app c =
      (degreeZeroAlgebras k).map (CommAlgCat.ofHom (affineFunctionsEquiv k (b.obj c).1).toAlgHom) ≫
        eqToHom (congrArg (fun t : _ × _ => (functionsFunctor k ⋙ degreeZeroAlgebras k).obj t.1)
          (Functor.congr_obj h c).symm) := by
  refine (Category.assoc _ _ _).symm.trans ((Category.comp_id _).trans (congrArg (_ ≫ ·) ?_))
  exact ((CategoryTheory.Prod.fst _ _ ⋙ functionsFunctor k ⋙ degreeZeroAlgebras k).congr_map
    (eqToHom_app h.symm c)).trans (eqToHom_map _ _)

end Tuples

variable {k : Type u} [Field k] (R : CommAlgCat.{u} k)

/-- The K-flat complexes on the spectrum of an algebra, in the fibre at one position. -/
abbrev affineComplexes :=
  Scheme.KFlatTuple.fibreFunctor ((affineSchemes k).obj R).unop ⋙
    (Functor.Fiber.fiberInclusion : (Scheme.KFlatTuple.proj (P := qcsSchemes k)).Fiber _ ⥤ _)

/-- They lie over the spectrum and one position. -/
theorem affineComplexes_proj :
    affineComplexes R ⋙ Scheme.KFlatTuple.proj =
      (Functor.const _).obj (R, FinPtd.of.{u + 1} 1) ⋙
        (affineSchemes k).prod (𝟭 FinPtd.{u + 1}) :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq
    (CategoryTheory.Functor.map_id ((affineSchemes k).prod (𝟭 FinPtd.{u + 1}))
      (R, FinPtd.of.{u + 1} 1)).symm

variable [CharZero k]

/-- The semifree resolution of an algebra placed in degree zero. -/
abbrev affineResolved : {A : CommDGAlgCat.{u} k // IsSemifree A} :=
  ⟨semifreeResolution (CommDGAlgCat.ofAlgebra k R), isSemifree_semifreeResolution _⟩

/-- The category of K-flat complexes of quasi-coherent sheaves on a spectrum. -/
abbrev AffineKFlat :=
  (Scheme.isKFlatQuasicoherent ((affineSchemes k).obj R).unop.obj.left).FullSubcategory

/-- The resolution, to the functions on the spectrum. -/
def toFunctions : (affineResolved R).1 ⟶
    CommDGAlgCat.ofAlgebra k (Scheme.functionsAlgebra ((affineSchemes k).obj R).unop.obj) :=
  resolutionProj (CommDGAlgCat.ofAlgebra k R) ≫
    (degreeZeroAlgebras k).map (CommAlgCat.ofHom (affineFunctionsEquiv k R).toAlgHom)

/-- The tuples of global sections of the complexes. -/
abbrev affineSectionTuples : AffineKFlat R ⥤ ModuleTuple.{u} k :=
  affineTuples (affineComplexes R) _ (affineComplexes_proj R)

/-- Their semifree tuples. -/
abbrev affineComplexModel : AffineKFlat R ⥤ SemifreeTuples k :=
  affineModel (affineComplexes R) _ (affineComplexes_proj R)

/-- The modules of the semifree tuples at the position. -/
def affineModelModules (K : AffineKFlat R) : Fin 1 → SemifreeModule (affineResolved R).1.obj :=
  fun i => ((affineComplexModel R).obj K).obj i

variable {R} {K L : AffineKFlat R} (φ : K ⟶ L)

/-- The maps of semifree tuples. -/
def affineModelMap :
    (positionTuple (affineResolved R) (affineModelModules R K)).toModuleTuple ⟶
      (positionTuple (affineResolved R) (affineModelModules R L)).toModuleTuple :=
  ((affineComplexModel R).map φ).hom

/-- The maps fix the algebra. -/
theorem affineModelMap_algHom : (affineModelMap φ).algHom = 𝟙 (affineResolved R).1 := by
  have h := heq_of_eq (Functor.congr_hom
    (affineTuples_toAlgebra (affineComplexes R) _ (affineComplexes_proj R)) φ)
  change resolutionMap _ = _
  refine (congrArg resolutionMap (eq_of_heq (h.trans ?_))).trans (resolutionMap_id _)
  exact (eqToHom_comp_heq_iff _ _ _).2 ((comp_eqToHom_heq_iff _ _ _).2
    (heq_of_eq ((degreeZeroAlgebras k).map_id R)))

/-- The maps fix the position. -/
theorem affineModelMap_indexHom : (affineModelMap φ).indexHom = 𝟙 (FinPtd.of.{u} 1) := by
  have h := heq_of_eq (Functor.congr_hom
    (affineTuples_toFinPtd (affineComplexes R) _ (affineComplexes_proj R)) φ)
  exact eq_of_heq (h.trans
    ((eqToHom_comp_heq_iff _ _ _).2 ((comp_eqToHom_heq_iff _ _ _).2 HEq.rfl)))

/-- Identities go to identities. -/
theorem affineModelMap_id (K : AffineKFlat R) : affineModelMap (𝟙 K) = 𝟙 _ :=
  congrArg InducedCategory.Hom.hom ((affineComplexModel R).map_id K)

/-- Composites go to composites. -/
theorem affineModelMap_comp {K L M : AffineKFlat R} (φ : K ⟶ L) (ψ : L ⟶ M) :
    affineModelMap (φ ≫ ψ) = affineModelMap φ ≫ affineModelMap ψ :=
  congrArg InducedCategory.Hom.hom ((affineComplexModel R).map_comp φ ψ)

variable (R) in
/-- The semifree modules of the global sections of complexes on a spectrum. -/
def affineResolution : AffineKFlat R ⥤ SemifreeModuleCat (affineResolved R).1.obj :=
  oneModuleFunctor (affineModelModules R) affineModelMap affineModelMap_id affineModelMap_comp
    affineModelMap_algHom affineModelMap_indexHom

variable (R) in
/-- The simplices of the complexes in the family of modules are those of their modules. -/
theorem affineFamily_affineComplexes :
    affineFamily (affineComplexes R) _ (affineComplexes_proj R) =
      nerveMap (affineResolution R) ≫ nerveMap (moduleFunctor (affineResolved R)) ≫
        CoherentNerve.ofNerve (semifreeModules (affineResolved R)).Obj ≫
          moduleNerveMap (affineResolved R) :=
  (congrArg (fun F => nerveMap F ≫ SemifreeTuples.toFamily k)
    (CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl :
      affineComplexModel R = oneModuleTuples (affineModelModules R) affineModelMap
        affineModelMap_id affineModelMap_comp)).trans
    (nerveMap_oneModuleTuples (affineModelModules R) affineModelMap affineModelMap_id
      affineModelMap_comp affineModelMap_algHom affineModelMap_indexHom)

variable (K) in
/-- The map of tuples to the global sections. -/
def toSectionsTuple : ((affineComplexModel R).obj K).toModuleTuple ⟶
    Scheme.KFlatTuple.sectionsTuple ((affineComplexes R).obj K) :=
  (ModuleTuple.toSemifreeTuplesMap k).app ((affineSectionTuples R).obj K) ≫
    (affineTuplesIso (affineComplexes R) _ (affineComplexes_proj R)).inv.app K

omit [CharZero k] in
variable (K) in
/-- The map back to the sections keeps the position. -/
theorem affineTuplesIso_inv_indexHom :
    ((affineTuplesIso (affineComplexes R) _ (affineComplexes_proj R)).inv.app K).indexHom =
      𝟙 (FinPtd.of.{u} 1) :=
  (affineTuplesIso_inv_app _ _ _ K).2

variable (K) in
/-- The replacement map keeps the position. -/
theorem toSemifreeTuplesMap_indexHom :
    ((ModuleTuple.toSemifreeTuplesMap k).app ((affineSectionTuples R).obj K)).indexHom =
      𝟙 (FinPtd.of.{u} 1) :=
  (congrArg ModuleTuple.Hom.indexHom (ModuleTuple.replacementAlongMap_app
    (resolutionProjNat k) ((affineSectionTuples R).obj K))).trans (Category.id_comp _)

variable (K) in
/-- Its map of algebras is the resolution. -/
theorem toSectionsTuple_algHom : (toSectionsTuple K).algHom = toFunctions R :=
  congrArg₂ (· ≫ ·) ((congrArg ModuleTuple.Hom.algHom (ModuleTuple.replacementAlongMap_app
    (resolutionProjNat k) ((affineSectionTuples R).obj K))).trans (Category.id_comp _))
      ((affineTuplesIso_inv_app _ _ _ K).1.trans ((affineTuplesAlgebras_hom_app _ _ _ K).trans
        (Category.comp_id _)))

variable (K) in
/-- It keeps the position. -/
theorem toSectionsTuple_indexHom : (toSectionsTuple K).indexHom = 𝟙 (FinPtd.of.{u} 1) :=
  (congrArg₂ (· ≫ ·) (toSemifreeTuplesMap_indexHom K) (affineTuplesIso_inv_indexHom K)).trans
    (Category.comp_id _)

variable (K) in
/-- The position of the source is the only one over that of the target. -/
theorem fibre_toSectionsTuple :
    Koszul.fibre (toSectionsTuple K).indexHom (0 : Fin 1) = ({0} : Finset (Fin 1)) := by
  rw [toSectionsTuple_indexHom]
  exact ModuleTuple.fibre_id _

variable (K) in
/-- The natural map from the semifree module to the sections. -/
def toAffineSections :
    ((affineResolution R).obj K).toDGModule ⟶
      (Scheme.sectionsModule ((affineSchemes k).obj R).unop.obj K.obj).restrictScalars
        (toFunctions R).hom :=
  ModuleTuple.unaryPart (toSectionsTuple K) (φ := toFunctions R) (toSectionsTuple_algHom K)
    (fibre_toSectionsTuple K)

variable (K) in
/-- It is a quasi-isomorphism. -/
theorem quasiIsomorphisms_toAffineSections :
    DGModule.quasiIsomorphisms _ (toAffineSections K) := by
  have h := ModuleTuple.isQuasiIso_toSemifreeTuplesMap k ((affineSectionTuples R).obj K)
  have hi : ((affineTuplesIso (affineComplexes R) _ (affineComplexes_proj R)).hom.app K).indexHom =
      𝟙 (FinPtd.of.{u} 1) := by
    refine Eq.trans ?_ (congrArg ModuleTuple.Hom.indexHom
      ((affineTuplesIso (affineComplexes R) _ (affineComplexes_proj R)).hom_inv_id_app K))
    exact ((congrArg (_ ≫ ·) (affineTuplesIso_inv_indexHom K)).trans (Category.comp_id _)).symm
  exact ModuleTuple.quasiIsomorphisms_unaryPart_comp_iso
    ((ModuleTuple.toSemifreeTuplesMap k).app ((affineSectionTuples R).obj K))
    (h.2 (0 : Fin 1) (0 : Fin 1) (congrFun (toSemifreeTuplesMap_indexHom K) _))
    (by rw [toSemifreeTuplesMap_indexHom]; exact ModuleTuple.fibre_id _)
    ((affineTuplesIso (affineComplexes R) _ (affineComplexes_proj R)).app K).symm
    (l := (0 : Fin 1))
    ((congrArg (fun f => Koszul.fibre f (0 : Fin 1)) (affineTuplesIso_inv_indexHom K)).trans
      (ModuleTuple.fibre_id _))
    ((congrArg (fun f => Koszul.fibre f (0 : Fin 1)) hi).trans (ModuleTuple.fibre_id _))
    (toSectionsTuple_algHom K) (fibre_toSectionsTuple K)

omit [CharZero k] in
/-- The values of the global sections of a map of complexes, as tuples. -/
theorem unaryPart_sectionsTupleMap (v) :
    (ModuleTuple.unaryPart (Scheme.KFlatTuple.sectionsTupleMap ((affineComplexes R).map φ))
        (φ := 𝟙 _) (j := (0 : Fin 1)) (a := (0 : Fin 1)) (ObjectProperty.hom_ext _ rfl)
        (ModuleTuple.fibre_id (n := FinPtd.of.{u} 1) _)).toLinearMap v =
      (Scheme.sectionsModuleMap φ.hom).toLinearMap v := by
  induction v using DGModule.induction_deg with
  | zero => exact (map_zero _).trans (map_zero _).symm
  | add x y hx hy =>
    exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)
  | homog n v hv =>
    refine (ModuleTuple.unaryPart_homog _ _ _ v hv).trans ?_
    obtain ⟨y, hy⟩ := hv
    obtain rfl := hy
    refine Eq.trans ?_ (Scheme.sectionsModuleMap_of φ.hom n y).symm
    let x : ∀ b : Fin 1,
        ((Scheme.KFlatTuple.sectionsTuple ((affineComplexes R).obj K)).obj b).Homog :=
      DGModule.slot (fun b => DGModule.zeroHomog _) (0 : Fin 1)
        ⟨n, DirectSum.of (fun n : ℤ => (Scheme.sectionsComplex K.obj ⊤).X (-n)) n y, ⟨y, rfl⟩⟩
    let := Scheme.KFlatTuple.uniqueFiber (0 : Fin 1)
    have hx : Scheme.homogSection (x 0) = ⟨-n, y⟩ :=
      Scheme.homogSection_eq (x 0) y (by simp [x, DGModule.slot]) (by simp [x, DGModule.slot]; rfl)
    change DirectSum.of (fun n : ℤ => (Scheme.sectionsComplex L.obj ⊤).X (-n))
        (∑ a ∈ Koszul.fibre (some : Fin 1 → Option (Fin 1)) 0, (x a).degree)
        (((φ.hom.f _).app ⊤) ((Scheme.homogSection (x 0)).component _)) = _
    have hS : ∑ a ∈ Koszul.fibre (some : Fin 1 → Option (Fin 1)) 0, (x a).degree = n := by
      rw [show Koszul.fibre (some : Fin 1 → Option (Fin 1)) 0 = {0} from rfl, Finset.sum_singleton]
      simp [x, DGModule.slot]
    rw [hx]
    generalize ∑ a ∈ Koszul.fibre (some : Fin 1 → Option (Fin 1)) 0, (x a).degree = D at hS
    subst hS
    rw [Scheme.GradedSection.component_self]

/-- The map to the tuples of sections is natural. -/
theorem toSectionsTuple_naturality :
    affineModelMap φ ≫ toSectionsTuple L =
      toSectionsTuple K ≫ Scheme.KFlatTuple.sectionsTupleMap ((affineComplexes R).map φ) :=
  (Functor.whiskerLeft (affineSectionTuples R) (ModuleTuple.toSemifreeTuplesMap k) ≫
    (affineTuplesIso (affineComplexes R) _ (affineComplexes_proj R)).inv).naturality φ

/-- It is natural. -/
theorem toAffineSections_naturality :
    ((affineResolution R).map φ).hom ≫ toAffineSections L =
      toAffineSections K ≫ DGModule.restrictHom _ (Scheme.sectionsModuleMap φ.hom) := by
  refine DGModule.hom_ext fun v => ?_
  have halg : (affineModelMap φ ≫ toSectionsTuple L).algHom = toFunctions R :=
    (congrArg₂ (· ≫ ·) (affineModelMap_algHom φ) (toSectionsTuple_algHom L)).trans
      (Category.id_comp _)
  have hidx : Koszul.fibre (affineModelMap φ ≫ toSectionsTuple L).indexHom (0 : Fin 1) =
      ({0} : Finset (Fin 1)) :=
    (congrArg (fun f => Koszul.fibre f (0 : Fin 1))
      ((congrArg₂ (· ≫ ·) (affineModelMap_indexHom φ) (toSectionsTuple_indexHom L)).trans
        (Category.id_comp (𝟙 (FinPtd.of.{u} 1))))).trans (ModuleTuple.fibre_id _)
  have e₁ := ModuleTuple.unaryPart_comp (affineModelMap φ) (affineModelMap_algHom φ)
    (fibre_oneModule (affineModelModules R) affineModelMap affineModelMap_indexHom φ)
    (toSectionsTuple L) (toSectionsTuple_algHom L) (fibre_toSectionsTuple L) halg hidx v
  have hsq := toSectionsTuple_naturality φ
  have halg' : (toSectionsTuple K ≫
      Scheme.KFlatTuple.sectionsTupleMap ((affineComplexes R).map φ)).algHom = toFunctions R :=
    (congrArg ModuleTuple.Hom.algHom hsq).symm.trans halg
  have hidx' : Koszul.fibre (toSectionsTuple K ≫
      Scheme.KFlatTuple.sectionsTupleMap ((affineComplexes R).map φ)).indexHom (0 : Fin 1) =
      ({0} : Finset (Fin 1)) :=
    (congrArg (fun f => Koszul.fibre f (0 : Fin 1))
      (congrArg ModuleTuple.Hom.indexHom hsq)).symm.trans hidx
  have e₂ := ModuleTuple.unaryPart_congr _ halg hidx hsq halg' hidx' v
  have e₃ := ModuleTuple.unaryPart_comp (toSectionsTuple K) (toSectionsTuple_algHom K)
    (fibre_toSectionsTuple K) (Scheme.KFlatTuple.sectionsTupleMap ((affineComplexes R).map φ))
    (ψ := 𝟙 _) (j := (0 : Fin 1)) (l := (0 : Fin 1)) (ObjectProperty.hom_ext _ rfl)
    (ModuleTuple.fibre_id (n := FinPtd.of.{u} 1) _) halg' hidx' v
  exact e₁.symm.trans (e₂.trans (e₃.trans (unaryPart_sectionsTupleMap φ _)))

end SatakeTheory.RankOne.DerivedGeometry

end
