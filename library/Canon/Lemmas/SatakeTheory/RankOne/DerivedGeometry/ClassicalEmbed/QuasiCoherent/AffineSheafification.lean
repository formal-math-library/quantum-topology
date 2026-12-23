import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassicalEmbed.QuasiCoherent.AffineResolution
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Resolution.SectionsCriterion

/-!
# Sheaves of semifree modules over the resolution of an algebra

A semifree module over the semifree resolution of an algebra gives, after base change to the
functions on the spectrum, a K-flat complex of quasi-coherent sheaves there.  This respects
quasi-isomorphisms and undoes the semifree modules of global sections up to quasi-isomorphism.

## Main definitions and results

* `DerivedGeometry.affineSheafification R`: the functor;
* `DerivedGeometry.exists_sheafifiedResolutionCounit`: the sheafified resolution maps to the
  complex by a natural quasi-isomorphism;
* `DerivedGeometry.exists_toSheafifiedSections`: a module maps to the sections of its
  sheafification by a natural quasi-isomorphism.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry InfinityCat

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open SatakeTheory.RankOne _root_.DerivedGeometry

/-- The two ways to find the addition of the integers in the shape of a complex give the same
condition. (For a variable functor this is quick to check.) -/
theorem quasiIso_map_of_integerSemigroup {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [CategoryWithHomology D] (F : C ⥤ D) [F.PreservesZeroMorphisms]
    {K L : CochainComplex C ℤ} (g : K ⟶ L)
    (h : QuasiIso (c := @ComplexShape.up ℤ integerSemigroup.toAdd
      integerSemigroup.toIsRightCancelAdd _) ((F.mapHomologicalComplex (@ComplexShape.up ℤ
        integerSemigroup.toAdd integerSemigroup.toIsRightCancelAdd _)).map g)) :
    QuasiIso ((F.mapHomologicalComplex _).map g) :=
  h

namespace DGModule

open _root_.DerivedGeometry.DGModule

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [Algebra k A]
  {M N P : DGModule (CommDGAlgCat.ofAlgebra k A).obj}

/-- The complexes of composites are the composites. -/
theorem degreeCochainMap_comp (f : M ⟶ N) (g : N ⟶ P) :
    degreeCochainMap (f ≫ g) = degreeCochainMap f ≫ degreeCochainMap g := by
  ext m x
  rfl

/-- The complex of the identity is the identity. -/
theorem degreeCochainMap_id : degreeCochainMap (𝟙 M) = 𝟙 (degreeCochain M) := by
  ext m x
  rfl

/-- A map is determined by the map of complexes. -/
theorem degreeCochainMap_injective :
    Function.Injective (degreeCochainMap : (M ⟶ N) → _) := fun f g h => by
  refine DGModule.hom_ext fun x => ?_
  induction x using M.induction_deg with
  | zero => exact (map_zero _).trans (map_zero _).symm
  | add x y hx hy =>
    exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)
  | homog n x hx =>
    exact congrArg (cochainVal N) (ConcreteCategory.congr_hom (congrArg (fun e => e.f (-n)) h)
      (cochainMk M (-n) x (by rwa [neg_neg])))

end DGModule

attribute [local instance] Scheme.functionsAlgebraStructure

section Sections

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
  {K L : CochainComplex X.left.Modules ℤ}

/-- The complex of the map of sections of a map of complexes. -/
theorem degreeCochainMap_sectionsModuleMap (a : K ⟶ L) :
    DGModule.degreeCochainMap (Scheme.sectionsModuleMap a) ≫
        (DGModule.cochainOfComplexIso (Scheme.sectionsComplex L ⊤)).inv =
      (DGModule.cochainOfComplexIso (k := k) (A := Scheme.functionsAlgebra X)
          (Scheme.sectionsComplex K ⊤)).inv ≫
        ((Scheme.Modules.openModuleSections ⊤).mapHomologicalComplex _).map a := by
  rw [Scheme.sectionsModuleMap, DGModule.degreeCochainMap_toOfComplex, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]
  rfl

variable (X) in
/-- Global sections of complexes, as dg modules over the functions. -/
def sectionsModuleFunctor : CochainComplex X.left.Modules ℤ ⥤
    DGModule (CommDGAlgCat.ofAlgebra k (Scheme.functionsAlgebra X)).obj where
  obj K := Scheme.sectionsModule X K
  map a := Scheme.sectionsModuleMap a
  map_id K := DGModule.degreeCochainMap_injective
    ((cancel_mono (DGModule.cochainOfComplexIso _).inv).1
      ((degreeCochainMap_sectionsModuleMap (𝟙 K)).trans (((congrArg (_ ≫ ·)
        (CategoryTheory.Functor.map_id _ K)).trans (Category.comp_id _)).trans
        ((congrArg (· ≫ _) DGModule.degreeCochainMap_id).trans (Category.id_comp _)).symm)))
  map_comp a b := DGModule.degreeCochainMap_injective
    ((cancel_mono (DGModule.cochainOfComplexIso _).inv).1
      ((degreeCochainMap_sectionsModuleMap (a ≫ b)).trans
        (((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_comp _ a b)).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
            (degreeCochainMap_sectionsModuleMap a).symm).trans ((Category.assoc _ _ _).trans
              ((congrArg (_ ≫ ·) (degreeCochainMap_sectionsModuleMap b).symm).trans
                (Category.assoc _ _ _).symm))))).trans
          (congrArg (· ≫ _) (DGModule.degreeCochainMap_comp _ _).symm))))

/-- The module of a module over the functions on an affine scheme is natural in its sections. -/
theorem moduleOnSectionsHom_naturality (hX : IsAffineOpen (⊤ : X.left.Opens))
    {D E : CochainComplex (ModuleCat.{u} Γ(X.left, ⊤)) ℤ} (g : D ⟶ E) :
    g ≫ hX.moduleOnSectionsHom E = hX.moduleOnSectionsHom D ≫
      ((Scheme.Modules.openModuleSections ⊤).mapHomologicalComplex _).map
        ((hX.moduleOn.mapHomologicalComplex _).map g) := by
  ext n d
  refine (hX.moduleOnValue (E.X n)).injective ?_
  refine ((hX.moduleOnValue (E.X n)).apply_symm_apply _).trans ?_
  exact (((hX.moduleOnValue_map (g.f n) _)).trans
    (congrArg (g.f n) ((hX.moduleOnValue (D.X n)).apply_symm_apply d))).symm

end Sections

variable {k : Type u} [Field k] [CharZero k] (R : CommAlgCat.{u} k)

/-- The functions on the spectrum, in degree zero. -/
abbrev affineFunctionsAlgebra : CommDGAlgCat.{u} k :=
  CommDGAlgCat.ofAlgebra k (Scheme.functionsAlgebra ((affineSchemes k).obj R).unop.obj)

/-- The projection of the resolution to the functions is onto in every degree. -/
theorem exists_toFunctions_eq (n : ℤ) (b : (affineFunctionsAlgebra R).obj.carrier)
    (hb : b ∈ (affineFunctionsAlgebra R).obj.deg n) :
    ∃ a ∈ (affineResolved R).1.obj.deg n, (toFunctions R).hom.toAlgHom a = b := by
  let e := affineFunctionsEquiv k R
  have hb' : e.symm b ∈ (CommDGAlgCat.ofAlgebra k R).obj.deg n := by
    by_cases h : n = 0
    · subst h
      exact CommDGAlgCat.mem_degreeZeroDeg_zero (k := k) _
    · rw [CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg h hb]
      exact (map_zero e.symm).symm ▸ zero_mem _
  obtain ⟨a, ha, h⟩ := CellExtension.Factorization.exists_proj_eq
    (fromGround (CommDGAlgCat.ofAlgebra k R))
    (fun m hm a ha => CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hm.ne ha) n (e.symm b) hb'
  exact ⟨a, ha, (congrArg e h).trans (e.apply_symm_apply b)⟩

/-- The kernel of the projection to the functions is acyclic. -/
theorem exists_primitive_toFunctions (m : ℤ) (a : (affineResolved R).1.obj.carrier)
    (ha : a ∈ (affineResolved R).1.obj.deg (m - 1)) (h₀ : (toFunctions R).hom.toAlgHom a = 0)
    (hd : (affineResolved R).1.obj.d a = 0) :
    ∃ c ∈ (affineResolved R).1.obj.deg m,
      (toFunctions R).hom.toAlgHom c = 0 ∧ (affineResolved R).1.obj.d c = a := by
  obtain ⟨c, hc, hc₀, hdc⟩ := CellExtension.Factorization.exists_primitive
    (fromGround (CommDGAlgCat.ofAlgebra k R)) groundAlgebra_deg_eq_zero (m - 1) a ha
    ((affineFunctionsEquiv k R).injective (h₀.trans (map_zero _).symm)) hd
  exact ⟨c, (sub_add_cancel m 1) ▸ hc,
    (congrArg (affineFunctionsEquiv k R) hc₀).trans (map_zero _), hdc⟩

/-- `m ↦ 1 ⊗ m` to the functions is a quasi-isomorphism. -/
theorem quasiIsomorphisms_toBaseChangeHom_toFunctions
    (M : SemifreeModule (affineResolved R).1.obj) :
    DGModule.quasiIsomorphisms _ (DGModule.toBaseChangeHom (toFunctions R).hom M) :=
  (DGModule.isAcyclicSurjection_toBaseChangeHom_of_kernel _ (exists_toFunctions_eq R)
    (exists_primitive_toFunctions R) M).quasiIsomorphisms

omit [CharZero k] in
/-- The spectrum of an algebra is affine. -/
theorem isAffineOpen_top_affineSchemes :
    IsAffineOpen (⊤ : ((affineSchemes k).obj R).unop.obj.left.Opens) :=
  isAffineOpen_top (Spec _)

omit [CharZero k] in
/-- The spectrum of an algebra is separated. -/
theorem isSeparated_affineSchemes :
    ((affineSchemes k).obj R).unop.obj.left.IsSeparated :=
  inferInstanceAs (Spec _).IsSeparated

attribute [local instance] isSeparated_affineSchemes

/-- The complex of modules over the functions of a semifree module. -/
def baseChangeCochain : SemifreeModuleCat (affineResolved R).1.obj ⥤
    CochainComplex (ModuleCat.{u} Γ(((affineSchemes k).obj R).unop.obj.left, ⊤)) ℤ where
  obj M := DGModule.degreeCochain (M.baseChange (toFunctions R).hom).toDGModule
  map f := DGModule.degreeCochainMap (SemifreeModule.baseChangeHom (toFunctions R).hom f.hom)
  map_id _ := (congrArg DGModule.degreeCochainMap (SemifreeModule.baseChangeHom_id _)).trans
    DGModule.degreeCochainMap_id
  map_comp f g := (congrArg DGModule.degreeCochainMap
    (SemifreeModule.baseChangeHom_comp _ f.hom g.hom)).trans (DGModule.degreeCochainMap_comp _ _)

/-- The complexes of sheaves of semifree modules are K-flat complexes of quasi-coherent
sheaves. -/
theorem isKFlatQuasicoherent_baseChangeCochain (M : SemifreeModuleCat (affineResolved R).1.obj) :
    Scheme.isKFlatQuasicoherent _ ((baseChangeCochain R ⋙
      (isAffineOpen_top_affineSchemes R).moduleOn.mapHomologicalComplex _).obj M) :=
  have : ((baseChangeCochain R).obj M).IsKProjective :=
    SemifreeModule.isKProjective_degreeCochain _
  (isAffineOpen_top_affineSchemes R).isKFlatQuasicoherent_moduleOn
    (CochainComplex.isKFlat_of_isKProjective _)

/-- The sheaves of semifree modules over the resolution. -/
def affineSheafification : SemifreeModuleCat (affineResolved R).1.obj ⥤ AffineKFlat R :=
  (Scheme.isKFlatQuasicoherent _).lift (baseChangeCochain R ⋙
      (isAffineOpen_top_affineSchemes R).moduleOn.mapHomologicalComplex _)
    (isKFlatQuasicoherent_baseChangeCochain R)

/-- Sheafification is the lift of a composite of functors of complexes. -/
theorem affineSheafification_eq :
    affineSheafification R = (Scheme.isKFlatQuasicoherent _).lift (baseChangeCochain R ⋙
      (isAffineOpen_top_affineSchemes R).moduleOn.mapHomologicalComplex _)
        (isKFlatQuasicoherent_baseChangeCochain R) :=
  rfl

variable {R}

omit [CharZero k] in
/-- The sheaves of quasi-isomorphic complexes of sections are quasi-isomorphic. -/
theorem quasiIso_moduleOn_affineSchemes
    {D E : CochainComplex (ModuleCat.{u} Γ(((affineSchemes k).obj R).unop.obj.left, ⊤)) ℤ}
    (g : D ⟶ E) [QuasiIso g] :
    QuasiIso (((isAffineOpen_top_affineSchemes R).moduleOn.mapHomologicalComplex _).map g) :=
  quasiIso_map_of_integerSemigroup _ g ((isAffineOpen_top_affineSchemes R).quasiIso_moduleOn g)

/-- Sheafification respects quasi-isomorphisms. -/
theorem quasiIso_affineSheafification_map {M N : SemifreeModuleCat (affineResolved R).1.obj}
    (f : M ⟶ N) (hf : SemifreeModuleCat.quasiIsomorphisms _ f) :
    QuasiIso ((affineSheafification R).map f).hom := by
  have h₁ : DGModule.quasiIsomorphisms _
      (SemifreeModule.baseChangeHom (toFunctions R).hom f.hom) := by
    refine DGModule.of_quasiIsomorphisms_restrictHom (toFunctions R).hom ?_
    refine (DGModule.quasiIsomorphisms _).of_precomp _ _
      (quasiIsomorphisms_toBaseChangeHom_toFunctions R M) ?_
    have h := (DGModule.quasiIsomorphisms _).comp_mem f.hom _ hf
      (quasiIsomorphisms_toBaseChangeHom_toFunctions R N)
    rwa [DGModule.toBaseChangeHom_naturality] at h
  have : QuasiIso ((baseChangeCochain R).map f) := (DGModule.quasiIso_degreeCochainMap_iff _).2 h₁
  rw [affineSheafification_eq]
  exact quasiIso_moduleOn_affineSchemes ((baseChangeCochain R).map f)

omit [CharZero k] in
/-- Every quasi-coherent module on the spectrum is supported everywhere. -/
theorem isSupported_top (N : ((affineSchemes k).obj R).unop.obj.left.Modules) :
    IsAffineOpen.IsSupported ⊤ N := fun V _ =>
  ⟨fun x y h => by
    simpa [Scheme.Modules.res_res, Scheme.Modules.res_self] using
      congrArg (N.res (le_inf le_top le_rfl : V ≤ ⊤ ⊓ V)) h,
   fun y => ⟨N.res (le_inf le_top le_rfl : V ≤ ⊤ ⊓ V) y, by
    rw [Scheme.Modules.res_res, Scheme.Modules.res_self]⟩⟩

/-- A complex on the spectrum is that of the modules of its sections. -/
def affineComplexIso (K : AffineKFlat R) :
    K.obj ≅ ((isAffineOpen_top_affineSchemes R).moduleOn.mapHomologicalComplex _).obj
      (Scheme.sectionsComplex K.obj ⊤) :=
  have := K.property.1
  (isAffineOpen_top_affineSchemes R).supportedComplexIso K.obj fun _ => isSupported_top _

omit [CharZero k] in
/-- Degreewise, it is natural. -/
theorem affineComplexIso_hom_f_naturality {K L : AffineKFlat R} (φ : K ⟶ L) (n : ℤ) :
    φ.hom.f n ≫ (affineComplexIso L).hom.f n = (affineComplexIso K).hom.f n ≫
      (((isAffineOpen_top_affineSchemes R).moduleOn.mapHomologicalComplex _).map
        (sectionsMap φ.hom ⊤)).f n :=
  have := K.property.1
  have := L.property.1
  (isAffineOpen_top_affineSchemes R).toModuleOn_naturality (φ.hom.f n)

omit [CharZero k] in
/-- It is natural. -/
theorem affineComplexIso_hom_naturality {K L : AffineKFlat R} (φ : K ⟶ L) :
    φ.hom ≫ (affineComplexIso L).hom =
      (affineComplexIso K).hom ≫
        ((isAffineOpen_top_affineSchemes R).moduleOn.mapHomologicalComplex _).map
          (sectionsMap φ.hom ⊤) :=
  HomologicalComplex.hom_ext _ _ (affineComplexIso_hom_f_naturality φ)

/-- The base change of the semifree module of sections, to the sections. -/
def baseChangeToSections (K : AffineKFlat R) :
    (baseChangeCochain R).obj ((affineResolution R).obj K) ⟶
      Scheme.sectionsComplex K.obj ⊤ :=
  DGModule.degreeCochainMap (DGModule.baseChangeLift (toFunctions R).hom (toAffineSections K)) ≫
    (DGModule.cochainOfComplexIso _).inv

/-- It is natural. -/
theorem baseChangeToSections_naturality {K L : AffineKFlat R} (φ : K ⟶ L) :
    (baseChangeCochain R).map ((affineResolution R).map φ) ≫ baseChangeToSections L =
      baseChangeToSections K ≫ sectionsMap φ.hom ⊤ := by
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) ((DGModule.degreeCochainMap_comp _ _).symm.trans ((congrArg
    DGModule.degreeCochainMap (DGModule.baseChangeLift_naturality (toFunctions R).hom
      ((affineResolution R).map φ).hom (Scheme.sectionsModuleMap φ.hom) (toAffineSections K)
      (toAffineSections L) (toAffineSections_naturality φ))).trans
        (DGModule.degreeCochainMap_comp _ _)))).trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (degreeCochainMap_sectionsModuleMap φ.hom)).trans (Category.assoc _ _ _).symm)

/-- The sheafified resolution of a complex, to the complex. -/
theorem sheafifiedResolution_naturality {K L : AffineKFlat R} (φ : K ⟶ L) :
    ((isAffineOpen_top_affineSchemes R).moduleOn.mapHomologicalComplex _).map
        ((baseChangeCochain R).map ((affineResolution R).map φ)) ≫
        (((isAffineOpen_top_affineSchemes R).moduleOn.mapHomologicalComplex _).map
          (baseChangeToSections L) ≫ (affineComplexIso L).inv) =
      (((isAffineOpen_top_affineSchemes R).moduleOn.mapHomologicalComplex _).map
          (baseChangeToSections K) ≫ (affineComplexIso K).inv) ≫ φ.hom :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((Functor.map_comp _ _ _).symm.trans
    ((congrArg _ (baseChangeToSections_naturality φ)).trans (Functor.map_comp _ _ _)))).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (CommSq.vert_inv (f := φ.hom)
        (g := affineComplexIso K) (h := affineComplexIso L)
          ⟨affineComplexIso_hom_naturality φ⟩).w).trans (Category.assoc _ _ _).symm)))

variable (R) in
/-- The sheafified resolution of a complex maps to the complex by a quasi-isomorphism,
naturally. -/
theorem exists_sheafifiedResolutionCounit :
    ∃ η : affineResolution R ⋙ affineSheafification R ⟶ 𝟭 _, ∀ K, QuasiIso (η.app K).hom := by
  rw [affineSheafification_eq]
  refine ⟨{ app := fun K => ObjectProperty.homMk
              (((isAffineOpen_top_affineSchemes R).moduleOn.mapHomologicalComplex _).map
                (baseChangeToSections K) ≫ (affineComplexIso K).inv)
            naturality := fun _ _ φ =>
              InducedCategory.hom_ext (sheafifiedResolution_naturality φ) }, fun K => ?_⟩
  have := (DGModule.quasiIso_degreeCochainMap_iff _).2
    (DGModule.quasiIsomorphisms_baseChangeLift _
      (quasiIsomorphisms_toBaseChangeHom_toFunctions R _) (quasiIsomorphisms_toAffineSections K))
  have : QuasiIso (baseChangeToSections K) :=
    quasiIso_comp (DGModule.degreeCochainMap _) (DGModule.cochainOfComplexIso _).inv
  have := quasiIso_moduleOn_affineSchemes (baseChangeToSections K)
  exact quasiIso_comp
    (((isAffineOpen_top_affineSchemes R).moduleOn.mapHomologicalComplex _).map
      (baseChangeToSections K)) (affineComplexIso K).inv

variable (R) in
/-- Global sections of complexes, as dg modules over the resolution. -/
def resolvedSections : AffineKFlat R ⥤ DGModule (affineResolved R).1.obj :=
  (Scheme.isKFlatQuasicoherent _).ι ⋙ sectionsModuleFunctor _ ⋙
    DGModule.restrictFunctor (toFunctions R).hom

/-- The resolution respects quasi-isomorphisms. -/
theorem quasiIsomorphisms_affineResolution_map {K L : AffineKFlat R} (φ : K ⟶ L)
    [QuasiIso φ.hom] : SemifreeModuleCat.quasiIsomorphisms _ ((affineResolution R).map φ) := by
  have := Scheme.quasiIso_moduleSections φ.hom K.property.1 L.property.1
    (isAffineOpen_top_affineSchemes R)
  refine (DGModule.quasiIsomorphisms _).of_postcomp _ _ (quasiIsomorphisms_toAffineSections L) ?_
  refine (congrArg (fun g => DGModule.quasiIsomorphisms _ g)
    (toAffineSections_naturality φ)).mpr ?_
  exact (DGModule.quasiIsomorphisms _).comp_mem _ _ (quasiIsomorphisms_toAffineSections K)
    (DGModule.quasiIsomorphisms_restrictHom _ (Scheme.quasiIsomorphisms_sectionsModuleMap φ.hom))

variable (R) in
/-- The semifree modules of sections map to the sections. -/
def toResolvedSections :
    affineResolution R ⋙ inducedFunctor SemifreeModule.toDGModule ⟶ resolvedSections R where
  app K := toAffineSections K
  naturality _ _ φ := toAffineSections_naturality φ

/-- The map of the base change of a module to the sections of its sheaf is natural. -/
theorem baseChangeToSheafSections_naturality {M N : SemifreeModuleCat (affineResolved R).1.obj}
    (f : M ⟶ N) :
    SemifreeModule.baseChangeHom (toFunctions R).hom f.hom ≫
        DGModule.toOfComplex ((isAffineOpen_top_affineSchemes R).moduleOnSectionsHom
          ((baseChangeCochain R).obj N)) =
      DGModule.toOfComplex ((isAffineOpen_top_affineSchemes R).moduleOnSectionsHom
          ((baseChangeCochain R).obj M)) ≫
        Scheme.sectionsModuleMap
          (((isAffineOpen_top_affineSchemes R).moduleOn.mapHomologicalComplex _).map
            ((baseChangeCochain R).map f)) := by
  refine DGModule.degreeCochainMap_injective ((cancel_mono
    (DGModule.cochainOfComplexIso _).inv).1 ?_)
  have hM : ∀ M, DGModule.degreeCochainMap (DGModule.toOfComplex
      ((isAffineOpen_top_affineSchemes R).moduleOnSectionsHom ((baseChangeCochain R).obj M))) ≫
        (DGModule.cochainOfComplexIso _).inv =
          (isAffineOpen_top_affineSchemes R).moduleOnSectionsHom ((baseChangeCochain R).obj M) :=
    fun M => (congrArg (· ≫ _) (DGModule.degreeCochainMap_toOfComplex _)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.hom_inv_id _)).trans
        (Category.comp_id _)))
  refine ((congrArg (· ≫ _) (DGModule.degreeCochainMap_comp _ _)).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (hM N)))).trans ?_
  refine (moduleOnSectionsHom_naturality (isAffineOpen_top_affineSchemes R)
    ((baseChangeCochain R).map f)).trans ?_
  refine Eq.trans ?_ (congrArg (· ≫ _) (DGModule.degreeCochainMap_comp
    (DGModule.toOfComplex
      ((isAffineOpen_top_affineSchemes R).moduleOnSectionsHom ((baseChangeCochain R).obj M)))
    (Scheme.sectionsModuleMap
      (((isAffineOpen_top_affineSchemes R).moduleOn.mapHomologicalComplex _).map
        ((baseChangeCochain R).map f))))).symm
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (DGModule.degreeCochainMap (DGModule.toOfComplex
      ((isAffineOpen_top_affineSchemes R).moduleOnSectionsHom ((baseChangeCochain R).obj M))) ≫ ·)
    (degreeCochainMap_sectionsModuleMap
      (((isAffineOpen_top_affineSchemes R).moduleOn.mapHomologicalComplex _).map
        ((baseChangeCochain R).map f)))).symm
  exact (congrArg (· ≫ _) (hM M).symm).trans (Category.assoc _ _ _)

/-- The map of a module to the sections of its sheaf is natural. -/
theorem toSheafifiedSections_naturality {M N : SemifreeModuleCat (affineResolved R).1.obj}
    (f : M ⟶ N) :
    f.hom ≫ DGModule.toBaseChangeHom (toFunctions R).hom N ≫
        DGModule.restrictHom (toFunctions R).hom
          (DGModule.toOfComplex ((isAffineOpen_top_affineSchemes R).moduleOnSectionsHom
            ((baseChangeCochain R).obj N))) =
      (DGModule.toBaseChangeHom (toFunctions R).hom M ≫
        DGModule.restrictHom (toFunctions R).hom
          (DGModule.toOfComplex ((isAffineOpen_top_affineSchemes R).moduleOnSectionsHom
            ((baseChangeCochain R).obj M)))) ≫
        DGModule.restrictHom (toFunctions R).hom (Scheme.sectionsModuleMap
          (((isAffineOpen_top_affineSchemes R).moduleOn.mapHomologicalComplex _).map
            ((baseChangeCochain R).map f))) := by
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _)
    (DGModule.toBaseChangeHom_naturality (toFunctions R).hom f.hom)).trans ?_
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (DGModule.toBaseChangeHom (toFunctions R).hom M ≫ ·)
    (congrArg (DGModule.restrictHom (toFunctions R).hom)
      (baseChangeToSheafSections_naturality f) :)

variable (R) in
/-- A module maps to the sections of its sheaf by a quasi-isomorphism, naturally. -/
theorem exists_toSheafifiedSections :
    ∃ η : inducedFunctor SemifreeModule.toDGModule ⟶ affineSheafification R ⋙ resolvedSections R,
      ∀ M, DGModule.quasiIsomorphisms _ (η.app M) := by
  rw [affineSheafification_eq]
  refine ⟨{ app := fun M => DGModule.toBaseChangeHom (toFunctions R).hom M ≫
              DGModule.restrictHom (toFunctions R).hom
                (DGModule.toOfComplex ((isAffineOpen_top_affineSchemes R).moduleOnSectionsHom
                  ((baseChangeCochain R).obj M)))
            naturality := fun _ _ f => CommSq.w (by
              have h := CommSq.mk (toSheafifiedSections_naturality f)
              exact h) }, fun M => ?_⟩
  refine (DGModule.quasiIsomorphisms _).comp_mem _ _
    (quasiIsomorphisms_toBaseChangeHom_toFunctions R M)
    (DGModule.quasiIsomorphisms_restrictHom _ ?_)
  let s := (isAffineOpen_top_affineSchemes R).moduleOnSectionsHom ((baseChangeCochain R).obj M)
  have : ∀ n, IsIso (s.f n) := fun n => (ConcreteCategory.isIso_iff_bijective _).2
    ((isAffineOpen_top_affineSchemes R).moduleOnValue _).symm.bijective
  have : IsIso s := HomologicalComplex.Hom.isIso_of_components s
  refine (DGModule.quasiIso_degreeCochainMap_iff _).1 ?_
  exact (congrArg (fun g => QuasiIso g) (DGModule.degreeCochainMap_toOfComplex s)).mpr
    (quasiIso_comp s (DGModule.cochainOfComplexIso _).hom)

end SatakeTheory.RankOne.DerivedGeometry

end
