import Mathlib.CategoryTheory.Sites.Sheafification
import Canon.Lemmas.ClassicalLanglands.SixOperations.DirectImageRestrictionKInjective
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenDirectImageHolonomic
import Canon.Lemmas.SatakeTheory.IndProper.Light.DirectImageAssembly
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.DModule.OperatorRing
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.DModule.QuasicoherentHomology
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.ChartResolution
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.DirectImageChart
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.DirectImageChartHolonomic
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.IndProper.Light.ChartDirectImage
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.IndProper.Light.ChartSections

/-!
# Direct images keep holonomic complexes

For a map of smooth schemes with quasi-compact source and separated target the direct image of a
bounded complex of D-modules with holonomic cohomology is one. On a chart `A` of the source over a
chart `V` of the target a holonomic module has a finite resolution by summands of free modules,
whose tensor products with the transfer bimodule are acyclic for direct image along the affine map
`A ⟶ Y`; the two comparisons this needs hold for any map of spaces with a map of sheaves of rings.

## Main results

* `SatakeTheory.holonomicComplexes_directImage`
-/

universe w w' u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry TopologicalSpace Opposite
  ClassicalLanglands SatakePackage.ClassicalLanglands

namespace SatakePackage.SatakeTheory

open _root_.SatakeTheory

attribute [local instance high] SemilatticeInf.toPartialOrder Lattice.toSemilatticeInf
  instLatticeInt TopologicalSpace.Opens.instPartialOrder sheafToPresheaf_isRightAdjoint

attribute [local instance] sectionsAlgebra opRing Abelian.hasFiniteBiproducts

attribute [local instance 2000] opModule

attribute [local instance low] SubmonoidClass.instPow OneMemClass.one ZeroMemClass.zero
  AddSubgroupClass.sub

/-- Equal functors into complexes take the same maps to quasi-isomorphisms. -/
private theorem quasiIso_map_of_eq {C D ι : Type*} [Category* C] [Category* D]
    [HasZeroMorphisms D] [CategoryWithHomology D] {c : ComplexShape ι}
    {E E' : C ⥤ HomologicalComplex D c} (h : E = E') {K L : C} {ε : K ⟶ L}
    (hε : QuasiIso (E'.map ε)) : HomologicalComplex.quasiIso D c (E.map ε) := by
  subst h
  exact (HomologicalComplex.mem_quasiIso_iff _).2 hε

section Chart

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] (f : X ⟶ Y) {V : Y.left.Opens} (hV : IsAffineOpen V) {n : ℕ}
  (c : CoordinateSystem k Γ(Y.left, V) (Fin n)) (hn : V ≤ dimensionLocus Y n)
  {A : X.left.Opens} (hA : IsAffineOpen A) {d : ℕ}
  (cA : CoordinateSystem k Γ(X.left, A) (Fin d)) (hd : A ≤ dimensionLocus X d)
  (hAV : A ≤ f.left ⁻¹ᵁ V)

omit [CharZero k] [Smooth X.hom] in
/-- The sections of a module over an open as a module over the operators there; the ring of the
sheaf is compared with that of the operators through its own ring structure, which is faster. -/
theorem dSections_heq_evaluation (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (U : X.left.Opens) :
    HEq (dSections M U) ((SheafOfModules.evaluation (differentialOperatorSheaf X) (op U)).obj M) :=
  have h : HEq (dSections M U) (show @ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U))
    ((differentialOperatorSheaf X).obj.obj (op U)).ring from M.val.obj (op U)) := HEq.rfl
  h.trans HEq.rfl

omit [CharZero k] [Smooth X.hom] in
/-- The ring of the sheaf of differential operators on an open. -/
private theorem differentialOperatorSheaf_obj (U : X.left.Opens) :
    (differentialOperatorSheaf X).obj.obj (op U) = RingCat.of (differentialOperatorsOn X U) :=
  rfl

include hA cA hd in
/-- The homology of the image on `Y` of a complex of chart summands resolving a holonomic module
on a chart is holonomic. -/
theorem isHolonomicDModule_homology_chartImage [Y.left.IsSeparated] (V : Y.left.affineOpens)
    (c : CoordinateSystem k Γ(Y.left, V.1) (Fin n)) (hn : V.1 ≤ dimensionLocus Y n)
    (hAV : A ≤ f.left ⁻¹ᵁ V.1)
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsHolonomicDModule M)
    (P : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ) (b : ℤ)
    [P.IsStrictlyLE b] (hP : ∀ p, IsChartSummand A (P.X p))
    (ε : P ⟶ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M)
    (hε : QuasiIso (((LanglandsStatement.sectionsAt A).mapHomologicalComplex
      (ComplexShape.up ℤ)).map ε))
    {C : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf Y)) ℤ}
    (hC : C = ((chartImage f A).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) (p : ℤ) :
    IsHolonomicDModule (C.homology p) := by
  have hC' : ∀ q, isQuasicoherentDModule Y (C.X q) := fun q => by
    subst hC
    obtain ⟨m, ⟨r⟩⟩ := hP q
    exact isQuasicoherentDModule_chartImage f V.2 c hn hA cA hd hAV r
  have hbij : ∀ U : Y.left.Opens, ∀ q, Function.Bijective
      ((C.X q).val.map (homOfLE (inf_le_left : U ⊓ V.1 ≤ U)).op) := fun U q => by
    subst hC
    exact bijective_map_chartImage f hAV (P.X q) U
  have hproj : ∀ q, Projective ((LanglandsStatement.sectionsAt A).obj (P.X q)) := fun q => by
    obtain ⟨m, ⟨r⟩⟩ := hP q
    have := projective_sectionsAt_sumFreeOn (X := X) A (m := m)
    exact (r.map (LanglandsStatement.sectionsAt A)).projective
  refine isHolonomicDModule_of_injective_restriction (isQuasicoherentDModule_homology C hC' p)
    (W := V.1) (fun U hU => isCompact_inf_of_smooth hU V.1)
    (fun U hU => injective_map_homology C hC' hU (hU.inf V.2) inf_le_left (hbij U) p)
    fun x hx => ⟨V, n, c, hx, ?_⟩
  let := Module.compHom (dSections M A) (algebraMap k (differentialOperatorsOn X A))
  have : IsScalarTower k (differentialOperatorsOn X A) (dSections M A) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have := smooth_sections (X := X) hA
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType k Γ(X.left, A)).out
  have hg : Algebra.adjoin k (Set.range (Subtype.val : s → Γ(X.left, A))) = ⊤ := by
    rw [Subtype.range_coe_subtype]
    exact hs
  have hdim : (differentialFrameOn X hA cA).HasCharDimLE (dSections M A) d :=
    (isHolonomicDModule_iff.1 hM).2 ⟨A, hA⟩ d cA
  have := isNoetherianRing_sections (X := Y) V.2
  exact ChartImage.prop_of_chart
    (X := X.left.toPresheafedSpace.carrier) (Y := Y.left.toPresheafedSpace.carrier)
    (transferBimoduleLeft f) f.left.base (operatorsToPushforward f) hAV
    (D₁ := differentialOperatorsOn X A) (D₂ := differentialOperatorsOn Y V.1)
    (m₂ := chartLeftModule f hAV) (n₂ := chartLeftModule f hAV) (n₁ := chartRightModule f)
    (hm := smulCommClass_chartSections f hAV) (hn := smulCommClass_chartSections f hAV)
    (M' := dSections M A) (B' := dSections (C.homology p) V.1)
    (fun r x => congrArg (fun a : (inverseImageRing f.left.base
      (differentialOperatorSheaf Y).obj).obj.obj (op A) => a • x)
        (Subtype.ext (funext fun y => rfl)))
    (isSheaf_transferBimoduleLeft f) (p := pushforwardModules f) rfl P b hP hproj ε
    (E := (SheafOfModules.evaluation (differentialOperatorSheaf X) (op A)).mapHomologicalComplex
      (ComplexShape.up ℤ)) (by exact quasiIso_map_of_eq (by exact rfl) hε) p
    (nonempty_homology_sections_iso C hC' V.2 p)
    hC rfl rfl rfl rfl rfl rfl (differentialOperatorSheaf_obj A)
    (differentialOperatorSheaf_obj V.1) HEq.rfl HEq.rfl
    (dSections_heq_evaluation M A) (dSections_heq_evaluation _ V.1)
    (G := fun Z => (differentialFrameOn Y V.2 c).HasCharDimLE Z n)
    (fun e h => h.of_injective e.hom.hom e.toLinearEquiv.injective)
    fun N _ _ ε' _ => hasCharDimLE_homology_chartTensor f V.2 c hn hA cA hd hAV N b ε' hg
      (hdim.hasGrowth (differentialFrameOn_coeff_algebraMap hA cA) hg) p

variable [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Y))]

include hV c hn hA cA hd hAV in
/-- **The direct image of a holonomic module from a chart** is bounded with holonomic
cohomology. -/
theorem boundedHomologyIn_pushforward_extendComplex [Y.left.IsSeparated]
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsHolonomicDModule M)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u}
      (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj))]
    (I : CochainComplex (SheafOfModules.{u}
      (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj)) ℤ) [I.IsKInjective]
    (e : DerivedCategory.Q.obj ((RelativeBimodule.tensorComplex (constantsHom X)
        (transferBimoduleLeft f)).obj
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M)) ≅ DerivedCategory.Q.obj I) :
    DerivedCategory.boundedHomologyIn (IsHolonomicDModule (X := Y))
      ((derivedPushforwardModules f).obj (DerivedCategory.Q.obj (extendComplex A I))) := by
  classical
  let hDA := HasDerivedCategory.standard (SheafOfModules.{u} (restrictSheafRing A
    (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj)))
  have : IsAffine A.toScheme := hA
  have : IsAffineHom ((A.ι ≫ f.left) ≫ Y.hom) := isAffineHom_of_isAffine _
  have : IsSeparated Y.hom := IsSeparated.of_comp Y.hom (terminal.from _)
  have : IsAffineHom (A.ι ≫ f.left) := IsAffineHom.of_comp (A.ι ≫ f.left) Y.hom
  have : PreservesFiniteLimits (pushforwardModules f) :=
    have : PreservesLimitsOfSize.{0, 0} (pushforwardModules f) :=
      (inverseImageModulesAdjunction f.left.base
        (differentialOperatorSheaf Y)).rightAdjoint_preservesLimits
    PreservesLimitsOfSize.preservesFiniteLimits _
  have := SheafOfModules.isGrothendieckAbelian (restrictSheafRing A
    (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj))
  have := isLeftAdjoint_Qh_sheafOfModules (restrictSheafRing A
    (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj))
  have := isLeftAdjoint_Qh_sheafOfModules
    (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj)
  obtain ⟨P, ε, hGE, hLE, hP, hres, hsec⟩ :=
    exists_chartResolution_of_isCoherentDModule hA cA hM.1
  obtain ⟨e₀⟩ := @ChartImage.nonempty_iso_restrict_of_tensorComplex_iso
    X.left.toPresheafedSpace.carrier k _ _ _ (constantsHom X)
    (transferBimoduleLeft f) A hDA _ _ _ _ _ ε 0 _ _
    ((HomologicalComplex.mem_quasiIso_iff _).2 hres) (fun p => by
      obtain ⟨m, hm⟩ := hP p
      exact ⟨m, inferInstance, hm⟩) _ _ _ _ _ _ _ _ _ _ e rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl
  exact ChartImage.boundedHomologyIn_derived_extension (p := pushforwardModules f)
    (L := (transferBimoduleLeft f).sheafTensorOnSheaves)
    (restrictModulesAdjunction A (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj))
    (restrictDirectImageIso A (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj))
    (ChartImage.isAcyclicClass_chartPushforward f.left (operatorsToPushforward f) A)
    P (-((d + 1 : ℕ) : ℤ)) 0 (fun q => by
      obtain ⟨m, ⟨t⟩⟩ := hP q
      exact hasSplitSections_chartTensor f hV c hn hA cA hd hAV _ t)
    (isKInjective_restrictModules A _ I) e₀
    (isHolonomicDModule_homology_chartImage f hA cA hd ⟨V, hV⟩ c hn hAV hM P 0 hP ε hsec rfl)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

end Chart

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [QuasiCompact X.hom] [Smooth Y.hom] [Y.left.IsSeparated] (f : X ⟶ Y)
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Y))]

/-- **Direct images keep bounded complexes with holonomic cohomology**, for a quasi-compact
smooth source and a separated smooth target. -/
theorem holonomicComplexes_directImage
    (M : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)))
    (hM : holonomicComplexes X M) : holonomicComplexes Y ((directImage f).obj M) :=
  holonomicComplexes_directImage_of_chart f
    (fun _ hN I _ e _ hV _ c hn _ hA _ cA hd hAV =>
      letI := HasDerivedCategory.standard
        (SheafOfModules.{u} (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj))
      boundedHomologyIn_pushforward_extendComplex f hV c hn hA cA hd hAV hN I e) M hM

end SatakePackage.SatakeTheory

end
