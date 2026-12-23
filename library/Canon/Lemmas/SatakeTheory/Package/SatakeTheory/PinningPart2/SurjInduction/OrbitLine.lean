import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.StepLifts
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.FibreInstance.ClosedProduct
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.LevelRestriction
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.SupportedInjective
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.SurjInduction.LowestLine
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.SurjInduction.OrbitLineChart
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.SurjInduction.OrbitLineRestrict
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.ThetaInstance

/-!
# The lowest class on an open holding a stratum

Let `U` be an open of the ambient scheme of dimension `e` everywhere. A class of lowest degree of
`IC_μ` is seen on every basic open of a chart of the orbit inside `U`, where there is one line of
them, so its restriction spans the classes of `U` in that degree. For a quasi-minuscule `θ` it
reaches on the strata of the Schubert variety inside `U`, with one parity there.

## Main results

* `SatakeTheory.exists_smul_restrict_eq`: the restriction spans.
* `SatakeTheory.exists_lowest_class_open`: the strata of a quasi-minuscule Schubert variety.
-/

set_option maxSynthPendingDepth 3

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace Topology DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement LanglandsSatake
  SatakePackage.LanglandsSatake HopfAlgebra

namespace SatakePackage.SatakeTheory

open SatakePackage

open MatrixRealisation SatakePackage.LanglandsStatement.MatrixRealisation

attribute [local instance] zariskiTopologyPoints smooth_latticeAmbient isProper_latticeAmbient
  sectionsAlgebra operatorsRing SheafOfModules.hasExt

section Abstract

universe w₁ w₂ v₁ v₂ u₁ u₂

/-- A class whose image is not zero spans the classes of the image when the classes of a subobject,
which see every class of the image, are a line. -/
theorem exists_smul_eq_of_line {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [Abelian C]
    [Linear k C] [HasExt.{w₁} C] {D : Type u₂} [Category.{v₂} D] [Abelian D] [Linear k D]
    [HasExt.{w₂} D] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [F.Linear k] {O T A : C} {T' : D} (h : O ⟶ T) (ω : F.obj T ≅ T') {i : ℕ} {v : Ext T A i}
    (hv : v.mapExactFunctor F ≠ 0)
    (hinj : ∀ y : Ext T' (F.obj A) i, (Ext.mk₀ (F.map h ≫ ω.hom)).comp y (zero_add i) = 0 → y = 0)
    (hsurj : Function.Surjective (F.mapExtAddHom O A i))
    (hline : Nonempty (Ext O A i ≃ₗ[k] k)) (z : Ext T' (F.obj A) i) :
    ∃ c : k, c • (Ext.mk₀ ω.inv).comp (v.mapExactFunctor F) (zero_add i) = z := by
  obtain ⟨yα, hyα⟩ := hsurj ((Ext.mk₀ (F.map h ≫ ω.hom)).comp
    ((Ext.mk₀ ω.inv).comp (v.mapExactFunctor F) (zero_add i)) (zero_add i))
  obtain ⟨yz, hyz⟩ := hsurj ((Ext.mk₀ (F.map h ≫ ω.hom)).comp z (zero_add i))
  rw [Functor.mapExtAddHom_apply] at hyα hyz
  obtain ⟨E⟩ := hline
  have h₀ : E yα ≠ 0 := fun h₀ => hv <| by
    rw [E.map_eq_zero_iff.1 h₀, Ext.mapExactFunctor_zero] at hyα
    simpa using congrArg (fun a => (Ext.mk₀ ω.hom).comp a (zero_add i)) (hinj _ hyα.symm)
  obtain ⟨a, rfl⟩ : ∃ a : k, a • yα = yz :=
    ⟨E yz / E yα, E.injective (by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h₀])⟩
  refine ⟨a, sub_eq_zero.1 (hinj _ ?_)⟩
  rw [sub_eq_add_neg, Ext.comp_add, Ext.comp_neg, ← sub_eq_add_neg, Ext.comp_smul, ← hyα, ← hyz,
    Functor.mapExactFunctor_smul, sub_self]

end Abstract

section Generic

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X V : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [IsSeparated X.hom] [QuasiCompact X.hom]

/-- **A low class of a module on an irreducible subset that vanishes near the generic point is
zero.** -/
theorem ext_eq_zero_of_generic (j : V ⟶ X) [IsOpenImmersion j.left]
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsHolonomicDModule M)
    {K : Set X.left} (hK : IsClosed K)
    (hM₀ : ∀ x, x ∉ K → IsZero ((SheafOfModules.stalkAb _ x).obj M)) {η : X.left}
    (hη : η ∈ K) (hKη : K ⊆ closure {η}) {d : ℕ} (hdim : topologicalKrullDim K ≤ (d : ℕ)) {n : ℕ}
    (hn : K ⊆ dimensionLocus X n) (hηj : η ∈ Set.range j.left) {q : ℕ} (hq : q + d ≤ n)
    (v : Ext.{u} (structureModuleOfDim X n) M q)
    (hv : v.mapExactFunctor (restrictDModules j) = 0) : v = 0 := by
  by_cases hne : (K \ Set.range j.left).Nonempty
  · obtain ⟨e, he, hdim'⟩ := LanglandsSatake.exists_topologicalKrullDim_lt hη hKη hdim
      j.left.isOpenEmbedding.isOpen_range hηj Set.sdiff_subset Set.disjoint_sdiff_left hne
    exact ext_eq_zero_of_restrictDModules_eq_zero j hM hK hM₀ (Set.sdiff_subset.trans hn) hdim'
      (fun _ => by omega) v hv
  · have h0 := Set.not_nonempty_iff_eq_empty.1 hne
    have : IsEmpty ↥(K \ Set.range j.left) := Set.isEmpty_coe_sort.2 h0
    have : IsEmpty (IrreducibleCloseds ↥(K \ Set.range j.left)) :=
      ⟨fun c => isEmptyElim c.isIrreducible.nonempty.some⟩
    refine ext_eq_zero_of_restrictDModules_eq_zero j hM hK hM₀ (Set.sdiff_subset.trans hn)
      (e := 0) ?_ (fun h => (hne h).elim) v hv
    rw [topologicalKrullDim, Order.krullDim_eq_bot]
    exact bot_le

/-- **A low class is zero when a map onto the functions near the generic point kills it.** -/
theorem ext_eq_zero_of_comp_eq_zero {M O : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : IsHolonomicDModule M) {K : Set X.left} (hK : IsClosed K)
    (hM₀ : ∀ x, x ∉ K → IsZero ((SheafOfModules.stalkAb _ x).obj M)) {η : X.left}
    (hη : η ∈ K) (hKη : K ⊆ closure {η}) {d : ℕ} (hdim : topologicalKrullDim K ≤ (d : ℕ)) {n : ℕ}
    (hn : K ⊆ dimensionLocus X n) {D : X.left.Opens} (hηD : η ∈ D)
    (g : O ⟶ structureModuleOfDim X n)
    (hg : ∀ x ∈ D, IsIso ((SheafOfModules.stalkAb _ x).map g)) {q : ℕ} (hq : q + d ≤ n)
    (y : Ext.{u} (structureModuleOfDim X n) M q)
    (hy : (Ext.mk₀ g).comp y (zero_add q) = 0) : y = 0 := by
  obtain ⟨V, j, _, hj⟩ : ∃ (V : Over (Spec (CommRingCat.of k))) (j : V ⟶ X)
      (_ : IsOpenImmersion j.left), Set.range j.left = D :=
    ⟨Over.mk (D.ι ≫ X.hom), Over.homMk D.ι, (inferInstance : IsOpenImmersion D.ι), D.range_ι⟩
  have hiso : IsIso ((restrictDModules j).map g) :=
    SheafOfModules.isIso_of_stalkAb _ fun w =>
      isIso_stalkAb_restrictDModules_map j g (hg _ (hj.le ⟨w, rfl⟩))
  refine ext_eq_zero_of_generic j hM hK hM₀ hη hKη hdim hn (hj.ge hηD) hq y ?_
  have h := congrArg (fun a => (Ext.mk₀ (inv ((restrictDModules j).map g))).comp
    (Ext.mapExactFunctor (restrictDModules j) a) (zero_add q)) hy
  simpa [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀] using h

end Generic

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X]

section Line

variable (hG : HopfAlgebra.IsReductive k H) (P : HopfAlgebra.BorelTorus k H X)
  (ρ : MatrixRealisation k H) {N : ℕ} {μ : X →+ ℤ} (hμ : P.IsDominant μ)
  {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
  (hA : ρ.IsIntersectionCohomology P N μ A) {e : ℕ}
  (he : ρ.schubertVariety P N μ ⊆ dimensionLocus (ρ.latticeAmbient N k) e) {i : ℕ}
  (hi : (i : ℤ) + μ P.twoRho = e)

include hG hμ hA in
/-- The module of the Schubert variety has zero stalks off it. -/
theorem isZero_stalkAb_of_notMem_schubertVariety {x : (ρ.latticeAmbient N k).left}
    (hx : x ∉ ρ.schubertVariety P N μ) :
    IsZero ((SheafOfModules.stalkAb _ x).obj A) :=
  Semipurity.isZero_stalkAb_of_isZeroOn
    (V := ⟨(ρ.schubertVariety P N μ)ᶜ, isClosed_closure.isOpen_compl⟩)
    (fun W hW => isZeroOn_of_isIntermediateExtension hA.2 W
      (hW.trans fun _ hy h => hy (ρ.closure_schubertCell hG P hμ ▸ h))) hx

variable {U : Over (Spec (CommRingCat.of k))} [Smooth U.hom] [QuasiCompact U.hom]
  [IsSeparated U.hom] (u : U ⟶ ρ.latticeAmbient N k) [IsOpenImmersion u.left]
  (hU : dimensionLocus U e = ⊤)

omit [ConnectedSpace (PrimeSpectrum H)] in
include hA in
/-- The restriction is holonomic. -/
theorem isHolonomicDModule_restrict_intersectionCohomology :
    IsHolonomicDModule ((restrictDModules u).obj A) := by
  let U' : SmoothVariety k := ⟨U, ‹_›, inferInstance, inferInstance⟩
  let X' : SmoothVariety k :=
    ⟨ρ.latticeAmbient N k, ρ.smooth_latticeAmbient N k, inferInstance, inferInstance⟩
  let u' : U' ⟶ X' := ObjectProperty.homMk u
  have : IsOpenImmersion u'.hom.left := ‹IsOpenImmersion u.left›
  exact isHolonomicDModule_restrictDModules_hom u' (isHolonomic_of_isIntermediateExtension hA.2)

include hG hμ hA hi hU in
/-- **No classes on an open below the degree of the lowest.** -/
theorem subsingleton_ext_open_of_lt {q : ℕ} (hq : q < i) :
    Subsingleton (Ext.{u} (structureModuleOfDim U e) ((restrictDModules u).obj A) q) := by
  obtain ⟨d, hd⟩ := exists_nat_twoRho P hG hμ
  refine subsingleton_ext_structureModuleOfDim_of_supported
    (D := u.left ⁻¹' ρ.schubertVariety P N μ) (isClosed_closure.preimage u.left.continuous)
    (fun x _ => hU ▸ trivial) (e := d) ?_
    (isHolonomicDModule_restrict_intersectionCohomology P ρ hA u)
    (fun x hx => isZero_stalkAb_restrictDModules u A
      (isZero_stalkAb_of_notMem_schubertVariety hG P ρ hμ hA hx)) (by omega)
  exact ((u.left.isOpenEmbedding.restrictPreimage _).isEmbedding.isInducing.topologicalKrullDim_le
    ).trans (ρ.topologicalKrullDim_schubertVariety_le hG P hμ
      ((ρ.schubertPoints_nonempty_iff P).2 hA.1) hd)

include hG hμ hA he hi in
omit [QuasiCompact U.hom] [IsSeparated U.hom] [Smooth U.hom] in
/-- **The chart.** Inside an open meeting the Schubert variety there is an open through its generic
point on which the classes of lowest degree are a line. -/
theorem exists_open_line (hmeet : (Set.range u.left ∩ ρ.schubertVariety P N μ).Nonempty) :
    ∃ η, η ∈ ρ.schubertVariety P N μ ∧ ρ.schubertVariety P N μ ⊆ closure {η} ∧
      ∃ D : (ρ.latticeAmbient N k).left.Opens, η ∈ D ∧ D ≤ u.left.opensRange ∧
        D ≤ dimensionLocus (ρ.latticeAmbient N k) e ∧
        Nonempty (Ext.{u} (sectionsSupportedIn (structureModule (ρ.latticeAmbient N k)) D) A i
          ≃ₗ[k] k) := by
  have := hG.1
  have hcell := ρ.closure_schubertCell hG P (N := N) hμ
  have hirr := ρ.isIrreducible_schubertCell hG P hμ hA.1
  obtain ⟨η, hη⟩ := QuasiSober.sober (hcell ▸ hirr.closure) isClosed_closure
  have hηK : η ∈ ρ.schubertVariety P N μ := hη.mem
  have hgen : ∀ {O : Set (ρ.latticeAmbient N k).left}, IsOpen O →
      (O ∩ ρ.schubertVariety P N μ).Nonempty → η ∈ O := fun hO ⟨x, hxO, hx⟩ => by
    obtain ⟨w, hwO, hw⟩ := mem_closure_iff.1 (hη.symm.subset hx) _ hO hxO
    exact (Set.mem_singleton_iff.1 hw) ▸ hwO
  obtain ⟨ι, _, D, b, F, htor, hroot, hsurj, hred, hev, -, -, -, -, hpos⟩ := P.exists_cellDatum hG
  let Fw := fun j => (FDComod.exists_weightFrame P.torus (ρ.isComatrix j)).some
  obtain ⟨n, c, hpoly, S, m, -, hWn, hS, -, E, hSmem, -⟩ := exists_orbitChart hG P ρ Fw hev htor
    hsurj hpos F hroot hμ hA (l := μ)
    ⟨1, congrArg _ ((congrArg (· * _) (map_one _)).trans (one_mul _))⟩ hA.1
  have hμmem : ρ.loopClosedPoint N (P.loopPoint μ) ∈ ρ.schubertCell P N μ :=
    ((ρ.schubertCell_inter_closedPoints hG P hμ).superset ⟨_, ⟨hA.1, 1, by simp⟩, rfl⟩).1
  have hμK : ρ.loopClosedPoint N (P.loopPoint μ) ∈ ρ.schubertVariety P N μ :=
    hcell.subset (subset_closure hμmem)
  have hηW : η ∈ cellOpen Fw μ N :=
    hgen (cellOpen Fw μ N).isOpen ⟨_, loopClosedPoint_mem_cellOpen Fw μ hA.1, hμK⟩
  have hηC : η ∈ ρ.schubertCell P N μ := by
    have h : η ∈ coborder (ρ.schubertCell P N μ) :=
      hgen (ρ.isLocallyClosed_schubertCell P μ).isOpen_coborder
        ⟨_, subset_coborder hμmem, hμK⟩
    exact coborder_inter_closure.subset ⟨h, hcell.symm.subset hηK⟩
  obtain rfl : n = e := dimensionLocus_unique (hWn hηW) (he hηK)
  have hSi : S.ncard = i := by omega
  obtain ⟨f, hfu, hηf⟩ := (isAffineOpen_cellOpen Fw μ N).exists_basicOpen_le
    (⟨η, hgen u.left.isOpenEmbedding.isOpen_range hmeet⟩ : u.left.opensRange) hηW
  have hf := notMem_span_coord_of_mem_basicOpen c S hηW ((hSmem η hηW).1 hηC) hηf
  exact ⟨η, hηK, hη.symm.subset, _, hηf, hfu,
    ((ρ.latticeAmbient N k).left.basicOpen_le f).trans hWn,
    nonempty_linearEquiv_ext_supported_basicOpen (isAffineOpen_cellOpen Fw μ N) c
      (isQuasicoherent_of_isHolonomic (isHolonomic_of_isIntermediateExtension hA.2))
      E.nonempty_deltaEquiv hSi hpoly hf⟩

set_option maxHeartbeats 400000 in
-- the classes on the opens are compared by unfolding the modules of one dimension
include hG hμ hA he hi hU in
/-- **The restriction of a non-zero lowest class spans on an open.** -/
theorem exists_smul_restrict_eq
    {v : Ext.{u} (structureModuleOfDim (ρ.latticeAmbient N k) e) A i} (hv : v ≠ 0)
    (ω : (restrictDModules u).obj (structureModuleOfDim (ρ.latticeAmbient N k) e) ≅
      structureModuleOfDim U e)
    (z : Ext.{u} (structureModuleOfDim U e) ((restrictDModules u).obj A) i) :
    ∃ c : k, c • (Ext.mk₀ ω.inv).comp (v.mapExactFunctor (restrictDModules u)) (zero_add i) =
      z := by
  have := hG.1
  have hA₀ := fun x => isZero_stalkAb_of_notMem_schubertVariety hG P ρ hμ hA (x := x)
  by_cases hmeet : (Set.range u.left ∩ ρ.schubertVariety P N μ).Nonempty
  swap
  · have h0 : IsZeroOn A u.left.opensRange := LanglandsSatake.isZeroOn_of_isZero_stalkAb
      fun x hx => hA₀ x fun h => hmeet ⟨x, hx, h⟩
    have hz : IsZero ((restrictDModules u).obj A) :=
      (isZero_restrictDModules_iff u A).2 fun W hW s => (h0 W hW).elim _ _
    refine ⟨0, ?_⟩
    rw [zero_smul, ← Ext.comp_mk₀_id z, hz.eq_of_src (𝟙 _) 0, Ext.mk₀_zero, Ext.comp_zero]
  obtain ⟨d, hd⟩ := exists_nat_twoRho P hG hμ
  obtain ⟨η, hηK, hKη, D, hηD, hDu, hle, hline⟩ := exists_open_line hG P ρ hμ hA he hi u hmeet
  obtain ⟨η', hη'⟩ := hDu hηD
  have hdim := ρ.topologicalKrullDim_schubertVariety_le hG P hμ
    ((ρ.schubertPoints_nonempty_iff P).2 hA.1) hd
  -- the class is seen
  have hv' : v.mapExactFunctor (restrictDModules u) ≠ 0 := fun h => hv <|
    ext_eq_zero_of_generic u (isHolonomic_of_isIntermediateExtension hA.2) isClosed_closure
      hA₀ hηK hKη hdim he ⟨η', hη'⟩ (by omega) v h
  let O := sectionsSupportedIn (structureModule (ρ.latticeAmbient N k)) D
  let g : (restrictDModules u).obj O ⟶ structureModuleOfDim U e :=
    (restrictDModules u).map (sectionsSupportedInOfLE (structureModule _) hle) ≫ ω.hom
  -- a class vanishing there is zero
  have hg : ∀ x ∈ u.left ⁻¹ᵁ D,
      IsIso ((SheafOfModules.stalkAb (differentialOperatorSheaf U) x).map g) := fun x hx => by
    have := isIso_stalkAb_sectionsSupportedInι (structureModule (ρ.latticeAmbient N k))
      (U := D) hx
    have := isIso_stalkAb_sectionsSupportedInι (structureModule (ρ.latticeAmbient N k))
      (hle hx)
    have h₁ := isIso_stalkAb_restrictDModules_map u
      (sectionsSupportedInOfLE (structureModule _) hle) (v := x)
      (IsIso.of_isIso_fac_right (((SheafOfModules.stalkAb _ _).map_comp _ _).symm.trans
        (congrArg (SheafOfModules.stalkAb _ _).map (sectionsSupportedInOfLE_ι _ hle))))
    simp only [g, Functor.map_comp]
    infer_instance
  have hinj : ∀ y : Ext.{u} (structureModuleOfDim U e) ((restrictDModules u).obj A) i,
      (Ext.mk₀ g).comp y (zero_add i) = 0 → y = 0 := by
    refine ext_eq_zero_of_comp_eq_zero
      (isHolonomicDModule_restrict_intersectionCohomology P ρ hA u)
      (K := u.left ⁻¹' ρ.schubertVariety P N μ) (isClosed_closure.preimage u.left.continuous)
      (fun x hx => isZero_stalkAb_restrictDModules u A (hA₀ _ hx))
      (η := η') (show u.left η' ∈ _ from hη'.symm ▸ hηK) (fun x hx => ?_)
      (((u.left.isOpenEmbedding.restrictPreimage _).isEmbedding.isInducing.topologicalKrullDim_le
        ).trans hdim) (fun x _ => hU ▸ trivial) (D := u.left ⁻¹ᵁ D)
      (show u.left η' ∈ D from hη'.symm ▸ hηD) g hg (by omega)
    rw [u.left.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image, Set.image_singleton,
      hη']
    exact hKη hx
  -- there is one line there
  have := linear_restrictDModules (k := k) u
  exact exists_smul_eq_of_line (restrictDModules u) (T := structureModuleOfDim _ e)
    (sectionsSupportedInOfLE (structureModule _) hle) ω hv' hinj
    (bijective_mapExtAddHom_restrictDModules u O (fun x hx =>
      isZero_stalkAb_sectionsSupportedIn _ fun h => hx (hDu h)) A i).2 hline z

end Line

variable {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {P : Pinning k H X} {Pd : Pinning k Hd (Module.Dual ℤ X)} (hG : IsReductive k H)
  (hGd : IsReductive k Hd) (hdual : P.IsDual Pd) {ρ : MatrixRealisation k H}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)}
  (hγ : ∀ n, IsFundamentalClass (γ n))
  {c : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient n k))
    (structureModule (ρ.latticeAmbient n k)) 2}
  (hc : ρ.CommutesWithCup γ c) [MonoidalCategory (ρ.SatakeCategory P.toBorelTorus)]
  [SymmetricCategory (ρ.SatakeCategory P.toBorelTorus)]
  [(ρ.cohomology P.toBorelTorus γ).Braided]
  {wt : (ρ.cohomology P.toBorelTorus γ).Grading (X →+ ℤ)}
  (hwt : ∀ A l, wt.part A l = ρ.closureWeightPart P.toBorelTorus γ A l)
  {S : FDComod k Hd ⥤ ρ.SatakeCategory P.toBorelTorus} [S.Braided]
  {β : S ⋙ ρ.cohomology P.toBorelTorus γ ≅ FDComod.forgetModule}
  (hS : IsPinnedEquivalence (ρ.cohomology P.toBorelTorus γ)
    (fun A (l : Module.Dual ℤ X) => wt.part A l.toAddMonoidHom)
    (ρ.classCupMap P.toBorelTorus hc) Pd.torus Pd.principalNilpotent S β)

include hG hGd hdual hγ hwt hS in
/-- **The lowest class on an open holding a stratum of a quasi-minuscule Schubert variety**: on
every open of dimension `e` there is a spanning class of lowest degree, which reaches on the
stratum, where the extensions have one parity. -/
theorem exists_lowest_class_open {θ : X →+ ℤ} (hθ : P.IsDominant θ)
    (h0 : θ ≠ 0) (hcone : P.DominanceLE 0 θ)
    (hmin : ∀ l, P.IsDominant l → P.DominanceLE l θ → l = 0 ∨ l = θ) {N : ℕ}
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hA : ρ.IsIntersectionCohomology P.toBorelTorus N θ A) {e : ℕ}
    (he : ρ.schubertVariety P.toBorelTorus N θ ⊆ dimensionLocus (ρ.latticeAmbient N k) e) :
    ∃ i : ℕ, (i : ℤ) + θ P.twoRho = e ∧
    ∃ (_ : Finite {l : X →+ ℤ // ρ.IsBounded N (P.loopPoint l)})
      (_ : PartialOrder {l : X →+ ℤ // ρ.IsBounded N (P.loopPoint l)})
      (S : Strata (ρ.latticeAmbient N k).left.toPresheafedSpace.carrier
        {l : X →+ ℤ // ρ.IsBounded N (P.loopPoint l)})
      (T : LowerSet {l : X →+ ℤ // ρ.IsBounded N (P.loopPoint l)}),
      S.closedUnion T = ρ.schubertVariety P.toBorelTorus N θ ∧
      (∀ a, a ∈ T ↔ P.grassmannianPoint a.1 ∈
        @closure _ (zariskiTopologyPoints (loopQuotient k H)) (P.arcOrbit θ)) ∧
      (∃ (ι : Type u) (_ : Finite ι) (D : CellDatum k H ι X (X →+ ℤ)) (b : D.P.Base)
        (F : RootDecomposition P.toBorelTorus.torus D.P) (_ : D.P.IsReduced),
        (∀ x l, D.P.toLinearMap x l = l x) ∧ D.torus = P.toBorelTorus.torus ∧
        D.root = F.rootCurve ∧
        ∀ a, S.stratum a ∩ closedPoints (ρ.latticeAmbient N k).left = ρ.levelPoints N
          (loopQuotientPoint k H (CommAlgCat.of k k) '' (D.iwahoriDatum b).cell a.1)) ∧
      ∀ a ∈ T, ∀ {U : Over (Spec (CommRingCat.of k))} [Smooth U.hom] [QuasiCompact U.hom]
        [IsSeparated U.hom] (u : U ⟶ ρ.latticeAmbient N k) [IsOpenImmersion u.left],
        dimensionLocus U e = ⊤ → S.stratum a ⊆ Set.range u.left →
        ∃ α : Ext.{u} (structureModuleOfDim U e) ((restrictDModules u).obj A) i,
          (∀ z, ∃ c : k, c • α = z) ∧
          (∀ q < i, Subsingleton
            (Ext.{u} (structureModuleOfDim U e) ((restrictDModules u).obj A) q)) ∧
          Reaches ((S.isLocallyClosed a).preimage u.left.continuous) α
            (structureModuleOfDim U e) ∧
          (∀ q, Odd (q + i) → Subsingleton (Ext.{u}
            ((zeroExtension ((S.isLocallyClosed a).preimage u.left.continuous)).obj
              ((restrictDModules u).obj A)) (structureModuleOfDim U e) q)) ∧
          ∀ q < i, Subsingleton (Ext.{u}
            ((zeroExtension ((S.isLocallyClosed a).preimage u.left.continuous)).obj
              (structureModuleOfDim U e)) (structureModuleOfDim U e) q) := by
  obtain ⟨i, hi, -, v, hv, -⟩ := exists_lowest_ext hG P.toBorelTorus ρ hθ hA he
  obtain ⟨hfin, o, S', T, hT, hmem, hiw, -, hstr⟩ := exists_reaches_strata_of_isPinnedEquivalence
    hG hGd hdual hγ hc hwt hS hθ h0 hcone hmin hA hi v hv he
  refine ⟨i, hi, hfin, o, S', T, hT, hmem, hiw, fun a ha U _ _ _ u _ hU hau => ?_⟩
  obtain ⟨ω⟩ := nonempty_restrict_structureModuleOfDim_iso_of_top u hU
  refine ⟨_, exists_smul_restrict_eq hG P.toBorelTorus ρ hθ hA he hi u hU hv ω,
    fun q hq => subsingleton_ext_open_of_lt hG P.toBorelTorus ρ hθ hA hi u hU hq,
    reaches_restrict u _ hau ω ω (hstr a ha).2,
    fun q hq => subsingleton_ext_restrict u _ hau ω ((hstr a ha).1 q hq), fun q hq => ?_⟩
  have : Algebra.Smooth k H := hG.1
  have : IsLocallyNoetherian (ρ.latticeAmbient N k).left :=
    LocallyOfFiniteType.isLocallyNoetherian (ρ.latticeAmbient N k).hom
  have : CompactSpace (ρ.latticeAmbient N k).left :=
    QuasiCompact.compactSpace_of_compactSpace (ρ.latticeAmbient N k).hom
  have : IsNoetherian (ρ.latticeAmbient N k).left := { }
  obtain ⟨d', hd⟩ := exists_nat_twoRho P.toBorelTorus hG hθ
  have hsub : S'.stratum a ⊆ ρ.schubertVariety P.toBorelTorus N θ :=
    fun x hx => hT ▸ S'.mem_closedUnion.2 ⟨a, ha, hx⟩
  exact subsingleton_ext_restrict_of_iso u (S'.isLocallyClosed a) hau ω ω
    (subsingleton_ext_structureModuleOfDim_of_topologicalKrullDim_le (S'.isLocallyClosed a)
      (hsub.trans he)
      ((topologicalKrullDim_mono hsub).trans (ρ.topologicalKrullDim_schubertVariety_le hG
        P.toBorelTorus hθ ((ρ.schubertPoints_nonempty_iff _).2 hA.1) hd)) (by omega))

end SatakePackage.SatakeTheory

end
