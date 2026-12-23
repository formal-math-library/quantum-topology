/-
The class of the kappa classes on the orbits of families of metrics.
-/
import Canon.Lemmas.StableMappingClass.Recon.Automorphisms
import Canon.Lemmas.StableMappingClass.Recon.Bridge.KappaModuli
import Canon.Lemmas.StableMappingClass.Recon.Bridge.Proofs.SpaceMaps
import Canon.Lemmas.StableMappingClass.Recon.Bundle.Proofs.MarkedModuliMap
import Canon.Lemmas.StableMappingClass.Recon.Bundle.Proofs.TotalFibration
import Canon.Lemmas.StableMappingClass.Recon.Comparison.ForgetPushforward
import Canon.Lemmas.StableMappingClass.Recon.Comparison.Proofs.ForgetSurface
import Canon.Lemmas.StableMappingClass.Recon.Euler.Proofs.ComplexTransfer
import Canon.Lemmas.StableMappingClass.Recon.Gysin.Transport
import Canon.Lemmas.StableMappingClass.UpperBound.GroupSide

/-!
# The class of `κ` on the base

The bundle of a moving point lifts to the curves with so many fixed marks in the cap that they
have no automorphisms, where forgetting the point is a surface fibration and integration along
the fibres is push-forward.  So when the class `ψ` of the moving point is a non-zero multiple of
the Euler class, the class of `κ` of the curves without points on the orbits of families of
metrics is a non-zero multiple of the kappa class of the stabiliser.

## Main results

* `StableMappingClass.Recon.exists_groupClass_baseSpaceMap_kappaClass_eq_smul`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Set Function HigherBord
open AlgebraicTopology ModuliIntersectionData
open groupCohomology (iCocycles π)
open StableMappingClass.Classifying StableMappingClass.Moduli StableMappingClass.FibreTransfer
open Surface (surfaceGroup)
open Surface.Johnson (wordStabilizer)
open StableMappingClass.Kappa (SurfaceBundle bundleEuler pointedGroup pointedAct pointedProj
  wordTwist)
open scoped Manifold ContDiff Simplicial

noncomputable section

namespace StableMappingClass.Recon

section Base

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S}
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace Plane X]
  [IsManifold (𝓡 2) ∞ X] [ConnectedSpace X] (κ : QuantumRep.Capping S X 1)
  {o' : Manifold.Orientation (𝓡 2) X} {g₀ : MetricField X}
  (hg₀ : ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P],
    IsMetricFamilyOn (univ : Set P) fun _ => g₀)
  (hκ : o.Preserves o' κ.map) (hne : (range κ.map)ᶜ.Nonempty)
  {p : X} (hp : p ∉ range κ.map)
  {cap : Surface.Mod o (∅ : Set S) →* Surface.Mod o' ({p} : Set X)}
  (hcap : IsPointedExtensionHom o o' p cap κ.map)

include hκ hne in
/-- The orbits of families of metrics are connected. -/
theorem subsingleton_π₀_metricOrbits (hfill : FillsDiffeoFamilies o)
    {fQ : metricOrbits o κ hg₀ ⟶ barSSet (Surface.Mod o (∅ : Set S))}
    (hfQ : (metricAction κ hg₀ hκ hne).freeQuotient.IsClassifying fQ) :
    Subsingleton (SSet.π₀ (metricOrbits o κ hg₀)) :=
  subsingleton_π₀_of_isHomologyInjectiveIn (k := ℂ) (isHomologyIso_of_trivialFibrations ℂ
    ((metricAction κ hg₀ hκ hne).freeQuotient.trivialFibrations_of_isClassifying
      ((metricAction κ hg₀ hκ hne).trivialFibrations_toUnit_kernelOrbits
        (trivialFibrations_toUnit_metricClass hg₀)
        (trivialFibrations_kernel_of_fills hfill _ rfl HEq.rfl)) hfQ)).isHomologyInjectiveIn
    (subsingleton_barSSet_zero _)

omit [CompactSpace X] in
/-- The bundle of the moving point is a surface fibration for a class of the bundle of closed
surfaces that detects the homology of degree two of the fibre. -/
theorem isSurfaceFibration_cappedPoint {g : ℕ} (hg : 2 ≤ g) [PathConnectedSpace X]
    (hX : SSet.trivialFibrations (toUnit (PathCover p)))
    {fC : (cappedPoint κ hg₀ hκ hne hp hcap).total ⟶
      barSSet (cappedPoint κ hg₀ hκ hne hp hcap).bundleGroup}
    (hfC : (cappedPoint κ hg₀ hκ hne hp hcap).lifted.freeQuotient.IsClassifying fC)
    (ν : FundamentalGroup X p ≃* surfaceGroup g)
    (E : Surface.Mod o (∅ : Set S) ≃* wordStabilizer g)
    (eC : (cappedPoint κ hg₀ hκ hne hp hcap).bundleGroup ≃*
      SurfaceBundle (Kappa.closedAction (MonoidHom.id (wordStabilizer g))))
    (hCr : SemidirectProduct.rightHom.comp eC.toMonoidHom =
      E.toMonoidHom.comp SemidirectProduct.rightHom)
    (eS : groupCohomology.cocycles
      (Rep.trivial ℂ (SurfaceBundle (Kappa.closedAction (MonoidHom.id (wordStabilizer g)))) ℂ) 2)
    (heS : ∃ z, fibreBoundary (SemidirectProduct.rightHom :
        SurfaceBundle (Kappa.closedAction (MonoidHom.id (wordStabilizer g))) →* _) 1 z = 0 ∧
      chainEval (iCocycles _ 2 eS) z ≠ 0) :
    IsSurfaceFibration (cappedPoint κ hg₀ hκ hne hp hcap).proj
      (SSet.pullCochain (fC ≫ barMap eC.toMonoidHom) (barCochain ℂ 2 (iCocycles _ 2 eS))) := by
  let P := cappedPoint κ hg₀ hκ hne hp hcap
  obtain ⟨z₀, hz₀, hz₀v⟩ := heS
  let εP : surfaceGroup g ≃* (SemidirectProduct.rightHom : P.bundleGroup →* _).ker :=
    (ν.symm.trans (MonoidHom.ofInjective SemidirectProduct.inl_injective)).trans
      (MulEquiv.subgroupCongr SemidirectProduct.range_inl_eq_ker_rightHom)
  obtain ⟨e₂P⟩ := nonempty_secondHomology_surfaceGroup ℂ (by omega : 1 ≤ g) εP
  let eP := pullCocycle eC.toMonoidHom eS
  have heP : ∃ z, fibreBoundary (SemidirectProduct.rightHom : P.bundleGroup →* _) 1 z = 0 ∧
      chainEval (iCocycles _ 2 eP) z ≠ 0 := by
    refine ⟨pushChain E.symm.toMonoidHom eC.symm.toMonoidHom 2 z₀, ?_, ?_⟩
    · rw [fibreBoundary_pushChain (p' := (SemidirectProduct.rightHom :
          SurfaceBundle (Kappa.closedAction (MonoidHom.id (wordStabilizer g))) →* _)) ?_, hz₀,
        map_zero]
      refine MonoidHom.ext fun y => E.injective ?_
      show E ((eC.symm y).right) = E (E.symm y.right)
      rw [E.apply_symm_apply]
      exact ((DFunLike.congr_fun hCr (eC.symm y)).symm.trans
        (congrArg SemidirectProduct.rightHom (eC.apply_symm_apply y)))
    · rw [chainEval_pushChain, iCocycles_pullCocycle]
      simpa [Function.comp_def] using hz₀v
  have hq := P.isSurfaceFibration_proj hX hfC
    (fun i hi => isZero_groupHomology_surfaceGroup ℂ (by omega : 1 ≤ g) εP _ hi) e₂P eP heP
  have e' : SSet.pullCochain fC (barCochain ℂ 2 (iCocycles _ 2 eP)) =
      SSet.pullCochain (fC ≫ barMap eC.toMonoidHom) (barCochain ℂ 2 (iCocycles _ 2 eS)) := by
    rw [iCocycles_pullCocycle]
    rfl
  rwa [e'] at hq

/-- **The class of `κ_(j+1)` on the orbits of families of metrics** is a non-zero multiple of the
kappa class of the stabiliser, when the class of the moving point is a non-zero multiple of the
Euler class. -/
theorem exists_groupClass_baseSpaceMap_kappaClass_eq_smul {M : ModuliIntersectionData.{1}}
    (hM : M.IsDeligneMumford) (hG : ForgetFacts M) {g j : ℕ} (hj : 6 * (j + 1) + 3 ≤ g)
    (hgen : Surface.genus X = g) [PathConnectedSpace X]
    (hfill : FillsDiffeoFamilies o) (hX : SSet.trivialFibrations (toUnit (PathCover p)))
    {marks : ℕ → X} (hmarks : Injective marks) (hoff : ∀ i, marks i ∉ range κ.map)
    (e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n)
    (hr : ∀ (g n : ℕ) (σ : Equiv.Perm (Fin n)) (x : M.space g n),
      e g n (M.relabel σ x) = relabelMap g σ (e g n x))
    (hf : ∀ (g n : ℕ) (h : 2 < 2 * g + n) (x : M.space g (n + 1)),
      e g n (M.forget h x) = forgetClass h (e g (n + 1) x))
    {Y₀ Y₁ : Type} [TopologicalSpace Y₀] [TopologicalSpace Y₁]
    (a₀ : Y₀ ≃ₜ M.space g 0) (a₁ : Y₁ ≃ₜ M.space g 1)
    {fQ : metricOrbits o κ hg₀ ⟶ barSSet (Surface.Mod o (∅ : Set S))}
    {fC : (cappedPoint κ hg₀ hκ hne hp hcap).total ⟶
      barSSet (cappedPoint κ hg₀ hκ hne hp hcap).bundleGroup}
    (hfQ : (metricAction κ hg₀ hκ hne).freeQuotient.IsClassifying fQ)
    (hfC : (cappedPoint κ hg₀ hκ hne hp hcap).lifted.freeQuotient.IsClassifying fC)
    (ν : FundamentalGroup X p ≃* surfaceGroup g)
    (E : Surface.Mod o (∅ : Set S) ≃* wordStabilizer g)
    (eC : (cappedPoint κ hg₀ hκ hne hp hcap).bundleGroup ≃*
      SurfaceBundle (Kappa.closedAction (MonoidHom.id (wordStabilizer g))))
    (hCr : SemidirectProduct.rightHom.comp eC.toMonoidHom =
      E.toMonoidHom.comp SemidirectProduct.rightHom)
    (hbQ : ∀ n, Bijective (cohomologyMap ℂ (fQ ≫ barMap E.toMonoidHom) n))
    (hbC : ∀ n, Bijective (cohomologyMap ℂ (fC ≫ barMap eC.toMonoidHom) n))
    (hsq : (fC ≫ barMap eC.toMonoidHom) ≫ barMap SemidirectProduct.rightHom =
      (cappedPoint κ hg₀ hκ hne hp hcap).proj ≫ fQ ≫ barMap E.toMonoidHom)
    (hT : Closing.TwistKernel g)
    {ψ : groupCohomology (Rep.trivial ℚ (pointedGroup g) ℚ) 2}
    (hψ : IsExtensionClass (pointedAct g).rangeRestrict (wordTwist g) ψ) {c : ℂ} (hc : c ≠ 0)
    (hclosed : groupClass hbC
        (cappedSpaceMap e κ hg₀ hκ hne hp hcap hgen (by omega : 2 ≤ g) a₁) 2
        (cohomologyRingTransport ℂ (a₁ : C(Y₁, M.space g 1)) (M.psiClass (0 : Fin 1))) =
      c • complexClass (bundleEuler hT ψ (Kappa.closedAction (MonoidHom.id _))))
    {K : groupCohomology (Rep.trivial ℚ (Closing.closedGroup g) ℚ) (2 * (j + 1))}
    (hK : IsKappaIntegral (pointedProj g) ψ g (j + 1) K) :
    let b := complexClass (groupCohomology.map (A := Rep.trivial ℚ (Closing.closedGroup g) ℚ)
      (B := Rep.trivial ℚ (wordStabilizer g) ℚ)
      ((pointedProj g).comp (pointedAct g).rangeRestrict) (𝟙 _) (2 * (j + 1)) K)
    b ≠ 0 ∧ ∃ t : ℂ, t ≠ 0 ∧ groupClass hbQ
        (baseSpaceMap e κ (o' := o') hg₀ hκ hne hgen (by omega : 2 ≤ g) a₀) (2 * j + 2)
        (cohomologyRingTransport ℂ (a₀ : C(Y₀, M.space g 0)) (kappaClass M (j + 1) g 0)) =
      t • b := by
  intro b₁
  have hg : 2 ≤ g := by omega
  let P := cappedPoint κ hg₀ hκ hne hp hcap
  obtain ⟨hvan, e₂, eS, T, b, heS, ⟨z₀, hz₀, hz₀v⟩, hv, hb, hb₀, hbK⟩ :=
    exists_complexFibreData hj hT hψ
  obtain rfl : b = b₁ := hbK K hK
  refine ⟨hb₀, ?_⟩
  have hq' := isSurfaceFibration_cappedPoint κ hg₀ hκ hne hp hcap hg hX hfC ν E eC hCr eS
    ⟨z₀, hz₀, hz₀v⟩
  have hπ₀ := subsingleton_π₀_metricOrbits κ hg₀ hκ hne hfill hfQ
  -- the curves with many marks
  obtain ⟨pt⟩ := nonempty_space_zero_three hM
  let J := 2 * g + 2
  have h₀ : 2 < 2 * g + 0 := by omega
  have h' : 2 < 2 * g + (0 + J + 1) := by omega
  have hst : 3 ≤ 2 * g + (0 + J + 1) := by omega
  let m₀ : Fin (0 + J + 1) → X := fun i => marks i
  have hm₀ : Injective m₀ := fun a b h => Fin.ext (hmarks h)
  have hm₀κ : ∀ i, m₀ i ∉ range κ.map := fun i => hoff i
  obtain ⟨Z, W, _, _, _, _, _, _, a, bW, q, ε, hcopy⟩ :=
    exists_isForgetCopy hM hG (m := 0 + J) h' (by omega)
  obtain ⟨-, hfibre, hqU⟩ := hcopy.isSurfaceFibration h' e hf
  let U₀ : Set (M.space g (0 + J + 1)) := e g _ ⁻¹' freeSmoothLocus g (0 + J + 1)
  let U : Set W := bW ⁻¹' U₀
  have hU : IsOpen U :=
    ((isOpen_freeSmoothLocus h').preimage (e g _).continuous).preimage bW.continuous
  have hU₀ : ∀ (g' : MetricField X) (hg' : IsMetric g'), (e g (0 + J + 1)).symm
      (StableNodalCurve.Moduli.mk (structCurve o' hg' hgen m₀ hm₀ hst)) ∈ U₀ := fun g' hg' => by
    rw [mem_preimage, Homeomorph.apply_symm_apply]
    exact ⟨_, rfl, (automorphisms_eq_bot_of_two_mul_add_two_lt _ rfl (by omega)).1, rfl⟩
  have hqb : ∀ z, M.forget h' (a z) = bW (q z) := fun z =>
    congrArg (fun F : C(Z, M.space g (0 + J + 1)) => F z) hcopy.comm
  let c₁ : (q ⁻¹' U : Set Z) ≃ₜ (M.forget h' ⁻¹' U₀ : Set (M.space g (0 + J + 2))) :=
    a.subtype fun z => by
      show bW (q z) ∈ U₀ ↔ M.forget h' (a z) ∈ U₀
      rw [hqb]
  let c₀ : U ≃ₜ U₀ := bW.subtype fun _ => Iff.rfl
  have hι : ∀ d x s (y : X), P.move d x (s, y) = extendedMotion κ d x (s, y) :=
    fun _ _ _ _ => rfl
  let gE := moduliMap κ hg₀ hκ hne P hι
    (isModulus_markedPointValue κ e hf hgen (e 0 3 pt) hm₀ hst h' hU₀ c₁ hm₀κ)
  let fB := orbitModuliMap κ hg₀ hκ hne (isModulus_markValue κ hne e hgen hm₀ hst hU₀ c₀ hm₀κ)
  have hsquare : gE ≫ restrictOver q U = P.proj ≫ fB := by
    rw [restrictOver, show q.restrictPreimage U = forgetRestrict h' c₁ c₀ from
      ContinuousMap.ext fun z =>
        Subtype.ext ((bW.symm_apply_apply _).symm.trans (congrArg bW.symm (hqb z.1).symm))]
    exact moduliMap_markedPoint_comp_forget κ hg₀ hκ hne P hι e hf hgen (e 0 3 pt) hm₀ hst h'
      hU₀ c₁ c₀ hm₀κ
  let ι : TopCat.toSSet.obj (TopCat.of (q ⁻¹' U : Set Z)) ⟶ TopCat.toSSet.obj (TopCat.of Z) :=
    TopCat.toSSet.map (TopCat.ofHom ((ContinuousMap.id Z).restrict (q ⁻¹' U)))
  let ι' : TopCat.toSSet.obj (TopCat.of U) ⟶ TopCat.toSSet.obj (TopCat.of W) :=
    TopCat.toSSet.map (TopCat.ofHom ((ContinuousMap.id W).restrict U))
  let fZ : C(Z, M.space g 1) := (forgetMiddle M h₀ (J + 1)).comp (a : C(Z, M.space g (0 + J + 2)))
  let fW : C(W, M.space g 0) := (M.forgetMany h₀ (J + 1)).comp (bW : C(W, M.space g (0 + J + 1)))
  let π₁ : C(Z, Y₁) := (a₁.symm : C(M.space g 1, Y₁)).comp fZ
  let π₀ : C(W, Y₀) := (a₀.symm : C(M.space g 0, Y₀)).comp fW
  have hψE : groupClass hbC (gE ≫ ι) 2 (cohomologyRingTransport ℂ fZ (M.psiClass (Fin.last 0))) =
      c • complexClass (bundleEuler hT ψ (Kappa.closedAction (MonoidHom.id _))) := by
    rw [show fZ = (a₁ : C(Y₁, M.space g 1)).comp π₁ from
        ContinuousMap.ext fun z => (a₁.apply_symm_apply _).symm,
      ← cohomologyRingTransport_cohomologyRingTransport, cohomologyRingTransport_eq_map,
      groupClass_pullback, ← hclosed]
    congr 2
    rw [Category.assoc, ← TopCat.toSSet.map_comp]
    refine moduliMap_map κ hg₀ hκ hne P hι _ _ (π₁.comp ((ContinuousMap.id Z).restrict (q ⁻¹' U)))
      fun g' hg' x => congrArg a₁.symm ?_
    show forgetMiddle M h₀ (J + 1) (a (c₁.symm _).1) = _
    rw [show a (c₁.symm _).1 = (c₁ (c₁.symm _)).1 from rfl, Homeomorph.apply_symm_apply]
    exact (forgetMiddle_pointClass hg' hgen e hr hf h₀ hm₀ hst (e 0 3 pt) x).trans
      (congrArg (e g 1).symm (mk_structCurve_congr hg' hgen _ _ _ fun i => by fin_cases i; rfl))
  obtain ⟨t, ht, hκt⟩ := exists_groupClass_kappaClass_eq_smul (M := M)
    (integralFacts_of_isDeligneMumford hM)
    (intersectionFacts_of_isDeligneMumford hM).eq_zero_of_integral_mul fZ fW
    SemidirectProduct.rightHom_surjective hvan e₂ eS ⟨z₀, hz₀, hz₀v⟩ hq' hsq hbC hbQ hπ₀ hv
    hb hb₀ (e' := singularCochainMap ℂ ℂ 2 ((ContinuousMap.id Z).restrict (q ⁻¹' U)) ε.1)
    (by
      show singularCoboundary ℂ _ ℂ 2 _ = 0
      rw [← singularCochainMap_singularCoboundary, ε.2, map_zero])
    hsquare ι ι'
    (fun φ β hφ hβ r' T' hT' => hcopy.integral_sub_mem_coboundaries_kappa (m := J + 1) hM hG h₀
      hU hfibre hqU hT' (j + 1) hφ hβ) hc hψE
  refine ⟨t, ht, (Eq.trans ?_ hκt)⟩
  rw [show fW = (a₀ : C(Y₀, M.space g 0)).comp π₀ from
      ContinuousMap.ext fun z => (a₀.apply_symm_apply _).symm,
    ← cohomologyRingTransport_cohomologyRingTransport, cohomologyRingTransport_eq_map,
    groupClass_pullback]
  congr 2
  rw [Category.assoc, ← TopCat.toSSet.map_comp]
  refine (orbitModuliMap_comp_map κ hg₀ hκ hne _ _ (π₀.comp ((ContinuousMap.id W).restrict U))
    fun g' hg' => congrArg a₀.symm ?_).symm
  show M.forgetMany h₀ (J + 1) (bW (c₀.symm _).1) = _
  rw [show bW (c₀.symm _).1 = (c₀ (c₀.symm _)).1 from rfl, Homeomorph.apply_symm_apply]
  exact (forgetMany_mk_structCurve hg' hgen e hf h₀ (J + 1) hm₀ (by omega)).trans
    (congrArg (e g 0).symm (mk_structCurve_congr hg' hgen _ _ _ fun i => i.elim0))

end Base

end StableMappingClass.Recon
