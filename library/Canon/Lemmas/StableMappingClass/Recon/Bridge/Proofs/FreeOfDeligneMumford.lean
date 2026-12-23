/-
The classes kappa and psi generate freely on smooth curves in large genus.
-/
import Canon.Lemmas.StableMappingClass.Kappa.Proofs.NonVanishing
import Canon.Lemmas.StableMappingClass.Recon.Bridge.Proofs.BaseValue
import Canon.Lemmas.StableMappingClass.Recon.Bridge.Proofs.ClosedPointClass
import Canon.Lemmas.StableMappingClass.Recon.Bridge.Proofs.FramedMarks
import Canon.Lemmas.StableMappingClass.Recon.Bridge.Proofs.FramedPsi
import Canon.Lemmas.StableMappingClass.Recon.Bridge.Proofs.MarkedSubsurface
import Canon.Lemmas.StableMappingClass.Recon.Bridge.Proofs.ModelSurface
import Canon.Lemmas.StableMappingClass.Recon.Bridge.SmoothLocus
import Canon.Lemmas.StableMappingClass.Recon.Bundle.Proofs.Aspherical
import Canon.Lemmas.StableMappingClass.Recon.Bundle.Proofs.Models
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.SectionLaws
import Canon.Lemmas.StableMappingClass.Recon.Framed.Action
import Canon.Lemmas.StableMappingClass.Recon.Framed.Forget
import Canon.Lemmas.StableMappingClass.Recon.Framed.Torus
import Canon.Lemmas.StableMappingClass.Recon.Gysin.Smooth
import Canon.Lemmas.StableMappingClass.Recon.Structures.EveryCurve
import Canon.Lemmas.StableMappingClass.Recon.Structures.Proofs.Injectivity
import Canon.Lemmas.StableMappingClass.Recon.Structures.Proofs.LiftValue

/-!
# Free generation in large genus

On the orbits of families of metrics of a model capped surface the class `ψ` of the moving point
is a non-zero multiple of the Euler class and the classes `κ` are non-zero multiples of those of
the group, which are free in the stable range.  So the classes `κ` generate freely on framed
curves, and the torus quotients over the smooth curves make the classes `κ` and `ψ` generate
freely there, for every number of marks and in every degree once the genus is large.

## Main results

* `StableMappingClass.Recon.exists_isFreeUpTo_of_isDeligneMumford`.
-/

open CategoryTheory Opposite Set Filter Topology Function HigherBord AlgebraicTopology
open ModuliIntersectionData StableMappingClass.Classifying StableMappingClass.Moduli
open Surface.Johnson (wordStabilizer)
open StableMappingClass.Kappa (SurfaceBundle pointedGroup pointedAct pointedProj bundleEuler
  wordTwist)
open scoped Manifold ContDiff Simplicial

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}}

/-- The smooth curves with marks are path connected. -/
theorem SmoothModel.pathConnectedSpace_smooth (E : SmoothModel M) {g n : ℕ}
    (h : 3 ≤ 2 * g + n) :
    PathConnectedSpace ((M.toModularGluingData.boundary g n)ᶜ : Set (M.space g n)) := by
  refine isPathConnected_iff_pathConnectedSpace.1 ?_
  convert (isPathConnected_compl_compactificationDivisor (G := g) (n := n) h).image
    (E.equiv g n).symm.continuous using 1
  ext x
  rw [Homeomorph.image_symm, mem_preimage, mem_compl_iff, mem_compl_iff,
    notMem_compactificationDivisor_iff]
  constructor
  · intro hx
    obtain ⟨C, hC, hxC⟩ := E.exists_smooth_eq hx
    exact ⟨C, hC, hxC.symm⟩
  · rintro ⟨C, hC, hxC⟩ hx
    exact E.symm_notMem hC (by rwa [hxC, Homeomorph.symm_apply_apply])

/-- The smooth curve of a framed curve. -/
private def smoothForget {g n : ℕ} (hc : Continuous (FramedModuli.forget (g := g) (n := n))) :
    C(FramedModuli g n,
      {x : StableNodalCurve.Moduli g n // ∃ C, C.nodes = 0 ∧ StableNodalCurve.Moduli.mk C = x}) :=
  ⟨fun a => ⟨a.forget, Quotient.inductionOn a fun X => ⟨_, X.nodes_eq, rfl⟩⟩, hc.subtype_mk _⟩

variable (E : SmoothModel M)

/-- **The classes `κ` generate freely on framed curves with marks**, given their classes on the
orbits of the model. -/
theorem SmoothModel.isFreelyGeneratedAt_framedKappa_of_modelSurface (hM : M.IsDeligneMumford)
    (hF : PsiGluingFacts M) (hG : ForgetFacts M)
    (hf : ∀ (g n : ℕ) (h : 2 < 2 * g + n) (x : M.space g (n + 1)),
      E.equiv g n (M.forget h x) = forgetClass h (E.equiv g (n + 1) x))
    {g m q : ℕ} (hg : 2 ≤ g) (hq : 3 * q + 3 ≤ g) (D : ModelSurface g)
    (hm : 1 ≤ 0 + m)
    (hc : Continuous (FramedModuli.forget (g := g) (n := 0 + m)))
    (hψ : ∀ i, singularCohomologyB.map ℂ ℂ 2 (E.framedProj hc) (smoothPsi M g (0 + m) i) = 0)
    {Y₀ : Type} [TopologicalSpace Y₀] (a₀ : Y₀ ≃ₜ M.space g 0)
    {fQ : metricOrbits D.orientation D.capping D.isMetricFamilyOn_metric ⟶
      barSSet (Surface.Mod D.orientation (∅ : Set D.bordered))}
    (hfQ : (metricAction D.capping D.isMetricFamilyOn_metric D.preserves_capping
      D.nonempty_compl_range).freeQuotient.IsClassifying fQ)
    (hbQ : ∀ n, Bijective (cohomologyMap ℂ (fQ ≫ barMap D.modEquiv.toMonoidHom) n))
    (u : (j : ℕ) → groupCohomology (Rep.trivial ℚ (wordStabilizer g) ℚ) (2 * (j + 1)))
    (hu : Bijective fun P :
        MvPolynomial.weightedHomogeneousSubmodule ℚ (fun j => 2 * (j + 1)) q =>
      DirectSum.component ℚ ℕ (StableMappingClass.Graded ℚ (wordStabilizer g)) q
        (StableMappingClass.Graded.evenEval u P.1))
    (hbase : ∀ j, kappaWeight j ≤ q → ∃ t : ℂ, t ≠ 0 ∧ groupClass hbQ
        (baseSpaceMap E.equiv D.capping (o' := QuantumRep.closedModelOrientation g)
          D.isMetricFamilyOn_metric D.preserves_capping D.nonempty_compl_range
          (genus_closedModel g) hg a₀) (2 * j + 2)
        (cohomologyRingTransport ℂ (a₀ : C(Y₀, M.space g 0)) (kappaClass M (j + 1) g 0)) =
      t • complexClass (u j)) :
    IsFreelyGeneratedAt ℂ kappaWeight even_kappaWeight
      (fun i => singularCohomologyB.map ℂ ℂ (kappaWeight i) (E.framedProj hc)
        (smoothKappa M g (0 + m) i)) q := by
  obtain ⟨S, _, _, _, _, _, o, κ, e, hS, hκ, hes, hei, heo, hd, he⟩ :=
    exists_markedSubsurface D hm
  have := small_moduli (g := g) (n := 0 + m) (by omega)
  have := FramedModuli.small (g := g) (n := 0 + m)
  have hst : 3 ≤ 2 * g + (0 + m) := by omega
  let a : FramedModuli g (0 + m) ≃ₜ Shrink.{0} (FramedModuli g (0 + m)) := Shrink.homeomorph.{0} _
  have hcont := fun (l : ℕ) (g' : _ → ExtSimplex l → PlaneForm)
      (hg' : (metricClass D.metric).good l g') =>
    continuous_orbitPoint (o' := QuantumRep.closedModelOrientation g)
      (hgen := genus_closedModel g) (hst := hst) κ hg'
  exact SmoothModel.isFreelyGeneratedAt_framedKappa E hf hes hei heo hd κ D.capping he
    D.isMetricFamilyOn_metric hκ D.preserves_capping D.nonempty_compl_range (genus_closedModel g)
    hg hst a hcont a₀ hc hM hF hG hψ hS hm D.isOfType hq
    (fun hb => injective_groupClass_orbitsToSing D.isMetricFamilyOn_metric hκ
      (genus_closedModel g) hst a hcont (by omega) (isOfType_closedModel g) hb q)
    D.modEquiv hfQ hbQ u hu hbase

/-- **The classes `κ` and `ψ` generate freely on smooth curves of large genus.** -/
theorem isFreeUpTo_of_isDeligneMumford (hM : M.IsDeligneMumford) (hF : PsiGluingFacts M)
    (hG : ForgetFacts M) (hB : GluingBaseChange M) {g k K : ℕ} (hg : 9 ≤ g)
    (hK : 3 * K + 3 ≤ g) :
    IsFreeUpTo M g (k + 1) K := by
  obtain ⟨E, hr, hs, hn, hf⟩ := exists_smoothModel hM
  have hg₂ : 2 ≤ g := by omega
  have hgen := genus_closedModel g
  obtain ⟨D⟩ := nonempty_modelSurface hg₂
  have hX := isOfType_closedModel g
  have := hX.pathConnectedSpace
  obtain ⟨Y₀, _, -, -, a₀, -⟩ := exists_smallCopy hM (g := g) (n := 0) (by omega) (by omega)
  obtain ⟨Y₁, _, -, -, a₁, -⟩ := exists_smallCopy hM (g := g) (n := 1) (by omega) (by omega)
  have hXP := trivialFibrations_pathCover_of_closed hX (by omega : 1 ≤ g) D.point
  obtain ⟨_, eC, _, fQ, fC, _, ⟨hfQ, hfC, -⟩, hbij, ⟨hCsq, -⟩, -, -, -, hval⟩ :=
    exists_models D.capping D.injective_circle D.range_circle D.disc_circle D.marking
      D.marking_circle D.path D.isMetricFamilyOn_metric D.preserves_capping
      D.nonempty_compl_range D.point_notMem D.isPointedExtensionHom D.circle_one_mem_boundary
      D.path_mem D.modEquiv ℂ D.fillsDiffeoFamilies hXP
      (trivialFibrations_pathCover_of_bordered D.orientation D.circle_one_mem_boundary D.isOfType _)
      D.modEquiv_eq
  obtain ⟨ν, hν⟩ := exists_marking_of_eC D.capping D.isMetricFamilyOn_metric D.preserves_capping
    D.nonempty_compl_range D.point_notMem D.isPointedExtensionHom D.injective_circle
    D.range_circle D.disc_circle D.marking D.marking_circle D.path D.modEquiv eC
    fun w φ => (hval w φ).1
  have hCr : SemidirectProduct.rightHom.comp eC.toMonoidHom =
      D.modEquiv.toMonoidHom.comp SemidirectProduct.rightHom :=
    MonoidHom.ext fun x => congrArg (fun y : SurfaceBundle _ => y.right) (hν x.left x.right)
  have hT : Closing.TwistKernel g := twistKernel hg₂
  obtain ⟨ψ, hψ⟩ := Kappa.exists_twistClass hg₂
  -- the class of the moving point
  obtain ⟨c, hc, hclosed⟩ := exists_groupClass_cappedSpaceMap_eq_smul_complexEuler D.capping
    D.isMetricFamilyOn_metric D.preserves_capping D.nonempty_compl_range D.point_notMem
    D.isPointedExtensionHom hM hF hG hB hr hf hs hn hX hgen hg₂ D.isOfType D.injective_circle
    D.range_circle D.disc_circle D.marking D.marking_circle D.circle_one_mem_boundary D.path
    D.path_mem D.injective_marks a₁ hT hψ D.modEquiv D.modEquiv_eq eC (fun w φ => (hval w φ).1)
    hfQ (hbij 2).1.1 hfC fun n => (hbij n).2.1
  -- the classes of the base
  obtain ⟨κ, hspec, hadd, hstab, hne⟩ := Kappa.exists_nonvanishing_kappaFamily
  have hbase : ∀ j, kappaWeight j ≤ K → ∃ t : ℂ, t ≠ 0 ∧ groupClass (fun n => (hbij n).1)
      (baseSpaceMap E.equiv D.capping (o' := QuantumRep.closedModelOrientation g)
        D.isMetricFamilyOn_metric D.preserves_capping D.nonempty_compl_range hgen hg₂ a₀)
      (2 * j + 2)
      (cohomologyRingTransport ℂ (a₀ : C(Y₀, M.space g 0)) (kappaClass M (j + 1) g 0)) =
      t • complexClass (κ g j) := fun j hj => by
    have hj' : 6 * (j + 1) + 3 ≤ g := by
      simp only [kappaWeight] at hj
      omega
    obtain ⟨Q, hQ⟩ := (Kappa.existsUnique_closedKappa hg₂ hT hψ (j + 1)).exists
    rw [hspec g hg₂ j ψ Q hψ hQ]
    exact (exists_groupClass_baseSpaceMap_kappaClass_eq_smul D.capping D.isMetricFamilyOn_metric
      D.preserves_capping D.nonempty_compl_range D.point_notMem D.isPointedExtensionHom hM hG hj'
      hgen D.fillsDiffeoFamilies hXP D.injective_marks D.marks_notMem E.equiv hr hf a₀ a₁ hfQ
      hfC ν D.modEquiv eC hCr (fun n => (hbij n).1) (fun n => (hbij n).2.1) hCsq hT hψ hc
      hclosed hQ).2
  -- the classes psi
  have hsm : ∀ C : StableNodalCurve g 1, C.nodes = 0 →
      StableNodalCurve.Moduli.mk C ∈ offBoundary E.equiv g 1 :=
    fun C hC => symm_mk_notMem_boundary M E.equiv hr hs hn hC
  have hψne : smoothPsi M g 1 0 ≠ 0 := smoothPsi_ne_zero D.isMetricFamilyOn_metric
    D.preserves_capping D.nonempty_compl_range D.point_notMem D.isPointedExtensionHom E.equiv hsm
    hgen hg a₁ hT hψ (fun n => (hbij n).2.1) hc hclosed
  have := small_moduli (g := g) (n := 1) (by omega)
  have := FramedModuli.small (g := g) (n := 1)
  let a : FramedModuli g 1 ≃ₜ Shrink.{0} (FramedModuli g 1) := Shrink.homeomorph.{0} _
  have hst : 3 ≤ 2 * g + 1 := by omega
  have hcont := fun (l : ℕ) (g' : _ → ExtSimplex l → PlaneForm)
      (hg' : (metricClass D.metric).good l g') =>
    continuous_orbitPoint (o' := QuantumRep.closedModelOrientation g) (hgen := hgen) (hst := hst)
      D.capping hg'
  have hc₁ : Continuous (FramedModuli.forget (g := g) (n := 1)) := FramedModuli.continuous_forget
  have hψ0 : singularCohomologyB.map ℂ ℂ 2 (E.framedProj hc₁) (smoothPsi M g 1 0) = 0 :=
    E.map_framedProj_smoothPsi_eq_zero D.isMetricFamilyOn_metric D.preserves_capping hM hr hs hn
      hgen hst hc₁ a hcont (injective_cohomologyMap_orbitsToSing D.isMetricFamilyOn_metric
        D.preserves_capping hgen hst a hcont zero_lt_one hX 2)
  -- the laws of forgetting
  obtain ⟨pt⟩ := nonempty_space_zero_three hM
  have := subsingleton_space_zero_three hM
  have hforget : ∀ g n (h : 2 < 2 * g + n) (x : M.space g (n + 1)),
      x ∉ M.toModularGluingData.boundary g (n + 1) →
        M.forget h x ∉ M.toModularGluingData.boundary g n :=
    fun _ _ h _ hx => forget_notMem_boundary hM h hx
  have hrelabel : ∀ g n (σ : Equiv.Perm (Fin n)) (x : M.space g n),
      x ∉ M.toModularGluingData.boundary g n →
        M.relabel (g := g) σ x ∉ M.toModularGluingData.boundary g n :=
    fun _ _ σ _ hx => relabel_notMem_boundary σ hx
  have hpsi : ∀ g n (h : 2 < 2 * g + n) (a : Fin n),
      ComplexCohomology.pullback (smoothInclusion M g (n + 1))
          (ComplexCohomology.pullback (M.forget h) (M.psiClass a)) =
        ComplexCohomology.pullback (smoothInclusion M g (n + 1)) (M.psiClass a.castSucc) :=
    fun _ _ h a => pullback_forget_psiClass hM hG pt
      (fun _ _ hs i _ hD => pullback_smoothInclusion_sectionClass hM hs i pt hD) h a
  -- the classes kappa on framed curves with marks
  have hκ : ∀ n, 1 ≤ n → ∀ hc : Continuous (FramedModuli.forget (g := g) (n := n)),
      (∀ i, singularCohomologyB.map ℂ ℂ 2 (E.framedProj hc) (smoothPsi M g n i) = 0) →
      ∀ q ≤ K, IsFreelyGeneratedAt ℂ kappaWeight even_kappaWeight
        (fun i => singularCohomologyB.map ℂ ℂ (kappaWeight i) (E.framedProj hc)
          (smoothKappa M g n i)) q := fun n => by
    rw [← Nat.zero_add n]
    exact fun hm hc hψ' q hq => E.isFreelyGeneratedAt_framedKappa_of_modelSurface hM hF hG hf hg₂
      (by omega) D hm hc hψ' a₀ hfQ (fun n => (hbij n).1) (κ g)
      (bijective_evenEval_kappa κ hadd hstab hne (by omega)) fun j hj => hbase j (hj.trans hq)
  have hg₁ : 1 ≤ g := by omega
  have hc' : Continuous (FramedModuli.forget (g := g) (n := k + 1)) :=
    FramedModuli.continuous_forget
  have := E.pathConnectedSpace_smooth (g := g) (n := 1) hst
  exact E.isFreelyGeneratedAt hforget hrelabel hg₁ k
    (E.isTorusQuotient_framedProj hc' (p := smoothForget hc') (fun _ => rfl)
      (isTorusQuotient_forget k.succ_pos (by omega) _ fun _ => rfl))
    (E.isTorusQuotient_framedProj hc₁ (p := smoothForget hc₁) (fun _ => rfl)
      (isTorusQuotient_forget zero_lt_one (by omega) _ fun _ => rfl))
    hpsi hF hψ0 hψne (hκ _ (by omega) hc' fun i =>
      E.map_framedProj_smoothPsi_eq_zero_marks hM hF hrelabel hpsi hg₁ hc' hψ0 i)

/-- **Freeness in large genus.** -/
theorem exists_isFreeUpTo_of_isDeligneMumford (hM : M.IsDeligneMumford) (hF : PsiGluingFacts M)
    (hG : ForgetFacts M) (hB : GluingBaseChange M) (j : ℕ) :
    ∃ G₀, ∀ G, G₀ ≤ G → ∀ m, 1 ≤ m → IsFreeUpTo M G m j :=
  ⟨3 * j + 9, fun G hG' m hm => by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact isFreeUpTo_of_isDeligneMumford hM hF hG hB (by omega) (by omega)⟩

end StableMappingClass.Recon
