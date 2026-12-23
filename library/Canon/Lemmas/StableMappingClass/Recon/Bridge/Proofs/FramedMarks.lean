/-
The kappa classes generate freely on framed curves with several marks.
-/
import Canon.Lemmas.StableMappingClass.EarleEells.Proofs.Fills
import Canon.Lemmas.StableMappingClass.Holed.Proofs.GluingHomology
import Canon.Lemmas.StableMappingClass.Kappa.RationalDual
import Canon.Lemmas.StableMappingClass.Recon.Bridge.ForgetData
import Canon.Lemmas.StableMappingClass.Recon.Bridge.GroupClassMul
import Canon.Lemmas.StableMappingClass.Recon.Bridge.ManyMarks
import Canon.Lemmas.StableMappingClass.Recon.Bridge.MovingPointMarks
import Canon.Lemmas.StableMappingClass.Recon.Bridge.Proofs.KappaFree
import Canon.Lemmas.StableMappingClass.Recon.Bridge.Proofs.SpaceMaps
import Canon.Lemmas.StableMappingClass.Recon.Bridge.SimplicialClasses
import Canon.Lemmas.StableMappingClass.Recon.Gysin.SmoothTransport
import Canon.Lemmas.StableMappingClass.Recon.Structures.Proofs.Beta
import Canon.Lemmas.StableMappingClass.Recon.Structures.Proofs.OrbitsEmbedding

/-!
# Framed curves with several marks

On framed curves the classes `ψ` vanish, so the classes `κ` are pulled back from the curves
without marks.  A bordered surface with `n` circles in a surface with one makes the orbits of
families of metrics of the first map to those of the second, and both to the curves without marks
compatibly, and the homomorphism of mapping class groups is bijective in homology in the stable
range.  So the classes `κ` generate the cohomology of the framed curves with `n` marks freely
there, as they do for the group.

## Main results

* `StableMappingClass.Recon.SmoothModel.map_framedProj_smoothPsi_eq_zero_marks`: `ψ` vanishes.
* `StableMappingClass.Recon.SmoothModel.pullback_framedProj_kappaClass`: `κ` comes from no marks.
* `StableMappingClass.Recon.SmoothModel.isFreelyGeneratedAt_framedKappa`: free generation.
-/

open CategoryTheory Opposite Set Filter Topology Function HigherBord AlgebraicTopology DirectSum
open ModuliIntersectionData StableMappingClass.Classifying StableMappingClass.Moduli
open StableMappingClass.Graded (pull pullAt)
open Surface.Johnson (wordStabilizer)
open StableMappingClass.GroupStability (trivialMap)
open scoped Manifold ContDiff Simplicial

noncomputable section

namespace StableMappingClass.Recon

namespace SmoothModel

variable {M : ModuliIntersectionData.{1}} (E : SmoothModel M)

variable {g : ℕ}

/-- **The classes `ψ` vanish on framed curves** when the class of the only point does. -/
theorem map_framedProj_smoothPsi_eq_zero_marks (hM : M.IsDeligneMumford) (hF : PsiGluingFacts M)
    (hrelabel : ∀ g n (σ : Equiv.Perm (Fin n)) (x : M.space g n),
      x ∉ M.toModularGluingData.boundary g n →
        M.relabel (g := g) σ x ∉ M.toModularGluingData.boundary g n)
    (hpsi : ∀ g n (h : 2 < 2 * g + n) (a : Fin n),
      ComplexCohomology.pullback (smoothInclusion M g (n + 1))
          (ComplexCohomology.pullback (M.forget h) (M.psiClass a)) =
        ComplexCohomology.pullback (smoothInclusion M g (n + 1)) (M.psiClass a.castSucc))
    (hg : 1 ≤ g) {k : ℕ} (hc : Continuous (FramedModuli.forget (g := g) (n := k + 1)))
    {hc₁ : Continuous (FramedModuli.forget (g := g) (n := 1))}
    (hψ0 : singularCohomologyB.map ℂ ℂ 2 (E.framedProj hc₁) (smoothPsi M g 1 0) = 0)
    (a : Fin (k + 1)) :
    singularCohomologyB.map ℂ ℂ 2 (E.framedProj hc) (smoothPsi M g (k + 1) a) = 0 := by
  have hf : ∀ g n (h : 2 < 2 * g + n) (x : M.space g (n + 1)),
      x ∉ M.toModularGluingData.boundary g (n + 1) →
        M.forget h x ∉ M.toModularGluingData.boundary g n :=
    fun _ _ h _ hx => forget_notMem_boundary hM h hx
  have hsq : (markMap hf hrelabel hg a).comp (E.framedProj hc) = (E.framedProj hc₁).comp
      (FramedModuli.select (injective_of_subsingleton fun _ : Fin 1 => a) (by omega)) :=
    ContinuousMap.ext fun x => E.markMap_framedProj hf hrelabel hg hc hc₁ a x
  rw [← map_markMap_smoothPsi hf hrelabel hpsi hF hg a, ← LinearMap.comp_apply,
    ← singularCohomologyB.map_comp, hsq, singularCohomologyB.map_comp, LinearMap.comp_apply, hψ0,
    map_zero]

/-- The map forgetting the framing and all marks. -/
def framedToBase {m : ℕ} (h₀ : 2 < 2 * g + 0)
    (hc : Continuous (FramedModuli.forget (g := g) (n := 0 + m))) :
    C(FramedModuli g (0 + m), M.space g 0) :=
  (M.forgetMany h₀ m).comp ((smoothInclusion M g (0 + m)).comp (E.framedProj hc))

/-- **On framed curves `κ` comes from the curves without marks**, as `ψ` vanishes there. -/
theorem pullback_framedProj_kappaClass (hM : M.IsDeligneMumford) (hF : PsiGluingFacts M)
    (hG : ForgetFacts M) {m : ℕ} (h₀ : 2 < 2 * g + 0)
    (hc : Continuous (FramedModuli.forget (g := g) (n := 0 + m)))
    (hψ : ∀ a, singularCohomologyB.map ℂ ℂ 2 (E.framedProj hc) (smoothPsi M g (0 + m) a) = 0)
    (j : ℕ) :
    ComplexCohomology.pullback ((smoothInclusion M g (0 + m)).comp (E.framedProj hc))
        (kappaClass M (j + 1) g (0 + m)) =
      ComplexCohomology.pullback (E.framedToBase h₀ hc) (kappaClass M (j + 1) g 0) := by
  have := subsingleton_space_zero_three hM
  obtain ⟨pt⟩ := nonempty_space_zero_three hM
  have hk := congrArg (ComplexCohomology.pullback (E.framedProj hc))
    (pullback_forgetMany_kappaClass hM hF hG pt
      (fun _ _ hs i _ hD => pullback_smoothInclusion_sectionClass hM hs i pt hD)
      (fun _ _ hs α => exists_isPushforward_space hM hs _ _ α)
      (intersectionFacts_of_isDeligneMumford hM).eq_zero_of_integral_mul h₀ (j + 1) m)
  have hψ' : ∀ a, ComplexCohomology.pullback (E.framedProj hc)
      (ComplexCohomology.pullback (smoothInclusion M g (0 + m)) (M.psiClass a)) = 0 := fun a => by
    rw [show ComplexCohomology.pullback (smoothInclusion M g (0 + m)) (M.psiClass a) =
      ComplexCohomology.of 2 (smoothPsi M g (0 + m) a) from singularCohomologyRingMap_of ℂ _ _ _]
    exact (singularCohomologyRingMap_of ℂ _ _ _).trans
      ((congrArg _ (hψ a)).trans (map_zero _))
  simp only [map_sub, map_sum, map_pow, hψ', zero_pow (Nat.succ_ne_zero j),
    Finset.sum_const_zero, sub_zero] at hk
  rw [framedToBase, ← singularCohomologyRingMap_map, ← hk, singularCohomologyRingMap_map,
    singularCohomologyRingMap_map]

end SmoothModel

/-- Forgetting all marks of the curve of a metric leaves the curve. -/
theorem forgetMany_symm_mk_structCurve {M : ModuliIntersectionData.{1}}
    (e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n)
    (hf : ∀ (g n : ℕ) (h : 2 < 2 * g + n) (x : M.space g (n + 1)),
      e g n (M.forget h x) = forgetClass h (e g (n + 1) x))
    {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [ChartedSpace Plane X] [IsManifold (𝓡 2) ∞ X] {o : Manifold.Orientation (𝓡 2) X} {G : ℕ}
    {g : MetricField X} (hg : IsMetric g) (hgen : Surface.genus X = G) (h₀ : 2 < 2 * G + 0) :
    ∀ (m : ℕ) (marks : Fin (0 + m) → X) (hm : Injective marks) (hst : 3 ≤ 2 * G + (0 + m)),
      M.forgetMany h₀ m ((e G (0 + m)).symm
          (StableNodalCurve.Moduli.mk (structCurve o hg hgen marks hm hst))) =
        (e G 0).symm (StableNodalCurve.Moduli.mk
          (structCurve o hg hgen (Fin.elim0 : Fin 0 → X) (injective_of_subsingleton _)
            (by omega : 3 ≤ 2 * G + 0))) := by
  intro m
  induction m with
  | zero =>
    exact fun marks hm hst => congrArg (e G 0).symm (mk_structCurve_congr (n := 0) (m := marks)
      hg hgen hm (injective_of_subsingleton (Fin.elim0 : Fin 0 → X)) hst fun i => i.elim0)
  | succ m ih =>
    intro marks hm hst
    have h : 2 < 2 * G + (0 + m) := by omega
    exact (congrArg (M.forgetMany h₀ m) (forget_symm_apply e hf h _)).trans
      ((congrArg (fun x => M.forgetMany h₀ m ((e G (0 + m)).symm x))
        (forgetClass_mk_structCurve (o := o) hg hgen hm hst h)).trans (ih _ _ _))

section Marks

variable {M : ModuliIntersectionData.{1}} (E : SmoothModel M)
  (hf : ∀ (g n : ℕ) (h : 2 < 2 * g + n) (x : M.space g (n + 1)),
    E.equiv g n (M.forget h x) = forgetClass h (E.equiv g (n + 1) x))
  {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S}
  {S' : Type} [TopologicalSpace S'] [T2Space S'] [CompactSpace S']
  [ChartedSpace (EuclideanHalfSpace 2) S'] [IsManifold (𝓡∂ 2) ∞ S']
  {o' : Manifold.Orientation (𝓡∂ 2) S'} {e : S → S'} (hes : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ e)
  (hei : Injective e) (heo : o.Preserves o' e) (hd : Disjoint (range e) ((𝓡∂ 2).boundary S'))
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [ChartedSpace Plane X] [IsManifold (𝓡 2) ∞ X] {oX : Manifold.Orientation (𝓡 2) X}
  {G m : ℕ} (κ : QuantumRep.Capping S X (0 + m)) (κ' : QuantumRep.Capping S' X 1)
  (he : ∀ x, κ'.map (e x) = κ.map x) {g₀ : MetricField X}
  (hg₀ : ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P],
    IsMetricFamilyOn (univ : Set P) fun _ => g₀)
  (hκ : o.Preserves oX κ.map) (hκ' : o'.Preserves oX κ'.map)
  (hne' : (range κ'.map)ᶜ.Nonempty) (hgen : Surface.genus X = G) (hG : 2 ≤ G)
  (hst : 3 ≤ 2 * G + (0 + m)) {Y : Type} [TopologicalSpace Y] (a : FramedModuli G (0 + m) ≃ₜ Y)
  (hcont : ∀ (l : ℕ) (g : X → ExtSimplex l → PlaneForm) (hg : (metricClass g₀).good l g),
    Continuous (orbitPoint κ oX hgen hst hg))
  {Y₀ : Type} [TopologicalSpace Y₀] (a₀ : Y₀ ≃ₜ M.space G 0)
  (hc : Continuous (FramedModuli.forget (g := G) (n := 0 + m)))

include hf in
/-- **Forgetting all marks on the orbits** is the map of orbits followed by that of the surface
with one circle. -/
theorem orbitsToSing_framedToBase :
    orbitsToSing κ hg₀ hκ hgen hst (a : C(FramedModuli G (0 + m), Y)) hcont ≫
        TopCat.toSSet.map (TopCat.ofHom ((a₀.symm : C(M.space G 0, Y₀)).comp
          ((E.framedToBase (by omega) hc).comp (a.symm : C(Y, FramedModuli G (0 + m)))))) =
      orbitsMap hes hei heo hd κ κ' he hg₀ ≫
        baseSpaceMap E.equiv κ' (o' := oX) hg₀ hκ' hne' hgen hG a₀ := by
  ext d z
  induction z using Quotient.inductionOn with
  | h z =>
    refine congrArg ((TopCat.of Y₀).toSSetObjEquiv d).symm
      (show (((a₀.symm : C(M.space G 0, Y₀)).comp
          ((E.framedToBase (by omega) hc).comp (a.symm : C(Y, FramedModuli G (0 + m)))))).comp
        (((a : C(FramedModuli G (0 + m), Y)).comp
          ⟨orbitPoint κ oX hgen hst z.2, hcont _ z.1 z.2⟩).comp
            (HigherCat.stdSimplexIncl d.unop.len)) =
        moduliSimplex κ'
          (isModulus_fixedMarks κ' (o' := oX) (fun _ : PUnit => hne'.some) (marks := Fin.elim0)
            (injective_of_subsingleton _) (fun i => i.elim0) hgen (by omega : 3 ≤ 2 * G + 0)
            (fun _ _ => mem_univ _) (copyClass E.equiv a₀))
          z (.const _ PUnit.unit) from ContinuousMap.ext fun s => ?_)
    refine congrArg a₀.symm ((congrArg (E.framedToBase (by omega) hc)
      (a.symm_apply_apply _)).trans ?_)
    exact forgetMany_symm_mk_structCurve E.equiv hf _ hgen _ m _ (injective_capMark κ) hst

include hes hei heo hd he hκ hκ' hne' hf in
/-- **The classes `κ` generate freely on framed curves with several marks**, in a degree in which
they do so rationally for the group and the surfaces are bijective in homology, when their
classes on the orbits of the surface with one circle are non-zero multiples of those of the
group. -/
theorem SmoothModel.isFreelyGeneratedAt_framedKappa (hM : M.IsDeligneMumford)
    (hF : PsiGluingFacts M) (hF' : ForgetFacts M)
    (hψ : ∀ i, singularCohomologyB.map ℂ ℂ 2 (E.framedProj hc) (smoothPsi M G (0 + m) i) = 0)
    {q : ℕ} (hS : Surface.IsOfType S G (0 + m) 0) (hm : 1 ≤ 0 + m)
    (hS' : Surface.IsOfType S' G 1 0) (hq : 3 * q + 3 ≤ G)
    (hinj : ∀ {H : Type} [Group H] {f : metricOrbits o κ hg₀ ⟶ barSSet H}
      (hf : ∀ k, Bijective (cohomologyMap ℂ f k)),
      Injective fun x : singularCohomologyB ℂ Y ℂ q =>
        groupClass hf (orbitsToSing κ hg₀ hκ hgen hst (a : C(FramedModuli G (0 + m), Y)) hcont) q
          (ComplexCohomology.of q x))
    (ModE : Surface.Mod o' (∅ : Set S') ≃* wordStabilizer G)
    {fQ : metricOrbits o' κ' hg₀ ⟶ barSSet (Surface.Mod o' (∅ : Set S'))}
    (hfQ : (metricAction κ' hg₀ hκ' hne').freeQuotient.IsClassifying fQ)
    (hbQ : ∀ n, Bijective (cohomologyMap ℂ (fQ ≫ barMap ModE.toMonoidHom) n))
    (u : (j : ℕ) → groupCohomology (Rep.trivial ℚ (wordStabilizer G) ℚ) (2 * (j + 1)))
    (hu : Bijective fun P :
        MvPolynomial.weightedHomogeneousSubmodule ℚ (fun j => 2 * (j + 1)) q =>
      component ℚ ℕ (StableMappingClass.Graded ℚ (wordStabilizer G)) q
        (StableMappingClass.Graded.evenEval u P.1))
    (hbase : ∀ j, kappaWeight j ≤ q → ∃ t : ℂ, t ≠ 0 ∧ groupClass hbQ
        (baseSpaceMap E.equiv κ' (o' := oX) hg₀ hκ' hne' hgen hG a₀) (2 * j + 2)
        (cohomologyRingTransport ℂ (a₀ : C(Y₀, M.space G 0)) (kappaClass M (j + 1) G 0)) =
      t • complexClass (u j)) :
    IsFreelyGeneratedAt ℂ kappaWeight even_kappaWeight
      (fun i => singularCohomologyB.map ℂ ℂ (kappaWeight i) (E.framedProj hc)
        (smoothKappa M G (0 + m) i)) q := by
  have hne : (range κ.map)ᶜ.Nonempty := ⟨_, capMark_notMem_range κ ⟨0, hm⟩⟩
  -- the model of the orbits
  obtain ⟨fS, hfS, hfS'⟩ := (metricAction κ hg₀ hκ hne).exists_classifyingMap
    (trivialFibrations_toUnit_metricClass hg₀) (trivialFibrations_kernel_of_fills
      (EarleEells.fillsDiffeoFamilies_of_isOfType o hm hS) _ rfl HEq.rfl)
  have hbS : ∀ n, Bijective (cohomologyMap ℂ fS n) := fun n =>
    IsHomologyIso.bijective_cohomologyMap (isHomologyIso_of_trivialFibrations ℂ hfS') n
  obtain ⟨φ, hφ⟩ := exists_hom_apply_mk hes hei heo
  obtain ⟨H⟩ := nonempty_homotopy_orbitsMap hes hei heo hd κ κ' he hg₀ hκ hκ' hne hne' φ hφ hfS hfQ
  let ψ : Surface.Mod o (∅ : Set S) →* wordStabilizer G := ModE.toMonoidHom.comp φ
  let β := orbitsToSing κ hg₀ hκ hgen hst (a : C(FramedModuli G (0 + m), Y)) hcont
  let v : metricOrbits o κ hg₀ ⟶ metricOrbits o' κ' hg₀ := orbitsMap hes hei heo hd κ κ' he hg₀
  have hh : ∀ (n : ℕ) x, cohomologyMap ℂ (v ≫ fQ ≫ barMap ModE.toMonoidHom) n x =
      cohomologyMap ℂ (fS ≫ barMap ψ) n x := fun n x => by
    have h := LinearMap.congr_fun
      (cohomologyMap_comp_eq_of_homotopy (k := ℂ) H (barMap ModE.toMonoidHom) n) x
    rw [Category.assoc, Category.assoc, barMap_comp] at h
    exact h.symm
  -- the homomorphism is bijective in rational cohomology
  have hφbij : Bijective (trivialMap φ q) := bijective_trivialMap_of_apply_mk hS hm hS' le_rfl
    (hes.continuous.isClosedEmbedding hei) hes heo hφ hq
  have hψbij : Bijective (pullAt (k := ℚ) ψ q) :=
    bijective_map_of_bijective_trivialMap ψ (by
      rw [Boundaries.trivialMap_comp]
      exact (Boundaries.bijective_trivialMap_mulEquiv ModE q).comp hφbij)
  let u' : (j : ℕ) → groupCohomology (Rep.trivial ℚ (Surface.Mod o (∅ : Set S)) ℚ) (2 * (j + 1)) :=
    fun j => pullAt ψ (2 * (j + 1)) (u j)
  have hu' : Bijective fun P :
      MvPolynomial.weightedHomogeneousSubmodule ℚ (fun j => 2 * (j + 1)) q =>
      component ℚ ℕ (StableMappingClass.Graded ℚ (Surface.Mod o (∅ : Set S))) q
        (StableMappingClass.Graded.evenEval u' P.1) := by
    have h : ∀ P : MvPolynomial.weightedHomogeneousSubmodule ℚ (fun j => 2 * (j + 1)) q,
        component ℚ ℕ (StableMappingClass.Graded ℚ (Surface.Mod o (∅ : Set S))) q
            (StableMappingClass.Graded.evenEval u' P.1) =
          pullAt ψ q (component ℚ ℕ (StableMappingClass.Graded ℚ (wordStabilizer G)) q
            (StableMappingClass.Graded.evenEval u P.1)) := fun P => by
      rw [← StableMappingClass.Graded.pull_evenEval (κ := u) ψ (fun _ => rfl)]
      conv_lhs => rw [← StableMappingClass.Graded.of_component_evenEval u P.2]
      rw [StableMappingClass.Graded.pull_of]
      exact component.lof_self ℚ _ _
    have h2 := hψbij.comp hu
    rw [funext h]
    exact h2
  -- the classes of the group
  let τ : C(Y, FramedModuli G (0 + m)) := a.symm
  let L : ∀ n, singularCohomologyB ℂ (FramedModuli G (0 + m)) ℂ n →ₗ[ℂ]
      StableMappingClass.Graded ℂ (Surface.Mod o (∅ : Set S)) n := fun n =>
    (groupClass hbS β n).comp
      ((lof ℂ ℕ (singularCohomologyB ℂ Y ℂ) n).comp (cohomologyTransport ℂ τ n))
  have hLτ : ∀ n x, L n x = groupClass hbS β n
      (cohomologyRingTransport ℂ τ (ComplexCohomology.of n x)) := fun n x =>
    congrArg (groupClass hbS β n) (cohomologyRingTransport_of τ n x).symm
  have h₀ : 2 < 2 * G + 0 := by omega
  let π : C(Y, Y₀) :=
    (a₀.symm : C(M.space G 0, Y₀)).comp ((E.framedToBase h₀ hc).comp τ)
  -- the classes of the kappa classes
  have hclass : ∀ j, kappaWeight j ≤ q → ∃ t : ℂ, t ≠ 0 ∧
      L (kappaWeight j) (singularCohomologyB.map ℂ ℂ (kappaWeight j) (E.framedProj hc)
        (smoothKappa M G (0 + m) j)) = t • StableMappingClass.Graded.cls (complexClass (u' j)) :=
    fun j hj => by
      obtain ⟨t, ht, hb⟩ := hbase j hj
      refine ⟨t, ht, ?_⟩
      have hpure : ∀ n, IsPureDegree (kappaWeight j) (kappaClass M (j + 1) G n) := fun n =>
        isPureDegree_kappaClass (integralFacts_of_isDeligneMumford hM)
          (intersectionFacts_of_isDeligneMumford hM).eq_zero_of_integral_mul (j + 1) G n
      obtain ⟨k, hk⟩ := hpure (0 + m)
      have e1 : ComplexCohomology.of (kappaWeight j) (singularCohomologyB.map ℂ ℂ (kappaWeight j)
          (E.framedProj hc) (smoothKappa M G (0 + m) j)) =
          ComplexCohomology.pullback ((smoothInclusion M G (0 + m)).comp (E.framedProj hc))
            (kappaClass M (j + 1) G (0 + m)) := by
        rw [hk, ← singularCohomologyRingMap_map]
        refine (singularCohomologyRingMap_of ℂ (E.framedProj hc) _ _).symm.trans
          (congrArg _ ?_)
        rw [smoothKappa, hk]
        refine Eq.trans ?_ (singularCohomologyRingMap_of ℂ _ _ _).symm
        exact congrArg _ (congrArg _ (component.lof_self ℂ _ k))
      rw [hLτ, e1, E.pullback_framedProj_kappaClass hM hF hF' h₀ hc hψ j]
      have e2 : cohomologyRingTransport ℂ τ (ComplexCohomology.pullback (E.framedToBase h₀ hc)
          (kappaClass M (j + 1) G 0)) = ComplexCohomology.pullback π
            (cohomologyRingTransport ℂ (a₀ : C(Y₀, M.space G 0)) (kappaClass M (j + 1) G 0)) := by
        rw [ComplexCohomology.pullback, ComplexCohomology.pullback,
          ← cohomologyRingTransport_eq_map, ← cohomologyRingTransport_eq_map,
          cohomologyRingTransport_cohomologyRingTransport,
          cohomologyRingTransport_cohomologyRingTransport]
        exact congrArg (fun F => cohomologyRingTransport ℂ F (kappaClass M (j + 1) G 0))
          (ContinuousMap.ext fun y => (a₀.apply_symm_apply _).symm)
      rw [e2, groupClass_pullback, orbitsToSing_framedToBase E hf hes hei heo hd κ κ' he hg₀ hκ
        hκ' hne' hgen hG hst a hcont a₀ hc, ← map_groupClass hbQ hbS ψ v (hh _)]
      refine (congrArg _ hb).trans ?_
      rw [map_smul, map_complexClass]
      rfl
  choose! t ht using hclass
  refine isFreelyGeneratedAt_of_complexClass u' L ?_ ?_ ?_ _ t ht hu'
  · exact (hinj hbS).comp (bijective_cohomologyTransport (a.symm : Y ≃ₜ FramedModuli G (0 + m)) q).1
  · exact (hLτ _ _).trans ((congrArg (groupClass hbS β 0)
      (map_one (cohomologyRingTransport ℂ τ))).trans (groupClass_one hbS β))
  · intro p r hp x y
    have hxy := (congrArg (cohomologyRingTransport ℂ τ) (DirectSum.of_mul_of x y).symm).trans
      ((map_mul (cohomologyRingTransport ℂ τ) _ _).trans ((congrArg₂ (· * ·)
        (cohomologyRingTransport_of τ p x) (cohomologyRingTransport_of τ r y)).trans
          (DirectSum.of_mul_of _ _)))
    exact (hLτ _ _).trans ((congrArg (groupClass hbS β (p + r)) hxy).trans
      (groupClass_mul hbS β hp _ _))

end Marks

end StableMappingClass.Recon
