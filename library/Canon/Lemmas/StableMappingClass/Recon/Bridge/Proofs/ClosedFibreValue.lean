/-
The class of the moving point on a fibre of the bundle of closed surfaces.
-/
import Canon.Lemmas.StableMappingClass.Recon.Bridge.Proofs.PointFibreValue
import Canon.Lemmas.StableMappingClass.Recon.Bridge.Proofs.SpaceMaps
import Canon.Lemmas.StableMappingClass.Recon.Bundle.Fibre
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.KappaZero

/-!
# The moving point on a fibre of the closed bundle

Over a vertex of the metrics the fibre of the bundle of a moving point is the surface, mapped to
the curves with one mark by taking a point to the curve of the metric marked at it.  As `κ₀` is
`2g - 2`, the class `ψ` does not vanish along this map.

## Main results

* `StableMappingClass.Recon.cohomologyMap_fibreInclusion_cappedSpaceMap_ne_zero`: the value.
-/

open CategoryTheory Opposite Set Function HigherBord AlgebraicTopology ModuliIntersectionData
open StableMappingClass.Classifying StableMappingClass.Moduli
open scoped Manifold ContDiff Simplicial

noncomputable section

namespace StableMappingClass.Recon

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace Plane X]
  [IsManifold (𝓡 2) ∞ X] [ConnectedSpace X] {o' : Manifold.Orientation (𝓡 2) X}
  {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S} (κ : QuantumRep.Capping S X 1) {g₀ : MetricField X}
  (hg₀ : ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P],
    IsMetricFamilyOn (univ : Set P) fun _ => g₀)
  (hκ : o.Preserves o' κ.map) (hne : (range κ.map)ᶜ.Nonempty)
  {p : X} (hp : p ∉ range κ.map)
  {cap : Surface.Mod o (∅ : Set S) →* Surface.Mod o' ({p} : Set X)}
  (hcap : IsPointedExtensionHom o o' p cap κ.map)

/-- **The class of the moving point does not vanish on a fibre.** -/
theorem cohomologyMap_fibreInclusion_cappedSpaceMap_ne_zero {M : ModuliIntersectionData.{1}}
    (hM : M.IsDeligneMumford) (hF : PsiGluingFacts M) (hG : ForgetFacts M)
    (hB : GluingBaseChange M) {k : ℕ} (hk : 2 ≤ k) (hgen : Surface.genus X = k)
    {marks : ℕ → X} (hmarks : Injective marks)
    (e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n)
    (hr : ∀ (g n : ℕ) (σ : Equiv.Perm (Fin n)) (x : M.space g n),
      e g n (M.relabel σ x) = relabelMap g σ (e g n x))
    (hf : ∀ (g n : ℕ) (h : 2 < 2 * g + n) (x : M.space g (n + 1)),
      e g n (M.forget h x) = forgetClass h (e g (n + 1) x))
    {Y₁ : Type} [TopologicalSpace Y₁] (a₁ : Y₁ ≃ₜ M.space k 1)
    (v : (metricClass g₀).toSSet _⦋0⦌) :
    cohomologyMap ℂ ((cappedPoint κ hg₀ hκ hne hp hcap).fibreInclusion v ≫
        cappedSpaceMap e κ hg₀ hκ hne hp hcap hgen hk a₁) 2
      (simplicialClass 2 (cohomologyRingTransport ℂ (a₁ : C(Y₁, M.space k 1))
        (M.psiClass (0 : Fin 1)))) ≠ 0 := by
  let s₀ : Simp (op ⦋0⦌) := default
  let gv := metricAt v s₀
  have hgv : IsMetric gv := isMetric_metricAt v s₀
  have hst : 3 ≤ 2 * k + 1 := by omega
  have hc : ∀ x₀, ContinuousOn (fun u : X × Plane => metricInChart gv x₀ u.2)
      (univ ×ˢ (extChartAt (𝓡 2) x₀).target) := fun x₀ =>
    ContinuousOn.comp (g := fun u : ℝ × Plane => metricInChart gv x₀ u.2)
      (f := fun u : X × Plane => ((0 : ℝ), u.2)) (hgv.contDiffOn x₀).continuousOn
      (continuous_const.prodMk continuous_snd).continuousOn fun u hu => ⟨trivial, hu.2⟩
  let f : C(X, M.space k 1) := ⟨fun x => (e k 1).symm (StableNodalCurve.Moduli.mk
      (structCurve o' hgv hgen ![x] (injective_of_subsingleton _) hst)),
    (e k 1).symm.continuous.comp (continuous_mk_structCurve o' (g := fun _ : X => gv) hc
      (fun _ => hgv) hgen (m := fun x : X => ![x]) (by fun_prop)
      (fun _ => injective_of_subsingleton _) hst)⟩
  have hmap : (cappedPoint κ hg₀ hκ hne hp hcap).fibreInclusion v ≫
      cappedSpaceMap e κ hg₀ hκ hne hp hcap hgen hk a₁ =
        TopCat.toSSet.map (TopCat.ofHom ((a₁.symm : C(M.space k 1, Y₁)).comp f)) := by
    ext d σ
    refine ((TopCat.of Y₁).toSSetObjEquiv d).injective (ContinuousMap.ext fun s => ?_)
    have hv : metricAt ((SSet.const (X := TopCat.toSSet.obj (TopCat.of X)) v).app d σ) s = gv :=
      (metricAt_map _ v s).trans (congrArg (metricAt v) (Subsingleton.elim _ _))
    have key : ∀ (g' : MetricField X) (hg' : IsMetric g'), g' = gv →
        a₁.symm ((e k 1).symm (StableNodalCurve.Moduli.mk (structCurve o' hg' hgen
          ![(TopCat.of X).toSSetObjEquiv d σ s] (injective_of_subsingleton _) hst))) =
        a₁.symm (f ((TopCat.of X).toSSetObjEquiv d σ s)) := by
      rintro _ _ rfl
      rfl
    exact key _ (isMetric_metricAt _ s) hv
  rw [hmap, cohomologyMap_simplicialClass, ComplexCohomology.pullback,
    ← cohomologyRingTransport_eq_map, cohomologyRingTransport_cohomologyRingTransport,
    show (a₁ : C(Y₁, M.space k 1)).comp ((a₁.symm : C(M.space k 1, Y₁)).comp f) = f from
      ContinuousMap.ext fun x => a₁.apply_symm_apply _]
  exact simplicialClass_psiClass_point_ne_zero hgv hgen hM hG hk
    (exists_kappaClass_zero_eq_smul_one hM hF hG hB hk) e hr hf hmarks fun _ => rfl

end StableMappingClass.Recon
