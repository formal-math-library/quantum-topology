/-
The extension of forms on configurations and changes of the charts.
-/
import Canon.Lemmas.FurtherNotions.StratumCoordinates.Exponential
import Canon.Manifold.ConfigurationExtension.Witnesses.Transfer

/-!
# Charts and maps

The coordinates near a stratum of the compactified configurations use charts of the three-manifold.
Other charts, and more generally a smooth map with injective derivative, give a smooth change of the
parameters near the stratum.  So it is enough to read each configuration in one system of charts,
and forms that extend to the compactification can be pulled back.

## Main results

* `FurtherNotions.StratumCoordinates.extendsToCompactification_iff_exists_charts`: one system of charts.
* `FurtherNotions.StratumCoordinates.extendsToCompactification_comp`: the pull-back.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Manifold Jacobi.PointClusters Gauge.AxelrodSinger
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.StratumCoordinates

variable {m : ℕ} {M : Type*} {𝒮 : Finset (Finset (Fin m))} {x : Fin m → M}
  {u : ↥𝒮 → Fin m → E3}

/-- The coordinates near a stratum after a change of the charts. -/
theorem exists_parameters_of_transition (h : IsStratumPoint 𝒮 x u) {p : Fin m → E3}
    (hp : ∀ S ∈ 𝒮, ∀ i ∈ S, ∀ j ∈ S, p i = p j) {T : Fin m → E3 → E3}
    (hT : ∀ i, ∀ᶠ z in 𝓝 (p i), ContDiffAt ℝ ∞ (T i) z)
    (hcongr : ∀ S ∈ 𝒮, ∀ i ∈ S, ∀ j ∈ S, T i = T j)
    (hinj : ∀ i v, fderiv ℝ (T i) (p i) v = 0 → v = 0) :
    ∃ (N : Set (StratumParameters 𝒮)) (Ψ : StratumParameters 𝒮 → StratumParameters 𝒮)
      (u' : ↥𝒮 → Fin m → E3), IsOpen N ∧ (p, u, 0) ∈ N ∧ ContDiffOn ℝ ∞ Ψ N ∧
      IsStratumPoint 𝒮 x u' ∧ Ψ (p, u, 0) = (fun i => T i (p i), u', 0) ∧
      (∀ q ∈ N, (∀ S, 0 < q.2.2 S) → ∀ S, 0 < (Ψ q).2.2 S) ∧
      ∀ q ∈ N, ∀ i, stratumDisplacement (Ψ q) i = T i (stratumDisplacement q i) := by
  let A : Fin m → StratumParameters 𝒮 × E3 → E3 := fun i r =>
    blockMean (nestedBlock 𝒮 i) r.1.1 + r.2
  have hA : ∀ i, ContDiff ℝ ∞ (A i) := fun i =>
    ((contDiff_blockMean _).comp (contDiff_fst.comp contDiff_fst)).add contDiff_snd
  have hA₀ : ∀ i v, A i ((p, u, 0), v) = p i + v := fun i v =>
    congrArg (· + v) (blockMean_nestedBlock hp i)
  have hG : ∀ i, ∀ᶠ r in 𝓝 (((p, u, 0) : StratumParameters 𝒮), (0 : E3)),
      ContDiffAt ℝ ∞ (fun r => T i (A i r)) r := fun i => by
    have h1 := (hA i).continuous.tendsto (((p, u, 0) : StratumParameters 𝒮), (0 : E3))
    rw [hA₀, add_zero] at h1
    exact (h1.eventually (hT i)).mono fun r hr => hr.comp r (hA i).contDiffAt
  have hGinj : ∀ i v, fderiv ℝ (fun r => T i (A i r)) (((p, u, 0) : StratumParameters 𝒮), (0 : E3))
      (0, v) = 0 → v = 0 := by
    intro i v hv
    have h1 : HasFDerivAt (fun w : E3 => T i (A i ((p, u, 0), w)))
        ((fderiv ℝ (fun r => T i (A i r)) (((p, u, 0) : StratumParameters 𝒮), (0 : E3))).comp
          (ContinuousLinearMap.inr ℝ _ _)) 0 :=
      ((hG i).self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp (0 : E3)
        (hasFDerivAt_prodMk_right _ (0 : E3))
    have h2 : HasFDerivAt (fun w : E3 => T i (A i ((p, u, 0), w))) (fderiv ℝ (T i) (p i)) 0 := by
      simp only [hA₀]
      refine HasFDerivAt.comp (0 : E3) (f := fun w => p i + w) (g := T i)
        (f' := ContinuousLinearMap.id ℝ E3) ?_ ((hasFDerivAt_id (0 : E3)).const_add (p i))
      rw [add_zero]
      exact ((hT i).self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    exact hinj i v ((DFunLike.congr_fun (h1.unique h2) v).symm.trans hv)
  obtain ⟨N, Ψ, u', hN, hq₀, hΨ, hu', hΨ₀, hpos, heq⟩ := exists_reparametrisation h p hG
    (fun S hS i hi j hj => by
      simp only [A, hcongr S hS i hi j hj, nestedBlock_congr h.nested hS hi hj]) hGinj
  refine ⟨N, Ψ, u', hN, hq₀, hΨ, hu', hΨ₀.trans ?_, hpos, fun q hq i => (heq q hq i).2⟩
  simp only [hA₀, add_zero]

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
  [IsManifold (𝓡 3) ∞ M'] {Φ : M → M'}

/-- The coordinates near a stratum after a smooth map with injective derivative. -/
theorem exists_parameters_of_map (h : IsStratumPoint 𝒮 x u) {c : Fin m → M}
    (hc : ∀ i, x i ∈ (chartAt E3 (c i)).source) (hceq : ∀ i j, x i = x j → c i = c j)
    {c' : Fin m → M'} (hc' : ∀ i, Φ (x i) ∈ (chartAt E3 (c' i)).source)
    (hceq' : ∀ i j, x i = x j → c' i = c' j)
    (hΦ : ∀ i, ∀ᶠ y in 𝓝 (x i), ContMDiffAt (𝓡 3) (𝓡 3) ∞ Φ y)
    (hinj : ∀ i, Function.Injective (mfderiv (𝓡 3) (𝓡 3) Φ (x i))) :
    ∃ (Ψ : StratumParameters 𝒮 → StratumParameters 𝒮) (u' : ↥𝒮 → Fin m → E3),
      IsStratumPoint 𝒮 x u' ∧
      Ψ (fun i => extChartAt (𝓡 3) (c i) (x i), u, 0) =
        (fun i => extChartAt (𝓡 3) (c' i) (Φ (x i)), u', 0) ∧
      ∀ᶠ q in 𝓝 ((fun i => extChartAt (𝓡 3) (c i) (x i), u, 0) : StratumParameters 𝒮),
        ContDiffAt ℝ ∞ Ψ q ∧ (fun i => Φ (stratumCoordinates c q i)) = stratumCoordinates c' (Ψ q) ∧
          ((∀ S, 0 < q.2.2 S) → ∀ S, 0 < (Ψ q).2.2 S) := by
  have hx : ∀ S ∈ 𝒮, ∀ i ∈ S, ∀ j ∈ S, x i = x j := fun S hS i hi j hj =>
    (h.eq_iff i j).2 (Or.inr ⟨S, hS, hi, hj⟩)
  have hsrc : ∀ i, x i ∈ (extChartAt (𝓡 3) (c i)).source := fun i => by
    rw [extChartAt_source]
    exact hc i
  set p : Fin m → E3 := fun i => extChartAt (𝓡 3) (c i) (x i)
  have hp : ∀ S ∈ 𝒮, ∀ i ∈ S, ∀ j ∈ S, p i = p j := fun S hS i hi j hj => by
    simp only [p, hceq i j (hx S hS i hi j hj), hx S hS i hi j hj]
  have hpx : ∀ i, (extChartAt (𝓡 3) (c i)).symm (p i) = x i := fun i =>
    (extChartAt (𝓡 3) (c i)).left_inv (hsrc i)
  have hpt : ∀ i, p i ∈ (extChartAt (𝓡 3) (c i)).target := fun i =>
    (extChartAt (𝓡 3) (c i)).map_source (hsrc i)
  let T : Fin m → E3 → E3 := fun i z =>
    extChartAt (𝓡 3) (c' i) (Φ ((extChartAt (𝓡 3) (c i)).symm z))
  have hsymm : ∀ i, Tendsto (extChartAt (𝓡 3) (c i)).symm (𝓝 (p i)) (𝓝 (x i)) := fun i => by
    have h1 := (continuousOn_extChartAt_symm (I := 𝓡 3) (c i)).continuousAt
      ((isOpen_extChartAt_target (c i)).mem_nhds (hpt i))
    rwa [ContinuousAt, hpx] at h1
  have hmem : ∀ i, ∀ᶠ z in 𝓝 (p i),
      Φ ((extChartAt (𝓡 3) (c i)).symm z) ∈ (chartAt E3 (c' i)).source := fun i =>
    (hsymm i).eventually ((hΦ i).self_of_nhds.continuousAt.eventually
      ((chartAt E3 (c' i)).open_source.mem_nhds (hc' i)))
  have hT : ∀ i, ∀ᶠ z in 𝓝 (p i), ContDiffAt ℝ ∞ (T i) z := fun i => by
    filter_upwards [(hsymm i).eventually (hΦ i), hmem i,
      (isOpen_extChartAt_target (c i)).mem_nhds (hpt i)] with z hz hz' hzt
    exact ((contMDiffAt_extChartAt' hz').comp z (hz.comp z ((contMDiffOn_extChartAt_symm
      (c i)).contMDiffAt ((isOpen_extChartAt_target (c i)).mem_nhds hzt)))).contDiffAt
  have hTinj : ∀ i v, fderiv ℝ (T i) (p i) v = 0 → v = 0 := by
    intro i v hv
    have h1 : MDifferentiableAt 𝓘(ℝ, E3) (𝓡 3) (extChartAt (𝓡 3) (c i)).symm (p i) :=
      ((contMDiffOn_extChartAt_symm (n := ∞) (c i)).contMDiffAt
        ((isOpen_extChartAt_target (c i)).mem_nhds (hpt i))).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt (𝓡 3) (𝓡 3) Φ ((extChartAt (𝓡 3) (c i)).symm (p i)) := by
      rw [hpx]
      exact (hΦ i).self_of_nhds.mdifferentiableAt (by simp)
    have h3 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E3) (extChartAt (𝓡 3) (c' i))
        (Φ ((extChartAt (𝓡 3) (c i)).symm (p i))) :=
      mdifferentiableAt_extChartAt (by rw [hpx]; exact hc' i)
    have h4 : fderiv ℝ (T i) (p i) v = mfderiv (𝓡 3) 𝓘(ℝ, E3) (extChartAt (𝓡 3) (c' i))
        (Φ ((extChartAt (𝓡 3) (c i)).symm (p i))) (mfderiv (𝓡 3) (𝓡 3) Φ
          ((extChartAt (𝓡 3) (c i)).symm (p i))
            (mfderiv 𝓘(ℝ, E3) (𝓡 3) (extChartAt (𝓡 3) (c i)).symm (p i) v)) := by
      rw [← mfderiv_eq_fderiv]
      exact (DFunLike.congr_fun ((h3.hasMFDerivAt.comp (p i) (h2.hasMFDerivAt.comp (p i)
        h1.hasMFDerivAt)).mfderiv) v :)
    have h5 := (isInvertible_mfderiv_extChartAt (I := 𝓡 3) (x := c' i)
      (y := Φ ((extChartAt (𝓡 3) (c i)).symm (p i))) (by rw [hpx, extChartAt_source]; exact hc' i)
      ).injective
    have h6 : Function.Injective (mfderiv (𝓡 3) (𝓡 3) Φ ((extChartAt (𝓡 3) (c i)).symm (p i))) := by
      rw [hpx]
      exact hinj i
    have h7 : Function.Injective (mfderiv 𝓘(ℝ, E3) (𝓡 3) (extChartAt (𝓡 3) (c i)).symm (p i)) := by
      have h8 := (isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 3) (hpt i)).injective
      rwa [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h8
    exact (injective_iff_map_eq_zero _).1 h7 v ((injective_iff_map_eq_zero _).1 h6 _
      ((injective_iff_map_eq_zero _).1 h5 _ (h4.symm.trans hv)))
  obtain ⟨N, Ψ, u', hN, hqN, hΨ, hu', hΨ₀, hpos, heq⟩ := exists_parameters_of_transition h hp hT
    (fun S hS i hi j hj => by
      simp only [T, hceq i j (hx S hS i hi j hj), hceq' i j (hx S hS i hi j hj)]) hTinj
  refine ⟨Ψ, u', hu', hΨ₀.trans (Prod.ext (funext fun i => ?_) rfl), ?_⟩
  · show extChartAt (𝓡 3) (c' i) (Φ ((extChartAt (𝓡 3) (c i)).symm (p i))) = _
    rw [hpx]
  · have hd : ∀ᶠ q : StratumParameters 𝒮 in 𝓝 (p, u, 0), ∀ i,
        Φ (stratumCoordinates c q i) ∈ (chartAt E3 (c' i)).source := by
      refine eventually_all.2 fun i => Tendsto.eventually (f := fun q => stratumDisplacement q i) ?_
        (hmem i)
      have h1 := (contDiffOn_stratumDisplacement i).continuousOn.continuousAt
        (isOpen_screenDomain.mem_nhds (mem_screenDomain h p 0))
      rwa [ContinuousAt, stratumDisplacement_stratum h (y := p) (fun a b e => by
        simp only [p, hceq a b e, e])] at h1
    filter_upwards [hN.eventually_mem hqN, hd] with q hq hdq
    refine ⟨hΨ.contDiffAt (hN.mem_nhds hq), funext fun i => ?_, hpos q hq⟩
    refine (((congrArg (extChartAt (𝓡 3) (c' i)).symm (heq q hq i)).trans
      ((extChartAt (𝓡 3) (c' i)).left_inv ?_))).symm
    rw [extChartAt_source]
    exact hdq i

variable [T2Space M] [T2Space M'] {ι : Type*} [Finite ι]

/-- Around each configuration the form `F` extends in the coordinates by some charts, the same for
coinciding points. -/
def ExtendsInSomeCharts
    (F : (x : Fin m → M) → (ι → (i : Fin m) → TangentSpace (𝓡 3) (x i)) → ℝ) : Prop :=
  ∀ x : Fin m → M, ∃ c : Fin m → M, (∀ i, x i ∈ (chartAt E3 (c i)).source) ∧
    (∀ i j, x i = x j → c i = c j) ∧
    ∀ (𝒮 : Finset (Finset (Fin m))) (u : ↥𝒮 → Fin m → E3), IsStratumPoint 𝒮 x u →
      ExtendsAlong F (stratumCoordinates c) (fun i => extChartAt (𝓡 3) (c i) (x i), u, 0)

/-- **One system of charts is enough.**  A form on configurations extends to the compactification
exactly when around every configuration there are charts, the same for coinciding points, in which
it extends at the points of the strata over the configuration. -/
theorem extendsToCompactification_iff_exists_charts
    {F : (x : Fin m → M) → (ι → (i : Fin m) → TangentSpace (𝓡 3) (x i)) → ℝ}
    (hF : ∀ x : Fin m → M, Function.Injective x →
      ∃ η : ((i : Fin m) → TangentSpace (𝓡 3) (x i)) [⋀^ι]→ₗ[ℝ] ℝ, ∀ w, F x w = η w) :
    ExtendsToCompactification F ↔ ExtendsInSomeCharts F := by
  refine (and_iff_right hF).trans ⟨fun H x => ⟨x, fun i => mem_chart_source _ _,
    fun i j => id, fun 𝒮 u h => H 𝒮 x u h x (fun i => mem_chart_source _ _) fun i j => id⟩,
    fun H 𝒮 x u h c hc hceq => ?_⟩
  obtain ⟨c', hc', hceq', H'⟩ := H x
  obtain ⟨Ψ, u', hu', hΨ₀, hΨ⟩ := exists_parameters_of_map (Φ := id) h hc hceq hc' hceq'
    (fun i => Eventually.of_forall fun y => contMDiffAt_id) fun i => by
      rw [mfderiv_id]
      exact Function.injective_id
  refine ExtendsAlong.comp hF (Y' := stratumCoordinates c') (Ψ := Ψ) ?_
    (hΨ.mono fun q hq => hq.1) (hΨ.mono fun q hq => hq.2.1) (hΨ.mono fun q hq => hq.2.2) ?_ ?_
  · rw [hΨ₀]
    exact H' 𝒮 u' hu'
  · rw [hΨ₀]
    exact eventually_injective_stratumCoordinates hu' hc' hceq'
  · rw [hΨ₀]
    exact eventually_mdifferentiableAt_stratumCoordinates hu' hc' hceq'

/-- **The extension is natural.**  A form on configurations that extends to the compactification is
pulled back to one by every injective smooth map with injective derivative between three-manifolds,
so by every diffeomorphism and by the inclusion of every open set. -/
theorem extendsToCompactification_comp (hΦ : ContMDiff (𝓡 3) (𝓡 3) ∞ Φ)
    (hinj : Function.Injective Φ) (hd : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 3) Φ p))
    {F : (x : Fin m → M') → (ι → (i : Fin m) → TangentSpace (𝓡 3) (x i)) → ℝ}
    (H : ExtendsToCompactification F) :
    ExtendsToCompactification
      fun (x : Fin m → M) (w : ι → (i : Fin m) → TangentSpace (𝓡 3) (x i)) =>
        F (fun i => Φ (x i)) fun j i => mfderiv (𝓡 3) (𝓡 3) Φ (x i) (w j i) := by
  refine ⟨fun x hx => ?_, fun 𝒮 x u h c hc hceq => ?_⟩
  · obtain ⟨η, hη⟩ := H.1 (fun i => Φ (x i)) fun i j hij => hx (hinj hij)
    exact ⟨η.compLinearMap (LinearMap.pi fun i =>
      (mfderiv (𝓡 3) (𝓡 3) Φ (x i)).toLinearMap.comp (LinearMap.proj i)), fun w => hη _⟩
  have hceq' : ∀ i j, Φ (x i) = Φ (x j) → Φ (x i) = Φ (x j) := fun i j => id
  obtain ⟨Ψ, u', hu', hΨ₀, hΨ⟩ := exists_parameters_of_map (Φ := Φ) h hc hceq
    (c' := fun i => Φ (x i)) (fun i => mem_chart_source _ _) (fun i j hij => congrArg Φ hij)
    (fun i => Eventually.of_forall fun y => hΦ y) fun i => hd (x i)
  have hu : IsStratumPoint 𝒮 (fun i => Φ (x i)) u' :=
    { hu' with eq_iff := fun i j => hinj.eq_iff.trans (hu'.eq_iff i j) }
  have hY : ExtendsAlong F (fun q i => Φ (stratumCoordinates c q i))
      ((fun i => extChartAt (𝓡 3) (c i) (x i), u, 0) : StratumParameters 𝒮) := by
    refine ExtendsAlong.comp H.1 (Y' := stratumCoordinates fun i => Φ (x i)) (Ψ := Ψ) ?_
      (hΨ.mono fun q hq => hq.1) (hΨ.mono fun q hq => hq.2.1) (hΨ.mono fun q hq => hq.2.2) ?_ ?_
    · rw [hΨ₀]
      exact H.2 𝒮 _ u' hu _ (fun i => mem_chart_source _ _) hceq'
    · rw [hΨ₀]
      exact eventually_injective_stratumCoordinates hu (fun i => mem_chart_source _ _) hceq'
    · rw [hΨ₀]
      exact eventually_mdifferentiableAt_stratumCoordinates hu (fun i => mem_chart_source _ _) hceq'
  obtain ⟨N, hN, hNF⟩ := hY
  refine ⟨N ∩ {q | ∀ i, MDifferentiableAt 𝓘(ℝ, StratumParameters 𝒮) (𝓡 3)
    (fun q' => stratumCoordinates c q' i) q}, inter_mem hN
      (eventually_mdifferentiableAt_stratumCoordinates h hc hceq), fun a => ?_⟩
  obtain ⟨f, hf, hfF⟩ := hNF a
  refine ⟨f, hf.mono inter_subset_left, fun q hq hpos => (hfF q hq.1 hpos).trans
    (congrArg _ (funext fun j => funext fun i => ?_))⟩
  exact (DFunLike.congr_fun (mfderiv_comp q ((hΦ _).mdifferentiableAt (by simp)) (hq.2 i)) (a j) :)

end FurtherNotions.StratumCoordinates

end
