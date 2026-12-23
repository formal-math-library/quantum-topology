/-
Forms on configurations in other coordinates near a stratum.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Extension.Stratum

/-!
# Forms in other coordinates near a stratum

A form on configurations extends to the compactification when around each point of each stratum its
coefficients extend smoothly in coordinates by centres, screens and scales.  The coefficients in new
coordinates are combinations of the old ones with the derivatives of the change of coordinates, so
they extend as well, when the change is smooth and keeps positive scales positive.

## Main definitions and results

* `FurtherNotions.StratumCoordinates.ExtendsAlong`: the coefficients extend in given coordinates.
* `FurtherNotions.StratumCoordinates.ExtendsAlong.comp`: the change of the coordinates.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Manifold Jacobi.PointClusters Gauge.AxelrodSinger
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.StratumCoordinates

variable {m : ℕ} {M : Type*} {𝒮 : Finset (Finset (Fin m))} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {ι : Type*}

theorem eventually_mdifferentiableAt_stratumCoordinates [IsManifold (𝓡 3) ∞ M] {x : Fin m → M}
    {u : ↥𝒮 → Fin m → EuclideanSpace ℝ (Fin 3)} (h : IsStratumPoint 𝒮 x u) {c : Fin m → M}
    (hc : ∀ i, x i ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) (c i)).source)
    (hceq : ∀ i j, x i = x j → c i = c j) :
    ∀ᶠ q in 𝓝 ((fun i => extChartAt (𝓡 3) (c i) (x i), u, 0) : StratumParameters 𝒮), ∀ i,
      MDifferentiableAt 𝓘(ℝ, StratumParameters 𝒮) (𝓡 3)
        (fun q' => stratumCoordinates c q' i) q := by
  obtain ⟨Ω, hΩ, hqΩ, -, -, hsm, -⟩ := exists_stratumChartDomain h hc hceq
  filter_upwards [hΩ.mem_nhds hqΩ] with q hq i
  exact (hsm i q hq).mdifferentiableAt (by simp)

/-- In the coordinates `Y` the coefficients of the form `F` on configurations extend from the
positive scales smoothly to a neighbourhood of the parameters `q₀`. -/
def ExtendsAlong (F : (x : Fin m → M) → (ι → (i : Fin m) → TangentSpace (𝓡 3) (x i)) → ℝ)
    (Y : StratumParameters 𝒮 → Fin m → M) (q₀ : StratumParameters 𝒮) : Prop :=
  ∃ N ∈ 𝓝 q₀, ∀ a : ι → StratumParameters 𝒮,
    ∃ h : StratumParameters 𝒮 → ℝ, ContDiffOn ℝ ∞ h N ∧
      ∀ q ∈ N, (∀ S, 0 < q.2.2 S) → h q = F (Y q) fun j i =>
        mfderiv 𝓘(ℝ, StratumParameters 𝒮) (𝓡 3) (fun q' => Y q' i) q (a j)

/-- The coefficients extend in all coordinates that come from one by a smooth change of the
parameters that keeps positive scales positive. -/
theorem ExtendsAlong.comp [Finite ι]
    {F : (x : Fin m → M) → (ι → (i : Fin m) → TangentSpace (𝓡 3) (x i)) → ℝ}
    (hF : ∀ x : Fin m → M, Function.Injective x →
      ∃ η : ((i : Fin m) → TangentSpace (𝓡 3) (x i)) [⋀^ι]→ₗ[ℝ] ℝ, ∀ w, F x w = η w)
    {Y Y' : StratumParameters 𝒮 → Fin m → M} {q₀ : StratumParameters 𝒮}
    {Ψ : StratumParameters 𝒮 → StratumParameters 𝒮} (h : ExtendsAlong F Y' (Ψ q₀))
    (hΨ : ∀ᶠ q in 𝓝 q₀, ContDiffAt ℝ ∞ Ψ q) (hY : ∀ᶠ q in 𝓝 q₀, Y q = Y' (Ψ q))
    (hpos : ∀ᶠ q in 𝓝 q₀, (∀ S, 0 < q.2.2 S) → ∀ S, 0 < (Ψ q).2.2 S)
    (hinj : ∀ᶠ q in 𝓝 (Ψ q₀), (∀ S, 0 < q.2.2 S) → Function.Injective (Y' q))
    (hd : ∀ᶠ q in 𝓝 (Ψ q₀), ∀ i,
      MDifferentiableAt 𝓘(ℝ, StratumParameters 𝒮) (𝓡 3) (fun q' => Y' q' i) q) :
    ExtendsAlong F Y q₀ := by
  classical
  cases nonempty_fintype ι
  obtain ⟨U, hU, H⟩ := h
  have hcont : Tendsto Ψ (𝓝 q₀) (𝓝 (Ψ q₀)) := hΨ.self_of_nhds.continuousAt
  obtain ⟨N, hN, hNo, hq₀⟩ := eventually_nhds_iff.1 (hΨ.and (hY.and (hpos.and
    (hcont.eventually ((eventually_mem_nhds_iff.2 hU).and (hinj.and hd))))))
  let e := Module.finBasis ℝ (StratumParameters 𝒮)
  choose g hg hgF using fun κ : ι → Fin (Module.finrank ℝ (StratumParameters 𝒮)) =>
    H fun j => e (κ j)
  have hΨN : ContDiffOn ℝ ∞ Ψ N := fun q hq => (hN q hq).1.contDiffWithinAt
  have hΨ' : ContDiffOn ℝ ∞ (fderiv ℝ Ψ) N := hΨN.fderiv_of_isOpen hNo (by simp)
  refine ⟨N, hNo.mem_nhds hq₀, fun a => ?_⟩
  let c : ι → Fin (Module.finrank ℝ (StratumParameters 𝒮)) → StratumParameters 𝒮 → ℝ :=
    fun j k q => LinearMap.toContinuousLinearMap (e.coord k) (fderiv ℝ Ψ q (a j))
  have hc : ∀ j k, ContDiffOn ℝ ∞ (c j k) N := fun j k =>
    (ContinuousLinearMap.contDiff _).comp_contDiffOn (hΨ'.clm_apply contDiffOn_const)
  refine ⟨fun q => ∑ κ : ι → Fin (Module.finrank ℝ (StratumParameters 𝒮)),
    (∏ j, c j (κ j) q) * g κ (Ψ q), ContDiffOn.sum fun κ _ => ?_, fun q hq hq' => ?_⟩
  · exact (contDiffOn_prod fun j _ => hc j (κ j)).mul fun q hq =>
      ((hg κ).contDiffAt (hN q hq).2.2.2.1).comp_contDiffWithinAt q (hΨN q hq)
  obtain ⟨hΨq, hYq, hposq, hUq, hinjq, hdq⟩ := hN q hq
  obtain ⟨η, hη⟩ := hF (Y' (Ψ q)) (hinjq (hposq hq'))
  have hcongr : ∀ (y : Fin m → M) (w : ι → Fin m → EuclideanSpace ℝ (Fin 3)), y = Y' (Ψ q) →
      F y w = F (Y' (Ψ q)) w := by
    rintro y w rfl
    rfl
  have hder : ∀ i v, mfderiv 𝓘(ℝ, StratumParameters 𝒮) (𝓡 3) (fun q' => Y q' i) q v =
      mfderiv 𝓘(ℝ, StratumParameters 𝒮) (𝓡 3) (fun q' => Y' q' i) (Ψ q) (fderiv ℝ Ψ q v) := by
    intro i v
    have h1 : (fun q' => Y q' i) =ᶠ[𝓝 q] (fun q' => Y' q' i) ∘ Ψ := by
      filter_upwards [hNo.mem_nhds hq] with q' hq'
      rw [Function.comp_apply, (hN q' hq').2.1]
    rw [h1.mfderiv_eq, mfderiv_comp q (hdq i) (hΨq.differentiableAt (by simp)).mdifferentiableAt,
      mfderiv_eq_fderiv]
    rfl
  let D : StratumParameters 𝒮 →ₗ[ℝ] ((i : Fin m) → TangentSpace (𝓡 3) (Y' (Ψ q) i)) :=
    LinearMap.pi fun i =>
      (mfderiv 𝓘(ℝ, StratumParameters 𝒮) (𝓡 3) (fun q' => Y' q' i) (Ψ q)).toLinearMap
  have hsum : ∀ j, D (fderiv ℝ Ψ q (a j)) = ∑ k, c j k q • D (e k) := by
    intro j
    conv_lhs => rw [← e.sum_repr (fderiv ℝ Ψ q (a j))]
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => map_smul _ _ _
  have hlhs : (F (Y q) fun j i =>
      mfderiv 𝓘(ℝ, StratumParameters 𝒮) (𝓡 3) (fun q' => Y q' i) q (a j)) =
      η fun j => D (fderiv ℝ Ψ q (a j)) := by
    rw [← hη]
    refine (hcongr _ _ hYq).trans (congrArg _ ?_)
    funext j i
    exact hder i (a j)
  rw [hlhs]
  simp only [hsum]
  rw [← AlternatingMap.coe_multilinearMap, MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [MultilinearMap.map_smul_univ, smul_eq_mul, AlternatingMap.coe_multilinearMap, ← hη,
    hgF κ (Ψ q) (mem_of_mem_nhds hUq) (hposq hq')]
  rfl

end FurtherNotions.StratumCoordinates

end
