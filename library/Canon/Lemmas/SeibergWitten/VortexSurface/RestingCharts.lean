/-
Charts of holomorphic curves that do not move at late times.
-/
import Batteries.Tactic.OpenPrivate
import Canon.Lemmas.SeibergWitten.VortexPosition.BoxChange
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartOperator

/-!
# Charts that come to rest

If a part of a holomorphic curve does not move at late times, then its tangent vectors and the
frames of its normal planes have limits.

## Main results

* `SeibergWitten.VortexSurface.surfaceMap_eq_of_static`: the tangent vectors do not depend on the
  time where nothing moves.
* `SeibergWitten.VortexSurface.IsSurfaceChart.tendsto_surfaceMap_of_static`: **they have limits**, if
  nothing moves at late times.
-/

open Complex Filter Manifold Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexPosition
open scoped ContDiff Quaternion

open private IsSurfaceChart.contMDiffOn from Canon.Lemmas.SeibergWitten.VortexSurface.ChartOperator

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {F : ℂ → ℝ × Y}
  {E : ℂ → ℂ →L[ℝ] ℍ[ℝ]}

/-- **The tangent vectors of a surface** do not depend on the time where it does not move. -/
theorem surfaceMap_eq_of_static {z : ℂ} {c : ℝ} {p : ℝ → Y} {W : ℝ → ℂ →L[ℝ] ℍ[ℝ]}
    (hF : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) 1 F z)
    (h : ∀ᶠ z in 𝓝 z, F z = (c * z.im, p z.re)) (hE : E z = W z.re) :
    surfaceMap he F E z =
      surfaceMap he (fun z => (c * z.im, p z.re)) (fun z => W z.re) z.re := by
  let F₀ (z : ℂ) : ℝ × Y := (c * z.im, p z.re)
  let ψ (q : ℂ × ℂ) : ℂ × ℂ := q + ((z.im : ℂ) * I, 0)
  have h2 : ψ ((z.re : ℂ), 0) = (z, 0) := by simp [ψ, re_add_im]
  have h3 : (fun q : ℂ × ℂ => F₀ q.1) =ᶠ[𝓝 ((z.re : ℂ), 0)]
      fun q => EmbeddedContact.raise (-(c * z.im)) ((fun q : ℂ × ℂ => F q.1) (ψ q)) := by
    have h4 : Tendsto (fun q : ℂ × ℂ => (ψ q).1) (𝓝 ((z.re : ℂ), 0)) (𝓝 z) :=
      Continuous.tendsto' (by fun_prop) _ _ (congrArg Prod.fst h2)
    filter_upwards [h4.eventually h] with q h5
    rw [h5]
    simp [F₀, ψ, EmbeddedContact.raise]
    ring
  have h4 : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) 1 (fun q : ℂ × ℂ => F q.1)
      (ψ ((z.re : ℂ), 0)) := by
    rw [h2]
    exact hF.comp (z, (0 : ℂ)) (f := Prod.fst) contDiffAt_fst.contMDiffAt
  have h5 : fderiv ℝ ψ ((z.re : ℂ), 0) = .id ℝ _ := by
    simp only [ψ, fderiv_add_const]
    exact fderiv_id
  have h6 : boxQuaternion he (fun q => F₀ q.1) ((z.re : ℂ), 0) =
      boxQuaternion he (fun q => F q.1) (z, 0) := by
    have h6 := boxQuaternion_raise_comp (he := he) (Φ := fun q : ℂ × ℂ => F q.1) (ψ := ψ)
      (p := ((z.re : ℂ), 0)) (-(c * z.im)) h4 (by simp only [ψ]; fun_prop)
    rw [h5, ContinuousLinearMap.comp_id, h2] at h6
    exact (boxQuaternion_congr h3).trans h6
  simp only [surfaceMap, ← h6, hE, ofReal_re, F₀]

/-- **A surface that does not move at late times** comes to rest. -/
theorem IsSurfaceChart.tendsto_surfaceMap_of_static {v : ℝ → Y → Fin 3 → ℝ} {K : ℝ} {U : Set ℂ}
    {A A' C : ℂ → ℂ →L[ℝ] ℂ} (hF : IsSurfaceChart he v K U F E A A' C) {c ς x T : ℝ} (hς : |ς| = 1)
    {p : ℝ → Y} {W : ℝ → ℂ →L[ℝ] ℍ[ℝ]} (hU : ∀ᶠ s in 𝓝 x, ∀ z : ℂ, z.re = s → T ≤ ς * z.im →
      z ∈ U ∧ F z = (c * z.im, p s) ∧ E z = W s) :
    let l : Filter ℂ := comap re (𝓝 x) ⊓ comap (fun z => ς * z.im) atTop
    Tendsto (fun z => (F z).2) l (𝓝 (p x)) ∧ Tendsto (surfaceMap he F E) l
      (𝓝 (surfaceMap he (fun z => (c * z.im, p z.re)) (fun z => W z.re) x)) := by
  intro l
  have h0 : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ F U := IsSurfaceChart.contMDiffOn hF
  have hςς : ς * ς = 1 := by rw [← abs_mul_abs_self, hς, one_mul]
  have hre : Tendsto re l (𝓝 x) := tendsto_comap.mono_left inf_le_left
  have hlate : ∀ᶠ z in l, T < ς * z.im :=
    (tendsto_comap.mono_left inf_le_right).eventually_gt_atTop T
  let F₀ (z : ℂ) : ℝ × Y := (c * z.im, p z.re)
  have key {z : ℂ} (hz : ∀ᶠ s in 𝓝 z.re, ∀ z : ℂ, z.re = s → T ≤ ς * z.im →
      z ∈ U ∧ F z = (c * z.im, p s) ∧ E z = W s) (hT : T < ς * z.im) :
      surfaceMap he F₀ (fun z => W z.re) z.re = surfaceMap he F E z := by
    have h1 := hz.self_of_nhds z rfl hT.le
    have h2 : Continuous fun z : ℂ => ς * z.im := by fun_prop
    refine (surfaceMap_eq_of_static ((h0.contMDiffAt (hF.isOpen.mem_nhds h1.1)).of_le
      (by simp)) ?_ h1.2.2).symm
    filter_upwards [(continuous_re.tendsto z).eventually hz,
      (h2.tendsto z).eventually_const_lt hT] with w h5 h6 using (h5 w rfl h6.le).2.1
  let z₁ (s : ℝ) : ℂ := s + (ς * (T + 1) : ℝ) * I
  have h1 (s : ℝ) : T < ς * (z₁ s).im := by
    simp [z₁, ← mul_assoc, hςς]
  have h2 (s : ℝ) : (z₁ s).re = s := by simp [z₁]
  have h3 := eventually_eventually_nhds.2 hU
  have h4 : z₁ x ∈ U := (hU.self_of_nhds _ (h2 x) (h1 x).le).1
  have h5 : Continuous z₁ := by fun_prop
  have hn := hF.isOpen.mem_nhds h4
  have h6 : ∀ᶠ s in 𝓝 x, surfaceMap he F E (z₁ s) = surfaceMap he F₀ (fun z => W z.re) s := by
    filter_upwards [h3] with s hs
    rw [← key (by rwa [h2]) (h1 s), h2]
  refine ⟨?_, ?_⟩
  · have h7 : Tendsto (fun s => (F (z₁ s)).2) (𝓝 x) (𝓝 (F (z₁ x)).2) :=
      ((h0.continuousOn.continuousAt hn).snd.tendsto).comp (h5.tendsto x)
    rw [(hU.self_of_nhds _ (h2 x) (h1 x).le).2.1] at h7
    refine (h7.comp hre).congr' ?_
    filter_upwards [hre.eventually hU, hlate] with z h8 h9
    rw [Function.comp_apply, (h8 _ (h2 _) (h1 _).le).2.1, (h8 z rfl h9.le).2.1]
  · have h7 : Tendsto (fun s => surfaceMap he F E (z₁ s)) (𝓝 x) (𝓝 (surfaceMap he F E (z₁ x))) :=
      (hF.contDiffOn_surfaceMap.continuousOn.continuousAt hn).tendsto.comp (h5.tendsto x)
    rw [h6.self_of_nhds] at h7
    refine ((h7.congr' h6).comp hre).congr' ?_
    filter_upwards [hre.eventually h3, hlate] with z h8 h9 using key h8 h9

end SeibergWitten.VortexSurface
