/-
The lines of a field parametrised by a function that increases along it.
-/
import Canon.Lemmas.Manifold.DerivativeAlongField
import Canon.Lemmas.Manifold.SmoothFlow
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Lines of a field parametrised by a function

A smooth function on a manifold without boundary whose positive superlevel sets are compact and
that increases along a smooth field where it is less than `3` parametrises the trajectories of the
field through the points of the band `(0, 2)`: every point is on exactly one line, and the value
of the function is the parameter.

## Main results

* `Manifold.exists_flowLines`: the lines.
-/

open scoped Manifold ContDiff Topology NNReal
open Set Filter

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X]

/-- The field of unit speed in the function, cut off outside a band, has a global flow along
which the function increases at unit speed inside the smaller band. -/
private theorem exists_bandFlow {ρ : X → ℝ} (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ρ)
    {V : ∀ z : X, TangentSpace 𝓘(ℝ, E) z}
    (hV : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ fun z => (⟨z, V z⟩ : TangentBundle 𝓘(ℝ, E) X))
    (hc : ∀ c, 0 < c → IsCompact {z | c ≤ ρ z})
    (hpos : ∀ z, ρ z < 3 → 0 < (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ρ z (V z)))
    {c : ℝ} (hc0 : c ∈ Ioo (0 : ℝ) 1) :
    ∃ (Xc : ∀ z : X, TangentSpace 𝓘(ℝ, E) z) (Θ : ℝ → X → X),
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : ℝ × X => Θ p.1 p.2) ∧
      (∀ x, Θ 0 x = x) ∧ (∀ x, IsMIntegralCurve (fun t => Θ t x) Xc) ∧
      (∀ s t x, Θ (s + t) x = Θ s (Θ t x)) ∧
      (∀ (γ : ℝ → X) (a b : ℝ), 0 ∈ Ioo a b → IsMIntegralCurveOn γ Xc (Ioo a b) →
        ∀ t ∈ Ioo a b, γ t = Θ t (γ 0)) ∧
      (∀ z, ρ z ∈ Icc c 2 →
        Xc z = ((show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ρ z (V z)))⁻¹ • V z) ∧
      ∀ z, ρ z ∈ Ioo c 2 → ∀ t ∈ Ioo (c - ρ z) (2 - ρ z), ρ (Θ t z) = ρ z + t := by
  obtain ⟨hc1, hc2⟩ := hc0
  let θ : ContDiffBump (1 + c / 2 : ℝ) := ⟨1 - c / 2, 1, by linarith, by linarith⟩
  let g : X → ℝ := fun z => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ρ z (V z)
  have hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ g := fun z => contMDiffAt_mfderiv_apply (hρ z) (hV z)
  have hg0 : ∀ z, ρ z < 3 → 0 < g z := hpos
  have hθ1 : ∀ y ∈ Icc c 2, θ y = 1 := fun y hy => θ.one_of_mem_closedBall <| by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    constructor <;> simp only [θ] <;> linarith [hy.1, hy.2]
  have hθ0 : ∀ y, y ≤ c / 2 ∨ 2 + c / 2 ≤ y → θ y = 0 := fun y hy => θ.zero_of_le_dist <| by
    rw [Real.dist_eq]
    rcases hy with hy | hy
    · rw [abs_of_nonpos (by linarith)]; simp only [θ]; linarith
    · rw [abs_of_nonneg (by linarith)]; simp only [θ]; linarith
  let h : X → ℝ := fun z => θ (ρ z) / g z
  have hh : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ h := by
    intro z
    by_cases hz : ρ z < 3
    · simp only [h, div_eq_mul_inv]
      exact ContMDiffAt.smul ((θ.contDiff.contMDiff.comp hρ) z)
        ((contDiffAt_inv ℝ (hg0 z hz).ne').contMDiffAt.comp z (hg z))
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hρ.continuous.continuousAt.eventually
        (lt_mem_nhds (show (5 / 2 : ℝ) < ρ z by linarith [not_lt.1 hz]))] with y hy
      simp [h, hθ0 (ρ y) (Or.inr (by linarith))]
  let Xc : ∀ z : X, TangentSpace 𝓘(ℝ, E) z := fun z => h z • V z
  obtain ⟨Θ, hΘs, hΘ0, hΘc, hΘadd, -, -, hΘu⟩ := exists_contMDiff_flow (v := Xc)
    (ContMDiff.smul_section hh hV) (hc (c / 2) (by linarith))
    (fun z _ => BoundarylessManifold.isInteriorPoint) (fun z hz => by
      have : θ (ρ z) = 0 := hθ0 _ (Or.inl (le_of_lt (not_le.1 hz)))
      simp [Xc, h, this])
  refine ⟨Xc, Θ, hΘs, hΘ0, hΘc, hΘadd, hΘu, fun z hz => by
    show h z • V z = (g z)⁻¹ • V z
    rw [show h z = (g z)⁻¹ by simp [h, hθ1 _ hz]], ?_⟩
  intro z hz t ht
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) (n := 1)
    θ.hasCompactSupport θ.contDiff one_ne_zero
  have hd : ∀ t, HasDerivAt (fun t => ρ (Θ t z)) (θ (ρ (Θ t z))) t := by
    intro t
    have h1 := ((hρ.mdifferentiable (by simp) (Θ t z)).hasMFDerivAt).comp t (hΘc z t)
    have h2 : HasFDerivAt (fun t => ρ (Θ t z))
        ((show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ρ (Θ t z)).comp
          ((1 : ℝ →L[ℝ] ℝ).smulRight (show E from Xc (Θ t z)))) t :=
      hasMFDerivAt_iff_hasFDerivAt.1 h1
    refine h2.hasDerivAt.congr_deriv ?_
    show (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ρ (Θ t z))
      ((1 : ℝ) • (h (Θ t z) • (show E from V (Θ t z)))) = _
    rw [one_smul, map_smul, smul_eq_mul]
    show θ (ρ (Θ t z)) / g (Θ t z) * g (Θ t z) = _
    by_cases hlt : ρ (Θ t z) < 3
    · rw [div_mul_cancel₀ _ (hg0 _ hlt).ne']
    · rw [hθ0 _ (Or.inr (by linarith [not_lt.1 hlt]))]; simp
  refine ODE_solution_unique_of_mem_Ioo (v := fun _ y => θ y) (s := fun _ => univ)
    (K := K) (t₀ := 0) (fun _ _ => hK.lipschitzOnWith) ⟨by linarith [hz.1], by linarith [hz.2]⟩
    (fun s _ => ⟨hd s, trivial⟩) (fun s hs => ⟨?_, trivial⟩) ?_ ht
  · rw [hθ1 (ρ z + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩]
    simpa using (hasDerivAt_id s).const_add (ρ z)
  · simp [hΘ0]

/-- **Lines of a field parametrised by a function.** -/
theorem exists_flowLines {ρ : X → ℝ} (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ρ) (hρ0 : ∀ z, 0 < ρ z)
    (hc : ∀ c, 0 < c → IsCompact {z | c ≤ ρ z}) {V : ∀ z : X, TangentSpace 𝓘(ℝ, E) z}
    (hV : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ fun z => (⟨z, V z⟩ : TangentBundle 𝓘(ℝ, E) X))
    (hpos : ∀ z, ρ z < 3 → 0 < (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ρ z (V z))) :
    ∃ L : X → ℝ → X,
      ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞ (fun a : X × ℝ => L a.1 a.2)
        ({z | ρ z < 2} ×ˢ Ioo 0 2) ∧
      (∀ z, ρ z < 2 → ∀ r ∈ Ioo (0 : ℝ) 2, ρ (L z r) = r) ∧
      (∀ z, ρ z < 2 → L z (ρ z) = z) ∧
      (∀ z, ρ z < 2 → ∀ r ∈ Ioo (0 : ℝ) 2, ∀ s ∈ Ioo (0 : ℝ) 2, L (L z r) s = L z s) ∧
      ∀ z, ρ z < 2 → ∀ r ∈ Ioo (0 : ℝ) 2, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (L z) r
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          (((show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ρ (L z r) (V (L z r))))⁻¹ • V (L z r))) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨fun z _ => z, fun a _ => hX.elim a.1, fun z => hX.elim z, fun z => hX.elim z,
      fun z => hX.elim z, fun z => hX.elim z⟩
  have : Nonempty (ℝ → X → X) := ⟨fun _ x => x⟩
  choose! Xc Θ hΘs hΘ0 hΘc hΘadd hΘu hXc hΘρ using
    fun c (hc0 : c ∈ Ioo (0 : ℝ) 1) => exists_bandFlow hρ hV hc hpos hc0
  have hchange : ∀ c ∈ Ioo (0 : ℝ) 1, ∀ c' ∈ Ioo (0 : ℝ) 1, ∀ z, ρ z < 2 → c < ρ z → c' < ρ z →
      ∀ r < 2, c < r → c' < r → Θ c (r - ρ z) z = Θ c' (r - ρ z) z := by
    intro c hc0 c' hc0' z hz hcz hc'z r hr hcr hc'r
    set m := max c c'
    have hmz : m < ρ z := max_lt hcz hc'z
    have hmr : m < r := max_lt hcr hc'r
    have h1 : IsMIntegralCurveOn (fun t => Θ c t z) (Xc c') (Ioo (m - ρ z) (2 - ρ z)) := by
      intro t ht
      have hv := hΘρ c hc0 z ⟨hcz, hz⟩ t ⟨by linarith [ht.1, le_max_left c c'], ht.2⟩
      rw [hXc c' hc0' _ ⟨by linarith [hv, ht.1, le_max_right c c'], by linarith [hv, ht.2]⟩,
        ← hXc c hc0 _ ⟨by linarith [hv, ht.1, le_max_left c c'], by linarith [hv, ht.2]⟩]
      exact (hΘc c hc0 z t).hasMFDerivWithinAt
    have := hΘu c' hc0' _ _ _ ⟨by linarith, by linarith⟩ h1 (r - ρ z)
      ⟨by linarith, by linarith⟩
    rwa [hΘ0 c hc0] at this
  let L : X → ℝ → X := fun z r => Θ (min r (ρ z) / 2) (r - ρ z) z
  have hcm : ∀ z, ρ z < 2 → ∀ r ∈ Ioo (0 : ℝ) 2, min r (ρ z) / 2 ∈ Ioo (0 : ℝ) 1 ∧
      min r (ρ z) / 2 < ρ z ∧ min r (ρ z) / 2 < r := by
    intro z hz r hr
    have hm : 0 < min r (ρ z) := lt_min hr.1 (hρ0 z)
    exact ⟨⟨by linarith, by linarith [min_le_right r (ρ z)]⟩,
      by linarith [min_le_right r (ρ z)], by linarith [min_le_left r (ρ z)]⟩
  have hL : ∀ z, ρ z < 2 → ∀ r ∈ Ioo (0 : ℝ) 2, ∀ c ∈ Ioo (0 : ℝ) 1, c < ρ z → c < r →
      L z r = Θ c (r - ρ z) z := fun z hz r hr c hc0 hcz hcr =>
    hchange _ (hcm z hz r hr).1 c hc0 z hz (hcm z hz r hr).2.1 hcz r hr.2 (hcm z hz r hr).2.2 hcr
  have happ : ∀ z, ρ z < 2 → ∀ r ∈ Ioo (0 : ℝ) 2, ρ (L z r) = r := by
    intro z hz r hr
    obtain ⟨h1, h2, h3⟩ := hcm z hz r hr
    rw [hΘρ _ h1 z ⟨h2, hz⟩ (r - ρ z) ⟨by linarith, by linarith [hr.2]⟩]
    ring
  refine ⟨L, ?_, happ, fun z hz => ?_, ?_, ?_⟩
  · rintro ⟨z, r⟩ ⟨hz, hr⟩
    obtain ⟨h1, h2, h3⟩ := hcm z hz r hr
    set c := min r (ρ z) / 2
    have hG : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞
        (fun a : X × ℝ => Θ c (a.2 - ρ a.1) a.1) (z, r) :=
      ((hΘs c h1).comp (((contDiff_snd.sub contDiff_fst).contMDiff.comp
        ((hρ.comp contMDiff_fst).prodMk_space contMDiff_snd)).prodMk contMDiff_fst)) _
    refine (hG.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [(hρ.continuous.comp continuous_fst).continuousAt.eventually
        (Ioo_mem_nhds h2 hz), continuous_snd.continuousAt.eventually
          (Ioo_mem_nhds h3 hr.2)] with a ha hb
    exact hL a.1 ha.2 a.2 ⟨h1.1.trans hb.1, hb.2⟩ c h1 ha.1 hb.1
  · have hr : ρ z ∈ Ioo (0 : ℝ) 2 := ⟨hρ0 z, hz⟩
    show Θ _ (ρ z - ρ z) z = z
    rw [sub_self, hΘ0 _ (hcm z hz _ hr).1]
  · intro z hz r hr s hs
    have hw := happ z hz r hr
    set c := min (min r s) (ρ z) / 2 with hc_def
    have hm : 0 < min (min r s) (ρ z) := lt_min (lt_min hr.1 hs.1) (hρ0 z)
    have hcz : c < ρ z := by linarith [min_le_right (min r s) (ρ z)]
    have hcr : c < r := by linarith [min_le_left (min r s) (ρ z), min_le_left r s]
    have hcs : c < s := by linarith [min_le_left (min r s) (ρ z), min_le_right r s]
    have hc0 : c ∈ Ioo (0 : ℝ) 1 :=
      ⟨by linarith, by linarith [min_le_right (min r s) (ρ z)]⟩
    rw [hL (L z r) (hw.trans_lt hr.2) s hs c hc0 (by rw [hw]; exact hcr) hcs,
      hL z hz s hs c hc0 hcz hcs, hw, hL z hz r hr c hc0 hcz hcr, ← hΘadd c hc0]
    ring_nf
  · intro z hz r hr
    obtain ⟨h1, h2, h3⟩ := hcm z hz r hr
    set c := min r (ρ z) / 2
    have hd := (hΘc c h1 z).comp_add (-ρ z) r
    rw [Function.comp_apply, show r + -ρ z = r - ρ z from (sub_eq_add_neg _ _).symm,
      ← hL z hz r hr c h1 h2 h3] at hd
    rw [hXc c h1 _ ⟨by rw [happ z hz r hr]; linarith, by rw [happ z hz r hr]; exact hr.2.le⟩] at hd
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h3 hr.2] with t ht
    simpa [sub_eq_add_neg] using hL z hz t ⟨h1.1.trans ht.1, ht.2⟩ c h1 h2 ht.1

end Manifold
