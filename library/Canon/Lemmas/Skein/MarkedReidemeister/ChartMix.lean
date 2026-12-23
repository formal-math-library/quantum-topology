/-
Moving a band towards another band along the straight lines of a fibre chart.
-/
import Canon.Lemmas.Skein.Fibred.Thickening
import Canon.Lemmas.Skein.Fibred.HalfTwistLocal
import Canon.Lemmas.Skein.Fibred.ChartChange
import Canon.Lemmas.Diagram.PlaneIsotopyInvariants
import Canon.Lemmas.Reidemeister.PlaneLines

/-!
# Mixing two bands in a fibre chart

Let `ψ` be a fibre chart of a map `p : M → F` and let `g`, `g'` be two bands.  Read in the chart,
the point `g q` is moved towards the point `g' q` along the straight segment joining them, by the
fraction `u * φ q` of the segment, where `φ` is a cut-off on the plane of parameters.  Where the
cores of the two bands lie over the same curve of `F`, the cores of the mixed bands lie over that
curve again, at heights which are convex combinations of the heights of the two cores, and the
twist function of the mixed band is the convex combination of the twist functions.

## Main definitions

* `Skein.ChartMix.chartMix ψ φ g g' u`: the mixed band.

## Main results

* `Skein.Fibred.IsFibreChart.injective_mfderiv_of_twistDet_ne_zero`: a band is immersed at the
  points of its core where its twist function does not vanish.
* `Skein.Fibred.IsFibreChart.exists_twistDet_eq_mul`: the twist functions in two fibre charts
  differ by a nonzero factor which depends only on the point of the base.
* `Skein.ChartMix.contMDiff_chartMix`: the mixed band is smooth in the time and the parameters.
* `Skein.ChartMix.proj_chartMix`, `Skein.ChartMix.chartHeight_chartMix`,
  `Skein.ChartMix.twistDet_chartMix`: the shadow, the height and the twist function of the mixed
  band.
-/

open scoped ContDiff Manifold Topology

open Set

noncomputable section

namespace Skein.Fibred

open Reidemeister Diagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]
  {o : Manifold.Orientation I M} {p : M → F}
  {e e' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {ψ ψ' : EuclideanSpace ℝ (Fin 3) → M} {n : ℕ}

/-- Two vectors of the plane with nonzero determinant are linearly independent. -/
theorem eq_zero_of_planeDet_ne_zero {a b : EuclideanSpace ℝ (Fin 2)} (h : planeDet a b ≠ 0)
    {x y : ℝ} (hxy : x • a + y • b = 0) : x = 0 ∧ y = 0 := by
  have h0 : x * a 0 + y * b 0 = 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hxy
    simpa using this
  have h1 : x * a 1 + y * b 1 = 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hxy
    simpa using this
  have hx : x * planeDet a b = 0 := by
    unfold planeDet
    linear_combination b 1 * h0 - b 0 * h1
  have hy : y * planeDet a b = 0 := by
    unfold planeDet
    linear_combination a 0 * h1 - a 1 * h0
  exact ⟨(mul_eq_zero.1 hx).resolve_right h, (mul_eq_zero.1 hy).resolve_right h⟩

/-- A band is immersed at the points of its core at which its twist function in a fibre chart
does not vanish. -/
theorem IsFibreChart.injective_mfderiv_of_twistDet_ne_zero (h : IsFibreChart o p e ψ)
    {g : Fin n → ℝ × ℝ → M} (hg : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (g i)) (i : Fin n) {s : ℝ}
    (hs : g i (s, 0) ∈ range ψ) (h0 : twistDet p e g i s ≠ 0) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g i) (s, 0)) := by
  rw [h.injective_mfderiv_iff (hg i).contMDiffAt hs]
  rw [h.twistDet_eq hg i hs] at h0
  set A := fderiv ℝ (fun y => fibreInv ψ (g i y)) (s, 0) with hA
  refine (injective_iff_map_eq_zero A).2 fun v hv => ?_
  have hv' : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have h1 : v.1 • shadowL (A (1, 0)) + v.2 • shadowL (A (0, 1)) = 0 := by
    have h2 : shadowL (A v) = 0 := by rw [hv, map_zero]
    rw [hv', map_add, map_smul, map_smul, map_add, map_smul, map_smul] at h2
    exact h2
  obtain ⟨hx, hy⟩ := eq_zero_of_planeDet_ne_zero h0 h1
  exact Prod.ext hx hy

/-- **The twist functions in two fibre charts.**  Over a point of the base in the domains of the
base charts of two fibre charts, the twist function in the second chart of any band whose core
passes over the point is the twist function in the first chart times a nonzero number, the same
for all such bands: the determinant of the differential of the change of base charts. -/
theorem IsFibreChart.exists_twistDet_eq_mul (h : IsFibreChart o p e ψ)
    (h' : IsFibreChart o p e' ψ') {x : F} (hx : x ∈ e.source) (hx' : x ∈ e'.source) :
    ∃ κ : ℝ, κ ≠ 0 ∧ ∀ (g : Fin n → ℝ × ℝ → M) (i : Fin n) (s : ℝ),
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (g i) → I.IsInteriorPoint (g i (s, 0)) → p (g i (s, 0)) = x →
      twistDet p e' g i s = κ * twistDet p e g i s := by
  obtain ⟨L, hL⟩ := h.exists_linearEquiv_deriv h' hx hx'
  refine ⟨planeDet (L (EuclideanSpace.single 0 1)) (L (EuclideanSpace.single 1 1)), ?_,
    fun g i s hg hint hpx => ?_⟩
  · intro h0
    have hmap := planeDet_map (LinearMap.toContinuousLinearMap L.toLinearMap)
      (L.symm (EuclideanSpace.single 0 1)) (L.symm (EuclideanSpace.single 1 1))
    simp only [LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply] at hmap
    rw [h0, zero_mul] at hmap
    simp [planeDet] at hmap
  · have hline1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun τ : ℝ => ((τ, 0) : ℝ × ℝ) :=
      (contDiff_id.prodMk contDiff_const).contMDiff
    have hline2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun τ : ℝ => ((s, τ) : ℝ × ℝ) :=
      (contDiff_const.prodMk contDiff_id).contMDiff
    have hT := hL (fun τ => g i (τ, 0)) s (hg.comp hline1).contMDiffAt hint hpx
    have hN := hL (fun τ => g i (s, τ)) 0 (hg.comp hline2).contMDiffAt hint hpx
    have hmap := planeDet_map (LinearMap.toContinuousLinearMap L.toLinearMap)
      (deriv (fun τ => e (p (g i (τ, 0)))) s) (deriv (fun τ => e (p (g i (s, τ)))) 0)
    simp only [LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_coe] at hmap
    rw [twistDet, twistDet, hT, hN, hmap]

end Skein.Fibred

namespace Skein.ChartMix

open Fibred Reidemeister Diagram

section Def

variable {M : Type*} {ψ : EuclideanSpace ℝ (Fin 3) → M} {φ : ℝ × ℝ → ℝ} {g g' : ℝ × ℝ → M}

open Classical in
/-- The band `g` moved towards the band `g'` in the chart `ψ`: read in the chart, the point of
parameters `q` is moved along the straight segment from `g q` to `g' q`, by the fraction
`u * φ q` of the segment; where `φ` vanishes the point is not moved (so the definition does not
refer to the chart there). -/
def chartMix (ψ : EuclideanSpace ℝ (Fin 3) → M) (φ : ℝ × ℝ → ℝ) (g g' : ℝ × ℝ → M) (u : ℝ)
    (q : ℝ × ℝ) : M :=
  if φ q = 0 then g q
  else ψ (fibreInv ψ (g q) + (u * φ q) • (fibreInv ψ (g' q) - fibreInv ψ (g q)))

/-- Where the cut-off vanishes the mixed band is the first band. -/
theorem chartMix_of_eq_zero {q : ℝ × ℝ} (h : φ q = 0) (u : ℝ) :
    chartMix ψ φ g g' u q = g q := by
  simp [chartMix, h]

/-- The mixed band at a point depends only on the values of the cut-off and of the two bands at
the point. -/
theorem chartMix_congr {q q₁ : ℝ × ℝ} (hφ : φ q = φ q₁) (hg : g q = g q₁) (hg' : g' q = g' q₁)
    (u : ℝ) : chartMix ψ φ g g' u q = chartMix ψ φ g g' u q₁ := by
  simp only [chartMix, hφ, hg, hg']

end Def

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]
  {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
  {φ : ℝ × ℝ → ℝ} {g g' : ℝ × ℝ → M}

/-- At the points which the first band maps into the chart, the mixed band is given by the
chart. -/
theorem chartMix_of_mem_range (hψ : IsFibreChart o p e ψ) {q : ℝ × ℝ} (hq : g q ∈ range ψ)
    (u : ℝ) : chartMix ψ φ g g' u q =
      ψ (fibreInv ψ (g q) + (u * φ q) • (fibreInv ψ (g' q) - fibreInv ψ (g q))) := by
  by_cases h : φ q = 0
  · rw [chartMix_of_eq_zero h, h, mul_zero, zero_smul, add_zero, hψ.apply_fibreInv hq]
  · simp [chartMix, h]

/-- At the time `0` nothing is moved. -/
theorem chartMix_zero (hψ : IsFibreChart o p e ψ) {q : ℝ × ℝ} (hq : φ q ≠ 0 → g q ∈ range ψ) :
    chartMix ψ φ g g' 0 q = g q := by
  by_cases h : φ q = 0
  · exact chartMix_of_eq_zero h 0
  · rw [chartMix_of_mem_range hψ (hq h), zero_mul, zero_smul, add_zero,
      hψ.apply_fibreInv (hq h)]

/-- Where the two bands agree the mixed band agrees with them. -/
theorem chartMix_of_eq (hψ : IsFibreChart o p e ψ) {q : ℝ × ℝ} (hq : φ q ≠ 0 → g q ∈ range ψ)
    (h : g q = g' q) (u : ℝ) : chartMix ψ φ g g' u q = g q := by
  by_cases h0 : φ q = 0
  · exact chartMix_of_eq_zero h0 u
  · rw [chartMix_of_mem_range hψ (hq h0), ← h, sub_self, smul_zero, add_zero,
      hψ.apply_fibreInv (hq h0)]

/-- At the time `1`, where the cut-off is `1`, the mixed band is the second band. -/
theorem chartMix_one_of_eq_one (hψ : IsFibreChart o p e ψ) {q : ℝ × ℝ} (hq' : g' q ∈ range ψ)
    (h : φ q = 1) : chartMix ψ φ g g' 1 q = g' q := by
  have h0 : φ q ≠ 0 := by
    rw [h]
    exact one_ne_zero
  rw [chartMix, if_neg h0, h, mul_one, one_smul, add_sub_cancel, hψ.apply_fibreInv hq']

/-- The mixed band read in the chart. -/
theorem fibreInv_chartMix (hψ : IsFibreChart o p e ψ) {q : ℝ × ℝ} (hq : g q ∈ range ψ) (u : ℝ) :
    fibreInv ψ (chartMix ψ φ g g' u q) =
      fibreInv ψ (g q) + (u * φ q) • (fibreInv ψ (g' q) - fibreInv ψ (g q)) := by
  rw [chartMix_of_mem_range hψ hq, hψ.fibreInv_apply]

/-- The mixed band maps into the chart the points which the first band maps into the chart. -/
theorem chartMix_mem_range (hψ : IsFibreChart o p e ψ) {q : ℝ × ℝ} (hq : g q ∈ range ψ)
    (u : ℝ) : chartMix ψ φ g g' u q ∈ range ψ := by
  rw [chartMix_of_mem_range hψ hq]
  exact mem_range_self _

/-- The mixed band maps to interior points the points which the first band maps to interior
points. -/
theorem isInteriorPoint_chartMix (hψ : IsFibreChart o p e ψ) {q : ℝ × ℝ}
    (hint : I.IsInteriorPoint (g q)) (u : ℝ) : I.IsInteriorPoint (chartMix ψ φ g g' u q) := by
  unfold chartMix
  split_ifs
  exacts [hint, hψ.isInteriorPoint _]

/-- The shadow of the mixed band, read in the base chart, is the shadow of the first band moved
towards the shadow of the second band. -/
theorem chart_proj_chartMix (hψ : IsFibreChart o p e ψ) {q : ℝ × ℝ} (hq : g q ∈ range ψ)
    (hq' : g' q ∈ range ψ) (u : ℝ) :
    e (p (chartMix ψ φ g g' u q)) =
      e (p (g q)) + (u * φ q) • (e (p (g' q)) - e (p (g q))) := by
  rw [hψ.chart_proj_fibreInv (chartMix_mem_range hψ hq u), fibreInv_chartMix hψ hq,
    hψ.chart_proj_fibreInv hq, hψ.chart_proj_fibreInv hq', map_add, map_smul, map_sub]

/-- Where the two bands have the same shadow, the mixed band has this shadow. -/
theorem proj_chartMix (hψ : IsFibreChart o p e ψ) {q : ℝ × ℝ}
    (hq : φ q ≠ 0 → g q ∈ range ψ ∧ g' q ∈ range ψ) (hp : p (g' q) = p (g q)) (u : ℝ) :
    p (chartMix ψ φ g g' u q) = p (g q) := by
  by_cases h0 : φ q = 0
  · rw [chartMix_of_eq_zero h0]
  · obtain ⟨hq1, hq2⟩ := hq h0
    have h1 := chart_proj_chartMix (φ := φ) hψ hq1 hq2 u
    rw [hp, sub_self, smul_zero, add_zero] at h1
    have hsrc : ∀ x ∈ range ψ, p x ∈ e.source := by
      rintro x ⟨y, rfl⟩
      exact hψ.proj_mem_source y
    exact e.injOn (hsrc _ (chartMix_mem_range hψ hq1 u)) (hsrc _ hq1) h1

/-- The height of the mixed band is the convex combination of the heights of the two bands. -/
theorem chartHeight_chartMix (hψ : IsFibreChart o p e ψ) {q : ℝ × ℝ} (hq : g q ∈ range ψ)
    (hq' : g' q ∈ range ψ) (u : ℝ) :
    chartHeight ψ (chartMix ψ φ g g' u q) =
      (1 - u * φ q) * chartHeight ψ (g q) + u * φ q * chartHeight ψ (g' q) := by
  rw [hψ.chartHeight_eq (chartMix_mem_range hψ hq u), fibreInv_chartMix hψ hq,
    hψ.chartHeight_eq hq, hψ.chartHeight_eq hq']
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

/-- **The mixed band is smooth**, jointly in the time and the parameters, if the two bands map
the support of the cut-off into the chart. -/
theorem contMDiff_chartMix (hψ : IsFibreChart o p e ψ) (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g)
    (hg' : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g') (hφ : ContDiff ℝ ∞ φ)
    (hR : ∀ q ∈ tsupport φ, g q ∈ range ψ ∧ g' q ∈ range ψ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun z : ℝ × ℝ × ℝ => chartMix ψ φ g g' z.1 z.2 := by
  intro z
  by_cases hz : z.2 ∈ tsupport φ
  · obtain ⟨h1, h2⟩ := hR _ hz
    have hX : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℝ => fibreInv ψ (g z.2)) z :=
      (hψ.contDiffAt_fibreInv_comp hg h1).comp z contDiffAt_snd
    have hX' : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℝ => fibreInv ψ (g' z.2)) z :=
      (hψ.contDiffAt_fibreInv_comp hg' h2).comp z contDiffAt_snd
    have hc : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℝ => z.1 * φ z.2) z :=
      contDiffAt_fst.mul (hφ.contDiffAt.comp z contDiffAt_snd)
    have hY : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℝ => fibreInv ψ (g z.2) +
        (z.1 * φ z.2) • (fibreInv ψ (g' z.2) - fibreInv ψ (g z.2))) z :=
      hX.add (hc.smul (hX'.sub hX))
    have h3 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun z : ℝ × ℝ × ℝ => ψ (fibreInv ψ (g z.2) +
        (z.1 * φ z.2) • (fibreInv ψ (g' z.2) - fibreInv ψ (g z.2)))) z :=
      hψ.contMDiff.contMDiffAt.comp z hY.contMDiffAt
    refine h3.congr_of_eventuallyEq ?_
    have hcont : Continuous fun z : ℝ × ℝ × ℝ => g z.2 := hg.continuous.comp continuous_snd
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (hψ.isOpen_range.mem_nhds h1)] with w hw
    exact chartMix_of_mem_range hψ hw w.1
  · have h2 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun z : ℝ × ℝ × ℝ => g z.2) z :=
      (hg.comp contDiff_snd.contMDiff).contMDiffAt
    refine h2.congr_of_eventuallyEq ?_
    have hopen : IsOpen {w : ℝ × ℝ × ℝ | w.2 ∉ tsupport φ} :=
      (isClosed_tsupport φ).isOpen_compl.preimage continuous_snd
    filter_upwards [hopen.mem_nhds hz] with w hw
    exact chartMix_of_eq_zero (image_eq_zero_of_notMem_tsupport hw) w.1

end Chart

section Twist

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]
  {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
  {n : ℕ} {G g' : Fin n → ℝ × ℝ → M} {φ : Fin n → ℝ × ℝ → ℝ}

/-- **The twist function of the mixed band.**  At a parameter at which the cores of the two
bands run in the chart, over the same curve of the base, the twist function of the mixed band
is the convex combination of the twist functions of the two bands. -/
theorem twistDet_chartMix (hψ : IsFibreChart o p e ψ)
    (hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (G i)) (hg' : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (g' i))
    (i : Fin n) (hφ : ContDiff ℝ ∞ (φ i)) {s : ℝ} (hs : G i (s, 0) ∈ range ψ)
    (hs' : g' i (s, 0) ∈ range ψ)
    (hcore : ∀ᶠ τ in 𝓝 s, p (g' i (τ, 0)) = p (G i (τ, 0))) (u : ℝ) :
    twistDet p e (fun j => chartMix ψ (φ j) (G j) (g' j) u) i s =
      (1 - u * φ i (s, 0)) * twistDet p e G i s + u * φ i (s, 0) * twistDet p e g' i s := by
  have hc1 : Continuous fun τ : ℝ => ((τ, 0) : ℝ × ℝ) := by fun_prop
  have hc2 : Continuous fun τ : ℝ => ((s, τ) : ℝ × ℝ) := by fun_prop
  -- the cores
  have hev1 : ∀ᶠ τ in 𝓝 s, G i (τ, 0) ∈ range ψ ∧ g' i (τ, 0) ∈ range ψ := by
    have h1 : ∀ᶠ τ in 𝓝 s, G i (τ, 0) ∈ range ψ :=
      ((hG i).continuous.comp hc1).continuousAt.preimage_mem_nhds (hψ.isOpen_range.mem_nhds hs)
    have h2 : ∀ᶠ τ in 𝓝 s, g' i (τ, 0) ∈ range ψ :=
      ((hg' i).continuous.comp hc1).continuousAt.preimage_mem_nhds
        (hψ.isOpen_range.mem_nhds hs')
    exact h1.and h2
  have hA : deriv (fun τ => e (p (chartMix ψ (φ i) (G i) (g' i) u (τ, 0)))) s =
      deriv (fun τ => e (p (G i (τ, 0)))) s := by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [hev1, hcore] with τ hτ hpτ
    rw [proj_chartMix hψ (fun _ => hτ) hpτ]
  have hA' : deriv (fun τ => e (p (g' i (τ, 0)))) s = deriv (fun τ => e (p (G i (τ, 0)))) s := by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [hcore] with τ hpτ
    rw [hpτ]
  -- the transverse curves
  have hev2 : ∀ᶠ τ in 𝓝 (0 : ℝ), G i (s, τ) ∈ range ψ ∧ g' i (s, τ) ∈ range ψ := by
    have h1 : ∀ᶠ τ in 𝓝 (0 : ℝ), G i (s, τ) ∈ range ψ :=
      ((hG i).continuous.comp hc2).continuousAt.preimage_mem_nhds (hψ.isOpen_range.mem_nhds hs)
    have h2 : ∀ᶠ τ in 𝓝 (0 : ℝ), g' i (s, τ) ∈ range ψ :=
      ((hg' i).continuous.comp hc2).continuousAt.preimage_mem_nhds
        (hψ.isOpen_range.mem_nhds hs')
    exact h1.and h2
  have hline : DifferentiableAt ℝ (fun τ : ℝ => ((s, τ) : ℝ × ℝ)) 0 :=
    (differentiableAt_const _).prodMk differentiableAt_id
  have hdiff : ∀ b : ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ b → b (s, 0) ∈ range ψ →
      (∀ᶠ τ in 𝓝 (0 : ℝ), b (s, τ) ∈ range ψ) →
      HasDerivAt (fun τ => e (p (b (s, τ)))) (deriv (fun τ => e (p (b (s, τ)))) 0) 0 := by
    intro b hb hb0 hbev
    have h1 : DifferentiableAt ℝ (fun τ : ℝ => shadowL (fibreInv ψ (b (s, τ)))) 0 :=
      shadowL.differentiableAt.comp 0
        (DifferentiableAt.comp (g := fun y => fibreInv ψ (b y)) (0 : ℝ)
          ((hψ.contDiffAt_fibreInv_comp hb hb0).differentiableAt (by simp)) hline)
    have h2 : (fun τ => e (p (b (s, τ)))) =ᶠ[𝓝 0] fun τ => shadowL (fibreInv ψ (b (s, τ))) := by
      filter_upwards [hbev] with τ hτ
      exact hψ.chart_proj_fibreInv hτ
    exact (h1.congr_of_eventuallyEq h2).hasDerivAt
  have ha := hdiff (G i) (hG i) hs (hev2.mono fun _ h => h.1)
  have ha' := hdiff (g' i) (hg' i) hs' (hev2.mono fun _ h => h.2)
  have hf : HasDerivAt (fun τ : ℝ => u * φ i (s, τ)) (u * deriv (fun τ : ℝ => φ i (s, τ)) 0) 0 :=
    (DifferentiableAt.hasDerivAt (DifferentiableAt.comp (g := φ i) (0 : ℝ)
      (hφ.differentiable (by simp) _) hline)).const_mul u
  have hzero : e (p (g' i (s, 0))) - e (p (G i (s, 0))) = 0 := by
    rw [hcore.self_of_nhds, sub_self]
  have hB : deriv (fun τ => e (p (chartMix ψ (φ i) (G i) (g' i) u (s, τ)))) 0 =
      deriv (fun τ => e (p (G i (s, τ)))) 0 +
        (u * φ i (s, 0)) • (deriv (fun τ => e (p (g' i (s, τ)))) 0 -
          deriv (fun τ => e (p (G i (s, τ)))) 0) := by
    have hmix : (fun τ => e (p (chartMix ψ (φ i) (G i) (g' i) u (s, τ)))) =ᶠ[𝓝 0]
        fun τ => e (p (G i (s, τ))) +
          (u * φ i (s, τ)) • (e (p (g' i (s, τ))) - e (p (G i (s, τ)))) := by
      filter_upwards [hev2] with τ hτ
      exact chart_proj_chartMix hψ hτ.1 hτ.2 u
    rw [hmix.deriv_eq]
    have hd : HasDerivAt (fun τ => e (p (G i (s, τ))) +
          (u * φ i (s, τ)) • (e (p (g' i (s, τ))) - e (p (G i (s, τ)))))
        (deriv (fun τ => e (p (G i (s, τ)))) 0 +
          ((u * φ i (s, 0)) • (deriv (fun τ => e (p (g' i (s, τ)))) 0 -
              deriv (fun τ => e (p (G i (s, τ)))) 0) +
            (u * deriv (fun τ : ℝ => φ i (s, τ)) 0) •
              (e (p (g' i (s, 0))) - e (p (G i (s, 0)))))) 0 :=
      ha.add (hf.smul (ha'.sub ha))
    rw [hd.deriv, hzero, smul_zero, add_zero]
  show planeDet (deriv (fun τ => e (p (chartMix ψ (φ i) (G i) (g' i) u (τ, 0)))) s)
      (deriv (fun τ => e (p (chartMix ψ (φ i) (G i) (g' i) u (s, τ)))) 0) =
    (1 - u * φ i (s, 0)) * planeDet (deriv (fun τ => e (p (G i (τ, 0)))) s)
        (deriv (fun τ => e (p (G i (s, τ)))) 0) +
      u * φ i (s, 0) * planeDet (deriv (fun τ => e (p (g' i (τ, 0)))) s)
        (deriv (fun τ => e (p (g' i (s, τ)))) 0)
  rw [hA, hB, hA', planeDet_add_right, planeDet_smul_right, planeDet_sub_right]
  ring

end Twist

end Skein.ChartMix
