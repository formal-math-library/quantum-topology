/-
Every system of core curves of a three-manifold is framed.
-/
import Canon.Lemmas.Skein.CoreTube
import Canon.Lemmas.Skein.Fibred.Basic
import Canon.Lemmas.Manifold.InteriorChart
import Canon.Lemmas.Reidemeister.ParametricTransversality

/-!
# Framings of core systems

A system of disjoint embedded closed curves in the interior of a three-manifold `M` is the
system of cores of a family of bands: every link of `M` has a framing.  No orientation of `M` is
needed.

For one curve `c` the band is a smooth map `g` of the plane, of period `1` in the first
variable, with `g (s, 0) = c s` and injective differential along the first axis; thin bands
about the cores of such maps are families of bands
(`Skein.exists_pos_forall_isBandFamily_thinBand`).  The map `g` is built from `(s, t) ↦ c s` in
finitely many steps, one for each of finitely many periodic windows covering the parameter
circle: in a chart `e` onto `ℝ³` containing the curve over the window, `t` times a window
function of `s` times a fixed vector `v` is added.  At the points of the axis the derivative in
the second direction changes by the window function times `v`, and for almost every `v` the
result is nowhere over the window a multiple of the velocity of the curve: the multiples of the
velocity sweep out a set of dimension two in a space of dimension three
(`ParamTransversality.ae_ne_zero`).  So no choice of a side has to be carried around the curve.

## Main definitions and results

* `Skein.CoreFraming.exists_forall_add_smul_ne`: a generic vector is transverse.
* `Skein.CoreFraming.stepMap`, `Skein.CoreFraming.exists_step`: one step of the construction.
* `Skein.CoreFraming.exists_contMDiff_injective_mfderiv_axis`: the band germ along one curve.
* `Skein.Fibred.IsCoreSystem.exists_isBandFamily`: every core system is framed.
-/

open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace Skein.CoreFraming

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### Maps read in a chart onto a vector space -/

section Chart

variable {e : OpenPartialHomeomorph M V} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : F → M} {p : F}

omit [IsManifold I ∞ M] in
/-- A map which is smooth at `p`, read in a smooth chart `e` whose domain contains its value at
`p`, is smooth at `p`. -/
theorem contDiffAt_chart_comp (he : ContMDiffOn I 𝓘(ℝ, V) ∞ e e.source)
    (hf : ContMDiffAt 𝓘(ℝ, F) I ∞ f p) (hp : f p ∈ e.source) : ContDiffAt ℝ ∞ (e ∘ f) p :=
  contMDiffAt_iff_contDiffAt.1 ((he.contMDiffAt (e.open_source.mem_nhds hp)).comp p hf)

omit [IsManifold I ∞ M] in
/-- The differential of a map smooth at `p` vanishes on a vector exactly if the derivative of the
map read in a smooth chart with smooth inverse does. -/
theorem fderiv_chart_comp_eq_zero_iff (he : ContMDiffOn I 𝓘(ℝ, V) ∞ e e.source)
    (hes : ContMDiff 𝓘(ℝ, V) I ∞ e.symm) (hf : ContMDiffAt 𝓘(ℝ, F) I ∞ f p)
    (hp : f p ∈ e.source) {w : F} :
    fderiv ℝ (e ∘ f) p w = 0 ↔ mfderiv 𝓘(ℝ, F) I f p w = 0 := by
  have hed : MDifferentiableAt I 𝓘(ℝ, V) e (f p) :=
    (he.contMDiffAt (e.open_source.mem_nhds hp)).mdifferentiableAt (by simp)
  have hfd : MDifferentiableAt 𝓘(ℝ, F) I f p := hf.mdifferentiableAt (by simp)
  have hgd : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, V) (e ∘ f) p := hed.comp p hfd
  have hsd : MDifferentiableAt 𝓘(ℝ, V) I e.symm ((e ∘ f) p) := hes.mdifferentiableAt (by simp)
  constructor
  · intro hw
    have heq : f =ᶠ[𝓝 p] e.symm ∘ (e ∘ f) := by
      filter_upwards [hf.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hp)] with q hq
      exact (e.left_inv hq).symm
    have h := mfderiv_comp p hsd hgd
    rw [mfderiv_eq_fderiv] at h
    have h2 : mfderiv 𝓘(ℝ, F) I f p = mfderiv 𝓘(ℝ, F) I (e.symm ∘ (e ∘ f)) p := heq.mfderiv_eq
    refine (DFunLike.congr_fun (h2.trans h) w).trans ?_
    exact (congrArg (mfderiv 𝓘(ℝ, V) I e.symm ((e ∘ f) p)) hw).trans (map_zero _)
  · intro hw
    have h := mfderiv_comp p hed hfd
    rw [mfderiv_eq_fderiv] at h
    refine (DFunLike.congr_fun h w).trans ?_
    exact (congrArg (mfderiv I 𝓘(ℝ, V) e (f p)) hw).trans (map_zero _)

omit [IsManifold I ∞ M] in
/-- The differential of a map smooth at `p` is injective exactly if the derivative of the map
read in a smooth chart with smooth inverse is. -/
theorem injective_fderiv_chart_comp_iff (he : ContMDiffOn I 𝓘(ℝ, V) ∞ e e.source)
    (hes : ContMDiff 𝓘(ℝ, V) I ∞ e.symm) (hf : ContMDiffAt 𝓘(ℝ, F) I ∞ f p)
    (hp : f p ∈ e.source) :
    Function.Injective (fderiv ℝ (e ∘ f) p) ↔ Function.Injective (mfderiv 𝓘(ℝ, F) I f p) := by
  rw [injective_iff_map_eq_zero, injective_iff_map_eq_zero]
  exact forall_congr' fun w => imp_congr_left (fderiv_chart_comp_eq_zero_iff he hes hf hp)

end Chart

/-! ### One step: a transverse direction over a window -/

/-- The weight of a step: the window function of the first coordinate times a cutoff of the
second. -/
def stepWeight (s₀ δ ρ : ℝ) (q : ℝ × ℝ) : ℝ :=
  CoreTube.windowBump s₀ δ q.1 * CoreTube.cutoff ρ q.2

/-- The weight of a step is smooth. -/
theorem contDiff_stepWeight (s₀ δ ρ : ℝ) : ContDiff ℝ ∞ (stepWeight s₀ δ ρ) :=
  ((CoreTube.contDiff_windowBump s₀ δ).comp contDiff_fst).mul
    ((CoreTube.contDiff_cutoff ρ).comp contDiff_snd)

/-- The weight of a step vanishes outside the box over the window. -/
theorem stepWeight_eq_zero {s₀ δ ρ : ℝ} (hρ : 0 < ρ) {q : ℝ × ℝ}
    (hq : ¬ (Real.cos (2 * Real.pi * δ) ≤ Real.cos (2 * Real.pi * (q.1 - s₀)) ∧ |q.2| ≤ ρ)) :
    stepWeight s₀ δ ρ q = 0 := by
  unfold stepWeight
  by_cases h0 : Real.cos (2 * Real.pi * δ) ≤ Real.cos (2 * Real.pi * (q.1 - s₀))
  · have h1 : ρ ≤ |q.2| := le_of_not_ge fun h1 => hq ⟨h0, h1⟩
    rw [CoreTube.cutoff_eq_zero hρ h1, mul_zero]
  · rw [CoreTube.windowBump_eq_zero (not_le.1 h0).le, zero_mul]

/-- The weight of a step at a point of the axis is the window function. -/
theorem stepWeight_axis (s₀ δ ρ s : ℝ) :
    stepWeight s₀ δ ρ (s, 0) = CoreTube.windowBump s₀ δ s := by
  simp [stepWeight, CoreTube.cutoff_zero]

/-- One step of the construction of a framing: the map `g` of the plane is changed, where its
values lie in the domain of the chart `e`, by adding in the chart the weight of the step times
the second coordinate times the vector `v`. -/
def stepMap (e : OpenPartialHomeomorph M V) (g : ℝ × ℝ → M) (v : V) (s₀ δ ρ : ℝ) (q : ℝ × ℝ) :
    M :=
  open Classical in
  if g q ∈ e.source then e.symm (e (g q) + (stepWeight s₀ δ ρ q * q.2) • v) else g q

section Step

variable {e : OpenPartialHomeomorph M V} {g : ℝ × ℝ → M} {v : V} {s₀ δ ρ : ℝ}

omit [ChartedSpace H M] in
/-- The step at a point which `g` sends into the domain of the chart. -/
theorem stepMap_of_mem (v : V) (s₀ δ ρ : ℝ) {q : ℝ × ℝ} (hq : g q ∈ e.source) :
    stepMap e g v s₀ δ ρ q = e.symm (e (g q) + (stepWeight s₀ δ ρ q * q.2) • v) :=
  if_pos hq

omit [ChartedSpace H M] in
/-- Where the weight times the second coordinate vanishes the step changes nothing. -/
theorem stepMap_of_eq_zero (v : V) {q : ℝ × ℝ} (h : stepWeight s₀ δ ρ q * q.2 = 0) :
    stepMap e g v s₀ δ ρ q = g q := by
  unfold stepMap
  split_ifs with hq
  · rw [h, zero_smul, add_zero, e.left_inv hq]
  · rfl

omit [ChartedSpace H M] in
/-- A step does not move the points of the axis. -/
theorem stepMap_axis (v : V) (s₀ δ ρ s : ℝ) : stepMap e g v s₀ δ ρ (s, 0) = g (s, 0) :=
  stepMap_of_eq_zero v (mul_zero _)

omit [ChartedSpace H M] in
/-- A step keeps the period. -/
theorem stepMap_add_one (hper : ∀ s t, g (s + 1, t) = g (s, t)) (v : V) (s₀ δ ρ s t : ℝ) :
    stepMap e g v s₀ δ ρ (s + 1, t) = stepMap e g v s₀ δ ρ (s, t) := by
  have hw : stepWeight s₀ δ ρ (s + 1, t) = stepWeight s₀ δ ρ (s, t) := by
    simp [stepWeight, CoreTube.windowBump_add_one]
  unfold stepMap
  rw [hper, hw]

omit [ChartedSpace H M] in
/-- Near a point which `g` does not send into the domain of the chart, a step changes
nothing. -/
theorem stepMap_eventuallyEq_of_notMem (hρ : 0 < ρ)
    (hbox : ∀ s t, Real.cos (2 * Real.pi * δ) ≤ Real.cos (2 * Real.pi * (s - s₀)) → |t| ≤ ρ →
      g (s, t) ∈ e.source) (v : V) {q : ℝ × ℝ} (hq : g q ∉ e.source) :
    stepMap e g v s₀ δ ρ =ᶠ[𝓝 q] g := by
  have hC : IsClosed {q : ℝ × ℝ | Real.cos (2 * Real.pi * δ) ≤
      Real.cos (2 * Real.pi * (q.1 - s₀)) ∧ |q.2| ≤ ρ} :=
    (isClosed_le continuous_const (Real.continuous_cos.comp
      (continuous_const.mul (continuous_fst.sub continuous_const)))).inter
      (isClosed_le continuous_snd.abs continuous_const)
  have hqC : q ∈ {q : ℝ × ℝ | Real.cos (2 * Real.pi * δ) ≤
      Real.cos (2 * Real.pi * (q.1 - s₀)) ∧ |q.2| ≤ ρ}ᶜ := fun h => hq (hbox q.1 q.2 h.1 h.2)
  filter_upwards [hC.isOpen_compl.mem_nhds hqC] with q' hq'
  exact stepMap_of_eq_zero v (by rw [stepWeight_eq_zero hρ hq', zero_mul])

omit [IsManifold I ∞ M] in
/-- A step is smooth, when the values of `g` on the box over the window lie in the domain of the
chart. -/
theorem contMDiff_stepMap (he : ContMDiffOn I 𝓘(ℝ, V) ∞ e e.source)
    (hes : ContMDiff 𝓘(ℝ, V) I ∞ e.symm) (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g) (v : V)
    (hρ : 0 < ρ)
    (hbox : ∀ s t, Real.cos (2 * Real.pi * δ) ≤ Real.cos (2 * Real.pi * (s - s₀)) → |t| ≤ ρ →
      g (s, t) ∈ e.source) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (stepMap e g v s₀ δ ρ) := by
  intro q
  by_cases hq : g q ∈ e.source
  · have hκ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, V) ∞ (fun q => e (g q)) q :=
      (he.contMDiffAt (e.open_source.mem_nhds hq)).comp q hg.contMDiffAt
    have hw : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, V) ∞
        (fun q : ℝ × ℝ => (stepWeight s₀ δ ρ q * q.2) • v) q :=
      (((contDiff_stepWeight s₀ δ ρ).mul contDiff_snd).smul contDiff_const).contMDiff.contMDiffAt
    have hG : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞
        (fun q => e.symm (e (g q) + (stepWeight s₀ δ ρ q * q.2) • v)) q :=
      hes.contMDiffAt.comp q (hκ.add hw)
    refine hG.congr_of_eventuallyEq ?_
    filter_upwards [(e.open_source.preimage hg.continuous).mem_nhds hq] with q' hq'
    exact stepMap_of_mem v s₀ δ ρ hq'
  · exact hg.contMDiffAt.congr_of_eventuallyEq (stepMap_eventuallyEq_of_notMem hρ hbox v hq)

omit [IsManifold I ∞ M] in
/-- The derivative of a step, read in the chart, at a point of the axis which `g` sends into the
domain of the chart: the second basis vector gets the additional image `μ • v`, where `μ` is the
value of the window function. -/
theorem fderiv_chart_comp_stepMap (he : ContMDiffOn I 𝓘(ℝ, V) ∞ e e.source)
    (het : e.target = univ) (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g) (v : V) (s₀ δ ρ : ℝ) {s : ℝ}
    (hs : g (s, 0) ∈ e.source) :
    fderiv ℝ (e ∘ stepMap e g v s₀ δ ρ) (s, 0) = fderiv ℝ (e ∘ g) (s, 0) +
      (CoreTube.windowBump s₀ δ s • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v := by
  have hd : DifferentiableAt ℝ (e ∘ g) (s, 0) :=
    (contDiffAt_chart_comp he hg.contMDiffAt hs).differentiableAt (by simp)
  have hw : HasFDerivAt (fun q : ℝ × ℝ => stepWeight s₀ δ ρ q * q.2)
      (CoreTube.windowBump s₀ δ s • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, 0) := by
    have h1 := ((contDiff_stepWeight s₀ δ ρ).differentiable (by simp) (s, 0)).hasFDerivAt.mul
      (hasFDerivAt_snd (𝕜 := ℝ) (p := ((s, 0) : ℝ × ℝ)))
    simp only [stepWeight_axis, zero_smul, add_zero] at h1
    exact h1
  have hsum : HasFDerivAt (fun q : ℝ × ℝ => (e ∘ g) q + (stepWeight s₀ δ ρ q * q.2) • v)
      (fderiv ℝ (e ∘ g) (s, 0) +
        (CoreTube.windowBump s₀ δ s • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v) (s, 0) :=
    hd.hasFDerivAt.add (hw.smul_const v)
  rw [← hsum.fderiv]
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [(e.open_source.preimage hg.continuous).mem_nhds hs] with q hq
  rw [Function.comp_apply, stepMap_of_mem v s₀ δ ρ hq]
  exact e.right_inv (by rw [het]; exact mem_univ _)

end Step

/-! ### A generic vector -/

/-- **A generic vector is transverse.**  Let `ν`, `T` be fields along an open set `W` of the
line, with values in a vector space of dimension at least three, and `lam` a function without
zeros on `W`, all continuously differentiable.  Then there is a vector `v` such that the field
`ν + lam • v` is nowhere on `W` a multiple of `T`. -/
theorem exists_forall_add_smul_ne [FiniteDimensional ℝ V] (hV : 2 < Module.finrank ℝ V)
    {W : Set ℝ} (hW : IsOpen W) {ν T : ℝ → V} {lam : ℝ → ℝ} (hν : ContDiffOn ℝ 1 ν W)
    (hT : ContDiffOn ℝ 1 T W) (hlam : ContDiffOn ℝ 1 lam W) (hpos : ∀ s ∈ W, lam s ≠ 0) :
    ∃ v : V, ∀ s ∈ W, ∀ μ : ℝ, ν s + lam s • v ≠ μ • T s := by
  let _ : MeasurableSpace V := borel V
  have _ : BorelSpace V := ⟨rfl⟩
  set G : V × (ℝ × ℝ) → V := fun z => ν z.2.1 + lam z.2.1 • z.1 - z.2.2 • T z.2.1 with hG
  set Ω : Set (V × (ℝ × ℝ)) := {z | z.2.1 ∈ W} with hΩ
  have hΩo : IsOpen Ω := hW.preimage (continuous_fst.comp continuous_snd)
  have hs : ContDiffOn ℝ 1 (fun z : V × (ℝ × ℝ) => z.2.1) Ω :=
    (contDiff_fst.comp contDiff_snd).contDiffOn
  have hmaps : MapsTo (fun z : V × (ℝ × ℝ) => z.2.1) Ω W := fun z hz => hz
  have hGs : ContDiffOn ℝ 1 G Ω :=
    ((hν.comp hs hmaps).add ((hlam.comp hs hmaps).smul contDiff_fst.contDiffOn)).sub
      ((contDiff_snd.comp contDiff_snd).contDiffOn.smul (hT.comp hs hmaps))
  have hdim : Module.finrank ℝ (ℝ × ℝ) < Module.finrank ℝ V := by
    rw [Module.finrank_prod, Module.finrank_self]
    exact hV
  have hsurj : ∀ z ∈ Ω, G z = 0 →
      Function.Surjective (fderiv ℝ G z ∘L ContinuousLinearMap.inl ℝ V (ℝ × ℝ)) := by
    rintro ⟨v, x⟩ hz -
    have hd : DifferentiableAt ℝ G (v, x) :=
      (hGs.contDiffAt (hΩo.mem_nhds hz)).differentiableAt (by simp)
    have h0 : HasFDerivAt (fun v' : V => ((v', x) : V × (ℝ × ℝ)))
        (ContinuousLinearMap.inl ℝ V (ℝ × ℝ)) v :=
      (hasFDerivAt_id v).prodMk (hasFDerivAt_const x v)
    have h1 : HasFDerivAt (fun v' : V => G (v', x))
        ((fderiv ℝ G (v, x)).comp (ContinuousLinearMap.inl ℝ V (ℝ × ℝ))) v :=
      HasFDerivAt.comp (g := G) (f := fun v' : V => ((v', x) : V × (ℝ × ℝ))) v
        hd.hasFDerivAt h0
    have h2 : HasFDerivAt (fun v' : V => G (v', x))
        (lam x.1 • ContinuousLinearMap.id ℝ V) v := by
      have h3 : HasFDerivAt (fun v' : V => ν x.1 + lam x.1 • v' - x.2 • T x.1)
          (lam x.1 • ContinuousLinearMap.id ℝ V) v :=
        (((hasFDerivAt_id v).const_smul (lam x.1)).const_add (ν x.1)).sub_const _
      exact h3
    have h4 := h1.unique h2
    intro y
    refine ⟨(lam x.1)⁻¹ • y, ?_⟩
    rw [h4]
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply]
    rw [smul_smul, mul_inv_cancel₀ (hpos x.1 hz), one_smul]
  have hae := ParamTransversality.ae_ne_zero (Measure.addHaar : Measure V) hΩo hGs hdim hsurj
  obtain ⟨v, hv⟩ := hae.exists
  refine ⟨v, fun s hs μ h => hv (s, μ) hs ?_⟩
  show ν s + lam s • v - μ • T s = 0
  rw [h, sub_self]


/-! ### One step of the construction -/

/-- **A uniform height over a window.**  If an open set of the plane invariant under the
translation by the first basis vector contains the points of the first axis over a periodic
window, it contains the points within a uniform height of them. -/
theorem exists_pos_forall_mem_of_window {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hper : ∀ s t, ((s + 1, t) : ℝ × ℝ) ∈ O ↔ ((s, t) : ℝ × ℝ) ∈ O) {s₀ δ : ℝ}
    (h : ∀ s, Real.cos (2 * Real.pi * δ) ≤ Real.cos (2 * Real.pi * (s - s₀)) →
      ((s, 0) : ℝ × ℝ) ∈ O) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ s t, Real.cos (2 * Real.pi * δ) ≤ Real.cos (2 * Real.pi * (s - s₀)) →
      |t| ≤ ρ → ((s, t) : ℝ × ℝ) ∈ O := by
  set W : Set ℝ := {s | Real.cos (2 * Real.pi * δ) ≤ Real.cos (2 * Real.pi * (s - s₀))} with hW
  have hWc : IsClosed W := isClosed_le continuous_const (by fun_prop)
  set K₀ : Set (ℝ × ℝ) := (fun s : ℝ => ((s, 0) : ℝ × ℝ)) '' (W ∩ Icc 0 1) with hK₀
  have hK₀c : IsCompact K₀ :=
    (isCompact_Icc.inter_left hWc).image (continuous_id.prodMk continuous_const)
  have hsub : K₀ ⊆ O := by
    rintro _ ⟨s, ⟨hs, -⟩, rfl⟩
    exact h s hs
  obtain ⟨d, hd, hthick⟩ := hK₀c.exists_thickening_subset_open hO hsub
  refine ⟨d / 2, by positivity, fun s t hs ht => ?_⟩
  have hW' : Int.fract s ∈ W := by
    rw [hW, mem_ofPred_eq, Int.fract,
      show 2 * Real.pi * (s - ⌊s⌋ - s₀) = 2 * Real.pi * (s - s₀) - ⌊s⌋ * (2 * Real.pi) by ring,
      Real.cos_sub_int_mul_two_pi]
    exact hs
  have hmem : ((Int.fract s, t) : ℝ × ℝ) ∈ Metric.thickening d K₀ := by
    rw [Metric.mem_thickening_iff]
    refine ⟨(Int.fract s, 0), ⟨Int.fract s, ⟨hW', Int.fract_nonneg s,
      (Int.fract_lt_one s).le⟩, rfl⟩, ?_⟩
    rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, max_eq_right (abs_nonneg t)]
    linarith
  have hval := Skein.apply_add_int_of_periodic (f := fun q : ℝ × ℝ => q ∈ O)
    (fun s t => propext (hper s t)) ⌊s⌋ (Int.fract s) t
  rw [Int.fract_add_floor] at hval
  exact hval.mpr (hthick hmem)

omit [IsManifold I ∞ M] in
/-- **One step of the construction of a framing.**  Let `g` be a smooth map of the plane into
`M` with period `1` in the first variable which is the immersed closed curve `c` on the first
axis, and `e` a smooth chart onto a vector space of dimension at least three which contains the
curve over a periodic window.  Then there is a map `g'` with the same properties whose
differential is injective at the points of the first axis over the interior of the window, and
wherever the differential of `g` was. -/
theorem exists_step [FiniteDimensional ℝ V] (hV : 2 < Module.finrank ℝ V)
    {e : OpenPartialHomeomorph M V} (he : ContMDiffOn I 𝓘(ℝ, V) ∞ e e.source)
    (hes : ContMDiff 𝓘(ℝ, V) I ∞ e.symm) (het : e.target = univ) {c : ℝ → M}
    (himm : ∀ s, Function.Injective (mfderiv 𝓘(ℝ, ℝ) I c s)) {g : ℝ × ℝ → M}
    (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g) (hper : ∀ s t, g (s + 1, t) = g (s, t))
    (hgc : ∀ s, g (s, 0) = c s) (s₀ δ : ℝ)
    (hwin : ∀ s, Real.cos (2 * Real.pi * δ) ≤ Real.cos (2 * Real.pi * (s - s₀)) →
      c s ∈ e.source) :
    ∃ g' : ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g' ∧ (∀ s t, g' (s + 1, t) = g' (s, t)) ∧
      (∀ s, g' (s, 0) = c s) ∧
      (∀ s, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I g (s, 0)) →
        Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I g' (s, 0))) ∧
      ∀ s, Real.cos (2 * Real.pi * δ) < Real.cos (2 * Real.pi * (s - s₀)) →
        Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I g' (s, 0)) := by
  have hO : IsOpen (g ⁻¹' e.source) := e.open_source.preimage hg.continuous
  obtain ⟨ρ, hρ, hbox⟩ := exists_pos_forall_mem_of_window hO
    (fun s t => by
      show g (s + 1, t) ∈ e.source ↔ g (s, t) ∈ e.source
      rw [hper])
    (s₀ := s₀) (δ := δ) (fun s hs => by
      show g (s, 0) ∈ e.source
      rw [hgc]
      exact hwin s hs)
  have haxis : Continuous fun s : ℝ => ((s, 0) : ℝ × ℝ) := continuous_id.prodMk continuous_const
  have haxisd : ContDiff ℝ ∞ fun s : ℝ => ((s, 0) : ℝ × ℝ) := contDiff_id.prodMk contDiff_const
  have hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c := by
    have h1 : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun s : ℝ => g (s, 0) := hg.comp haxisd.contMDiff
    exact h1.congr fun s => (hgc s).symm
  -- the fields read in the chart
  set W : Set ℝ := {s | g (s, 0) ∈ e.source} with hW
  have hWo : IsOpen W := hO.preimage haxis
  have hgO : ContDiffOn ℝ ∞ (e ∘ g) (g ⁻¹' e.source) := fun q hq =>
    (contDiffAt_chart_comp he hg.contMDiffAt hq).contDiffWithinAt
  have hD : ContDiffOn ℝ 1 (fun s : ℝ => fderiv ℝ (e ∘ g) (s, 0)) W :=
    (hgO.fderiv_of_isOpen hO (m := 1) (by norm_cast)).comp
      (haxisd.of_le (by simp)).contDiffOn fun s hs => hs
  set ν : ℝ → V := fun s => fderiv ℝ (e ∘ g) (s, 0) (0, 1) with hν
  set T : ℝ → V := fun s => fderiv ℝ (e ∘ g) (s, 0) (1, 0) with hT
  set W₀ : Set ℝ := {s | Real.cos (2 * Real.pi * δ) < Real.cos (2 * Real.pi * (s - s₀))}
    with hW₀
  have hW₀o : IsOpen W₀ := isOpen_lt continuous_const (by fun_prop)
  have hW₀W : W₀ ⊆ W := fun s hs => by
    show g (s, 0) ∈ e.source
    rw [hgc]
    exact hwin s (le_of_lt hs)
  obtain ⟨v, hv⟩ := exists_forall_add_smul_ne hV hW₀o (ν := ν) (T := T)
    (lam := CoreTube.windowBump s₀ δ) ((hD.clm_apply contDiffOn_const).mono hW₀W)
    ((hD.clm_apply contDiffOn_const).mono hW₀W)
    ((CoreTube.contDiff_windowBump s₀ δ).of_le (by simp)).contDiffOn
    (fun s hs => (CoreTube.windowBump_pos hs).ne')
  -- the velocity of the curve in the chart does not vanish
  have hTne : ∀ s ∈ W, T s ≠ 0 := by
    intro s hs h0
    have hcs : c s ∈ e.source := by
      rw [← hgc]
      exact hs
    have hd : DifferentiableAt ℝ (e ∘ g) (s, 0) :=
      (contDiffAt_chart_comp he hg.contMDiffAt hs).differentiableAt (by simp)
    have h1 : HasFDerivAt (fun s : ℝ => (e ∘ g) (s, 0))
        ((fderiv ℝ (e ∘ g) (s, 0)).comp
          ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ))) s :=
      HasFDerivAt.comp (g := e ∘ g) (f := fun s : ℝ => ((s, 0) : ℝ × ℝ)) s hd.hasFDerivAt
        ((hasFDerivAt_id s).prodMk (hasFDerivAt_const (0 : ℝ) s))
    have h2 : (fun s : ℝ => (e ∘ g) (s, 0)) = e ∘ c := funext fun s => by
      simp only [Function.comp_apply, hgc]
    rw [h2] at h1
    have h3 : fderiv ℝ (e ∘ c) s 1 = 0 := by
      rw [h1.fderiv]
      exact h0
    have h4 := (fderiv_chart_comp_eq_zero_iff he hes hc.contMDiffAt hcs).1 h3
    have h5 : (1 : ℝ) = 0 := himm s (h4.trans (map_zero _).symm)
    exact one_ne_zero h5
  have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (stepMap e g v s₀ δ ρ) :=
    contMDiff_stepMap he hes hg v hρ hbox
  -- the derivative of the new map in the chart
  have hsplit : ∀ (L : ℝ × ℝ →L[ℝ] V) (a b : ℝ), L (a, b) = a • L (1, 0) + b • L (0, 1) := by
    intro L a b
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  have hinj : ∀ s ∈ W, Function.Injective (fderiv ℝ (e ∘ stepMap e g v s₀ δ ρ) (s, 0)) →
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (stepMap e g v s₀ δ ρ) (s, 0)) := by
    intro s hs h
    refine (injective_fderiv_chart_comp_iff he hes hsm.contMDiffAt ?_).1 h
    rw [stepMap_axis]
    exact hs
  have hgain : ∀ s ∈ W₀,
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (stepMap e g v s₀ δ ρ) (s, 0)) := by
    intro s hs
    refine hinj s (hW₀W hs) ((injective_iff_map_eq_zero _).2 ?_)
    rintro ⟨a, b⟩ hab
    rw [fderiv_chart_comp_stepMap he het hg v s₀ δ ρ (hW₀W hs)] at hab
    simp only [add_apply, ContinuousLinearMap.smulRight_apply,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_snd',
      smul_eq_mul] at hab
    rw [hsplit] at hab
    have hb : b = 0 := by
      by_contra hb
      refine hv s hs (-(a / b)) ?_
      have h1 : b • (ν s + CoreTube.windowBump s₀ δ s • v) = b • (-(a / b)) • T s := by
        rw [smul_smul, mul_neg, mul_div_cancel₀ a hb, smul_add, smul_smul, neg_smul,
          eq_neg_iff_add_eq_zero, ← hab, mul_comm b]
        abel
      exact smul_right_injective V hb h1
    subst hb
    simp only [zero_smul, add_zero, mul_zero] at hab
    have ha : a = 0 := by
      rcases smul_eq_zero.1 hab with h | h
      · exact h
      · exact absurd h (hTne s (hW₀W hs))
    rw [ha]
    rfl
  refine ⟨stepMap e g v s₀ δ ρ, hsm, fun s t => stepMap_add_one hper v s₀ δ ρ s t,
    fun s => by rw [stepMap_axis, hgc], fun s hs => ?_, hgain⟩
  by_cases hsW₀ : s ∈ W₀
  · exact hgain s hsW₀
  · have hlam : CoreTube.windowBump s₀ δ s = 0 := CoreTube.windowBump_eq_zero (not_lt.1 hsW₀)
    by_cases hsW : s ∈ W
    · refine hinj s hsW ?_
      rw [fderiv_chart_comp_stepMap he het hg v s₀ δ ρ hsW, hlam, zero_smul,
        ContinuousLinearMap.zero_smulRight, add_zero]
      exact (injective_fderiv_chart_comp_iff he hes hg.contMDiffAt hsW).2 hs
    · have heq := stepMap_eventuallyEq_of_notMem (e := e) (s₀ := s₀) (δ := δ) hρ hbox v hsW
      rw [heq.mfderiv_eq]
      exact hs

/-! ### Windows along a curve, and the framing -/

/-- **Windows exist.**  Around every parameter `s₀` of a closed curve in the interior of a
three-manifold there are a smooth chart onto `ℝ³` with smooth inverse and a periodic window
about `s₀` over which the curve lies in the domain of the chart. -/
theorem exists_window (hE : Module.finrank ℝ E = 3) {c : ℝ → M} (hc : Continuous c)
    (hper : ∀ s, c (s + 1) = c s) (hint : ∀ s, I.IsInteriorPoint (c s)) (s₀ : ℝ) :
    ∃ (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))) (δ : ℝ),
      ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ e e.source ∧
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ e.symm ∧ e.target = univ ∧ 0 < δ ∧
      δ ≤ 1 / 2 ∧
      ∀ s, Real.cos (2 * Real.pi * δ) ≤ Real.cos (2 * Real.pi * (s - s₀)) → c s ∈ e.source := by
  have hfin : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  obtain ⟨L⟩ : Nonempty (EuclideanSpace ℝ (Fin 3) ≃L[ℝ] E) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by
      rw [finrank_euclideanSpace_fin, hE])
  obtain ⟨e, hxe, -, -, het, he, hes, -⟩ :=
    Manifold.exists_openPartialHomeomorph_of_isInteriorPoint L (hint s₀) univ_mem
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    (hc.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hxe))
  have hδ : 0 < min (r / 2) (1 / 2) := lt_min (by positivity) (by norm_num)
  have hδ' : min (r / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
  refine ⟨e, min (r / 2) (1 / 2), he, hes, het, hδ, hδ', fun s hs => ?_⟩
  obtain ⟨k, hk⟩ := CoreTube.exists_int_abs_sub_le_of_cos_le hδ hδ' hs
  have hmem : s - k ∈ Metric.ball s₀ r := by
    rw [Metric.mem_ball, Real.dist_eq, show s - k - s₀ = s - s₀ - k by ring]
    exact lt_of_le_of_lt hk (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  have h1 : c (s - k) ∈ e.source := hball hmem
  have h2 : c (s - k + k) = c (s - k) := by
    have hp : Function.Periodic c 1 := hper
    have := (hp.int_mul k) (s - k)
    simpa using this
  rw [sub_add_cancel] at h2
  rw [h2]
  exact h1

/-- **A closed curve of a three-manifold is framed.**  An immersed smooth closed curve `c` in
the interior of a three-manifold is the restriction to the first axis of a smooth map of the
plane, of period `1` in the first variable, whose differential is injective at the points of the
first axis. -/
theorem exists_contMDiff_injective_mfderiv_axis (hE : Module.finrank ℝ E = 3) {c : ℝ → M}
    (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) (hper : ∀ s, c (s + 1) = c s)
    (himm : ∀ s, Function.Injective (mfderiv 𝓘(ℝ, ℝ) I c s))
    (hint : ∀ s, I.IsInteriorPoint (c s)) :
    ∃ g : ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g ∧ (∀ s t, g (s + 1, t) = g (s, t)) ∧
      (∀ s, g (s, 0) = c s) ∧ ∀ s, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I g (s, 0)) := by
  choose e δ he hes het hδ hδ' hwin using exists_window hE hc.continuous hper hint
  set U : ℝ → Set ℝ := fun s₀ =>
    {s | Real.cos (2 * Real.pi * δ s₀) < Real.cos (2 * Real.pi * (s - s₀))} with hU
  have hUo : ∀ s₀, IsOpen (U s₀) := fun s₀ => isOpen_lt continuous_const (by fun_prop)
  obtain ⟨t, ht⟩ := isCompact_Icc.elim_finite_subcover U hUo
    (fun s (_ : s ∈ Icc (0 : ℝ) 1) =>
      mem_iUnion.2 ⟨s, CoreTube.cos_lt_cos_self (hδ s) (hδ' s) s⟩)
  have hV : 2 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  have key : ∀ t : Finset ℝ, ∃ g : ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g ∧
      (∀ s t, g (s + 1, t) = g (s, t)) ∧ (∀ s, g (s, 0) = c s) ∧
      ∀ s₀ ∈ t, ∀ s ∈ U s₀, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I g (s, 0)) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      exact ⟨fun q => c q.1, hc.comp contDiff_fst.contMDiff, fun s t => hper s, fun s => rfl,
        fun s₀ hs₀ => absurd hs₀ (Finset.notMem_empty _)⟩
    | insert a t _ ih =>
      obtain ⟨g, hg, hgper, hgc, hinj⟩ := ih
      obtain ⟨g', hg', hg'per, hg'c, hkeep, hgain⟩ :=
        exists_step hV (he a) (hes a) (het a) himm hg hgper hgc a (δ a) (hwin a)
      refine ⟨g', hg', hg'per, hg'c, fun s₀ hs₀ s hs => ?_⟩
      rcases Finset.mem_insert.1 hs₀ with rfl | h
      · exact hgain s hs
      · exact hkeep s (hinj s₀ h s hs)
  obtain ⟨g, hg, hgper, hgc, hinj⟩ := key t
  refine ⟨g, hg, hgper, hgc, fun s => ?_⟩
  have hfr : Int.fract s ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  obtain ⟨s₀, hs₀, hmem⟩ := mem_iUnion₂.1 (ht hfr)
  refine hinj s₀ hs₀ s ?_
  have h1 : Real.cos (2 * Real.pi * (Int.fract s - s₀)) = Real.cos (2 * Real.pi * (s - s₀)) := by
    rw [Int.fract, show 2 * Real.pi * (s - ⌊s⌋ - s₀) = 2 * Real.pi * (s - s₀) -
      ⌊s⌋ * (2 * Real.pi) by ring, Real.cos_sub_int_mul_two_pi]
  have h2 : Real.cos (2 * Real.pi * δ s₀) < Real.cos (2 * Real.pi * (Int.fract s - s₀)) := hmem
  rw [h1] at h2
  exact h2

end Skein.CoreFraming

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **Every core system is framed.**  A system of disjoint embedded closed curves in the
interior of a three-manifold is the system of cores of a family of bands. -/
theorem IsCoreSystem.exists_isBandFamily [T2Space M] (hE : Module.finrank ℝ E = 3) {n : ℕ}
    {c : Fin n → ℝ → M} (hc : IsCoreSystem I c) :
    ∃ b : Fin n → ℝ × ℝ → M, IsBandFamily I b ∧ ∀ i s, b i (s, 0) = c i s := by
  obtain ⟨hsm, hper, himm, hinj, hint⟩ := hc
  choose g hg hgper hgc hginj using fun i =>
    CoreFraming.exists_contMDiff_injective_mfderiv_axis hE (hsm i) (hper i) (himm i) (hint i)
  have hgerm : IsBandGerm I g := by
    refine ⟨hg, hgper, hginj, fun i j s s' h => ?_, fun i s => ?_⟩
    · rw [hgc, hgc] at h
      exact hinj i j s s' h
    · rw [hgc]
      exact hint i s
  obtain ⟨ε, hε, hfam⟩ := exists_pos_forall_isBandFamily_thinBand (Φ := fun _ => g)
    (fun i => (hg i).comp contDiff_snd.contMDiff) (fun _ _ => hgerm)
  refine ⟨thinBand ε g, hfam 0 (left_mem_Icc.2 zero_le_one) ε hε le_rfl, fun i s => ?_⟩
  rw [thinBand_apply, mul_zero, hgc]

end Skein.Fibred
