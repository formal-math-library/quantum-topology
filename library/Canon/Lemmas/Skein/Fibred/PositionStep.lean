/-
General position of the shadows of a core system over one more disc of a fibre chart.
-/
import Canon.Lemmas.Skein.Fibred.ChartChange
import Canon.Lemmas.Reidemeister.Smooth.StaticSmall
import Canon.Lemmas.Diagram.PlaneDet

/-!
# General position over one more disc

Let `p : M → F` be a fibred map, `ψ` a fibre chart over the chart `e` of `F`, and `c` a core
system whose shadows are regular over a subset `K` of `F`.  The cores are pushed horizontally in
the fibre chart by a small polynomial field, damped by a bump function of the shadow which is `1`
over the disc of radius `3 / 2` about `x₀` in the chart `e` and vanishes outside the disc of
radius `7 / 4`.  For almost every small field the pushed cores have regular shadows over the disc
of radius `1`, and they still have regular shadows over a given closed set in the interior of
`K`, because general position is an open condition.

## Main definitions and results

* `Skein.Fibred.cutAlong`: a function of the chart shadow along a curve, extended by zero.
* `Skein.Fibred.damp`, `Skein.Fibred.chartCore`: the damping functions of the cores and the cores
  read in the fibre chart, cut off outside a larger disc.
* `Skein.Fibred.pushCore`: the pushed cores.
* `Skein.Fibred.IsFibreChart.exists_isCoreFamily_isRegularOver_union_of_eventually`: general
  position over one more disc.
-/

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open Reidemeister (shadowL SameParam IsGenericOn)
open Reidemeister.Smooth (staticLift staticPert pertField horizLift)

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]
  {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}

/-! ### Parameter points -/

/-- Two parameter points of circles of period `1` are the same point exactly if they lie on the
same circle and the parameters differ by an integer. -/
theorem sameParam_one_iff {ι : Type*} {i j : ι} {s t : ℝ} :
    SameParam 1 i j s t ↔ i = j ∧ ∃ k : ℤ, t = s + k := by
  constructor
  · rintro ⟨hij, k, hk⟩
    exact ⟨hij, -k, by push_cast; linarith⟩
  · rintro ⟨hij, k, hk⟩
    exact ⟨hij, -k, by push_cast; linarith⟩

/-! ### Discs of the base chart -/

/-- The disc of radius `r` about `x₀` in the chart `e`, as a subset of the base. -/
def chartDisc (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (x₀ : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : Set F :=
  e.symm '' closedBall x₀ r

namespace IsFibreChart

/-- A point of the base lies in a disc of the base chart exactly if it lies in the domain of the
chart and the chart maps it into the closed ball. -/
theorem mem_chartDisc_iff (h : IsFibreChart o p e ψ) {x₀ : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {y : F} : y ∈ chartDisc e x₀ r ↔ y ∈ e.source ∧ dist (e y) x₀ ≤ r := by
  unfold chartDisc
  rw [h.mem_symm_image_iff, mem_closedBall]

/-- The discs of the base chart are compact. -/
theorem isCompact_chartDisc (h : IsFibreChart o p e ψ) (x₀ : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    IsCompact (chartDisc e x₀ r) :=
  h.isCompact_symm_image (isCompact_closedBall x₀ r)

/-- The discs of the base chart are closed. -/
theorem isClosed_chartDisc [T2Space F] (h : IsFibreChart o p e ψ) (x₀ : EuclideanSpace ℝ (Fin 2))
    (r : ℝ) : IsClosed (chartDisc e x₀ r) :=
  (h.isCompact_chartDisc x₀ r).isClosed

end IsFibreChart

/-! ### Functions of the chart shadow along a curve -/

open Classical in
/-- The function `f` of the shadow of the curve `σ` read in the chart `e`, extended by zero to
the parameters whose shadow is outside the domain of the chart. -/
def cutAlong (p : M → F) (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (σ : ℝ → M) (s : ℝ) : ℝ :=
  if p (σ s) ∈ e.source then f (e (p (σ s))) else 0

omit [TopologicalSpace M] in
/-- Where the shadow lies in the domain of the chart, the extended function is the function of
the chart shadow. -/
theorem cutAlong_of_mem {f : EuclideanSpace ℝ (Fin 2) → ℝ} {σ : ℝ → M} {s : ℝ}
    (hs : p (σ s) ∈ e.source) : cutAlong p e f σ s = f (e (p (σ s))) := by
  simp [cutAlong, hs]

omit [TopologicalSpace M] in
/-- Where the shadow lies outside the domain of the chart, the extended function vanishes. -/
theorem cutAlong_of_notMem {f : EuclideanSpace ℝ (Fin 2) → ℝ} {σ : ℝ → M} {s : ℝ}
    (hs : p (σ s) ∉ e.source) : cutAlong p e f σ s = 0 := by
  simp [cutAlong, hs]

omit [TopologicalSpace M] in
/-- The extended function depends only on the point of the curve. -/
theorem cutAlong_congr {f : EuclideanSpace ℝ (Fin 2) → ℝ} {σ : ℝ → M} {s t : ℝ}
    (hst : σ s = σ t) : cutAlong p e f σ s = cutAlong p e f σ t := by
  unfold cutAlong
  rw [hst]

omit [TopologicalSpace M] in
/-- Where the extended function does not vanish, the shadow lies in the domain of the chart and
the function does not vanish at the chart shadow. -/
theorem mem_source_of_cutAlong_ne_zero {f : EuclideanSpace ℝ (Fin 2) → ℝ} {σ : ℝ → M} {s : ℝ}
    (hs : cutAlong p e f σ s ≠ 0) : p (σ s) ∈ e.source ∧ f (e (p (σ s))) ≠ 0 := by
  by_cases hm : p (σ s) ∈ e.source
  · exact ⟨hm, by rwa [cutAlong_of_mem hm] at hs⟩
  · exact absurd (cutAlong_of_notMem hm) hs

/-- A smooth function of the chart shadow which vanishes outside a disc, extended by zero along a
smooth curve of interior points and multiplied by a function which is smooth where the shadow of
the curve lies in the domain of the chart, is smooth. -/
theorem IsFibreChart.contDiff_cutAlong_smul [T2Space F] (h : IsFibreChart o p e ψ)
    (hp : IsFibred o p) {σ : ℝ → M} (hσ : ContMDiff 𝓘(ℝ, ℝ) I ∞ σ)
    (hint : ∀ s, I.IsInteriorPoint (σ s)) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ ∞ f) {x₀ : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hfr : ∀ x, r < dist x x₀ → f x = 0) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B : ℝ → V} (hB : ∀ s, p (σ s) ∈ e.source → ContDiffAt ℝ ∞ B s) :
    ContDiff ℝ ∞ fun s => cutAlong p e f σ s • B s := by
  have hcont : Continuous fun s => p (σ s) := hp.continuous_comp hσ.continuous hint
  refine contDiff_iff_contDiffAt.2 fun s => ?_
  by_cases hs : p (σ s) ∈ e.source
  · have h1 : ContDiffAt ℝ ∞ (fun t => f (e (p (σ t)))) s :=
      hf.contDiffAt.comp s (h.contDiffAt_comp hσ (hint s) hs)
    have h2 : (fun t => cutAlong p e f σ t) =ᶠ[𝓝 s] fun t => f (e (p (σ t))) := by
      filter_upwards [hcont.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hs)] with t ht
      exact cutAlong_of_mem ht
    exact (h1.congr_of_eventuallyEq h2).smul (hB s hs)
  · have h1 : p (σ s) ∉ chartDisc e x₀ r := fun hmem => hs (h.mem_chartDisc_iff.1 hmem).1
    have h2 : (fun t => cutAlong p e f σ t • B t) =ᶠ[𝓝 s] fun _ => (0 : V) := by
      filter_upwards [hcont.continuousAt.preimage_mem_nhds
        ((h.isClosed_chartDisc x₀ r).isOpen_compl.mem_nhds h1)] with t ht
      by_cases hm : p (σ t) ∈ e.source
      · have h3 : r < dist (e (p (σ t))) x₀ := by
          by_contra hcon
          exact ht (h.mem_chartDisc_iff.2 ⟨hm, not_lt.1 hcon⟩)
        rw [cutAlong_of_mem hm, hfr _ h3, zero_smul]
      · rw [cutAlong_of_notMem hm, zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq h2

/-! ### The damping functions and the cores in the fibre chart -/

/-- A bump function on the plane which is `1` on the disc of radius `3 / 2` about `x₀` and
vanishes outside the disc of radius `7 / 4`. -/
def bumpIn (x₀ : EuclideanSpace ℝ (Fin 2)) : ContDiffBump x₀ :=
  ⟨3 / 2, 7 / 4, by norm_num, by norm_num⟩

/-- A bump function on the plane which is `1` on the disc of radius `3` about `x₀` and vanishes
outside the disc of radius `7 / 2`. -/
def bumpOut (x₀ : EuclideanSpace ℝ (Fin 2)) : ContDiffBump x₀ :=
  ⟨3, 7 / 2, by norm_num, by norm_num⟩

section Push

variable (p e ψ) (x₀ : EuclideanSpace ℝ (Fin 2)) {n : ℕ} (c : Fin n → ℝ → M)

/-- The damping function of the `i`-th core: the inner bump function of its chart shadow,
extended by zero. -/
def damp (i : Fin n) (s : ℝ) : ℝ :=
  cutAlong p e (bumpIn x₀) (c i) s

/-- The `i`-th core read in the fibre chart and cut off by the outer bump function of its chart
shadow: a closed curve in `ℝ³` which is the core read in the fibre chart where the chart shadow
lies in the disc of radius `3`. -/
def chartCore (i : Fin n) (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  cutAlong p e (bumpOut x₀) (c i) s • fibreInv ψ (c i s)

variable {p e ψ x₀ c}

omit [TopologicalSpace M] in
/-- The damping function is `1` where the chart shadow lies in the disc of radius `3 / 2`. -/
theorem damp_eq_one {i : Fin n} {s : ℝ} (hs : p (c i s) ∈ e.source)
    (hx : dist (e (p (c i s))) x₀ ≤ 3 / 2) : damp p e x₀ c i s = 1 := by
  rw [damp, cutAlong_of_mem hs]
  exact (bumpIn x₀).one_of_mem_closedBall (mem_closedBall.2 hx)

omit [TopologicalSpace M] in
/-- Where the damping function does not vanish, the chart shadow lies in the open disc of radius
`7 / 4`. -/
theorem mem_of_damp_ne_zero {i : Fin n} {s : ℝ} (hs : damp p e x₀ c i s ≠ 0) :
    p (c i s) ∈ e.source ∧ dist (e (p (c i s))) x₀ < 7 / 4 := by
  obtain ⟨h1, h2⟩ := mem_source_of_cutAlong_ne_zero hs
  refine ⟨h1, ?_⟩
  by_contra hcon
  exact h2 ((bumpIn x₀).zero_of_le_dist (not_lt.1 hcon))

/-- The damping function vanishes where the shadow lies outside the disc of radius `7 / 4`. -/
theorem damp_eq_zero_of_notMem {i : Fin n} {s : ℝ} (h : IsFibreChart o p e ψ)
    (hs : p (c i s) ∉ chartDisc e x₀ (7 / 4)) : damp p e x₀ c i s = 0 := by
  by_contra hcon
  obtain ⟨h1, h2⟩ := mem_of_damp_ne_zero hcon
  exact hs (h.mem_chartDisc_iff.2 ⟨h1, h2.le⟩)

/-- The damping functions are smooth. -/
theorem IsFibreChart.contDiff_damp [T2Space F] (h : IsFibreChart o p e ψ) (hp : IsFibred o p)
    (hc : IsCoreSystem I c) (i : Fin n) : ContDiff ℝ ∞ (damp p e x₀ c i) := by
  have h1 := h.contDiff_cutAlong_smul hp (hc.1 i) (hc.2.2.2.2 i) (f := bumpIn x₀)
    (bumpIn x₀).contDiff (x₀ := x₀) (r := 7 / 4)
    (fun _ hx => (bumpIn x₀).zero_of_le_dist hx.le) (B := fun _ => (1 : ℝ))
    (fun _ _ => contDiffAt_const)
  have h2 : damp p e x₀ c i = fun s => cutAlong p e (bumpIn x₀) (c i) s • (1 : ℝ) := by
    funext s
    simp [damp]
  rw [h2]
  exact h1

omit [IsManifold I ∞ M] in
/-- The damping functions have period `1`. -/
theorem periodic_damp (hc : IsCoreSystem I c) (i : Fin n) :
    Function.Periodic (damp p e x₀ c i) 1 := fun s =>
  cutAlong_congr (hc.2.1 i s)

omit [TopologicalSpace M] in
/-- Where the chart shadow lies in the disc of radius `3`, the core cut off in the fibre chart is
the core read in the fibre chart. -/
theorem chartCore_eq {i : Fin n} {s : ℝ} (hs : p (c i s) ∈ e.source)
    (hx : dist (e (p (c i s))) x₀ ≤ 3) : chartCore p e ψ x₀ c i s = fibreInv ψ (c i s) := by
  rw [chartCore, cutAlong_of_mem hs, (bumpOut x₀).one_of_mem_closedBall (mem_closedBall.2 hx),
    one_smul]

/-- The cores read in the fibre chart and cut off are smooth. -/
theorem IsFibreChart.contDiff_chartCore [T2Space F] (h : IsFibreChart o p e ψ)
    (hp : IsFibred o p) (hc : IsCoreSystem I c) (i : Fin n) :
    ContDiff ℝ ∞ (chartCore p e ψ x₀ c i) :=
  h.contDiff_cutAlong_smul hp (hc.1 i) (hc.2.2.2.2 i) (f := bumpOut x₀)
    (bumpOut x₀).contDiff (x₀ := x₀) (r := 7 / 2)
    (fun _ hx => (bumpOut x₀).zero_of_le_dist hx.le)
    (fun s hs => (h.deriv_chart_shadow (hc.1 i).contMDiffAt
      (h.mem_range _ (hc.2.2.2.2 i s) hs)).1)

omit [IsManifold I ∞ M] in
/-- The cores read in the fibre chart and cut off have period `1`. -/
theorem periodic_chartCore (hc : IsCoreSystem I c) (i : Fin n) :
    Function.Periodic (chartCore p e ψ x₀ c i) 1 := fun s => by
  simp only [chartCore]
  rw [cutAlong_congr (hc.2.1 i s), hc.2.1 i s]

/-- The parameters of a core whose shadow lies in the domain of the base chart and in an open
disc form an open set. -/
theorem IsFibred.eventually_mem_disc (hp : IsFibred o p) (hc : IsCoreSystem I c) {i : Fin n}
    {s : ℝ} {r : ℝ} (hs : p (c i s) ∈ e.source) (hx : dist (e (p (c i s))) x₀ < r) :
    ∀ᶠ t in 𝓝 s, p (c i t) ∈ e.source ∧ dist (e (p (c i t))) x₀ < r :=
  (hp.continuous_comp_core hc i).continuousAt.preimage_mem_nhds
    ((e.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hs, mem_ball.2 hx⟩)

end Push

/-! ### The pushed cores -/

section Pushed

variable (S D : ℕ) (p e ψ) (x₀ : EuclideanSpace ℝ (Fin 2)) {n : ℕ} (c : Fin n → ℝ → M)

open Classical in
/-- The cores pushed horizontally in the fibre chart by the polynomial field with coefficients
`b`: where the damping function vanishes the core is not moved, elsewhere it is the image under
the fibre chart of the pushed curve `Reidemeister.Smooth.staticLift`. -/
def pushCore (b : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) (i : Fin n) (s : ℝ) : M :=
  if damp p e x₀ c i s = 0 then c i s
  else ψ (staticLift S D (damp p e x₀ c) (chartCore p e ψ x₀ c) b i s)

/-- The chart shadows of the pushed cores: the chart shadows of the cores perturbed by the
polynomial field. -/
def pushShadow :
    (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) → Fin n → ℝ → EuclideanSpace ℝ (Fin 2) :=
  staticPert S D (damp p e x₀ c) (chartCore p e ψ x₀ c)
    fun i t => shadowL (chartCore p e ψ x₀ c i t)

variable {S D p e ψ x₀ c} {b : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)} {i : Fin n}
  {s : ℝ}

omit [TopologicalSpace M] in
/-- Where the damping function vanishes, the core is not moved. -/
theorem pushCore_of_damp_eq_zero (hs : damp p e x₀ c i s = 0) :
    pushCore p e ψ S D x₀ c b i s = c i s := by
  simp [pushCore, hs]

/-- Where the chart shadow of a core lies in the disc of radius `3`, the pushed core is the image
under the fibre chart of the pushed curve. -/
theorem IsFibreChart.pushCore_eq (h : IsFibreChart o p e ψ) (hc : IsCoreSystem I c)
    (hs : p (c i s) ∈ e.source) (hx : dist (e (p (c i s))) x₀ ≤ 3) :
    pushCore p e ψ S D x₀ c b i s =
      ψ (staticLift S D (damp p e x₀ c) (chartCore p e ψ x₀ c) b i s) := by
  by_cases hd : damp p e x₀ c i s = 0
  · rw [pushCore_of_damp_eq_zero hd, Reidemeister.Smooth.staticLift_of_eq_zero _ _ _ _ hd,
      chartCore_eq hs hx, h.apply_fibreInv (h.mem_range _ (hc.2.2.2.2 i s) hs)]
  · simp [pushCore, hd]

/-- With zero coefficients the cores are not moved. -/
theorem IsFibreChart.pushCore_zero (h : IsFibreChart o p e ψ) (hc : IsCoreSystem I c) :
    pushCore p e ψ S D x₀ c 0 = c := by
  funext i s
  by_cases hd : damp p e x₀ c i s = 0
  · exact pushCore_of_damp_eq_zero hd
  · obtain ⟨h1, h2⟩ := mem_of_damp_ne_zero hd
    rw [h.pushCore_eq hc h1 (by linarith), Reidemeister.Smooth.staticLift_zero,
      chartCore_eq h1 (by linarith), h.apply_fibreInv (h.mem_range _ (hc.2.2.2.2 i s) h1)]

/-- Where the shadow of a core lies outside the disc of radius `7 / 4`, the core is not moved. -/
theorem IsFibreChart.pushCore_of_notMem (h : IsFibreChart o p e ψ)
    (hs : p (c i s) ∉ chartDisc e x₀ (7 / 4)) : pushCore p e ψ S D x₀ c b i s = c i s :=
  pushCore_of_damp_eq_zero (damp_eq_zero_of_notMem h hs)

/-- Where the chart shadow of a core lies in the disc of radius `3`, the shadow of the pushed
core lies in the domain of the base chart and its chart shadow is the perturbed chart shadow. -/
theorem IsFibreChart.proj_pushCore (h : IsFibreChart o p e ψ) (hc : IsCoreSystem I c)
    (hs : p (c i s) ∈ e.source) (hx : dist (e (p (c i s))) x₀ ≤ 3) :
    p (pushCore p e ψ S D x₀ c b i s) ∈ e.source ∧
      e (p (pushCore p e ψ S D x₀ c b i s)) = pushShadow p e ψ S D x₀ c b i s := by
  rw [h.pushCore_eq hc hs hx]
  exact ⟨h.proj_mem_source _, by
    rw [h.chart_proj, Reidemeister.Smooth.shadowL_staticLift, pushShadow]⟩

/-- The perturbed chart shadow is the chart shadow of the core moved by the damped field. -/
theorem IsFibreChart.pushShadow_eq (h : IsFibreChart o p e ψ) (hc : IsCoreSystem I c)
    (hs : p (c i s) ∈ e.source) (hx : dist (e (p (c i s))) x₀ ≤ 3) :
    pushShadow p e ψ S D x₀ c b i s = e (p (c i s)) +
      damp p e x₀ c i s • pertField S D b (chartCore p e ψ x₀ c i s) := by
  have h1 : shadowL (chartCore p e ψ x₀ c i s) = e (p (c i s)) := by
    rw [chartCore_eq hs hx, ← h.chart_proj_fibreInv (h.mem_range _ (hc.2.2.2.2 i s) hs)]
  rw [pushShadow, staticPert, h1]

/-- The perturbed chart shadow is as close to the chart shadow of the core as the damped field is
small. -/
theorem IsFibreChart.dist_pushShadow (h : IsFibreChart o p e ψ) (hc : IsCoreSystem I c)
    (hs : p (c i s) ∈ e.source) (hx : dist (e (p (c i s))) x₀ ≤ 3) :
    dist (pushShadow p e ψ S D x₀ c b i s) (e (p (c i s))) =
      ‖damp p e x₀ c i s • pertField S D b (chartCore p e ψ x₀ c i s)‖ := by
  rw [h.pushShadow_eq hc hs hx, dist_eq_norm, add_sub_cancel_left]

/-- Near a parameter where the chart shadow of a core lies in the open disc of radius `3`, the
pushed core is the image under the fibre chart of the pushed curve. -/
theorem IsFibreChart.eventually_pushCore_eq (h : IsFibreChart o p e ψ) (hp : IsFibred o p)
    (hc : IsCoreSystem I c) (hs : p (c i s) ∈ e.source) (hx : dist (e (p (c i s))) x₀ < 3) :
    pushCore p e ψ S D x₀ c b i =ᶠ[𝓝 s]
      fun t => ψ (staticLift S D (damp p e x₀ c) (chartCore p e ψ x₀ c) b i t) :=
  (hp.eventually_mem_disc hc hs hx).mono fun _ ht => h.pushCore_eq hc ht.1 ht.2.le

/-- Near a parameter where the chart shadow of a core lies in the open disc of radius `3`, the
chart shadow of the pushed core is the perturbed chart shadow. -/
theorem IsFibreChart.eventually_proj_pushCore (h : IsFibreChart o p e ψ) (hp : IsFibred o p)
    (hc : IsCoreSystem I c) (hs : p (c i s) ∈ e.source) (hx : dist (e (p (c i s))) x₀ < 3) :
    (fun t => e (p (pushCore p e ψ S D x₀ c b i t))) =ᶠ[𝓝 s] pushShadow p e ψ S D x₀ c b i :=
  (hp.eventually_mem_disc hc hs hx).mono fun _ ht => (h.proj_pushCore hc ht.1 ht.2.le).2

/-- Near a parameter where the chart shadow of a core lies in the open disc of radius `3`, the
core cut off in the fibre chart is the core read in the fibre chart. -/
theorem IsFibred.eventually_chartCore_eq (hp : IsFibred o p) (hc : IsCoreSystem I c)
    (hs : p (c i s) ∈ e.source) (hx : dist (e (p (c i s))) x₀ < 3) :
    chartCore p e ψ x₀ c i =ᶠ[𝓝 s] fun t => fibreInv ψ (c i t) :=
  (hp.eventually_mem_disc hc hs hx).mono fun _ ht => chartCore_eq ht.1 ht.2.le

/-- Near a parameter where the shadow of a core lies outside the disc of radius `7 / 4`, the
core is not moved. -/
theorem IsFibreChart.eventually_pushCore_eq_self [T2Space F] (h : IsFibreChart o p e ψ)
    (hp : IsFibred o p) (hc : IsCoreSystem I c) (hs : p (c i s) ∉ chartDisc e x₀ (7 / 4)) :
    pushCore p e ψ S D x₀ c b i =ᶠ[𝓝 s] c i := by
  filter_upwards [(hp.continuous_comp_core hc i).continuousAt.preimage_mem_nhds
    ((h.isClosed_chartDisc x₀ (7 / 4)).isOpen_compl.mem_nhds hs)] with t ht
  exact h.pushCore_of_notMem ht

end Pushed

/-! ### The pushed cores form core systems -/

section CoreSystem

variable {S D : ℕ} {x₀ : EuclideanSpace ℝ (Fin 2)} {n : ℕ} {c : Fin n → ℝ → M}

omit [TopologicalSpace M] in
/-- The discs of the base chart grow with the radius. -/
theorem chartDisc_mono {r r' : ℝ} (hr : r ≤ r') : chartDisc e x₀ r ⊆ chartDisc e x₀ r' :=
  image_mono (closedBall_subset_closedBall hr)

/-- Where the chart shadow of a core lies in the open disc of radius `3`, the core cut off in the
fibre chart has nonzero velocity. -/
theorem IsFibreChart.deriv_chartCore_ne_zero (h : IsFibreChart o p e ψ) (hp : IsFibred o p)
    (hc : IsCoreSystem I c) {i : Fin n} {s : ℝ} (hs : p (c i s) ∈ e.source)
    (hx : dist (e (p (c i s))) x₀ < 3) : deriv (chartCore p e ψ x₀ c i) s ≠ 0 := by
  have hr : c i s ∈ range ψ := h.mem_range _ (hc.2.2.2.2 i s) hs
  rw [(hp.eventually_chartCore_eq (ψ := ψ) hc hs hx).deriv_eq]
  have h2 : ContDiffAt ℝ ∞ (fun t => fibreInv ψ (c i t)) s :=
    (h.deriv_chart_shadow (hc.1 i).contMDiffAt hr).1
  have h3 : c i =ᶠ[𝓝 s] fun t => ψ (fibreInv ψ (c i t)) := by
    filter_upwards [(hc.1 i).continuous.continuousAt.preimage_mem_nhds
      (h.isOpen_range.mem_nhds hr)] with t ht
    exact (h.apply_fibreInv ht).symm
  have h4 : Injective (mfderiv 𝓘(ℝ, ℝ) I (fun t => ψ (fibreInv ψ (c i t))) s) := by
    rw [← h3.mfderiv_eq]
    exact hc.2.2.1 i s
  exact (h.injective_mfderiv_comp_iff (h2.differentiableAt (by simp))).1 h4

/-- Where the chart shadows of the cores lie in the disc of radius `3`, the cores cut off in the
fibre chart meet only at the same parameter point. -/
theorem IsFibreChart.sameParam_of_chartCore_eq (h : IsFibreChart o p e ψ)
    (hc : IsCoreSystem I c) {i j : Fin n} {s t : ℝ} (hs : p (c i s) ∈ e.source)
    (hx : dist (e (p (c i s))) x₀ ≤ 3) (ht : p (c j t) ∈ e.source)
    (hy : dist (e (p (c j t))) x₀ ≤ 3)
    (heq : chartCore p e ψ x₀ c i s = chartCore p e ψ x₀ c j t) :
    i = j ∧ ∃ k : ℤ, t = s + k := by
  rw [chartCore_eq hs hx, chartCore_eq ht hy] at heq
  have h1 : c i s = c j t := by
    rw [← h.apply_fibreInv (h.mem_range _ (hc.2.2.2.2 i s) hs), heq,
      h.apply_fibreInv (h.mem_range _ (hc.2.2.2.2 j t) ht)]
  exact hc.2.2.2.1 i j s t h1

/-- **The pushed cores form a core system** when the damped field is small and the pushed curves
in the fibre chart are still embedded with nonzero velocity over the disc of radius `2`. -/
theorem IsFibreChart.isCoreSystem_pushCore [T2Space F] (h : IsFibreChart o p e ψ)
    (hp : IsFibred o p) (hc : IsCoreSystem I c)
    {b : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)}
    (hclose : ∀ i t,
      ‖damp p e x₀ c i t • pertField S D b (chartCore p e ψ x₀ c i t)‖ < 1 / 4)
    (hder : ∀ i, ∀ τ ∈ {s | p (c i s) ∈ chartDisc e x₀ 2},
      deriv (staticLift S D (damp p e x₀ c) (chartCore p e ψ x₀ c) b i) τ ≠ 0)
    (hinj : ∀ i j, ∀ σ ∈ {s | p (c i s) ∈ chartDisc e x₀ 2},
      ∀ τ ∈ {s | p (c j s) ∈ chartDisc e x₀ 2},
      staticLift S D (damp p e x₀ c) (chartCore p e ψ x₀ c) b i σ =
        staticLift S D (damp p e x₀ c) (chartCore p e ψ x₀ c) b j τ → SameParam 1 i j σ τ) :
    IsCoreSystem I (pushCore p e ψ S D x₀ c b) := by
  have hθ := fun i => h.contDiff_damp (x₀ := x₀) hp hc i
  have hG := fun i => h.contDiff_chartCore (x₀ := x₀) hp hc i
  have hlift : ∀ i, ContDiff ℝ ∞
      (staticLift S D (damp p e x₀ c) (chartCore p e ψ x₀ c) b i) := fun i => by
    have h0 := Reidemeister.Smooth.contDiff_staticLift S D hθ hG i
    have h1 : ContDiff ℝ ∞ fun t : ℝ =>
        ((b, t) : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ) :=
      contDiff_const.prodMk contDiff_id
    exact h0.comp h1
  -- the points over the disc of radius `2` and the others
  have hA : ∀ i s, p (c i s) ∈ chartDisc e x₀ 2 →
      pushCore p e ψ S D x₀ c b i s =
        ψ (staticLift S D (damp p e x₀ c) (chartCore p e ψ x₀ c) b i s) ∧
      p (pushCore p e ψ S D x₀ c b i s) ∈ chartDisc e x₀ 2 := by
    intro i s hs
    obtain ⟨h1, h2⟩ := h.mem_chartDisc_iff.1 hs
    refine ⟨h.pushCore_eq hc h1 (by linarith), ?_⟩
    by_cases hd : damp p e x₀ c i s = 0
    · rw [pushCore_of_damp_eq_zero hd]
      exact hs
    · obtain ⟨-, h3⟩ := mem_of_damp_ne_zero hd
      obtain ⟨h4, h5⟩ := h.proj_pushCore (b := b) hc h1
        (by linarith : dist (e (p (c i s))) x₀ ≤ 3)
      refine h.mem_chartDisc_iff.2 ⟨h4, ?_⟩
      rw [h5]
      have h6 := h.dist_pushShadow (b := b) hc h1 (by linarith : dist (e (p (c i s))) x₀ ≤ 3)
      have h7 := hclose i s
      have h8 := dist_triangle (pushShadow p e ψ S D x₀ c b i s) (e (p (c i s))) x₀
      linarith
  have hB : ∀ i s, p (c i s) ∉ chartDisc e x₀ 2 → pushCore p e ψ S D x₀ c b i s = c i s :=
    fun i s hs => h.pushCore_of_notMem fun hmem => hs (chartDisc_mono (by norm_num) hmem)
  refine ⟨fun i s => ?_, fun i s => ?_, fun i s => ?_, fun i j s t heq => ?_, fun i s => ?_⟩
  · -- smooth
    by_cases hs : p (c i s) ∈ chartDisc e x₀ (7 / 4)
    · obtain ⟨h1, h2⟩ := h.mem_chartDisc_iff.1 hs
      have hev := h.eventually_pushCore_eq (b := b) hp hc h1
        (by linarith : dist (e (p (c i s))) x₀ < 3)
      exact ((h.contMDiff.contMDiffAt).comp s
        (hlift i).contMDiff.contMDiffAt).congr_of_eventuallyEq hev
    · exact ((hc.1 i) s).congr_of_eventuallyEq (h.eventually_pushCore_eq_self hp hc hs)
  · -- periodic
    have e1 := periodic_damp (p := p) (e := e) (x₀ := x₀) hc i s
    have e2 := periodic_chartCore (p := p) (e := e) (ψ := ψ) (x₀ := x₀) hc i s
    simp only [pushCore, staticLift]
    rw [e1, e2, hc.2.1 i s]
  · -- injective differential
    by_cases hs : p (c i s) ∈ chartDisc e x₀ (7 / 4)
    · obtain ⟨h1, h2⟩ := h.mem_chartDisc_iff.1 hs
      have hev := h.eventually_pushCore_eq (b := b) hp hc h1
        (by linarith : dist (e (p (c i s))) x₀ < 3)
      rw [hev.mfderiv_eq]
      exact (h.injective_mfderiv_comp_iff ((hlift i).differentiable (by simp) s)).2
        (hder i s (chartDisc_mono (by norm_num) hs))
    · rw [(h.eventually_pushCore_eq_self hp hc hs).mfderiv_eq]
      exact hc.2.2.1 i s
  · -- embedded
    by_cases hs : p (c i s) ∈ chartDisc e x₀ 2 <;> by_cases ht : p (c j t) ∈ chartDisc e x₀ 2
    · rw [(hA i s hs).1, (hA j t ht).1] at heq
      exact sameParam_one_iff.1 (hinj i j s hs t ht (h.injective heq))
    · exfalso
      have h1 := (hA i s hs).2
      rw [heq, hB j t ht] at h1
      exact ht h1
    · exfalso
      have h1 := (hA j t ht).2
      rw [← heq, hB i s hs] at h1
      exact hs h1
    · rw [hB i s hs, hB j t ht] at heq
      exact hc.2.2.2.1 i j s t heq
  · -- interior points
    by_cases hd : damp p e x₀ c i s = 0
    · rw [pushCore_of_damp_eq_zero hd]
      exact hc.2.2.2.2 i s
    · simp only [pushCore, hd, if_false]
      exact h.isInteriorPoint _

/-- The pushed cores with the coefficients `u • a` are jointly smooth in `u` and the
parameter. -/
theorem IsFibreChart.contMDiff_pushCore_smul [T2Space F] (h : IsFibreChart o p e ψ)
    (hp : IsFibred o p) (hc : IsCoreSystem I c)
    (a : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) (i : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => pushCore p e ψ S D x₀ c (q.1 • a) i q.2 := by
  have hθ := fun i => h.contDiff_damp (x₀ := x₀) hp hc i
  have hG := fun i => h.contDiff_chartCore (x₀ := x₀) hp hc i
  have hlift : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      staticLift S D (damp p e x₀ c) (chartCore p e ψ x₀ c) (q.1 • a) i q.2 := by
    have h0 := Reidemeister.Smooth.contDiff_staticLift S D hθ hG i
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
        ((q.1 • a, q.2) : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ) :=
      (contDiff_fst.smul contDiff_const).prodMk contDiff_snd
    exact h0.comp h1
  intro q
  by_cases hs : p (c i q.2) ∈ chartDisc e x₀ (7 / 4)
  · obtain ⟨h1, h2⟩ := h.mem_chartDisc_iff.1 hs
    have hev : (fun q : ℝ × ℝ => pushCore p e ψ S D x₀ c (q.1 • a) i q.2) =ᶠ[𝓝 q] fun q =>
        ψ (staticLift S D (damp p e x₀ c) (chartCore p e ψ x₀ c) (q.1 • a) i q.2) := by
      filter_upwards [continuousAt_snd.eventually (hp.eventually_mem_disc hc h1
        (by linarith : dist (e (p (c i q.2))) x₀ < 3))] with q' hq'
      exact h.pushCore_eq hc hq'.1 hq'.2.le
    exact (h.contMDiff.contMDiffAt.comp q hlift.contMDiff.contMDiffAt).congr_of_eventuallyEq hev
  · have hev : (fun q : ℝ × ℝ => pushCore p e ψ S D x₀ c (q.1 • a) i q.2) =ᶠ[𝓝 q] fun q =>
        c i q.2 := by
      filter_upwards [continuousAt_snd.eventually
        ((hp.continuous_comp_core hc i).continuousAt.preimage_mem_nhds
          ((h.isClosed_chartDisc x₀ (7 / 4)).isOpen_compl.mem_nhds hs))] with q' hq'
      exact h.pushCore_of_notMem hq'
    have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => c i q.2 :=
      (hc.1 i).comp contDiff_snd.contMDiff
    exact (h1 q).congr_of_eventuallyEq hev

end CoreSystem

/-! ### Regular shadows of the pushed cores -/

section Regular

variable {S D : ℕ} {x₀ : EuclideanSpace ℝ (Fin 2)} {n : ℕ} {c : Fin n → ℝ → M}

/-- On sets of parameters over which the shadows of the cores are regular and lie in the open
disc of radius `3` of the base chart, the chart shadows of the cores cut off in the fibre chart
are in general position. -/
theorem IsFibreChart.isGenericOn_chartCore (h : IsFibreChart o p e ψ) (hp : IsFibred o p)
    (hc : IsCoreSystem I c) {K : Set F} (hreg : IsRegularOver o p c K) {P : Fin n → Set ℝ}
    (hP : ∀ i, ∀ t ∈ P i,
      p (c i t) ∈ K ∧ p (c i t) ∈ e.source ∧ dist (e (p (c i t))) x₀ < 3) :
    IsGenericOn 1 (fun i t => shadowL (chartCore p e ψ x₀ c i t)) P := by
  have hev : ∀ i, ∀ t ∈ P i, (fun t => shadowL (chartCore p e ψ x₀ c i t)) =ᶠ[𝓝 t]
      fun t => e (p (c i t)) := by
    intro i t ht
    obtain ⟨-, h1, h2⟩ := hP i t ht
    filter_upwards [hp.eventually_mem_disc hc h1 h2] with t' ht'
    rw [chartCore_eq ht'.1 ht'.2.le,
      ← h.chart_proj_fibreInv (h.mem_range _ (hc.2.2.2.2 i t') ht'.1)]
  have hval : ∀ i, ∀ t ∈ P i, shadowL (chartCore p e ψ x₀ c i t) = e (p (c i t)) :=
    fun i t ht => (hev i t ht).eq_of_nhds
  refine ⟨fun i t ht => ?_, fun i j s hs t ht heq hne => ?_,
    fun i j k s hs t ht u hu h1 h2 => ?_⟩
  · beta_reduce
    rw [(hev i t ht).deriv_eq]
    exact hreg.1 e ψ h i t (hP i t ht).1 (hP i t ht).2.1
  · beta_reduce at heq ⊢
    rw [(hev i s hs).deriv_eq, (hev j t ht).deriv_eq]
    rw [hval i s hs, hval j t ht] at heq
    have h3 : p (c i s) = p (c j t) := e.injOn (hP i s hs).2.1 (hP j t ht).2.1 heq
    exact Diagram.planeDet_ne_zero_of_linearIndependent
      (hreg.2.1 e ψ h i j s t (hP i s hs).1 (hP i s hs).2.1 h3
        fun hsame => hne (sameParam_one_iff.2 hsame))
  · beta_reduce at h1 h2
    rw [hval i s hs, hval j t ht] at h1
    rw [hval j t ht, hval k u hu] at h2
    have e1 : p (c i s) = p (c j t) := e.injOn (hP i s hs).2.1 (hP j t ht).2.1 h1
    have e2 : p (c j t) = p (c k u) := e.injOn (hP j t ht).2.1 (hP k u hu).2.1 h2
    rcases hreg.2.2 i j k s t u (hP i s hs).1 e1 e2 with h3 | h3 | h3
    · exact Or.inl (sameParam_one_iff.2 h3)
    · exact Or.inr (Or.inl (sameParam_one_iff.2 h3))
    · exact Or.inr (Or.inr (sameParam_one_iff.2 h3))

/-- **The pushed cores have regular shadows over one more disc.**  Suppose the cores have regular
shadows over `K`, the damped field is small, the perturbed chart shadows are in general position
on sets `P i` containing the parameters whose chart shadow is close to a point of the closed set
`K' ⊆ K` in the disc of radius `5 / 2`, and the perturbed chart shadows are immersed, cross
transversally and have no triple points where the damping function does not vanish.  Then the
pushed cores have regular shadows over `K'` and over the disc of radius `1`. -/
theorem IsFibreChart.isRegularOver_pushCore [T2Space F] (h : IsFibreChart o p e ψ)
    (hp : IsFibred o p) (hc : IsCoreSystem I c) {K K' : Set F} (hreg : IsRegularOver o p c K)
    (hKK : K' ⊆ K) {a : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)} {δ : ℝ}
    (hδ : δ ≤ 1 / 4) {P : Fin n → Set ℝ}
    (hcs : IsCoreSystem I (pushCore p e ψ S D x₀ c a))
    (hclose : ∀ i t,
      ‖damp p e x₀ c i t • pertField S D a (chartCore p e ψ x₀ c i t)‖ < δ)
    (hP : ∀ i t, p (c i t) ∈ e.source → ∀ y ∈ K' ∩ chartDisc e x₀ (5 / 2),
      dist (e (p (c i t))) (e y) ≤ δ → t ∈ P i)
    (hgen : IsGenericOn 1 (pushShadow p e ψ S D x₀ c a) P)
    (ha1 : ∀ i t, damp p e x₀ c i t ≠ 0 → deriv (chartCore p e ψ x₀ c i) t ≠ 0 →
      deriv (pushShadow p e ψ S D x₀ c a i) t ≠ 0)
    (ha2 : ∀ i j s t, damp p e x₀ c i s ≠ 0 → damp p e x₀ c j t ≠ 0 →
      deriv (chartCore p e ψ x₀ c i) s ≠ 0 → deriv (chartCore p e ψ x₀ c j) t ≠ 0 →
      chartCore p e ψ x₀ c i s ≠ chartCore p e ψ x₀ c j t →
      pushShadow p e ψ S D x₀ c a i s = pushShadow p e ψ S D x₀ c a j t →
      Diagram.planeDet (deriv (pushShadow p e ψ S D x₀ c a i) s)
        (deriv (pushShadow p e ψ S D x₀ c a j) t) ≠ 0)
    (ha3 : ∀ i j k s t u, damp p e x₀ c i s ≠ 0 → damp p e x₀ c j t ≠ 0 →
      damp p e x₀ c k u ≠ 0 → deriv (chartCore p e ψ x₀ c i) s ≠ 0 →
      deriv (chartCore p e ψ x₀ c j) t ≠ 0 → deriv (chartCore p e ψ x₀ c k) u ≠ 0 →
      chartCore p e ψ x₀ c i s ≠ chartCore p e ψ x₀ c j t →
      chartCore p e ψ x₀ c j t ≠ chartCore p e ψ x₀ c k u →
      chartCore p e ψ x₀ c i s ≠ chartCore p e ψ x₀ c k u →
      pushShadow p e ψ S D x₀ c a i s = pushShadow p e ψ S D x₀ c a j t →
      pushShadow p e ψ S D x₀ c a j t ≠ pushShadow p e ψ S D x₀ c a k u) :
    IsRegularOver o p (pushCore p e ψ S D x₀ c a) (K' ∪ chartDisc e x₀ 1) := by
  -- the points over the open disc of radius `3`
  have hV : ∀ i s, p (c i s) ∈ e.source → dist (e (p (c i s))) x₀ < 3 →
      (fun t => e (p (pushCore p e ψ S D x₀ c a i t))) =ᶠ[𝓝 s]
        pushShadow p e ψ S D x₀ c a i ∧
      p (pushCore p e ψ S D x₀ c a i s) ∈ e.source ∧
      e (p (pushCore p e ψ S D x₀ c a i s)) = pushShadow p e ψ S D x₀ c a i s ∧
      dist (e (p (c i s))) (e (p (pushCore p e ψ S D x₀ c a i s))) < δ := by
    intro i s h1 h2
    obtain ⟨h3, h4⟩ := h.proj_pushCore (b := a) hc h1 h2.le
    refine ⟨h.eventually_proj_pushCore hp hc h1 h2, h3, h4, ?_⟩
    rw [h4, dist_comm, h.dist_pushShadow hc h1 h2.le]
    exact hclose i s
  -- the points which are not moved
  have hU : ∀ i s, p (c i s) ∉ chartDisc e x₀ (7 / 4) →
      pushCore p e ψ S D x₀ c a i =ᶠ[𝓝 s] c i :=
    fun i s hs => h.eventually_pushCore_eq_self hp hc hs
  -- a point whose new shadow is outside the disc of radius `5 / 2` is not moved
  have hT1 : ∀ i s, p (pushCore p e ψ S D x₀ c a i s) ∉ chartDisc e x₀ (5 / 2) →
      p (c i s) ∉ chartDisc e x₀ (7 / 4) := by
    intro i s hq hmem
    obtain ⟨h1, h2⟩ := h.mem_chartDisc_iff.1 hmem
    obtain ⟨-, h3, -, h5⟩ := hV i s h1 (by linarith)
    refine hq (h.mem_chartDisc_iff.2 ⟨h3, ?_⟩)
    have h6 := dist_triangle (e (p (pushCore p e ψ S D x₀ c a i s))) (e (p (c i s))) x₀
    rw [dist_comm] at h5
    linarith
  -- a point whose new shadow is in the disc of radius `5 / 2` lies over the disc of radius `3`
  have hT2 : ∀ i s, p (pushCore p e ψ S D x₀ c a i s) ∈ chartDisc e x₀ (5 / 2) →
      p (c i s) ∈ e.source ∧ dist (e (p (c i s))) x₀ < 3 := by
    intro i s hq
    by_cases hmem : p (c i s) ∈ chartDisc e x₀ (7 / 4)
    · obtain ⟨h1, h2⟩ := h.mem_chartDisc_iff.1 hmem
      exact ⟨h1, by linarith⟩
    · rw [h.pushCore_of_notMem hmem] at hq
      obtain ⟨h1, h2⟩ := h.mem_chartDisc_iff.1 hq
      exact ⟨h1, by linarith⟩
  -- a point whose new shadow is in the disc of radius `1` is a point where the field is on
  have hGood : ∀ i s, p (pushCore p e ψ S D x₀ c a i s) ∈ chartDisc e x₀ 1 →
      p (c i s) ∈ e.source ∧ dist (e (p (c i s))) x₀ ≤ 3 ∧ damp p e x₀ c i s ≠ 0 ∧
        deriv (chartCore p e ψ x₀ c i) s ≠ 0 := by
    intro i s hq1
    obtain ⟨h1, h2⟩ := hT2 i s (chartDisc_mono (by norm_num) hq1)
    obtain ⟨-, -, -, h5⟩ := hV i s h1 h2
    obtain ⟨-, h6⟩ := h.mem_chartDisc_iff.1 hq1
    have h7 : dist (e (p (c i s))) x₀ ≤ 3 / 2 := by
      have h8 := dist_triangle (e (p (c i s))) (e (p (pushCore p e ψ S D x₀ c a i s))) x₀
      linarith
    exact ⟨h1, h2.le, by rw [damp_eq_one h1 h7]; exact one_ne_zero,
      h.deriv_chartCore_ne_zero hp hc h1 h2⟩
  refine isRegularOver_of_exists_isFibreChart hcs (fun i s hQ => ?_)
    (fun i j s t hQ heq hne => ?_) (fun i j k s t u hQ h12 h23 => ?_)
  · -- the velocity
    by_cases hq : p (pushCore p e ψ S D x₀ c a i s) ∈ chartDisc e x₀ (5 / 2)
    · obtain ⟨h1, h2⟩ := hT2 i s hq
      obtain ⟨hev, h3, -, h5⟩ := hV i s h1 h2
      refine ⟨e, ψ, h, h3, ?_⟩
      rw [hev.deriv_eq]
      by_cases hq1 : p (pushCore p e ψ S D x₀ c a i s) ∈ chartDisc e x₀ 1
      · obtain ⟨-, -, g3, g4⟩ := hGood i s hq1
        exact ha1 i s g3 g4
      · have hqK : p (pushCore p e ψ S D x₀ c a i s) ∈ K' := hQ.resolve_right hq1
        exact hgen.deriv_ne_zero i s (hP i s h1 _ ⟨hqK, hq⟩ h5.le)
    · have hq1 : p (pushCore p e ψ S D x₀ c a i s) ∉ chartDisc e x₀ 1 :=
        fun hmem => hq (chartDisc_mono (by norm_num) hmem)
      have hqK : p (pushCore p e ψ S D x₀ c a i s) ∈ K' := hQ.resolve_right hq1
      have hev := hU i s (hT1 i s hq)
      have hval : pushCore p e ψ S D x₀ c a i s = c i s := hev.eq_of_nhds
      obtain ⟨e', ψ', h', hsrc⟩ := hp (c i s) (hc.2.2.2.2 i s)
      refine ⟨e', ψ', h', by rw [hval]; exact hsrc, ?_⟩
      have hev' : (fun t => e' (p (pushCore p e ψ S D x₀ c a i t))) =ᶠ[𝓝 s]
          fun t => e' (p (c i t)) := hev.mono fun _ ht => congrArg (fun x => e' (p x)) ht
      rw [hev'.deriv_eq]
      rw [hval] at hqK
      exact hreg.1 e' ψ' h' i s (hKK hqK) hsrc
  · -- double points
    by_cases hq : p (pushCore p e ψ S D x₀ c a i s) ∈ chartDisc e x₀ (5 / 2)
    · have hq' : p (pushCore p e ψ S D x₀ c a j t) ∈ chartDisc e x₀ (5 / 2) := heq ▸ hq
      obtain ⟨h1, h2⟩ := hT2 i s hq
      obtain ⟨h1', h2'⟩ := hT2 j t hq'
      obtain ⟨hev, h3, h4, h5⟩ := hV i s h1 h2
      obtain ⟨hev', -, h4', h5'⟩ := hV j t h1' h2'
      have hgeq : pushShadow p e ψ S D x₀ c a i s = pushShadow p e ψ S D x₀ c a j t := by
        rw [← h4, ← h4', heq]
      refine ⟨e, ψ, h, h3, ?_⟩
      rw [hev.deriv_eq, hev'.deriv_eq]
      apply Diagram.linearIndependent_of_planeDet_ne_zero
      by_cases hq1 : p (pushCore p e ψ S D x₀ c a i s) ∈ chartDisc e x₀ 1
      · obtain ⟨g1, g2, g3, g4⟩ := hGood i s hq1
        obtain ⟨g1', g2', g3', g4'⟩ := hGood j t (heq ▸ hq1)
        exact ha2 i j s t g3 g3' g4 g4'
          (fun hG => hne (h.sameParam_of_chartCore_eq hc g1 g2 g1' g2' hG)) hgeq
      · have hqK : p (pushCore p e ψ S D x₀ c a i s) ∈ K' := hQ.resolve_right hq1
        have hs : s ∈ P i := hP i s h1 _ ⟨hqK, hq⟩ h5.le
        have ht : t ∈ P j := hP j t h1' _ ⟨hqK, hq⟩ (by rw [heq]; exact h5'.le)
        exact hgen.transversal i j s hs t ht hgeq
          fun hsame => hne (sameParam_one_iff.1 hsame)
    · have hq' : p (pushCore p e ψ S D x₀ c a j t) ∉ chartDisc e x₀ (5 / 2) := heq ▸ hq
      have hq1 : p (pushCore p e ψ S D x₀ c a i s) ∉ chartDisc e x₀ 1 :=
        fun hmem => hq (chartDisc_mono (by norm_num) hmem)
      have hqK : p (pushCore p e ψ S D x₀ c a i s) ∈ K' := hQ.resolve_right hq1
      have hevi := hU i s (hT1 i s hq)
      have hevj := hU j t (hT1 j t hq')
      have hvi : pushCore p e ψ S D x₀ c a i s = c i s := hevi.eq_of_nhds
      have hvj : pushCore p e ψ S D x₀ c a j t = c j t := hevj.eq_of_nhds
      obtain ⟨e', ψ', h', hsrc⟩ := hp (c i s) (hc.2.2.2.2 i s)
      refine ⟨e', ψ', h', by rw [hvi]; exact hsrc, ?_⟩
      have hevi' : (fun t => e' (p (pushCore p e ψ S D x₀ c a i t))) =ᶠ[𝓝 s]
          fun t => e' (p (c i t)) := hevi.mono fun _ ht => congrArg (fun x => e' (p x)) ht
      have hevj' : (fun t => e' (p (pushCore p e ψ S D x₀ c a j t))) =ᶠ[𝓝 t]
          fun t => e' (p (c j t)) := hevj.mono fun _ ht => congrArg (fun x => e' (p x)) ht
      rw [hevi'.deriv_eq, hevj'.deriv_eq]
      rw [hvi, hvj] at heq
      rw [hvi] at hqK
      exact hreg.2.1 e' ψ' h' i j s t (hKK hqK) hsrc heq hne
  · -- triple points
    by_cases hq : p (pushCore p e ψ S D x₀ c a i s) ∈ chartDisc e x₀ (5 / 2)
    · have hq' : p (pushCore p e ψ S D x₀ c a j t) ∈ chartDisc e x₀ (5 / 2) := h12 ▸ hq
      have hq'' : p (pushCore p e ψ S D x₀ c a k u) ∈ chartDisc e x₀ (5 / 2) := h23 ▸ hq'
      obtain ⟨h1, h2⟩ := hT2 i s hq
      obtain ⟨h1', h2'⟩ := hT2 j t hq'
      obtain ⟨h1'', h2''⟩ := hT2 k u hq''
      obtain ⟨-, -, h4, h5⟩ := hV i s h1 h2
      obtain ⟨-, -, h4', h5'⟩ := hV j t h1' h2'
      obtain ⟨-, -, h4'', h5''⟩ := hV k u h1'' h2''
      have hg12 : pushShadow p e ψ S D x₀ c a i s = pushShadow p e ψ S D x₀ c a j t := by
        rw [← h4, ← h4', h12]
      have hg23 : pushShadow p e ψ S D x₀ c a j t = pushShadow p e ψ S D x₀ c a k u := by
        rw [← h4', ← h4'', h23]
      by_cases hq1 : p (pushCore p e ψ S D x₀ c a i s) ∈ chartDisc e x₀ 1
      · obtain ⟨g1, g2, g3, g4⟩ := hGood i s hq1
        obtain ⟨g1', g2', g3', g4'⟩ := hGood j t (h12 ▸ hq1)
        obtain ⟨g1'', g2'', g3'', g4''⟩ := hGood k u (h23 ▸ h12 ▸ hq1)
        by_contra hcon
        rw [not_or, not_or] at hcon
        obtain ⟨n1, n2, n3⟩ := hcon
        exact ha3 i j k s t u g3 g3' g3'' g4 g4' g4''
          (fun hG => n1 (h.sameParam_of_chartCore_eq hc g1 g2 g1' g2' hG))
          (fun hG => n2 (h.sameParam_of_chartCore_eq hc g1' g2' g1'' g2'' hG))
          (fun hG => n3 (h.sameParam_of_chartCore_eq hc g1 g2 g1'' g2'' hG)) hg12 hg23
      · have hqK : p (pushCore p e ψ S D x₀ c a i s) ∈ K' := hQ.resolve_right hq1
        have hs : s ∈ P i := hP i s h1 _ ⟨hqK, hq⟩ h5.le
        have ht : t ∈ P j := hP j t h1' _ ⟨hqK, hq⟩ (by rw [h12]; exact h5'.le)
        have hu : u ∈ P k := hP k u h1'' _ ⟨hqK, hq⟩ (by rw [h12, h23]; exact h5''.le)
        rcases hgen.no_triple i j k s hs t ht u hu hg12 hg23 with h3 | h3 | h3
        · exact Or.inl (sameParam_one_iff.1 h3)
        · exact Or.inr (Or.inl (sameParam_one_iff.1 h3))
        · exact Or.inr (Or.inr (sameParam_one_iff.1 h3))
    · have hq' : p (pushCore p e ψ S D x₀ c a j t) ∉ chartDisc e x₀ (5 / 2) := h12 ▸ hq
      have hq'' : p (pushCore p e ψ S D x₀ c a k u) ∉ chartDisc e x₀ (5 / 2) := h23 ▸ hq'
      have hq1 : p (pushCore p e ψ S D x₀ c a i s) ∉ chartDisc e x₀ 1 :=
        fun hmem => hq (chartDisc_mono (by norm_num) hmem)
      have hqK : p (pushCore p e ψ S D x₀ c a i s) ∈ K' := hQ.resolve_right hq1
      have hvi : pushCore p e ψ S D x₀ c a i s = c i s := (hU i s (hT1 i s hq)).eq_of_nhds
      have hvj : pushCore p e ψ S D x₀ c a j t = c j t := (hU j t (hT1 j t hq')).eq_of_nhds
      have hvk : pushCore p e ψ S D x₀ c a k u = c k u := (hU k u (hT1 k u hq'')).eq_of_nhds
      rw [hvi, hvj] at h12
      rw [hvj, hvk] at h23
      rw [hvi] at hqK
      exact hreg.2.2 i j k s t u (hKK hqK) h12 h23

end Regular

/-! ### General position over one more disc -/

/-- General position over one more disc, with a polynomial field with `S` separating functionals
and of degree `D`, keeping any property `Q` that the cores pushed with small coefficients have. -/
theorem IsFibreChart.exists_isCoreFamily_isRegularOver_union_of_eventually [T2Space F] {S D : ℕ}
    (hS : 42 < S) (hD : 23 ≤ D) (h : IsFibreChart o p e ψ) (hp : IsFibred o p) {n : ℕ}
    {c : Fin n → ℝ → M} (hc : IsCoreSystem I c) {K K' W : Set F} (hK' : IsClosed K')
    (hKK : K' ⊆ interior K) (hreg : IsRegularOver o p c K) (hW : IsOpen W)
    (hcW : ∀ i s, p (c i s) ∈ W) (x₀ : EuclideanSpace ℝ (Fin 2))
    {Q : (Fin n → ℝ → M) → Prop}
    (hQ : ∀ᶠ a in 𝓝 (0 : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)),
      ∀ u ∈ Icc (0 : ℝ) 1, Q (pushCore p e ψ S D x₀ c (u • a))) :
    ∃ C : ℝ → Fin n → ℝ → M, IsCoreFamily I C ∧ C 0 = c ∧
      IsRegularOver o p (C 1) (K' ∪ chartDisc e x₀ 1) ∧ (∀ i s, p (C 1 i s) ∈ W) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, Q (C u) := by
  have hcont : ∀ i, Continuous fun s => p (c i s) := hp.continuous_comp_core hc
  -- the part of `K'` in the disc of radius `5 / 2`, and its margin in the interior of `K`
  have hZK : IsCompact (e '' (K' ∩ chartDisc e x₀ (5 / 2))) :=
    ((h.isCompact_chartDisc x₀ (5 / 2)).inter_left hK').image_of_continuousOn
      (e.continuousOn.mono fun y hy => (h.mem_chartDisc_iff.1 hy.2).1)
  have hOK : IsOpen (e.symm ⁻¹' interior K ∩ ball x₀ 3) :=
    (h.continuous_symm.isOpen_preimage _ isOpen_interior).inter isOpen_ball
  have hZKO : e '' (K' ∩ chartDisc e x₀ (5 / 2)) ⊆ e.symm ⁻¹' interior K ∩ ball x₀ 3 := by
    rintro _ ⟨y, ⟨hyK, hyD⟩, rfl⟩
    obtain ⟨hys, hyd⟩ := h.mem_chartDisc_iff.1 hyD
    refine ⟨?_, mem_ball.2 (by linarith)⟩
    rw [mem_preimage, e.left_inv hys]
    exact hKK hyK
  obtain ⟨δK, hδK, hδKsub⟩ := hZK.exists_cthickening_subset_open hOK hZKO
  -- the shadows in the disc of radius `2`, and their margin in `W`
  have hShc : IsCompact (⋃ i, (fun s => p (c i s)) '' Icc (0 : ℝ) 1) :=
    isCompact_iUnion fun i => isCompact_Icc.image (hcont i)
  have hShmem : ∀ i s, p (c i s) ∈ ⋃ i, (fun s => p (c i s)) '' Icc (0 : ℝ) 1 := by
    intro i s
    refine mem_iUnion.2 ⟨i, Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ?_⟩
    have h1 := hc.apply_add_intCast i (Int.fract s) ⌊s⌋
    rw [Int.fract_add_floor] at h1
    simp only [h1]
  have hZW : IsCompact
      (e '' ((⋃ i, (fun s => p (c i s)) '' Icc (0 : ℝ) 1) ∩ chartDisc e x₀ 2)) :=
    (hShc.inter_right (h.isClosed_chartDisc x₀ 2)).image_of_continuousOn
      (e.continuousOn.mono fun y hy => (h.mem_chartDisc_iff.1 hy.2).1)
  have hOW : IsOpen (e.symm ⁻¹' W) := h.continuous_symm.isOpen_preimage _ hW
  have hZWO : e '' ((⋃ i, (fun s => p (c i s)) '' Icc (0 : ℝ) 1) ∩ chartDisc e x₀ 2) ⊆
      e.symm ⁻¹' W := by
    rintro _ ⟨y, ⟨hyS, hyD⟩, rfl⟩
    obtain ⟨hys, -⟩ := h.mem_chartDisc_iff.1 hyD
    rw [mem_preimage, e.left_inv hys]
    obtain ⟨i, s, -, rfl⟩ := mem_iUnion.1 hyS
    exact hcW i s
  obtain ⟨δW, hδW, hδWsub⟩ := hZW.exists_thickening_subset_open hOW hZWO
  -- the bound for the damped field
  obtain ⟨δ, hδ, hδ4, hδleK, hδleW⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧ δ ≤ δK ∧ δ ≤ δW :=
    ⟨min (min δK δW) (1 / 4), lt_min (lt_min hδK hδW) (by norm_num), min_le_right _ _,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _)⟩
  -- the closed periodic sets of parameters
  have hper : ∀ i τ (m : ℤ), c i (τ - m * 1) = c i τ := by
    intro i τ m
    have h1 := hc.apply_add_intCast i (τ - m * 1) m
    rw [mul_one, sub_add_cancel] at h1
    rw [mul_one]
    exact h1.symm
  have hRcl : ∀ i, IsClosed {s | p (c i s) ∈ chartDisc e x₀ 2} :=
    fun i => (h.isClosed_chartDisc x₀ 2).preimage (hcont i)
  have hRper : ∀ i τ (m : ℤ), τ ∈ {s | p (c i s) ∈ chartDisc e x₀ 2} →
      τ - m * 1 ∈ {s | p (c i s) ∈ chartDisc e x₀ 2} := by
    intro i τ m hτ
    have h1 : p (c i (τ - m * 1)) ∈ chartDisc e x₀ 2 := by
      rw [hper]
      exact hτ
    exact h1
  have hPcl : ∀ i, IsClosed
      {s | p (c i s) ∈ e.symm '' cthickening δK (e '' (K' ∩ chartDisc e x₀ (5 / 2)))} :=
    fun i => ((h.isCompact_symm_image hZK.cthickening).isClosed).preimage (hcont i)
  have hPper : ∀ i τ (m : ℤ),
      τ ∈ {s | p (c i s) ∈ e.symm '' cthickening δK (e '' (K' ∩ chartDisc e x₀ (5 / 2)))} →
      τ - m * 1 ∈
        {s | p (c i s) ∈ e.symm '' cthickening δK (e '' (K' ∩ chartDisc e x₀ (5 / 2)))} := by
    intro i τ m hτ
    have h1 : p (c i (τ - m * 1)) ∈
        e.symm '' cthickening δK (e '' (K' ∩ chartDisc e x₀ (5 / 2))) := by
      rw [hper]
      exact hτ
    exact h1
  have hPmem : ∀ i, ∀ t ∈
      {s | p (c i s) ∈ e.symm '' cthickening δK (e '' (K' ∩ chartDisc e x₀ (5 / 2)))},
      p (c i t) ∈ K ∧ p (c i t) ∈ e.source ∧ dist (e (p (c i t))) x₀ < 3 := by
    intro i t ht
    obtain ⟨hsrc, hth⟩ := h.mem_symm_image_iff.1 ht
    obtain ⟨hK1, hb⟩ := hδKsub hth
    refine ⟨interior_subset ?_, hsrc, mem_ball.1 hb⟩
    have h1 : e.symm (e (p (c i t))) ∈ interior K := hK1
    rwa [e.left_inv hsrc] at h1
  -- the coefficients
  have hθ := fun i => h.contDiff_damp (x₀ := x₀) hp hc i
  have hG := fun i => h.contDiff_chartCore (x₀ := x₀) hp hc i
  have hderiv : ∀ i, ∀ τ ∈ {s | p (c i s) ∈ chartDisc e x₀ 2},
      deriv (chartCore p e ψ x₀ c i) τ ≠ 0 := by
    intro i τ hτ
    obtain ⟨h1, h2⟩ := h.mem_chartDisc_iff.1 hτ
    exact h.deriv_chartCore_ne_zero hp hc h1 (by linarith)
  have hinj : ∀ i j, ∀ σ ∈ {s | p (c i s) ∈ chartDisc e x₀ 2},
      ∀ τ ∈ {s | p (c j s) ∈ chartDisc e x₀ 2},
      chartCore p e ψ x₀ c i σ = chartCore p e ψ x₀ c j τ → SameParam 1 i j σ τ := by
    intro i j σ hσ τ hτ heq
    obtain ⟨h1, h2⟩ := h.mem_chartDisc_iff.1 hσ
    obtain ⟨h1', h2'⟩ := h.mem_chartDisc_iff.1 hτ
    exact sameParam_one_iff.2
      (h.sameParam_of_chartCore_eq hc h1 (by linarith) h1' (by linarith) heq)
  have hgen := h.isGenericOn_chartCore hp hc hreg hPmem
  obtain ⟨a, ⟨hsmall, hQa⟩, ha1, ha2, ha3⟩ :=
    Reidemeister.Smooth.exists_and_of_eventually_of_ae MeasureTheory.Measure.addHaar _
      ((Reidemeister.Smooth.eventually_small_staticLift S D hθ hG (fun i => periodic_damp hc i)
        (fun i => periodic_chartCore hc i) hRcl hRper hPcl hPper hderiv hinj hgen hδ).and hQ)
      (Reidemeister.Smooth.ae_regular_staticPert hS hD hθ hG
        (σ := fun i t => shadowL (chartCore p e ψ x₀ c i t))
        (fun i => shadowL.contDiff.comp (hG i)) MeasureTheory.Measure.addHaar)
  have hcs : ∀ u ∈ Icc (0 : ℝ) 1, IsCoreSystem I (pushCore p e ψ S D x₀ c (u • a)) := by
    intro u hu
    obtain ⟨k1, k2, k3, -⟩ := hsmall u hu
    exact h.isCoreSystem_pushCore hp hc (fun i t => (k1 i t).trans_le hδ4) k2 k3
  obtain ⟨k1, -, -, k4⟩ := hsmall 1 ⟨zero_le_one, le_rfl⟩
  have hcs1 := hcs 1 ⟨zero_le_one, le_rfl⟩
  rw [one_smul] at k1 k4 hcs1
  refine ⟨fun u => pushCore p e ψ S D x₀ c (u • a),
    ⟨fun i => h.contMDiff_pushCore_smul hp hc a i, hcs⟩, ?_, ?_, ?_, hQa⟩
  · simp only [zero_smul]
    exact h.pushCore_zero hc
  · simp only [one_smul]
    refine h.isRegularOver_pushCore hp hc hreg (hKK.trans interior_subset) hδ4 hcs1 k1 ?_ k4
      ha1 ha2 ha3
    intro i t hsrc y hy hd
    exact h.mem_symm_image_iff.2 ⟨hsrc, mem_cthickening_of_dist_le _ (e y) _ _
      (mem_image_of_mem e hy) (hd.trans hδleK)⟩
  · intro i s
    simp only [one_smul]
    by_cases hs : p (c i s) ∈ chartDisc e x₀ 2
    · obtain ⟨h1, h2⟩ := h.mem_chartDisc_iff.1 hs
      obtain ⟨h3, h4⟩ := h.proj_pushCore (b := a) hc h1
        (by linarith : dist (e (p (c i s))) x₀ ≤ 3)
      have h5 : pushShadow p e ψ S D x₀ c a i s ∈ thickening δW
          (e '' ((⋃ i, (fun s => p (c i s)) '' Icc (0 : ℝ) 1) ∩ chartDisc e x₀ 2)) := by
        rw [mem_thickening_iff]
        refine ⟨e (p (c i s)), mem_image_of_mem e ⟨hShmem i s, hs⟩, ?_⟩
        rw [h.dist_pushShadow hc h1 (by linarith)]
        exact (k1 i s).trans_le hδleW
      have h6 : e.symm (pushShadow p e ψ S D x₀ c a i s) ∈ W := hδWsub h5
      rw [← h4, e.left_inv h3] at h6
      exact h6
    · rw [h.pushCore_of_notMem fun hmem => hs (chartDisc_mono (by norm_num) hmem)]
      exact hcW i s

end Skein.Fibred
