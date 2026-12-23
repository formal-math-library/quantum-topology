/-
Critical points of a function along the fibres of a map, read in fibre-preserving charts.
-/
import Canon.Lemmas.Manifold.MorseInvariance

/-!
# Critical points along the fibres of a map

Let `π : E → B` be a map of manifolds and `F` a normed space.  A *fibred chart* of `π` is a
diffeomorphism `Φ` between an open subset of `E` and an open subset of `B × F` that carries `π`
to the first projection; a local trivialisation of a smooth fibre bundle with fibre `F` is one.
In such a chart the restriction of a function `f : E → ℝ` to the fibre of `π` over `b` is the
function `w ↦ f (Φ⁻¹ (b, w))` of the fibre variable.  This file shows that whether a point is a
critical point, or a non-degenerate critical point, of the restriction of `f` to its fibre does
not depend on the fibred chart.

* `Manifold.isCriticalPoint_congr_of_eventuallyEq`,
  `Manifold.isNondegenerateCriticalPoint_congr_of_eventuallyEq`: critical points and
  non-degenerate critical points depend only on the germ of the function.
* `Manifold.isCriticalPoint_add_const_iff`, `Manifold.isNondegenerateCriticalPoint_add_const_iff`:
  they do not change when a constant is added.
* `Manifold.isLocalDiffeomorphAt_snd_comp_prodMk`: a diffeomorphism between open subsets of
  `B × F` that preserves the first coordinate restricts to local diffeomorphisms of the slices
  `{b} × F`.
* `Manifold.isCriticalPoint_fiber_iff_and`: for two fibred charts around a point, the point is a
  critical point, respectively a non-degenerate critical point, of `f` along the fibre in one
  chart if and only if it is one in the other.
-/

open scoped Manifold ContDiff Topology
open Set Filter

namespace Manifold

section Germ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Two functions that agree near `x` have the same critical points at `x`. -/
theorem isCriticalPoint_congr_of_eventuallyEq {f g : M → ℝ} {x : M} (h : f =ᶠ[𝓝 x] g) :
    IsCriticalPoint I f x ↔ IsCriticalPoint I g x := by
  unfold IsCriticalPoint
  rw [h.mfderiv_eq]
  exact and_congr_left fun _ =>
    ⟨fun hf => hf.congr_of_eventuallyEq h.symm, fun hg => hg.congr_of_eventuallyEq h⟩

/-- Two functions that agree near `x` have the same non-degenerate critical points at `x`. -/
theorem isNondegenerateCriticalPoint_congr_of_eventuallyEq [FiniteDimensional ℝ E] [IsManifold I 2 M] {f g : M → ℝ} {x : M}
    (h : f =ᶠ[𝓝 x] g) :
    IsNondegenerateCriticalPointB I f x ↔ IsNondegenerateCriticalPointB I g x := by
  have ht : Tendsto (extChartAt I x).symm (𝓝[range I] (extChartAt I x x)) (𝓝 x) :=
    (map_extChartAt_symm_nhdsWithin_range (I := I) x).le
  have h1 : f ∘ (extChartAt I x).symm =ᶠ[𝓝[range I] (extChartAt I x x)]
      g ∘ (extChartAt I x).symm := ht.eventually h
  have h2 := h1.fderivWithin (𝕜 := ℝ)
  have hH : chartHessianB I f x = chartHessianB I g x :=
    h2.fderivWithin_eq (h2.self_of_nhdsWithin (mem_range_self _))
  refine isNondegenerateCriticalPoint_congr
    ⟨fun hf => hf.congr_of_eventuallyEq h.symm, fun hg => hg.congr_of_eventuallyEq h⟩
    (fun v => by rw [h.mfderiv_eq]; exact Iff.rfl) fun u v => by rw [hH]

/-- Adding a constant does not change the critical points. -/
theorem isCriticalPoint_add_const_iff {f : M → ℝ} {x : M} (c : ℝ) :
    IsCriticalPoint I (fun y => f y + c) x ↔ IsCriticalPoint I f x := by
  have key : ∀ {g : M → ℝ} (d : ℝ), IsCriticalPoint I g x →
      IsCriticalPoint I (fun y => g y + d) x := by
    intro g d ⟨hmd, h0⟩
    refine ⟨hmd.add mdifferentiableAt_const, ?_⟩
    have h1 := mfderiv_add hmd (mdifferentiableAt_const (c := d) (I := I) (I' := 𝓘(ℝ, ℝ)))
    have h2 : (fun y => g y + d) = g + fun _ => d := rfl
    rw [h2, h1, h0, mfderiv_const]
    exact add_zero _
  refine ⟨fun h => ?_, key c⟩
  have h3 := key (-c) h
  simpa [add_assoc] using h3

/-- Adding a constant does not change the Hessian in the preferred chart. -/
theorem chartHessian_add_const (f : M → ℝ) (x : M) (c : ℝ) :
    chartHessianB I (fun y => f y + c) x = chartHessianB I f x := by
  unfold chartHessianB
  have h1 : (fun y => f y + c) ∘ (extChartAt I x).symm =
      fun z => (f ∘ (extChartAt I x).symm) z + c := rfl
  have h2 : fderivWithin ℝ (fun z => (f ∘ (extChartAt I x).symm) z + c) (range I) =
      fderivWithin ℝ (f ∘ (extChartAt I x).symm) (range I) := by
    funext z
    exact fderivWithin_add_const c
  rw [h1, h2]

/-- Adding a constant does not change the non-degenerate critical points. -/
theorem isNondegenerateCriticalPoint_add_const_iff [FiniteDimensional ℝ E] [IsManifold I 2 M] {f : M → ℝ} {x : M} (c : ℝ) :
    IsNondegenerateCriticalPointB I (fun y => f y + c) x ↔ IsNondegenerateCriticalPointB I f x := by
  have hmd : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => f y + c) x ↔
      MDifferentiableAt I 𝓘(ℝ, ℝ) f x := by
    refine ⟨fun h => ?_, fun h => h.add mdifferentiableAt_const⟩
    have h' : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => f y + c + -c) x :=
      h.add mdifferentiableAt_const
    simpa [add_assoc] using h'
  refine isNondegenerateCriticalPoint_congr hmd (fun v => ?_) fun u v => by
    rw [chartHessian_add_const]
  by_cases hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x
  · have h1 : mfderiv I 𝓘(ℝ, ℝ) (fun y => f y + c) x = mfderiv I 𝓘(ℝ, ℝ) f x := by
      have h2 := mfderiv_add hf (mdifferentiableAt_const (c := c) (I := I) (I' := 𝓘(ℝ, ℝ)))
      have h3 : (fun y => f y + c) = f + fun _ => c := rfl
      rw [h3, h2, mfderiv_const]
      exact add_zero _
    rw [h1]
    exact Iff.rfl
  · rw [mfderiv_zero_of_not_mdifferentiableAt hf,
      mfderiv_zero_of_not_mdifferentiableAt fun h => hf (hmd.1 h)]
    exact Iff.rfl

end Germ

section Fiber

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Slices of a fibre-preserving diffeomorphism.**  Let `θ` be a diffeomorphism between open
subsets of `B × F` that preserves the first coordinate.  For every point `q` of its source, the
map `w ↦ (θ (q.1, w)).2` of the fibre `F` is a local diffeomorphism at `q.2`. -/
theorem isLocalDiffeomorphAt_snd_comp_prodMk {θ : OpenPartialHomeomorph (B × F) (B × F)}
    (hθ : ContMDiffOn (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)) ∞ θ θ.source)
    (hθ' : ContMDiffOn (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)) ∞ θ.symm θ.target)
    (hfst : ∀ q ∈ θ.source, (θ q).1 = q.1) {q : B × F} (hq : q ∈ θ.source) :
    IsLocalDiffeomorphAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ (fun w => (θ (q.1, w)).2) q.2 := by
  have hfst' : ∀ p ∈ θ.target, (θ.symm p).1 = p.1 := by
    intro p hp
    have h := hfst _ (θ.map_target hp)
    rw [θ.right_inv hp] at h
    exact h.symm
  have hmk : ContMDiff 𝓘(ℝ, F) (IB.prod 𝓘(ℝ, F)) ∞ fun w : F => (q.1, w) :=
    contMDiff_const.prodMk contMDiff_id
  have hcont : Continuous fun w : F => (q.1, w) := by fun_prop
  have hto : ∀ w, (q.1, w) ∈ θ.source → θ (q.1, w) = (q.1, (θ (q.1, w)).2) := fun w hw =>
    Prod.ext (hfst _ hw) rfl
  have hinv : ∀ v, (q.1, v) ∈ θ.target → θ.symm (q.1, v) = (q.1, (θ.symm (q.1, v)).2) :=
    fun v hv => Prod.ext (hfst' _ hv) rfl
  let Θ : PartialDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, F) F F ∞ :=
    { toFun := fun w => (θ (q.1, w)).2
      invFun := fun v => (θ.symm (q.1, v)).2
      source := {w | (q.1, w) ∈ θ.source}
      target := {v | (q.1, v) ∈ θ.target}
      map_source' := fun w hw => by
        change (q.1, (θ (q.1, w)).2) ∈ θ.target
        rw [← hto w hw]
        exact θ.map_source hw
      map_target' := fun v hv => by
        change (q.1, (θ.symm (q.1, v)).2) ∈ θ.source
        rw [← hinv v hv]
        exact θ.map_target hv
      left_inv' := fun w hw => by rw [← hto w hw, θ.left_inv hw]
      right_inv' := fun v hv => by rw [← hinv v hv, θ.right_inv hv]
      open_source := θ.open_source.preimage hcont
      open_target := θ.open_target.preimage hcont
      contMDiffOn_toFun := contMDiff_snd.comp_contMDiffOn
        (hθ.comp hmk.contMDiffOn fun _ hw => hw)
      contMDiffOn_invFun := contMDiff_snd.comp_contMDiffOn
        (hθ'.comp hmk.contMDiffOn fun _ hv => hv) }
  exact ⟨Θ, hq, fun _ _ => rfl⟩

variable {EE : Type*} [NormedAddCommGroup EE] [NormedSpace ℝ EE]
  {HE : Type*} [TopologicalSpace HE] {IE : ModelWithCorners ℝ EE HE}
  {E : Type*} [TopologicalSpace E] [ChartedSpace HE E]

/-- **Critical points along a fibre do not depend on the fibred chart.**  Let `Φ` and `Ψ` be
diffeomorphisms between open subsets of `E` and of `B × F` that carry `π : E → B` to the first
projection, and let `f : E → ℝ` be smooth.  For a point `x` in the sources of both, the fibre
coordinate of `x` in the chart `Φ` is a critical point, respectively a non-degenerate critical
point, of the function `w ↦ f (Φ⁻¹ (π x, w))` if and only if its fibre coordinate in the chart
`Ψ` is one of the function `w ↦ f (Ψ⁻¹ (π x, w))`. -/
theorem isCriticalPoint_fiber_iff_and [FiniteDimensional ℝ F] {π : E → B} {Φ Ψ : OpenPartialHomeomorph E (B × F)}
    (hΦ : ContMDiffOn IE (IB.prod 𝓘(ℝ, F)) ∞ Φ Φ.source)
    (hΦ' : ContMDiffOn (IB.prod 𝓘(ℝ, F)) IE ∞ Φ.symm Φ.target)
    (hΦπ : ∀ x ∈ Φ.source, (Φ x).1 = π x)
    (hΨ : ContMDiffOn IE (IB.prod 𝓘(ℝ, F)) ∞ Ψ Ψ.source)
    (hΨ' : ContMDiffOn (IB.prod 𝓘(ℝ, F)) IE ∞ Ψ.symm Ψ.target)
    (hΨπ : ∀ x ∈ Ψ.source, (Ψ x).1 = π x)
    {f : E → ℝ} (hf : ContMDiff IE 𝓘(ℝ) ∞ f) {x : E} (hx : x ∈ Φ.source) (hx' : x ∈ Ψ.source) :
    (IsCriticalPoint 𝓘(ℝ, F) (fun w => f (Φ.symm (π x, w))) (Φ x).2 ↔
        IsCriticalPoint 𝓘(ℝ, F) (fun w => f (Ψ.symm (π x, w))) (Ψ x).2) ∧
      (IsNondegenerateCriticalPointB 𝓘(ℝ, F) (fun w => f (Φ.symm (π x, w))) (Φ x).2 ↔
        IsNondegenerateCriticalPointB 𝓘(ℝ, F) (fun w => f (Ψ.symm (π x, w))) (Ψ x).2) := by
  -- the transition map between the two charts
  obtain ⟨θ, hθdef⟩ : ∃ θ : OpenPartialHomeomorph (B × F) (B × F), θ = Φ.symm.trans Ψ := ⟨_, rfl⟩
  have hsrc : θ.source = Φ.target ∩ Φ.symm ⁻¹' Ψ.source := by
    rw [hθdef, OpenPartialHomeomorph.trans_source]; rfl
  have htgt : θ.target = Ψ.target ∩ Ψ.symm ⁻¹' Φ.source := by
    rw [hθdef, OpenPartialHomeomorph.trans_target]; rfl
  have hθapp : ∀ p, θ p = Ψ (Φ.symm p) := fun p => by rw [hθdef]; rfl
  have hθsymm : ∀ p, θ.symm p = Φ (Ψ.symm p) := fun p => by rw [hθdef]; rfl
  have hθ : ContMDiffOn (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)) ∞ θ θ.source := by
    have h : ContMDiffOn (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)) ∞ (Ψ ∘ Φ.symm) θ.source := by
      rw [hsrc]
      exact hΨ.comp (hΦ'.mono inter_subset_left) inter_subset_right
    exact h.congr fun p _ => hθapp p
  have hθ' : ContMDiffOn (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)) ∞ θ.symm θ.target := by
    have h : ContMDiffOn (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)) ∞ (Φ ∘ Ψ.symm) θ.target := by
      rw [htgt]
      exact hΦ.comp (hΨ'.mono inter_subset_left) inter_subset_right
    exact h.congr fun p _ => hθsymm p
  have hfst : ∀ p ∈ θ.source, (θ p).1 = p.1 := by
    intro p hp
    rw [hsrc] at hp
    rw [hθapp, hΨπ _ hp.2, ← hΦπ _ (Φ.map_target hp.1), Φ.right_inv hp.1]
  -- the point in the chart `Φ`
  have hq : Φ x ∈ θ.source := by
    rw [hsrc]
    exact ⟨Φ.map_source hx, by rw [mem_preimage, Φ.left_inv hx]; exact hx'⟩
  have hq1 : (Φ x).1 = π x := hΦπ x hx
  have hτ := isLocalDiffeomorphAt_snd_comp_prodMk hθ hθ' hfst hq
  rw [hq1] at hτ
  have hτx : (θ (π x, (Φ x).2)).2 = (Ψ x).2 := by
    rw [← hq1, Prod.mk.eta, hθapp, Φ.left_inv hx]
  -- the function in the chart `Ψ` is smooth near the point
  have hmk : ContMDiff 𝓘(ℝ, F) (IB.prod 𝓘(ℝ, F)) ∞ fun w : F => (π x, w) :=
    contMDiff_const.prodMk contMDiff_id
  have hcont : Continuous fun w : F => (π x, w) := by fun_prop
  have hΨx : (π x, (Ψ x).2) = Ψ x := by rw [← hΨπ x hx']
  have hgΨ : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ) ∞ (fun w => f (Ψ.symm (π x, w)))
      {w | (π x, w) ∈ Ψ.target} :=
    hf.comp_contMDiffOn (hΨ'.comp hmk.contMDiffOn fun _ hw => hw)
  have hopen : IsOpen {w : F | (π x, w) ∈ Ψ.target} := Ψ.open_target.preimage hcont
  have hmem : (Ψ x).2 ∈ {w : F | (π x, w) ∈ Ψ.target} := by
    change (π x, (Ψ x).2) ∈ Ψ.target
    rw [hΨx]
    exact Ψ.map_source hx'
  have hsm : ∀ᶠ y in 𝓝 ((θ (π x, (Φ x).2)).2),
      ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ (fun w => f (Ψ.symm (π x, w))) y := by
    rw [hτx]
    filter_upwards [hopen.mem_nhds hmem] with y hy
    exact hgΨ.contMDiffAt (hopen.mem_nhds hy)
  -- near the point, the function in the chart `Φ` is the one in the chart `Ψ` after the
  -- transition map
  have hev : (fun w => f (Φ.symm (π x, w))) =ᶠ[𝓝 (Φ x).2]
      (fun w => f (Ψ.symm (π x, w))) ∘ fun w => (θ (π x, w)).2 := by
    have hopen' : IsOpen {w : F | (π x, w) ∈ θ.source} := θ.open_source.preimage hcont
    have hmem' : (Φ x).2 ∈ {w : F | (π x, w) ∈ θ.source} := by
      change (π x, (Φ x).2) ∈ θ.source
      rw [← hq1, Prod.mk.eta]
      exact hq
    filter_upwards [hopen'.mem_nhds hmem'] with w hw
    have hw' : (π x, w) ∈ Φ.target ∧ Φ.symm (π x, w) ∈ Ψ.source := by
      have h : (π x, w) ∈ θ.source := hw
      rwa [hsrc] at h
    have h1 : (π x, (θ (π x, w)).2) = θ (π x, w) := Prod.ext (hfst _ hw).symm rfl
    rw [Function.comp_apply, h1, hθapp, Ψ.left_inv hw'.2]
  have hint : ∀ w : F, (𝓘(ℝ, F)).IsInteriorPoint w := fun _ =>
    BoundarylessManifold.isInteriorPoint
  constructor
  · rw [isCriticalPoint_congr_of_eventuallyEq hev,
      isCriticalPoint_comp_iff_of_isLocalDiffeomorphAt hτ
        ((hsm.self_of_nhds).mdifferentiableAt (by simp)), hτx]
  · rw [isNondegenerateCriticalPoint_congr_of_eventuallyEq hev,
      isNondegenerateCriticalPoint_comp_iff_of_isLocalDiffeomorphAt hτ hsm (hint _) (hint _),
      hτx]

end Fiber

end Manifold
