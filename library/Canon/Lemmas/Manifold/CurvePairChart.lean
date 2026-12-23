/-
Charts of a three-manifold in which two transverse curves are coordinate axes.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Charts adapted to one curve or to two transverse curves

In a smooth manifold `M` modelled on `ℝ³` two smooth curves through a point with linearly
independent velocities there are, in a suitable chart of the smooth structure, pieces of the
first two coordinate axes, each parametrized by its own parameter; a curve with non-zero velocity
is likewise a piece of the first axis.

## Main results

* `Manifold.mfderiv_curve_eq_deriv_chartAt`: the velocity of a curve as the derivative of the
  curve read in the chart at one of its points.
* `Manifold.exists_chart_of_inverse`: a smooth map with bijective derivative into a chart gives a
  chart, its local inverse.
* `Manifold.exists_chart_curve`, `Manifold.exists_chart_curve_pair`: the adapted charts.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The velocity of a curve at a point whose image is `x`, as the derivative of the curve read in
the chart at `x`. -/
theorem mfderiv_curve_eq_deriv_chartAt {a : ℝ → M} {t : ℝ} {x : M} (hx : a t = x)
    (ha : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) a t) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) a t : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ) =
      deriv (fun r => chartAt (EuclideanSpace ℝ (Fin 3)) x (a r)) t := by
  subst hx
  rw [ha.mfderiv]
  simp [writtenInExtChartAt, Function.comp_def]
  rfl

/-- A curve read in a chart is smooth where it runs in the domain of the chart. -/
theorem contDiffOn_chartAt_comp [IsManifold (𝓡 3) ∞ M] {a : ℝ → M}
    (ha : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ a) (x : M) :
    ContDiffOn ℝ ∞ (fun r => chartAt (EuclideanSpace ℝ (Fin 3)) x (a r))
      (a ⁻¹' (chartAt (EuclideanSpace ℝ (Fin 3)) x).source) :=
  contMDiffOn_iff_contDiffOn.1
    ((contMDiffOn_chart (I := 𝓡 3) (x := x)).comp ha.contMDiffOn fun _ hr => hr)

/-- **A local inverse is a chart.**  If `G` is smooth on a neighbourhood `U` of `0` in `ℝ³`, has
bijective derivative at `0` and takes there the value of the chart at `x` in `x`, then there is a
chart of the smooth structure around `x`, with `x ↦ 0`, that inverts `G` read in that chart. -/
theorem exists_chart_of_inverse [IsManifold (𝓡 3) ∞ M] (x : M)
    {G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ U)
    (hG : ContDiffOn ℝ ∞ G U) (hbij : Bijective (fderiv ℝ G 0))
    (hG0 : G 0 = chartAt (EuclideanSpace ℝ (Fin 3)) x x) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, x ∈ φ.source ∧ φ x = 0 ∧
      ∀ v ∈ φ.target, φ.symm v = (chartAt (EuclideanSpace ℝ (Fin 3)) x).symm (G v) := by
  obtain ⟨q, hq, L, Θ, V, hV, h0V, hVU, hΘ, hΘs, hg⟩ :=
    exists_straightening (E := EuclideanSpace ℝ (Fin 3)) (E'' := EuclideanSpace ℝ (Fin 3))
      (n := ∞) (by simp) hU h0 hG hbij.1
  set c := chartAt (EuclideanSpace ℝ (Fin 3)) x with hc
  -- the complement is trivial, so `u ↦ L (u, 0)` is a linear equivalence
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (L : (EuclideanSpace ℝ (Fin 3) × q) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
      (ContinuousLinearMap.inl ℝ _ q)
  have hA : Injective A := fun u v h => by simpa [A] using L.injective h
  let e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (LinearEquiv.ofInjectiveEndo (A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) hA).toContinuousLinearEquiv
  have he : ∀ u, e u = L (u, 0) := fun u => by simp [e, A]
  have hinv : ∀ u ∈ V, G u ∈ Θ.source ∧ e.symm (Θ (G u)) = u := fun u hu =>
    ⟨(hg u hu).1, by rw [(hg u hu).2, ← he, e.symm_apply_apply]⟩
  let φ₀ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)) :=
    (c.trans Θ).trans e.symm.toHomeomorph.toOpenPartialHomeomorph
  have hφ₀ : φ₀ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M := by
    apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · refine (e.symm.contDiff.contMDiff.comp_contMDiffOn ?_)
      refine (contMDiffOn_iff_contDiffOn.2 hΘ).comp
        ((contMDiffOn_chart (I := 𝓡 3) (x := x)).mono fun y hy => hy.1.1) fun y hy => hy.1.2
    · have h1 : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (fun v => Θ.symm (e v)) φ₀.target :=
        (contMDiffOn_iff_contDiffOn.2 hΘs).comp e.contDiff.contMDiff.contMDiffOn fun v hv =>
          hv.2.1
      exact (contMDiffOn_chart_symm (I := 𝓡 3) (n := ∞) (x := x)).comp h1 fun v hv => hv.2.2
  have hs : IsOpen (φ₀.source ∩ φ₀ ⁻¹' V) := φ₀.isOpen_inter_preimage hV
  refine ⟨φ₀.restr (φ₀.source ∩ φ₀ ⁻¹' V),
    restr_mem_maximalAtlas (contDiffGroupoid ∞ (𝓡 3)) hφ₀ hs, ?_, ?_, ?_⟩
  · have hx : c x ∈ Θ.source := hG0 ▸ (hinv 0 h0V).1
    have hx0 : φ₀ x = 0 := by
      show e.symm (Θ (c x)) = 0
      rw [hc, ← hG0]
      exact (hinv 0 h0V).2
    rw [OpenPartialHomeomorph.restr_source, hs.interior_eq]
    exact ⟨⟨⟨mem_chart_source _ x, hx⟩, mem_univ _⟩, ⟨⟨mem_chart_source _ x, hx⟩, mem_univ _⟩,
      by rw [mem_preimage, hx0]; exact h0V⟩
  · show e.symm (Θ (c x)) = 0
    rw [hc, ← hG0]
    exact (hinv 0 h0V).2
  · intro v hv
    rw [OpenPartialHomeomorph.restr_target] at hv
    have hv' : φ₀.symm v ∈ φ₀.source ∩ φ₀ ⁻¹' V := hs.interior_eq ▸ hv.2
    have hvV : v ∈ V := by simpa [φ₀.right_inv hv.1] using hv'.2
    show c.symm (Θ.symm (e v)) = c.symm (G v)
    rw [← Θ.left_inv (hinv v hvV).1, ← e.apply_symm_apply (Θ (G v)), (hinv v hvV).2]

/-- Around a point `x`, two curves of the coordinate space through the chart value of `x` with
linearly independent velocities become, in a chart of the smooth structure, the first two
coordinate axes. -/
theorem exists_chart_axes [IsManifold (𝓡 3) ∞ M] (x : M)
    {α β : ℝ → EuclideanSpace ℝ (Fin 3)} {Uα Uβ : Set ℝ} (hUα : IsOpen Uα) (hUβ : IsOpen Uβ)
    (h0α : (0 : ℝ) ∈ Uα) (h0β : (0 : ℝ) ∈ Uβ) (hα : ContDiffOn ℝ ∞ α Uα)
    (hβ : ContDiffOn ℝ ∞ β Uβ) (hα0 : α 0 = chartAt (EuclideanSpace ℝ (Fin 3)) x x)
    (hβ0 : β 0 = chartAt (EuclideanSpace ℝ (Fin 3)) x x)
    (hind : LinearIndependent ℝ ![deriv α 0, deriv β 0]) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, x ∈ φ.source ∧ φ x = 0 ∧ ∃ δ > (0 : ℝ),
      ∀ r : ℝ, |r| < δ →
        ((chartAt (EuclideanSpace ℝ (Fin 3)) x).symm (α r) ∈ φ.source ∧
          φ ((chartAt (EuclideanSpace ℝ (Fin 3)) x).symm (α r)) =
            EuclideanSpace.single 0 r) ∧
        ((chartAt (EuclideanSpace ℝ (Fin 3)) x).symm (β r) ∈ φ.source ∧
          φ ((chartAt (EuclideanSpace ℝ (Fin 3)) x).symm (β r)) =
            EuclideanSpace.single 1 r) := by
  set c := chartAt (EuclideanSpace ℝ (Fin 3)) x with hc
  -- a third vector
  obtain ⟨w, hw⟩ : ∃ w : EuclideanSpace ℝ (Fin 3),
      LinearIndependent ℝ (Fin.snoc ![deriv α 0, deriv β 0] w) :=
    exists_linearIndependent_snoc_of_lt_finrank hind (by simp)
  let π : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  let G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun v =>
    α (v 0) + β (v 1) - c x + v 2 • w
  let U : Set (EuclideanSpace ℝ (Fin 3)) := π 0 ⁻¹' Uα ∩ π 1 ⁻¹' Uβ
  have hU : IsOpen U := (hUα.preimage (π 0).continuous).inter (hUβ.preimage (π 1).continuous)
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ U := ⟨by simpa using h0α, by simpa using h0β⟩
  have hG : ContDiffOn ℝ ∞ G U := by
    refine ((ContDiffOn.add (hα.comp (π 0).contDiff.contDiffOn fun v hv => hv.1)
      (hβ.comp (π 1).contDiff.contDiffOn fun v hv => hv.2)).sub contDiffOn_const).add ?_
    exact ((π 2).contDiff.smul contDiff_const).contDiffOn
  have hdα : HasDerivAt α (deriv α 0) 0 :=
    ((hα.contDiffAt (hUα.mem_nhds h0α)).differentiableAt (by simp)).hasDerivAt
  have hdβ : HasDerivAt β (deriv β 0) 0 :=
    ((hβ.contDiffAt (hUβ.mem_nhds h0β)).differentiableAt (by simp)).hasDerivAt
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (π 0).smulRight (deriv α 0) + (π 1).smulRight (deriv β 0) + (π 2).smulRight w
  have hD : HasFDerivAt G D 0 := by
    have h1 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) => α (v 0))
        ((π 0).smulRight (deriv α 0)) 0 := by
      have h := hdα.hasFDerivAt
      rw [show (0 : ℝ) = π 0 0 by simp] at h
      refine (h.comp 0 (π 0).hasFDerivAt).congr_fderiv ?_
      ext v
      simp
    have h2 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) => β (v 1))
        ((π 1).smulRight (deriv β 0)) 0 := by
      have h := hdβ.hasFDerivAt
      rw [show (0 : ℝ) = π 1 0 by simp] at h
      refine (h.comp 0 (π 1).hasFDerivAt).congr_fderiv ?_
      ext v
      simp
    exact ((h1.add h2).sub_const (c x)).add ((π 2).hasFDerivAt.smul_const w)
  have hDinj : Injective D := by
    refine (injective_iff_map_eq_zero D).2 fun v hv => ?_
    have h := Fintype.linearIndependent_iff.1 hw (fun i => v i) (by
      simpa [Fin.sum_univ_three, Fin.snoc, D, π] using hv)
    ext i
    simpa using h i
  have hbij : Bijective (fderiv ℝ G 0) := by
    rw [hD.fderiv]
    exact ⟨hDinj, (LinearMap.injective_iff_surjective
      (f := (D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)))).1 hDinj⟩
  obtain ⟨φ, hφ, hx, hx0, hsymm⟩ := exists_chart_of_inverse x hU h0 hG hbij (by
    simp [G, hα0, hβ0, hc])
  have ht : (0 : EuclideanSpace ℝ (Fin 3)) ∈ φ.target := hx0 ▸ φ.map_source hx
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 φ.open_target 0 ht
  refine ⟨φ, hφ, hx, hx0, δ, hδ, fun r hr => ⟨?_, ?_⟩⟩
  · have hmem : EuclideanSpace.single (0 : Fin 3) r ∈ φ.target := hball (by simpa using hr)
    have hG' : G (EuclideanSpace.single (0 : Fin 3) r) = α r := by
      simp [G, hβ0, hc]
    rw [← hG', ← hsymm _ hmem]
    exact ⟨φ.map_target hmem, φ.right_inv hmem⟩
  · have hmem : EuclideanSpace.single (1 : Fin 3) r ∈ φ.target := hball (by simpa using hr)
    have hG' : G (EuclideanSpace.single (1 : Fin 3) r) = β r := by
      simp [G, hα0, hc]
    rw [← hG', ← hsymm _ hmem]
    exact ⟨φ.map_target hmem, φ.right_inv hmem⟩

/-- A smooth curve read in the chart at `a t₀`, from `t₀` on or backwards, near the parameter
`0`. -/
theorem exists_open_contDiffOn_affine [IsManifold (𝓡 3) ∞ M] {a : ℝ → M}
    (ha : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ a) {t₀ : ℝ} {x : M} (hx : a t₀ = x) (σ : ℝ) :
    ∃ U : Set ℝ, IsOpen U ∧ (0 : ℝ) ∈ U ∧
      (∀ r ∈ U, a (t₀ + σ * r) ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) x).source) ∧
      ContDiffOn ℝ ∞ (fun r => chartAt (EuclideanSpace ℝ (Fin 3)) x (a (t₀ + σ * r))) U ∧
      deriv (fun r => chartAt (EuclideanSpace ℝ (Fin 3)) x (a (t₀ + σ * r))) 0 =
        σ • (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) a t₀ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ) := by
  set c := chartAt (EuclideanSpace ℝ (Fin 3)) x
  have hcs : IsOpen (a ⁻¹' c.source) := c.open_source.preimage ha.continuous
  have ht : t₀ ∈ a ⁻¹' c.source := by simp [c, hx]
  refine ⟨(fun r => t₀ + σ * r) ⁻¹' (a ⁻¹' c.source), hcs.preimage (by fun_prop), by simpa using ht,
    fun r hr => hr, (contDiffOn_chartAt_comp ha x).comp (by fun_prop) fun r hr => hr, ?_⟩
  have h1 : HasDerivAt (fun r => c (a r)) (deriv (fun r => c (a r)) t₀) (t₀ + σ * 0) := by
    rw [mul_zero, add_zero]
    exact (((contDiffOn_chartAt_comp ha x).contDiffAt (hcs.mem_nhds ht)).differentiableAt
      (by simp)).hasDerivAt
  have h2 := h1.scomp (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).const_mul σ).const_add t₀)
  rw [mfderiv_curve_eq_deriv_chartAt hx ((ha.mdifferentiable (by simp)) t₀)]
  rw [mul_one] at h2
  exact h2.deriv

/-- **A curve in adapted coordinates.**  Near a parameter at which its velocity is non-zero a
smooth curve is a piece of the first coordinate axis of a chart of the smooth structure. -/
theorem exists_chart_curve [IsManifold (𝓡 3) ∞ M] {a : ℝ → M}
    (ha : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ a) {t₀ : ℝ}
    (hd : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) a t₀ ≠ 0) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, a t₀ ∈ φ.source ∧ φ (a t₀) = 0 ∧ ∃ δ > (0 : ℝ),
      ∀ r : ℝ, |r| < δ → a (t₀ + r) ∈ φ.source ∧
        φ (a (t₀ + r)) = EuclideanSpace.single 0 r := by
  obtain ⟨U, hU, h0, hsrc, hα, hdα⟩ := exists_open_contDiffOn_affine ha (x := a t₀) rfl 1
  set u := deriv (fun r => chartAt (EuclideanSpace ℝ (Fin 3)) (a t₀) (a (t₀ + 1 * r))) 0 with hu
  have hu0 : u ≠ 0 := fun h => hd (ContinuousLinearMap.ext_ring
    (((one_smul ℝ _).symm.trans hdα.symm).trans h))
  obtain ⟨w, hw⟩ : ∃ w : EuclideanSpace ℝ (Fin 3), LinearIndependent ℝ (Fin.snoc ![u] w) :=
    exists_linearIndependent_snoc_of_lt_finrank (LinearIndependent.of_subsingleton 0 (by simpa using hu0))
      (by simp)
  have hind : LinearIndependent ℝ ![u, w] := by
    convert hw using 1
    funext i
    fin_cases i <;> simp [Fin.snoc]
  obtain ⟨φ, hφ, hx, hx0, δ, hδ, h⟩ := exists_chart_axes (a t₀) hU isOpen_univ h0 (mem_univ _) hα
    (β := fun r => chartAt (EuclideanSpace ℝ (Fin 3)) (a t₀) (a t₀) + r • w)
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn (by simp) (by simp) (by
      rw [← hu]
      have : deriv (fun r : ℝ => chartAt (EuclideanSpace ℝ (Fin 3)) (a t₀) (a t₀) + r • w) 0 = w :=
        (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add _).deriv.trans (one_smul _ _)
      rw [this]
      exact hind)
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU 0 h0
  refine ⟨φ, hφ, hx, hx0, min δ ε, lt_min hδ hε, fun r hr => ?_⟩
  have hrU : r ∈ U := hεU (by simpa using lt_of_lt_of_le hr (min_le_right _ _))
  have h1 := (h r (lt_of_lt_of_le hr (min_le_left _ _))).1
  rw [one_mul] at h1
  rw [(chartAt _ _).left_inv (by simpa using hsrc r hrU)] at h1
  exact h1

/-- **Two transverse curves in adapted coordinates.**  If two smooth curves pass through one
point with linearly independent velocities, the first is a piece of the first coordinate axis of
a chart of the smooth structure, and the second, run through forwards or backwards, a piece of
the second axis. -/
theorem exists_chart_curve_pair [IsManifold (𝓡 3) ∞ M] {a b : ℝ → M}
    (ha : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ a) (hb : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ b) {t₀ s₀ σ : ℝ}
    (hσ : σ ≠ 0) (heq : b s₀ = a t₀)
    (hind : LinearIndependent ℝ
      (![(mfderiv 𝓘(ℝ, ℝ) (𝓡 3) a t₀ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ),
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) b s₀ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ)] :
        Fin 2 → EuclideanSpace ℝ (Fin 3))) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, a t₀ ∈ φ.source ∧ φ (a t₀) = 0 ∧ ∃ δ > (0 : ℝ),
      ∀ r : ℝ, |r| < δ →
        (a (t₀ + r) ∈ φ.source ∧ φ (a (t₀ + r)) = EuclideanSpace.single 0 r) ∧
        (b (s₀ + σ * r) ∈ φ.source ∧ φ (b (s₀ + σ * r)) = EuclideanSpace.single 1 r) := by
  obtain ⟨U, hU, h0, hsrc, hα, hdα⟩ := exists_open_contDiffOn_affine ha (x := a t₀) rfl 1
  obtain ⟨W, hW, h0', hsrc', hβ, hdβ⟩ := exists_open_contDiffOn_affine hb heq σ
  have hind' := LinearIndependent.pair_iff.1 hind
  obtain ⟨φ, hφ, hx, hx0, δ, hδ, h⟩ := exists_chart_axes (a t₀) hU hW h0 h0' hα hβ (by simp)
    (by simp [heq]) (by
      rw [hdα, hdβ, one_smul]
      refine LinearIndependent.pair_iff.2 fun p q hpq => ?_
      obtain ⟨hp, hq⟩ := hind' p (q * σ)
        ((congrArg (_ + ·) (mul_smul q σ _)).trans hpq)
      exact ⟨hp, (mul_eq_zero.1 hq).resolve_right hσ⟩)
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 (hU.inter hW) 0 ⟨h0, h0'⟩
  refine ⟨φ, hφ, hx, hx0, min δ ε, lt_min hδ hε, fun r hr => ?_⟩
  obtain ⟨hrU, hrW⟩ := hεU (show r ∈ Metric.ball (0 : ℝ) ε by
    simpa using lt_of_lt_of_le hr (min_le_right _ _))
  obtain ⟨h1, h2⟩ := h r (lt_of_lt_of_le hr (min_le_left _ _))
  rw [one_mul, (chartAt _ _).left_inv (by simpa using hsrc r hrU)] at h1
  rw [(chartAt _ _).left_inv (hsrc' r hrW)] at h2
  exact ⟨h1, h2⟩

end Manifold
