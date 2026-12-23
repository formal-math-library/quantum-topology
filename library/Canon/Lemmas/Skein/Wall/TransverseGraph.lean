/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.Tangency
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# The shadow near a transverse wall point is a graph

Near a parameter at which the core of a component of a germ of a tangle crosses the wall
transversally, the first coordinate `x₀` of the shadow of the core in a wall chart is a local
coordinate of the core: the second coordinate of the shadow and the height are smooth functions
of `x₀`.

## Main results

* `Skein.KRel.exists_contDiff_graph_of_deriv_ne_zero`: a smooth function near a point, along a
  smooth function of one variable with nonzero derivative there, is a globally smooth function
  of the values of the latter (one-variable inverse function theorem and a cut-off).
* `Skein.KRel.IsWallChart.exists_graph_of_deriv_ne_zero`: the shadow of a core near a transverse
  wall point is a graph over the first coordinate of the wall chart, with the height a function
  of this coordinate.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

/-- **A function of a transverse coordinate.**  Let `f` be a smooth function on an open set `O`
of the line whose derivative does not vanish at the point `s₀` of `O`, and `Y` a smooth map on
`O`.  There are a window `[s₀ - δ, s₀ + δ]` in `O` on which `f` is injective, a radius `ρ > 0`
such that `f` takes on the window every value within `ρ` of `f s₀`, and a smooth map `G` on the
line such that `Y s = G (f s)` at the points `s` of the window where `f s` is within `ρ` of
`f s₀`. -/
theorem exists_contDiff_graph_of_deriv_ne_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → ℝ} {Y : ℝ → F} {O : Set ℝ} (hO : IsOpen O) {s₀ : ℝ}
    (hs₀ : s₀ ∈ O) (hf : ContDiffOn ℝ ∞ f O) (hY : ContDiffOn ℝ ∞ Y O)
    (hd : deriv f s₀ ≠ 0) :
    ∃ (δ ρ : ℝ) (G : ℝ → F), 0 < δ ∧ 0 < ρ ∧ ContDiff ℝ ∞ G ∧
      Icc (s₀ - δ) (s₀ + δ) ⊆ O ∧ InjOn f (Icc (s₀ - δ) (s₀ + δ)) ∧
      (∀ x ∈ Icc (f s₀ - ρ) (f s₀ + ρ), ∃ s ∈ Icc (s₀ - δ) (s₀ + δ), f s = x) ∧
      ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), |f s - f s₀| ≤ ρ → Y s = G (f s) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hfat : ∀ s ∈ O, ContDiffAt ℝ ∞ f s := fun s hs => hf.contDiffAt (hO.mem_nhds hs)
  have hder : ∀ s ∈ O, HasDerivAt f (deriv f s) s := fun s hs =>
    ((hfat s hs).differentiableAt (by simp)).hasDerivAt
  -- the local homeomorphism
  set Φ : OpenPartialHomeomorph ℝ ℝ :=
    (hfat s₀ hs₀).toOpenPartialHomeomorph f ((hder s₀ hs₀).hasFDerivAt_equiv hd) hn with hΦ
  have hΦcoe : ⇑Φ = f := rfl
  have hs₀Φ : s₀ ∈ Φ.source := ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ hn
  -- the parameters where the derivative does not vanish
  have hcd : ContinuousOn (deriv f) O := hf.continuousOn_deriv_of_isOpen hO (by simp)
  have hO' : IsOpen (O ∩ deriv f ⁻¹' {0}ᶜ) := hcd.isOpen_inter_preimage hO isOpen_compl_singleton
  have hN : IsOpen (Φ.source ∩ (O ∩ deriv f ⁻¹' {0}ᶜ)) := Φ.open_source.inter hO'
  have hs₀N : s₀ ∈ Φ.source ∩ (O ∩ deriv f ⁻¹' {0}ᶜ) := ⟨hs₀Φ, hs₀, hd⟩
  obtain ⟨ε, hε, hεN⟩ := Metric.isOpen_iff.1 hN s₀ hs₀N
  have hwin : Icc (s₀ - ε / 2) (s₀ + ε / 2) ⊆ Φ.source ∩ (O ∩ deriv f ⁻¹' {0}ᶜ) := by
    intro s hs
    refine hεN ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  -- the values whose local preimage lies in the window
  have hW : IsOpen (Φ.target ∩ Φ.symm ⁻¹' ((O ∩ deriv f ⁻¹' {0}ᶜ) ∩ Metric.ball s₀ (ε / 2))) :=
    Φ.isOpen_inter_preimage_symm (hO'.inter Metric.isOpen_ball)
  have h0W : f s₀ ∈ Φ.target ∩ Φ.symm ⁻¹' ((O ∩ deriv f ⁻¹' {0}ᶜ) ∩ Metric.ball s₀ (ε / 2)) := by
    have h1 : Φ.symm (f s₀) = s₀ := Φ.left_inv hs₀Φ
    refine ⟨Φ.map_source hs₀Φ, ?_⟩
    rw [mem_preimage, h1]
    exact ⟨⟨hs₀, hd⟩, Metric.mem_ball_self (by linarith)⟩
  obtain ⟨η, hη, hηW⟩ := Metric.isOpen_iff.1 hW (f s₀) h0W
  -- the local inverse is smooth
  have hsymm : ∀ x ∈ Metric.ball (f s₀) η, ContDiffAt ℝ ∞ Φ.symm x := by
    intro x hx
    obtain ⟨hxt, ⟨hxO, hxd⟩, -⟩ := hηW hx
    exact Φ.contDiffAt_symm_deriv hxd hxt (hder _ hxO) (hfat _ hxO)
  have hYsymm : ∀ x ∈ Metric.ball (f s₀) η, ContDiffAt ℝ ∞ (fun x => Y (Φ.symm x)) x := by
    intro x hx
    obtain ⟨-, ⟨hxO, -⟩, -⟩ := hηW hx
    exact ContDiffAt.comp x (hY.contDiffAt (hO.mem_nhds hxO)) (hsymm x hx)
  -- the cut-off
  let χ : ContDiffBump (f s₀) := ⟨η / 3, 2 * η / 3, by positivity, by linarith⟩
  have hχ1 : ∀ x, |x - f s₀| ≤ η / 3 → χ x = 1 := fun x hx =>
    χ.one_of_mem_closedBall (by rwa [Metric.mem_closedBall, Real.dist_eq])
  have hG : ContDiff ℝ ∞ fun x => χ x • Y (Φ.symm x) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Metric.ball (f s₀) η
    · exact χ.contDiffAt.smul (hYsymm x hx)
    · have hxs : x ∉ tsupport χ := by
        rw [χ.tsupport_eq, Metric.mem_closedBall]
        rw [Metric.mem_ball] at hx
        change ¬dist x (f s₀) ≤ 2 * η / 3
        linarith
      have h0 : (fun x => χ x • Y (Φ.symm x)) =ᶠ[𝓝 x] fun _ => (0 : F) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hxs] with y hy
        simp [hy]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  refine ⟨ε / 2, η / 3, fun x => χ x • Y (Φ.symm x), by positivity, by positivity, hG,
    fun s hs => (hwin hs).2.1, Φ.injOn.mono fun s hs => (hwin hs).1, fun x hx => ?_,
    fun s hs hfs => ?_⟩
  · have hxb : x ∈ Metric.ball (f s₀) η := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2]
    obtain ⟨hxt, -, hxb'⟩ := hηW hxb
    refine ⟨Φ.symm x, ?_, Φ.right_inv hxt⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hxb'
    constructor <;> linarith [hxb'.1, hxb'.2]
  · change Y s = χ (f s) • Y (Φ.symm (Φ s))
    rw [Φ.left_inv (hwin hs).1, hχ1 _ hfs, one_smul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n m : ℕ}
  {o : Manifold.Orientation I S} {W X : Set S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
  {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- Let the core of the component `k` of a germ of a tangle cross the wall
transversally at the parameter `s₀`, over the domain of a wall chart `e`.  There are a window
`[s₀ - δ, s₀ + δ]` of interior parameters inside a given neighbourhood `U` of `s₀`, over the
domain of the chart, on which the first coordinate `x₀` of the shadow is continuous and
injective, a radius `ρ > 0` such that `x₀` takes every value of `[-ρ, ρ]` on the window, and
smooth functions `G`, `Z` on the line such that, at the parameters of the window with
`|x₀| ≤ ρ`, the second coordinate of the shadow is `G x₀` and the height is `Z x₀`. -/
theorem IsWallChart.exists_graph_of_deriv_ne_zero (hψ : IsWallChart o W e ψ)
    (hg : IsTangleGerm I X c a) {k : Fin n ⊕ Fin m} {s₀ : ℝ}
    (hs : s₀ ∈ coreDom (n := n) (m := m) k) (hsrc : (core c a k s₀).1 ∈ e.source)
    (h0 : e (core c a k s₀).1 0 = 0) (hd : deriv (fun s => e (core c a k s).1 0) s₀ ≠ 0)
    {U : Set ℝ} (hU : U ∈ 𝓝 s₀) :
    ∃ (δ ρ : ℝ) (G Z : ℝ → ℝ), 0 < δ ∧ 0 < ρ ∧ ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ Z ∧
      Icc (s₀ - δ) (s₀ + δ) ⊆ U ∧
      Icc (s₀ - δ) (s₀ + δ) ⊆ interior (coreDom (n := n) (m := m) k) ∧
      (∀ s ∈ Icc (s₀ - δ) (s₀ + δ), (core c a k s).1 ∈ e.source) ∧
      ContinuousOn (fun s => e (core c a k s).1 0) (Icc (s₀ - δ) (s₀ + δ)) ∧
      InjOn (fun s => e (core c a k s).1 0) (Icc (s₀ - δ) (s₀ + δ)) ∧
      (∀ x ∈ Icc (-ρ) ρ, ∃ s ∈ Icc (s₀ - δ) (s₀ + δ), e (core c a k s).1 0 = x) ∧
      ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), |e (core c a k s).1 0| ≤ ρ →
        e (core c a k s).1 1 = G (e (core c a k s).1 0) ∧
          (core c a k s).2 = Z (e (core c a k s).1 0) := by
  -- the interior parameters whose point lies over the chart
  set O₁ : Set ℝ := interior (coreDom (n := n) (m := m) k) ∩
    {s | (core c a k s).1 ∈ e.source} with hO₁
  have hO₁open : IsOpen O₁ := by
    rw [isOpen_iff_mem_nhds]
    rintro s ⟨hsi, hss⟩
    have h1 : ∀ᶠ t in 𝓝 s, (core c a k t).1 ∈ e.source :=
      (continuous_fst.continuousAt.comp
        (hψ.continuousAt_core hg (interior_subset hsi) hss)).eventually
          (e.open_source.mem_nhds hss)
    filter_upwards [isOpen_interior.mem_nhds hsi, h1] with t ht1 ht2 using ⟨ht1, ht2⟩
  have hOopen : IsOpen (O₁ ∩ interior U) := hO₁open.inter isOpen_interior
  have hs₀O : s₀ ∈ O₁ ∩ interior U :=
    ⟨⟨hψ.mem_interior_coreDom hg hs hsrc, hsrc⟩, mem_interior_iff_mem_nhds.2 hU⟩
  -- the coordinates of the core in the wall chart are smooth
  have hP : ∀ s ∈ O₁, ContDiffAt ℝ ∞ (fun s => Fibred.fibreInv ψ (core c a k s)) s := by
    rintro s ⟨hsi, hss⟩
    exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := Fibred.fibreInv ψ) s
      (hψ.isFibreChart.contMDiffAt_fibreInv (hψ.mem_range_iff.2 hss))
      (hψ.contMDiffAt_core hg (interior_subset hsi) hss))
  have hcoord : ∀ (i : Fin 3) (F : ℝ → ℝ),
      (∀ s ∈ O₁, F s = Fibred.fibreInv ψ (core c a k s) i) →
      ContDiffOn ℝ ∞ F (O₁ ∩ interior U) := by
    intro i F hF s hsO
    have h1 : ContDiffAt ℝ ∞ (fun s => Fibred.fibreInv ψ (core c a k s) i) s :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).contDiff.contDiffAt.comp s (hP s hsO.1)
    refine (h1.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hO₁open.mem_nhds hsO.1] with t ht using hF t ht
  have hf : ContDiffOn ℝ ∞ (fun s => e (core c a k s).1 0) (O₁ ∩ interior U) :=
    hcoord 0 _ fun s hsO => (hψ.fibreInv_apply_zero hsO.2).symm
  have hy : ContDiffOn ℝ ∞ (fun s => e (core c a k s).1 1) (O₁ ∩ interior U) :=
    hcoord 1 _ fun s hsO => (hψ.fibreInv_apply_one hsO.2).symm
  have hz : ContDiffOn ℝ ∞ (fun s => (core c a k s).2) (O₁ ∩ interior U) :=
    hcoord 2 _ fun s hsO => (hψ.fibreInv_apply_two hsO.2).symm
  obtain ⟨δ, ρ, G, hδ, hρ, hG, hsub, hinj, hsurj, hgraph⟩ :=
    exists_contDiff_graph_of_deriv_ne_zero hOopen hs₀O hf (hy.prodMk hz) hd
  refine ⟨δ, ρ, fun x => (G x).1, fun x => (G x).2, hδ, hρ, contDiff_fst.comp hG,
    contDiff_snd.comp hG, fun s hs' => interior_subset (hsub hs').2,
    fun s hs' => (hsub hs').1.1, fun s hs' => (hsub hs').1.2, hf.continuousOn.mono hsub, hinj,
    fun x hx => ?_, fun s hs' hfs => ?_⟩
  · refine hsurj x ?_
    simpa only [h0, zero_sub, zero_add] using hx
  · have h1 := hgraph s hs' (by simpa only [h0, sub_zero] using hfs)
    exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩

end Skein.KRel
