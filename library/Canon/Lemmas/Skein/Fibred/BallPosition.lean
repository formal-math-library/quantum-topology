/-
A coordinate ball of a fibred three-manifold is put in standard position over the surface.
-/
import Canon.Lemmas.Skein.Fibred.BallAlign
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Standard position of a coordinate ball over the surface

Let `p : M → F` be a fibred map from an oriented three-manifold to a surface
(`Skein.Fibred.IsFibred`), `φ` an oriented coordinate ball of `M` (`Skein.IsOrientedBall`) and
`c j` finitely many smooth closed curves which, inside the ball, are flat (`x 2 = 0`) or close
to the centre.  This file moves the ball by an ambient isotopy of `M` onto a fibre chart `ψ`, in
such a way that the moved curves pass over the open square of half side `27 / 10` of the chart
only with their pieces inside the ball.  The same holds for arcs whose end points may lie on the
boundary of `M`: the isotopy is the identity outside a compact set of interior points, hence
near the boundary.

The ball is first moved into a fibre chart `ψ₁`
(`Skein.Fibred.exists_diffeomorph_family_comp_eq_fibreChart`); after this move the curves may
still pass above or below the ball.  Their shadows are a null set of the plane of the chart, so
the column over some point `z` near the origin, and over a whole disc about `z`, is free of the
curves.  A compactly supported isotopy then shrinks the ball towards the point `z₀` of height
`0` of this column, until the square of half side `27 / 10` of the shrunk chart
`x ↦ ψ₁ ((1 - r) • z₀ + r • x)` lies over the free disc.  A point of a curve which ends over
this square was moved by the shrinking, hence comes from the ball, and flatness bounds its
height.

## Main results

* `Skein.Fibred.volume_image_planeCurve_eq_zero`: the image of a differentiable curve of the
  plane is a null set.
* `Skein.Fibred.IsFibreChart.exists_free_column`: finitely many arcs, or closed curves, leave
  a column of a fibre chart free.
* `Skein.Fibred.IsCompactIsotopy.conj_add`: a compactly supported isotopy conjugated by a
  translation.
* `Skein.Fibred.IsFibreChart.exists_diffeomorph_family_free_square`: the ball is shrunk into a free
  column of the chart.
* `Skein.Fibred.exists_diffeomorph_family_ball_position_of_arcs`: the standard position of a
  coordinate ball beside arcs with ends on the boundary, by diffeomorphisms which are the
  identity outside a compact set of interior points.
* `Skein.Fibred.exists_diffeomorph_family_ball_position`: the standard position of a coordinate
  ball beside closed curves.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein.Fibred

open BallStandard

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

/-! ### A free column -/

/-- The image of a set of parameters under a curve of the plane which is differentiable at each
of them has measure zero. -/
theorem volume_image_planeCurve_eq_zero {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {U : Set ℝ}
    (hγ : ∀ s ∈ U, DifferentiableAt ℝ γ s) : MeasureTheory.volume (γ '' U) = 0 := by
  have hsub : γ '' U ⊆ (fun q : EuclideanSpace ℝ (Fin 2) => γ (q 0)) '' {q | q 0 ∈ U} := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨!₂[s, 0], by simpa using hs, by simp⟩
  refine MeasureTheory.measure_mono_null hsub ?_
  refine MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero MeasureTheory.volume
    (f' := fun q => (fderiv ℝ γ (q 0)).comp
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) ?_ ?_
  · intro q hq
    have h1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) => q 0)
        (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) q :=
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    exact ((hγ (q 0) hq).hasFDerivAt.comp q h1).hasFDerivWithinAt
  · intro q _
    rw [ContinuousLinearMap.det, LinearMap.det_eq_zero_iff_ker_ne_bot]
    intro hker
    have h3 : (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) ∈ LinearMap.ker
        (((fderiv ℝ γ (q 0)).comp
          (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
          EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
      simp
    rw [hker] at h3
    have h4 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) ((Submodule.mem_bot ℝ).1 h3)
    simp at h4

/-- The shadow of a curve which is smooth at a parameter where it lies in the interior of `M`,
read in the base chart of a fibre chart, is smooth at this parameter if it lies in the domain of
the chart. -/
theorem IsFibreChart.contDiffAt_comp_of_contMDiffAt {o : Manifold.Orientation I M} {p : M → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (h : IsFibreChart o p e ψ) {γ : ℝ → M} {s : ℝ} (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ s)
    (hi : I.IsInteriorPoint (γ s)) (hs : p (γ s) ∈ e.source) :
    ContDiffAt ℝ ∞ (fun s => e (p (γ s))) s := by
  obtain ⟨V, g, hV, hxV, hg, hinv⟩ := h.exists_contMDiffOn_inverse hi hs
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (g ∘ γ) s :=
    (hg.contMDiffAt (hV.mem_nhds hxV)).comp s hγ
  have h2 : ContDiffAt ℝ ∞ (g ∘ γ) s := contMDiffAt_iff_contDiffAt.1 h1
  have h3 : ContDiffAt ℝ ∞
      (fun s => (!₂[g (γ s) 0, g (γ s) 1] : EuclideanSpace ℝ (Fin 2))) s :=
    contDiff_vertical.contDiffAt.comp s h2
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [hγ.continuousAt.preimage_mem_nhds (hV.mem_nhds hxV)] with t ht
  have h4 : p (γ t) = e.symm !₂[g (γ t) 0, g (γ t) 1] := by rw [← h.proj, hinv _ ht]
  rw [h4]
  exact e.right_inv (by rw [h.target_eq]; trivial)

/-- **A free column.**  Finitely many smooth arcs `c j`, with parameter in `[0, 1]`, whose points
with parameter in `(0, 1)` are interior points of a fibred manifold, leave a column of a fibre
chart free: some point `z` of the plane of the base chart, as close to the origin as we like, is
at a positive distance from the shadows of the arcs.  The end points of the arcs may lie on the
boundary; closed curves are arcs with equal end points. -/
theorem IsFibreChart.exists_free_column [T2Space F] {o : Manifold.Orientation I M} {p : M → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (h : IsFibreChart o p e ψ) {ι : Type*} [Finite ι]
    {c : ι → ℝ → M} (hc : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (c j) (Icc 0 1))
    (hpc : ∀ j, ContinuousOn (fun s => p (c j s)) (Icc 0 1))
    (hint : ∀ j, ∀ s ∈ Ioo (0 : ℝ) 1, I.IsInteriorPoint (c j s)) {η : ℝ} (hη : 0 < η) :
    ∃ (z : EuclideanSpace ℝ (Fin 2)) (δ : ℝ), ‖z‖ < η ∧ 0 < δ ∧
      ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, p (c j s) ∈ e.source → δ ≤ dist (e (p (c j s))) z := by
  have hsm : ∀ j, ∀ s ∈ Ioo (0 : ℝ) 1, p (c j s) ∈ e.source →
      ContDiffAt ℝ ∞ (fun s => e (p (c j s))) s := fun j s hs hsrc =>
    h.contDiffAt_comp_of_contMDiffAt ((hc j).contMDiffAt (Icc_mem_nhds hs.1 hs.2))
      (hint j s hs) hsrc
  -- the shadows of the arcs form a null set
  have hnull : MeasureTheory.volume
      (⋃ j, ((fun s => e (p (c j s))) '' (Ioo 0 1 ∩ {s | p (c j s) ∈ e.source}) ∪
        {e (p (c j 0)), e (p (c j 1))})) = 0 :=
    MeasureTheory.measure_iUnion_null fun j => MeasureTheory.measure_union_null
      (volume_image_planeCurve_eq_zero fun s hs =>
        (hsm j s hs.1 hs.2).differentiableAt (by simp))
      ((Set.toFinite _).measure_zero _)
  obtain ⟨z, hz, hzS⟩ : ∃ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) η,
      z ∉ ⋃ j, ((fun s => e (p (c j s))) '' (Ioo 0 1 ∩ {s | p (c j s) ∈ e.source}) ∪
        {e (p (c j 0)), e (p (c j 1))}) := by
    by_contra hcon
    push Not at hcon
    have h1 := MeasureTheory.measure_mono_null (μ := MeasureTheory.volume) hcon hnull
    exact (Metric.measure_ball_pos MeasureTheory.volume (0 : EuclideanSpace ℝ (Fin 2)) hη).ne' h1
  have hzne : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, p (c j s) ∈ e.source →
      0 < dist (e (p (c j s))) z := by
    intro j s hs hsrc
    refine dist_pos.2 fun heq => hzS (mem_iUnion.2 ⟨j, ?_⟩)
    rcases eq_or_lt_of_le hs.1 with h0 | h0
    · subst h0
      exact Or.inr (Or.inl heq.symm)
    · rcases eq_or_lt_of_le hs.2 with h1 | h1
      · subst h1
        exact Or.inr (Or.inr heq.symm)
      · exact Or.inl ⟨s, ⟨⟨h0, h1⟩, hsrc⟩, heq⟩
  -- on each arc the distance is bounded below where the shadow is near the origin
  have hloc : ∀ j, ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      p (c j s) ∈ e.symm '' Metric.closedBall 0 (η + 1) → δ ≤ dist (e (p (c j s))) z := by
    intro j
    obtain ⟨A, hA⟩ : ∃ A : Set ℝ, A = Icc (0 : ℝ) 1 ∩
        (fun s => p (c j s)) ⁻¹' (e.symm '' Metric.closedBall 0 (η + 1)) := ⟨_, rfl⟩
    have hAc : IsCompact A := by
      rw [hA]
      exact isCompact_Icc.of_isClosed_subset ((hpc j).preimage_isClosed_of_isClosed isClosed_Icc
        (h.isCompact_symm_image (isCompact_closedBall 0 (η + 1))).isClosed) inter_subset_left
    have hAsrc : ∀ s ∈ A, p (c j s) ∈ e.source := by
      intro s hs
      rw [hA] at hs
      exact (h.mem_symm_image_iff.1 hs.2).1
    have hAI : A ⊆ Icc (0 : ℝ) 1 := by
      rw [hA]
      exact inter_subset_left
    rcases A.eq_empty_or_nonempty with hAe | hAne
    · refine ⟨1, one_pos, fun s hs hmem => ?_⟩
      have : s ∈ A := by
        rw [hA]
        exact ⟨hs, hmem⟩
      rw [hAe] at this
      exact absurd this (notMem_empty s)
    · have hco : ContinuousOn (fun s => dist (e (p (c j s))) z) A := fun s hs => by
        have h1 : ContinuousWithinAt (fun s => e (p (c j s))) A s :=
          ContinuousAt.comp_continuousWithinAt (g := e) (f := fun s => p (c j s))
            (e.continuousAt (hAsrc s hs)) ((hpc j s (hAI hs)).mono hAI)
        exact h1.dist continuousWithinAt_const
      obtain ⟨s₀, hs₀, hmin⟩ := hAc.exists_isMinOn hAne hco
      refine ⟨_, hzne j s₀ (hAI hs₀) (hAsrc s₀ hs₀), fun s hs hmem => ?_⟩
      have hsA : s ∈ A := by
        rw [hA]
        exact ⟨hs, hmem⟩
      exact hmin hsA
  choose δ hδ hδle using hloc
  obtain ⟨δ₀, hδ₀, hδ₀le⟩ : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ j, δ₀ ≤ δ j := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨1, one_pos, fun j => isEmptyElim j⟩
    · obtain ⟨j₀, hj₀⟩ := Finite.exists_min δ
      exact ⟨δ j₀, hδ j₀, hj₀⟩
  refine ⟨z, min δ₀ 1, mem_ball_zero_iff.1 hz, lt_min hδ₀ one_pos, fun j s hs hsrc => ?_⟩
  by_cases hball : e (p (c j s)) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (η + 1)
  · exact (min_le_left _ _).trans ((hδ₀le j).trans
      (hδle j s hs (h.mem_symm_image_iff.2 ⟨hsrc, hball⟩)))
  · have h1 : η + 1 < dist (e (p (c j s))) 0 := by
      rw [Metric.mem_closedBall] at hball
      exact not_le.1 hball
    have h2 : dist (e (p (c j s))) 0 ≤ dist (e (p (c j s))) z + dist z 0 := dist_triangle _ _ _
    have h3 : dist z 0 < η := Metric.mem_ball.1 hz
    exact (min_le_right _ _).trans (by linarith)

/-- A compactly supported isotopy of `ℝ³` conjugated by a translation is a compactly supported
isotopy, with the translated support. -/
theorem IsCompactIsotopy.conj_add {D : ℝ → E3 → E3} {K : Set E3} (h : IsCompactIsotopy D K)
    (v : E3) : IsCompactIsotopy (fun s x => v + D s (x - v)) ((fun x => v + x) '' K) := by
  obtain ⟨hsm, h0, hbij, hder, hK, hsupp⟩ := h
  refine ⟨?_, fun x => ?_, fun s => ?_, fun s x => ?_, hK.image (by fun_prop), fun s x hx => ?_⟩
  · have h1 : ContDiff ℝ ∞ fun z : ℝ × E3 => ((z.1, z.2 - v) : ℝ × E3) :=
      contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)
    exact contDiff_const.add (hsm.comp h1)
  · change v + D 0 (x - v) = x
    rw [h0, add_sub_cancel]
  · have h1 : Function.Bijective fun x : E3 => x - v :=
      (Equiv.subRight v).bijective
    have h2 : Function.Bijective fun x : E3 => v + x := (Equiv.addLeft v).bijective
    exact h2.comp ((hbij s).comp h1)
  · obtain ⟨f', hf'⟩ := hder s (x - v)
    refine ⟨f', ?_⟩
    have h1 : HasFDerivAt (fun x : E3 => x - v) (ContinuousLinearMap.id ℝ E3) x :=
      (hasFDerivAt_id x).sub_const v
    have h2 := hf'.comp x h1
    exact (h2.const_add v)
  · have hx' : x - v ∉ K := fun hmem => hx ⟨x - v, hmem, add_sub_cancel v x⟩
    change v + D s (x - v) = x
    rw [hsupp s _ hx', add_sub_cancel]

/-! ### Standard position of a coordinate ball -/

/-- **A free square of a fibre chart.**  Let `ψ` be a fibre chart and `c j` finitely many smooth
arcs, with parameter in `[0, 1]`, whose points with parameter in `(0, 1)` are interior points of
`M` and which inside the standard ball of the chart are flat or close to the centre: if `ψ x` is a
point of an arc, with `x` in the standard ball, then `x 2 = 0` or all coordinates of `x` are at
most `1` in absolute value.  Then a smooth family of diffeomorphisms of `M`, starting at the
identity, shrinks the cube of half side `14 / 5` of the chart to a small cube of the chart in such
a way that every point of an arc which it carries over the open square of half side `27 / 10` of the
small cube comes from the large cube.  The diffeomorphisms only move points of a compact part of the
chart. -/
theorem IsFibreChart.exists_diffeomorph_family_free_square [T2Space M] [T2Space F]
    {o : Manifold.Orientation I M} {p : M → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : E3 → M}
    (h : IsFibreChart o p e ψ) {ι : Type*} [Finite ι] {c : ι → ℝ → M}
    (hc : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (c j) (Icc 0 1))
    (hpc : ∀ j, ContinuousOn (fun s => p (c j s)) (Icc 0 1))
    (hint : ∀ j, ∀ s ∈ Ioo (0 : ℝ) 1, I.IsInteriorPoint (c j s))
    (hflat : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, x ∈ standardBall → c j s = ψ x →
      x 2 = 0 ∨ ∀ k, |x k| ≤ 1) :
    ∃ (Ξ : ℝ → M ≃ₘ⟮I, I⟯ M) (z₀ : E3) (r : ℝ) (K : Set E3), 0 < r ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × M => Ξ z.1 z.2) ∧ (∀ x, Ξ 0 x = x) ∧
      (∀ x : E3, (∀ k, |x k| ≤ 14 / 5) → Ξ 1 (ψ x) = ψ (z₀ + r • x)) ∧
      (∀ j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q : E3, Ξ 1 (c j s) = ψ (z₀ + r • q) → |q 0| < 27 / 10 →
        |q 1| < 27 / 10 → ∃ x : E3, (∀ k, |x k| ≤ 14 / 5) ∧ c j s = ψ x) ∧
      IsCompact K ∧ ∀ u, ∀ x ∉ ψ '' K, Ξ u x = x := by
  -- a free column near the axis of the chart
  obtain ⟨z, δ, hz, hδ, hfree⟩ := h.exists_free_column hc hpc hint (η := 1 / 40) (by norm_num)
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : E3, z₀ = !₂[z 0, z 1, 0] := ⟨_, rfl⟩
  have hz₀0 : z₀ 0 = z 0 := by rw [hz₀]; rfl
  have hz₀1 : z₀ 1 = z 1 := by rw [hz₀]; rfl
  have hz₀2 : z₀ 2 = 0 := by rw [hz₀]; rfl
  have hzk : ∀ k : Fin 2, |z k| < 1 / 40 := fun k =>
    lt_of_le_of_lt (PiLp.norm_apply_le z k) hz
  have hz₀k : ∀ k, |z₀ k| < 1 / 40 := by
    intro k
    fin_cases k
    · exact hz₀0 ▸ hzk 0
    · exact hz₀1 ▸ hzk 1
    · change |z₀ 2| < 1 / 40
      rw [hz₀2, abs_zero]
      norm_num
  -- sublevel sets of a gauge between two cubes about the centre
  have hUo : IsOpen {y : E3 | ∀ k, |y k| < 59 / 20} := by
    have hU : {y : E3 | ∀ k, |y k| < 59 / 20} = ⋂ k, {y : E3 | |y k| < 59 / 20} := by
      ext y
      simp
    rw [hU]
    exact isOpen_iInter_of_finite fun k => isOpen_lt (by fun_prop) continuous_const
  obtain ⟨m, a, b, -, hab, hcube, hU, hK⟩ := exists_gauge_between (ρ := 57 / 20) (by norm_num)
    hUo (fun y hy k => lt_of_le_of_lt (hy k) (by norm_num))
  -- the ratio of the shrinking
  obtain ⟨r, hr0, hr1, hrδ⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ 4 * r ≤ δ :=
    ⟨min 1 (δ / 4), lt_min one_pos (by positivity), min_le_left _ _, by
      have := min_le_right 1 (δ / 4)
      linarith⟩
  -- the shrinking about the centre, implanted through the chart
  have hD := (isCompactIsotopy_shrink (m := m) hab hr0 hr1 hK).conj_add z₀
  obtain ⟨Ξ, hΞsm, hΞ0, hΞ, hΞout⟩ :=
    exists_diffeomorph_family_of_isCompactIsotopy h.injective h.isLocalDiffeomorph hD
  have hD1 : ∀ x : E3, z₀ + shrink m a b r (Real.smoothTransition 1, x - z₀) =
      z₀ + factor m a b r 1 (x - z₀) • (x - z₀) := fun x => by
    rw [Real.smoothTransition.one_of_one_le le_rfl]
    rfl
  refine ⟨Ξ, (1 - r) • z₀, r, (fun x => z₀ + x) '' {x : E3 | gauge m x ≤ b}, hr0, hΞsm, hΞ0, ?_, ?_,
    hD.2.2.2.2.1, hΞout⟩
  · intro x hx
    have hg : gauge m (x - z₀) ≤ a := by
      refine hcube _ fun k => ?_
      have h1 : |(x - z₀) k| ≤ |x k| + |z₀ k| := by
        have : (x - z₀) k = x k - z₀ k := rfl
        rw [this]
        exact abs_sub _ _
      have h2 := hx k
      have h3 := (hz₀k k).le
      linarith
    rw [hΞ]
    refine congrArg ψ ?_
    rw [Real.smoothTransition.one_of_one_le le_rfl, shrink_of_gauge_le hab hg, smul_sub, sub_smul,
      one_smul]
    abel
  · intro j s hs q hq hq0 hq1
    by_cases hy : c j s ∈ ψ '' ((fun x => z₀ + x) '' {x : E3 | gauge m x ≤ b})
    · obtain ⟨_, ⟨w, hw, rfl⟩, hxy⟩ := hy
      have hwU := hU w hw
      have hxsb : z₀ + w ∈ standardBall := by
        intro k
        have h1 : |(z₀ + w) k| ≤ |z₀ k| + |w k| := by
          have : (z₀ + w) k = z₀ k + w k := rfl
          rw [this]
          exact abs_add_le _ _
        have h2 := hwU k
        have h3 := hz₀k k
        linarith
      have hfl := hflat j s hs _ hxsb hxy.symm
      -- the point after the shrinking
      rw [← hxy, hΞ] at hq
      have hDx := h.injective hq
      change z₀ + shrink m a b r (Real.smoothTransition 1, z₀ + w - z₀) = _ at hDx
      rw [hD1, add_sub_cancel_left] at hDx
      obtain ⟨f, hfdef⟩ : ∃ f : ℝ, f = factor m a b r 1 w := ⟨_, rfl⟩
      rw [← hfdef] at hDx
      have hrf : r ≤ f := by
        rw [hfdef]
        exact le_factor hr1 ⟨zero_le_one, le_rfl⟩ w
      have hcoord : ∀ k : Fin 3, f * w k = r * (q k - z₀ k) := by
        intro k
        have h1 := congrArg (fun v : E3 => v k) hDx
        have h2 : (z₀ + f • w) k = z₀ k + f * w k := rfl
        have h3 : ((1 - r) • z₀ + r • q) k = (1 - r) * z₀ k + r * q k := rfl
        simp only [h2, h3] at h1
        linarith
      have hwk : ∀ k : Fin 3, |q k| < 27 / 10 → |w k| < 27 / 10 + 1 / 40 := by
        intro k hk
        have h1 : f * |w k| = r * |q k - z₀ k| := by
          rw [← abs_of_pos (lt_of_lt_of_le hr0 hrf), ← abs_mul, hcoord k, abs_mul,
            abs_of_pos hr0]
        have h2 : |q k - z₀ k| ≤ |q k| + |z₀ k| := abs_sub _ _
        have h3 := hz₀k k
        have h4 : f * |w k| ≤ f * |q k - z₀ k| := by
          rw [h1]
          exact mul_le_mul_of_nonneg_right hrf (abs_nonneg _)
        have h5 : |w k| ≤ |q k - z₀ k| := le_of_mul_le_mul_left h4 (lt_of_lt_of_le hr0 hrf)
        linarith
      refine ⟨z₀ + w, fun k => ?_, hxy.symm⟩
      have hsum : ∀ k : Fin 3, |(z₀ + w) k| ≤ |z₀ k| + |w k| := fun k => by
        have : (z₀ + w) k = z₀ k + w k := rfl
        rw [this]
        exact abs_add_le _ _
      fin_cases k
      · have h1 := hsum 0
        have h2 := hwk 0 hq0
        have h3 := hz₀k 0
        change |(z₀ + w) 0| ≤ 14 / 5
        linarith
      · have h1 := hsum 1
        have h2 := hwk 1 hq1
        have h3 := hz₀k 1
        change |(z₀ + w) 1| ≤ 14 / 5
        linarith
      · change |(z₀ + w) 2| ≤ 14 / 5
        rcases hfl with h0 | h1
        · rw [h0, abs_zero]
          norm_num
        · exact (h1 2).trans (by norm_num)
    · -- a point which the shrinking does not move would lie in the free column
      exfalso
      rw [hΞout 1 _ hy] at hq
      have hsrc : p (c j s) ∈ e.source := by
        rw [hq]
        exact h.proj_mem_source _
      have hfr := hfree j s hs hsrc
      have hsh : e (p (c j s)) = Reidemeister.shadowL ((1 - r) • z₀ + r • q) := by
        rw [hq]
        exact h.chart_proj _
      rw [hsh] at hfr
      have hlt : dist (Reidemeister.shadowL ((1 - r) • z₀ + r • q)) z < δ := by
        rw [EuclideanSpace.dist_eq, Real.sqrt_lt' hδ, Fin.sum_univ_two]
        have e0 : (Reidemeister.shadowL ((1 - r) • z₀ + r • q)) 0 - z 0 = r * (q 0 - z 0) := by
          rw [Reidemeister.shadowL_apply_zero]
          have : ((1 - r) • z₀ + r • q) 0 = (1 - r) * z₀ 0 + r * q 0 := rfl
          rw [this, hz₀0]
          ring
        have e1 : (Reidemeister.shadowL ((1 - r) • z₀ + r • q)) 1 - z 1 = r * (q 1 - z 1) := by
          rw [Reidemeister.shadowL_apply_one]
          have : ((1 - r) • z₀ + r • q) 1 = (1 - r) * z₀ 1 + r * q 1 := rfl
          rw [this, hz₀1]
          ring
        rw [Real.dist_eq, Real.dist_eq, sq_abs, sq_abs, e0, e1]
        have b0 : |q 0 - z 0| < 109 / 40 := by
          have := abs_sub (q 0) (z 0)
          have := hzk 0
          linarith
        have b1 : |q 1 - z 1| < 109 / 40 := by
          have := abs_sub (q 1) (z 1)
          have := hzk 1
          linarith
        have s0 : (q 0 - z 0) ^ 2 < 15 / 2 := by
          have := abs_lt.1 b0
          nlinarith
        have s1 : (q 1 - z 1) ^ 2 < 15 / 2 := by
          have := abs_lt.1 b1
          nlinarith
        have hA : (q 0 - z 0) ^ 2 + (q 1 - z 1) ^ 2 < 16 := by linarith
        have h16 : (4 * r) ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (by positivity) hrδ 2
        calc (r * (q 0 - z 0)) ^ 2 + (r * (q 1 - z 1)) ^ 2
            = r ^ 2 * ((q 0 - z 0) ^ 2 + (q 1 - z 1) ^ 2) := by ring
          _ < r ^ 2 * 16 := mul_lt_mul_of_pos_left hA (by positivity)
          _ = (4 * r) ^ 2 := by ring
          _ ≤ δ ^ 2 := h16
      exact absurd hfr (not_le.2 hlt)

/-- **Standard position of a coordinate ball over the surface, for arcs.**  Let `φ` be an
oriented coordinate ball of a fibred manifold and `c j` finitely many smooth arcs, with parameter
in `[0, 1]`, whose points with parameter in `(0, 1)` are interior points of `M` and which inside
the ball are flat or close to the centre: if `φ x` is a point of an arc, with `x` in the standard
ball, then `x 2 = 0` or all coordinates of `x` are at most `1` in absolute value.  Then a smooth
family of diffeomorphisms of `M`, starting at the identity, ends at a diffeomorphism `Ξ 1` such
that, for some fibre chart `ψ`, `Ξ 1 ∘ φ = ψ` on the cube of half side `14 / 5`, and every point
of an arc which `Ξ 1` carries over the open square of half side `27 / 10` of the chart comes from
this cube.  All the diffeomorphisms are the identity outside one compact set of interior points
of `M`, so they fix the boundary of `M` and the ends of the arcs that lie on it. -/
theorem exists_diffeomorph_family_ball_position_of_arcs [T2Space M] [T2Space F]
    {o : Manifold.Orientation I M} {p : M → F} (hp : IsFibred o p) {φ : E3 → M}
    (hφ : IsOrientedBall o φ) {ι : Type*} [Finite ι] {c : ι → ℝ → M}
    (hc : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (c j) (Icc 0 1))
    (hpc : ∀ j, ContinuousOn (fun s => p (c j s)) (Icc 0 1))
    (hint : ∀ j, ∀ s ∈ Ioo (0 : ℝ) 1, I.IsInteriorPoint (c j s))
    (hflat : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, x ∈ standardBall → c j s = φ x →
      x 2 = 0 ∨ ∀ k, |x k| ≤ 1) :
    ∃ (Ξ : ℝ → M ≃ₘ⟮I, I⟯ M) (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
      (ψ : E3 → M) (K : Set M), ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × M => Ξ z.1 z.2) ∧
      (∀ x, Ξ 0 x = x) ∧ IsFibreChart o p e ψ ∧
      (∀ x : E3, (∀ k, |x k| ≤ 14 / 5) → Ξ 1 (φ x) = ψ x) ∧
      (∀ j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q : E3, Ξ 1 (c j s) = ψ q → |q 0| < 27 / 10 →
        |q 1| < 27 / 10 → ∃ x : E3, (∀ k, |x k| ≤ 14 / 5) ∧ c j s = φ x) ∧
      IsCompact K ∧ (∀ x ∈ K, I.IsInteriorPoint x) ∧ ∀ u x, x ∉ K → Ξ u x = x := by
  -- the ball is moved into a fibre chart
  obtain ⟨Ξ₀, e₁, ψ₁, hΞ₀sm, hΞ₀0, h₁, hΞ₀φ, K₀, hK₀c, hK₀i, hK₀out⟩ :=
    exists_diffeomorph_family_comp_eq_fibreChart hp hφ
  -- the arcs after this move
  have hc' : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (fun s => Ξ₀ 1 (c j s)) (Icc 0 1) := fun j =>
    (Ξ₀ 1).contMDiff.comp_contMDiffOn (hc j)
  have hintΞ : ∀ x, I.IsInteriorPoint x → I.IsInteriorPoint (Ξ₀ 1 x) := fun x hx =>
    (((Ξ₀ 1).isLocalDiffeomorph x).isInteriorPoint_iff (by simp)).1 hx
  have hpc' : ∀ j, ContinuousOn (fun s => p (Ξ₀ 1 (c j s))) (Icc 0 1) := by
    intro j s hs
    by_cases hi : I.IsInteriorPoint (c j s)
    · exact ContinuousAt.comp_continuousWithinAt (g := p) (f := fun s => Ξ₀ 1 (c j s))
        (hp.continuousAt (hintΞ _ hi)) ((hc' j).continuousOn s hs)
    · -- near a boundary point the first move is the identity
      have hsK : c j s ∈ K₀ᶜ := fun hmem => hi (hK₀i _ hmem)
      have hev : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] s, c j t ∈ K₀ᶜ :=
        ((hc j).continuousOn s hs).preimage_mem_nhdsWithin
          (hK₀c.isClosed.isOpen_compl.mem_nhds hsK)
      refine (hpc j s hs).congr_of_eventuallyEq ?_ (by rw [hK₀out 1 _ hsK])
      filter_upwards [hev] with t ht
      rw [hK₀out 1 _ ht]
  have hback : ∀ j s x, x ∈ standardBall → Ξ₀ 1 (c j s) = ψ₁ x → c j s = φ x := fun j s x hx hcx =>
    (Ξ₀ 1).injective (hcx.trans (hΞ₀φ x hx).symm)
  -- the square is freed
  obtain ⟨Ξ₁, z₀, r, K₁, hr, hΞ₁sm, hΞ₁0, hΞ₁, hΞ₁free, hK₁, hΞ₁out⟩ :=
    h₁.exists_diffeomorph_family_free_square hc' hpc' (fun j s hs => hintΞ _ (hint j s hs))
      fun j s hs x hx hcx => hflat j s hs x hx (hback j s x hx hcx)
  -- the new fibre chart
  have hdet : 0 < ((ContinuousLinearEquiv.refl ℝ E3 : E3 ≃L[ℝ] E3) : E3 →L[ℝ] E3).det := by
    simp [ContinuousLinearMap.det]
  have hvert : Reidemeister.shadowL ((ContinuousLinearEquiv.refl ℝ E3)
      (EuclideanSpace.single 2 1 : E3)) = 0 := by
    ext k
    fin_cases k <;> simp
  obtain ⟨e', he'⟩ := h₁.exists_comp_affine (ContinuousLinearEquiv.refl ℝ E3) hvert hdet z₀ hr
  have hstd : ∀ x : E3, (∀ k, |x k| ≤ 14 / 5) → x ∈ standardBall := fun x hx k =>
    (hx k).trans (by norm_num)
  refine ⟨fun s => (Ξ₀ s).trans (Ξ₁ s), e', fun x => ψ₁ (z₀ + r • x), K₀ ∪ ψ₁ '' K₁, ?_, ?_, he',
    fun x hx => ?_, fun j s hs q hq hq0 hq1 => ?_, hK₀c.union (hK₁.image h₁.contMDiff.continuous),
    ?_, fun u x hx => ?_⟩
  · have h1 : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
        (fun z : ℝ × M => (z.1, Ξ₀ z.1 z.2)) := contMDiff_fst.prodMk hΞ₀sm
    exact hΞ₁sm.comp h1
  · intro x
    change Ξ₁ 0 (Ξ₀ 0 x) = x
    rw [hΞ₀0, hΞ₁0]
  · change Ξ₁ 1 (Ξ₀ 1 (φ x)) = ψ₁ (z₀ + r • x)
    rw [hΞ₀φ x (hstd x hx), hΞ₁ x hx]
  · obtain ⟨x, hx, hcx⟩ := hΞ₁free j s hs q hq hq0 hq1
    exact ⟨x, hx, hback j s x (hstd x hx) hcx⟩
  · rintro x (hx | ⟨y, -, rfl⟩)
    · exact hK₀i x hx
    · exact h₁.isInteriorPoint y
  · change Ξ₁ u (Ξ₀ u x) = x
    rw [hK₀out u x fun h => hx (Or.inl h), hΞ₁out u x fun h => hx (Or.inr h)]

/-- **Standard position of a coordinate ball over the surface.**  Let `φ` be an oriented
coordinate ball of a fibred manifold and `c j` finitely many smooth closed curves in the interior
of `M` which inside the ball are flat or close to the centre: if `φ x` is a point of a curve,
with `x` in the standard ball, then `x 2 = 0` or all coordinates of `x` are at most `1` in
absolute value.  Then a smooth family of diffeomorphisms of `M`, starting at the identity, ends
at a diffeomorphism `Ξ 1` such that, for some fibre chart `ψ`, `Ξ 1 ∘ φ = ψ` on the cube of half
side `14 / 5`, and every point of a curve which `Ξ 1` carries over the open square of half side
`27 / 10` of the chart comes from this cube. -/
theorem exists_diffeomorph_family_ball_position [T2Space M] [T2Space F]
    {o : Manifold.Orientation I M} {p : M → F} (hp : IsFibred o p) {φ : E3 → M}
    (hφ : IsOrientedBall o φ) {ι : Type*} [Finite ι] {c : ι → ℝ → M}
    (hc : ∀ j, ContMDiff 𝓘(ℝ, ℝ) I ∞ (c j)) (hper : ∀ j s, c j (s + 1) = c j s)
    (hint : ∀ j s, I.IsInteriorPoint (c j s))
    (hflat : ∀ j s x, x ∈ standardBall → c j s = φ x → x 2 = 0 ∨ ∀ k, |x k| ≤ 1) :
    ∃ (Ξ : ℝ → M ≃ₘ⟮I, I⟯ M) (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
      (ψ : E3 → M), ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × M => Ξ z.1 z.2) ∧
      (∀ x, Ξ 0 x = x) ∧ IsFibreChart o p e ψ ∧
      (∀ x : E3, (∀ k, |x k| ≤ 14 / 5) → Ξ 1 (φ x) = ψ x) ∧
      ∀ j s (q : E3), Ξ 1 (c j s) = ψ q → |q 0| < 27 / 10 → |q 1| < 27 / 10 →
        ∃ x : E3, (∀ k, |x k| ≤ 14 / 5) ∧ c j s = φ x := by
  obtain ⟨Ξ, e, ψ, K, hΞ, hΞ0, hψ, hF1, hF2, -⟩ :=
    exists_diffeomorph_family_ball_position_of_arcs hp hφ (fun j => (hc j).contMDiffOn)
      (fun j => (hp.continuous_comp (hc j).continuous (hint j)).continuousOn)
      (fun j s _ => hint j s) (fun j s _ => hflat j s)
  refine ⟨Ξ, e, ψ, hΞ, hΞ0, hψ, hF1, fun j s q hq hq0 hq1 => ?_⟩
  -- reduce the parameter to `[0, 1]`
  have hperj : Function.Periodic (c j) 1 := hper j
  have hfr : c j (Int.fract s) = c j s := by
    have := hperj.sub_int_mul_eq (x := s) ⌊s⌋
    rw [mul_one] at this
    exact this
  have h1 := hF2 j (Int.fract s) ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩ q
    (by rw [hfr]; exact hq) hq0 hq1
  rw [hfr] at h1
  exact h1

end Skein.Fibred
