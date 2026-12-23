/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.Framing
import Canon.Lemmas.Skein.Wall.HeightChange
import Canon.Lemmas.Skein.Wall.WallChartChange

/-!
# Changes of heights and bands vertical at the wall

A change of heights over the surface (`Skein.KRel.IsFibreHeightChange`) moves the points of the
thickened surface along the vertical lines.  It keeps the bands of a germ of a tangle vertical and
upward at the wall, to first order, and carries framings of the same cores in the same class to
framings of the same cores in the same class.

## Main results

* `Skein.KRel.IsFibreHeightChange.deriv_comp_of_deriv_chart_eq_zero`: along a curve whose shadow
  has vanishing velocity, the velocity of the new height is the velocity of the height times the
  derivative of the change of heights.
* `Skein.KRel.IsVerticalAtWall.heightMap`: bands vertical at the wall stay vertical at the wall.
* `Skein.KRel.FramingHomotopic.heightMap`: framings in the same class stay in the same class.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n m : ℕ}
  {o : Manifold.Orientation I S} {W X : Set S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
  {φ : S → ℝ → ℝ}

/-- Along a differentiable curve of the thickened surface whose shadow, read in the base chart of
a wall chart, has vanishing velocity at the time `t₀`, the velocity of the new height under a
change of heights is the velocity of the height times the derivative of the change of heights. -/
theorem IsFibreHeightChange.deriv_comp_of_deriv_chart_eq_zero (hφ : IsFibreHeightChange I φ)
    (hψ : IsWallChart o W e ψ) {γ : ℝ → S × ℝ} {t₀ : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) γ t₀) (hsrc : (γ t₀).1 ∈ e.source)
    (h0 : deriv (fun t => e (γ t).1) t₀ = 0) :
    deriv (fun t => φ (γ t).1 (γ t).2) t₀ =
      deriv (φ (γ t₀).1) (γ t₀).2 * deriv (fun t => (γ t).2) t₀ := by
  have hrange : γ t₀ ∈ range ψ := hψ.mem_range_iff.2 hsrc
  -- the curve read in the wall chart
  set q : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => Fibred.fibreInv ψ (γ t) with hq_def
  have hq : DifferentiableAt ℝ q t₀ :=
    mdifferentiableAt_iff_differentiableAt.1
      (((hψ.isFibreChart.contMDiffAt_fibreInv hrange).mdifferentiableAt (by simp)).comp t₀ hγ)
  have hev : ∀ᶠ t in 𝓝 t₀, ψ (q t) = γ t := by
    filter_upwards [hγ.continuousAt.preimage_mem_nhds
      (hψ.isFibreChart.isOpen_range.mem_nhds hrange)] with t ht
    exact hψ.isFibreChart.apply_fibreInv ht
  have hψq : ψ (q t₀) = γ t₀ := hev.self_of_nhds
  -- the change of heights read in the wall chart
  set Fc : EuclideanSpace ℝ (Fin 3) → ℝ := fun v => φ (ψ v).1 (ψ v).2 with hFc_def
  have hFc : ContDiff ℝ ∞ Fc :=
    contMDiff_iff_contDiff.1 (hφ.contMDiff.comp hψ.isFibreChart.contMDiff)
  have hFcd : DifferentiableAt ℝ Fc (q t₀) := (hFc.differentiable (by simp)).differentiableAt
  -- the three functions of the time, read in the chart
  have e1 : (fun t => φ (γ t).1 (γ t).2) =ᶠ[𝓝 t₀] Fc ∘ q := by
    filter_upwards [hev] with t ht
    simp only [comp_apply, hFc_def, ht]
  have e2 : (fun t => (γ t).2) =ᶠ[𝓝 t₀] fun t => Reidemeister.heightL (q t) := by
    filter_upwards [hev] with t ht
    rw [Reidemeister.heightL_apply, ← hψ.height (q t), ht]
  have e3 : (fun t => e (γ t).1) =ᶠ[𝓝 t₀] fun t => Reidemeister.shadowL (q t) := by
    filter_upwards [hev] with t ht
    rw [← hψ.isFibreChart.chart_proj (q t), ht]
  have d2 : deriv (fun t => (γ t).2) t₀ = Reidemeister.heightL (deriv q t₀) := by
    rw [e2.deriv_eq]
    exact (Reidemeister.heightL.hasFDerivAt.comp_hasDerivAt t₀ hq.hasDerivAt).deriv
  have d3 : Reidemeister.shadowL (deriv q t₀) = 0 := by
    rw [← h0, e3.deriv_eq]
    exact (Reidemeister.shadowL.hasFDerivAt.comp_hasDerivAt t₀ hq.hasDerivAt).deriv.symm
  -- the velocity of the curve in the chart is vertical
  have hvel : deriv q t₀ =
      deriv (fun t => (γ t).2) t₀ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    refine Reidemeister.eq_of_shadowL_eq_of_heightL_eq ?_ ?_
    · rw [d3, map_smul]
      have : Reidemeister.shadowL (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 0 := by
        ext i
        fin_cases i <;> simp [Reidemeister.shadowL]
      rw [this, smul_zero]
    · rw [map_smul, ← d2, Reidemeister.heightL_apply]
      simp
  -- the derivative of the change of heights along the vertical line
  have hline : deriv (φ (γ t₀).1) (γ t₀).2 =
      fderiv ℝ Fc (q t₀) (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
    set ℓ : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun z => q t₀ + (z - (γ t₀).2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) with hℓ_def
    have hℓ : HasDerivAt ℓ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (γ t₀).2 := by
      have h1 : HasDerivAt (fun z : ℝ => z - (γ t₀).2) 1 (γ t₀).2 :=
        (hasDerivAt_id _).sub_const _
      have h2 := (h1.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).const_add (q t₀)
      rwa [one_smul] at h2
    have hℓ0 : ℓ (γ t₀).2 = q t₀ := by simp [hℓ_def]
    have hcomp : Fc ∘ ℓ = φ (γ t₀).1 := by
      funext z
      have h1 : ψ (ℓ z) = ((γ t₀).1, z) := by
        have h2 := hψ.apply_eq (q t₀)
        rw [hψq] at h2
        rw [hψ.apply_eq (ℓ z)]
        have h3 : (!₂[ℓ z 0, ℓ z 1] : EuclideanSpace ℝ (Fin 2)) = !₂[q t₀ 0, q t₀ 1] := by
          ext i
          fin_cases i <;> simp [hℓ_def]
        have h4 : ℓ z 2 = z := by
          have h5 : q t₀ 2 = (γ t₀).2 := (congrArg Prod.snd h2).symm
          simp [hℓ_def, h5]
        rw [h3, h4, h2]
      simp only [comp_apply, hFc_def, h1]
    rw [← hcomp]
    have := (hFcd.hasFDerivAt (x := q t₀))
    rw [← hℓ0] at this
    exact (this.comp_hasDerivAt _ hℓ).deriv.trans (by rw [hℓ0])
  rw [e1.deriv_eq, (hFcd.hasFDerivAt.comp_hasDerivAt t₀ hq.hasDerivAt).deriv, hvel, map_smul,
    smul_eq_mul, ← hline, mul_comm]

/-- **Bands vertical at the wall stay vertical at the wall.**  A change of heights of a germ of a
tangle whose bands are vertical and upward at the wall, to first order, has bands vertical and
upward at the wall, to first order. -/
theorem IsVerticalAtWall.heightMap {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (hg : IsTangleGerm I X c a) (h : IsVerticalAtWall o W c a) (hφ : IsFibreHeightChange I φ) :
    IsVerticalAtWall o W (fun i q => heightMap φ (c i q)) fun j q => heightMap φ (a j q) := by
  intro e ψ hψ
  obtain ⟨hc, ha⟩ := h e ψ hψ
  have hline : ∀ s : ℝ, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun t : ℝ => (s, t) := fun s =>
    contMDiff_iff_contDiff.2 (contDiff_const.prodMk contDiff_id)
  refine ⟨fun i s hsrc h0 => ?_, fun j s hs hsrc h0 => ?_⟩
  · obtain ⟨hd, hpos⟩ := hc i s hsrc h0
    have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun t => c i (s, t)) 0 :=
      (((hg.closed.1 i).comp (hline s)).mdifferentiable (by simp)) 0
    refine ⟨hd, ?_⟩
    have hd' := hφ.deriv_comp_of_deriv_chart_eq_zero hψ hγ hsrc hd
    change 0 < deriv (fun t => φ (c i (s, t)).1 (c i (s, t)).2) 0
    rw [hd']
    exact mul_pos (hφ.deriv_pos _ _) hpos
  · obtain ⟨hd, hpos⟩ := ha j s hs hsrc h0
    have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun t => a j (s, t)) 0 :=
      ((((hg.contMDiffOn j).comp_contMDiff (hline s) fun t => ⟨hs, mem_univ _⟩).mdifferentiable
        (by simp))) 0
    refine ⟨hd, ?_⟩
    have hd' := hφ.deriv_comp_of_deriv_chart_eq_zero hψ hγ hsrc hd
    change 0 < deriv (fun t => φ (a j (s, t)).1 (a j (s, t)).2) 0
    rw [hd']
    exact mul_pos (hφ.deriv_pos _ _) hpos

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- **Framings in the same class stay in the same class.**  A change of heights carries two
framings of the same cores in the same class to framings of the same cores in the same class. -/
theorem FramingHomotopic.heightMap {c c' : Fin n → ℝ × ℝ → S × ℝ} {a a' : Fin m → ℝ × ℝ → S × ℝ}
    (h : FramingHomotopic I (I.boundary S) c c' a a') (hφ : IsFibreHeightChange I φ) :
    FramingHomotopic I (I.boundary S) (fun i q => heightMap φ (c i q))
      (fun i q => heightMap φ (c' i q)) (fun j q => heightMap φ (a j q))
      fun j q => heightMap φ (a' j q) := by
  obtain ⟨C, A, hG, hC0, hA0, hC1, hA1, hcore⟩ := h
  have hf : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
      fun q : ℝ × S × ℝ => φ q.2.1 q.2.2 := hφ.contMDiff.comp contMDiff_snd
  refine ⟨fun u i q => Skein.KRel.heightMap φ (C u i q),
    fun u j q => Skein.KRel.heightMap φ (A u j q),
    hG.heightMap (f := fun _ => φ) hf fun _ _ => hφ, ?_, ?_, ?_, ?_, fun u hu k s hs => ?_⟩
  · simp only [hC0]
  · simp only [hA0]
  · simp only [hC1]
  · simp only [hA1]
  · rw [core_heightMap, core_heightMap, hcore u hu k s hs]

end Skein.KRel
