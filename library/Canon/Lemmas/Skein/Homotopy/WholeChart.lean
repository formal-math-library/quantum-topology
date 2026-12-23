/-
Whole-space oriented charts with their inverses.
-/
import Canon.Lemmas.Skein.BallExistence
import Canon.Lemmas.Skein.Projections
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Whole-space charts

Around every interior point of an oriented three-manifold `M` there is a smooth injective
orientation-preserving map `ψ : ℝ³ → M` (`Skein.exists_contMDiff_injective_preserves`).  This file
records such a map together with a left inverse `g : M → ℝ³` which is smooth on the image of `ψ`,
an open set of interior points of `M`, and gives the two operations used to work in such a chart:
a smooth curve of `M` is read in the chart as a smooth curve of `ℝ³` on the open set of parameters
at which it lies in the image, and an immersed curve of `ℝ³` is carried to an immersed curve of
`M`.

## Main definitions and results

* `Skein.Homotopy.IsWholeChart o ψ g`: the chart `ψ` with inverse `g`.
* `Skein.Homotopy.exists_isWholeChart`: existence around interior points, inside a given
  neighbourhood.
* `Skein.Homotopy.IsWholeChart.contDiffOn_comp`: curves read in the chart.
* `Skein.Homotopy.IsWholeChart.injective_mfderiv_comp`: immersed curves through the chart.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Homotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The map `ψ : ℝ³ → M` is a **whole-space chart** of the oriented manifold `M` with inverse
`g`: it is smooth, at every point its differential is a linear isomorphism carrying the standard
orientation of `ℝ³` to the orientation of `M`, the map `g : M → ℝ³` is a left inverse of `ψ`, the
image of `ψ` is open and consists of interior points of `M`, and `g` is smooth on it. -/
structure IsWholeChart (o : Manifold.Orientation I M) (ψ : EuclideanSpace ℝ (Fin 3) → M)
    (g : M → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- The chart is smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ ψ
  /-- The chart is an orientation preserving local diffeomorphism. -/
  preserves : (Manifold.Orientation.euclidean 3).Preserves o ψ
  /-- The map `g` is a left inverse of the chart. -/
  left_inv : ∀ q, g (ψ q) = q
  /-- The image of the chart is open. -/
  isOpen_range : IsOpen (range ψ)
  /-- The inverse is smooth on the image of the chart. -/
  contMDiffOn : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ g (range ψ)
  /-- The chart takes its values in the interior of `M`. -/
  isInteriorPoint : ∀ q, I.IsInteriorPoint (ψ q)

/-- **Whole-space charts exist.**  Around every interior point `x` of an oriented manifold of
dimension three, and inside every neighbourhood `U` of `x`, there is a whole-space chart sending
the origin to `x`. -/
theorem exists_isWholeChart (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3) {x : M}
    (hx : I.IsInteriorPoint x) {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ (ψ : EuclideanSpace ℝ (Fin 3) → M) (g : M → EuclideanSpace ℝ (Fin 3)),
      IsWholeChart o ψ g ∧ ψ 0 = x ∧ range ψ ⊆ U := by
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := exists_contMDiff_injective_preserves o hE hx hU
  have hfin : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hcomp : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hloc : ∀ q, IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ ψ q := by
    intro q
    obtain ⟨A, hA, -⟩ := h3 q
    have hbij : Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ψ q) := by
      have h6 : ⇑(mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ψ q) = ⇑A :=
        funext fun v => (hA v).symm
      rw [h6]
      exact A.bijective
    exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => h1.contMDiffAt) hbij
  have hL : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ ψ := hloc
  refine ⟨ψ, invFun ψ, ⟨h1, h3, fun q => leftInverse_invFun h2 q, hL.isOpen_range, ?_,
    fun q => ?_⟩, h4, h5⟩
  · rintro _ ⟨q, rfl⟩
    have hq := hloc q
    refine ContMDiffAt.contMDiffWithinAt ?_
    refine hq.localInverse_contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hq.localInverse.open_source.mem_nhds hq.localInverse_mem_source] with y hy
    apply h2
    rw [hq.localInverse_right_inv hy]
    exact invFun_eq ⟨hq.localInverse y, hq.localInverse_right_inv hy⟩
  · exact (h1.mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
      (surjective_mfderiv_of_preservesAt (h3 q)) BoundarylessManifold.isInteriorPoint

namespace IsWholeChart

variable {o : Manifold.Orientation I M} {ψ : EuclideanSpace ℝ (Fin 3) → M}
  {g : M → EuclideanSpace ℝ (Fin 3)}

/-- A whole-space chart is injective. -/
theorem injective (h : IsWholeChart o ψ g) : Injective ψ :=
  LeftInverse.injective h.left_inv

/-- On the image of a whole-space chart, the chart undoes its inverse. -/
theorem apply_inv (h : IsWholeChart o ψ g) {y : M} (hy : y ∈ range ψ) : ψ (g y) = y := by
  obtain ⟨q, rfl⟩ := hy
  rw [h.left_inv]

/-- A smooth curve of `M`, read in a whole-space chart, is smooth on the open set of the
parameters at which the curve lies in the image of the chart. -/
theorem contDiffOn_comp (h : IsWholeChart o ψ g) {y : ℝ → M} (hy : ContMDiff 𝓘(ℝ, ℝ) I ∞ y) :
    ContDiffOn ℝ ∞ (fun s => g (y s)) (y ⁻¹' range ψ) := by
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (g ∘ y) (y ⁻¹' range ψ) :=
    h.contMDiffOn.comp hy.contMDiffOn fun s hs => hs
  exact contMDiffOn_iff_contDiffOn.1 h1

/-- A smooth curve of `ℝ³`, carried to `M` by a whole-space chart, is smooth. -/
theorem contMDiff_comp (h : IsWholeChart o ψ g) {c : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc : ContDiff ℝ ∞ c) : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun s => ψ (c s) :=
  h.contMDiff.comp hc.contMDiff

/-- A curve of `ℝ³` with nonvanishing velocity, carried to `M` by a whole-space chart, has
injective differential. -/
theorem injective_mfderiv_comp (h : IsWholeChart o ψ g) {c : ℝ → EuclideanSpace ℝ (Fin 3)}
    {s : ℝ} (hc : DifferentiableAt ℝ c s) (hd : deriv c s ≠ 0) :
    Injective (mfderiv 𝓘(ℝ, ℝ) I (fun t => ψ (c t)) s) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ψ (c s) :=
    h.contMDiff.mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) c s := hc.mdifferentiableAt
  have h3 : mfderiv 𝓘(ℝ, ℝ) I (fun t => ψ (c t)) s =
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ψ (c s)).comp
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) c s) := mfderiv_comp s h1 h2
  have h4 : Injective (fderiv ℝ c s) := by
    intro v w hvw
    have h5 : v • deriv c s = w • deriv c s := by
      rw [← fderiv_eq_smul_deriv, ← fderiv_eq_smul_deriv]
      exact hvw
    have h6 : (v - w) • deriv c s = 0 := by rw [sub_smul, h5, sub_self]
    rcases smul_eq_zero.1 h6 with h7 | h7
    · exact sub_eq_zero.1 h7
    · exact absurd h7 hd
  rw [h3, mfderiv_eq_fderiv]
  exact (injective_mfderiv_of_preservesAt (h.preserves (c s))).comp h4

end IsWholeChart

end Skein.Homotopy
