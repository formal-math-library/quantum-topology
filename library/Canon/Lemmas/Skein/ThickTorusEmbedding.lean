/-
The thickened torus embeds into Euclidean three-space, preserving orientation.
-/
import Canon.Surface.Torus
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Lemmas.Skein.TorusChart
import Canon.Lemmas.Skein.SurfaceChart
import Canon.Lemmas.PlanarDomain.Polar
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# The thickened torus in Euclidean three-space

The thickened torus `(Circle × Circle) × ℝ` is mapped into `ℝ³` as the open solid torus of
revolution with core radius `4` and tube radius less than `4`, minus its core circle: the point
`((a, b), t)` goes to the point with meridian `a`, longitude `b` and tube radius
`Skein.TorusChart.radius t`.  This map is smooth and injective, and it carries the orientation
of the thickened torus, torus first and line second, to the standard orientation of `ℝ³`.
Composed with a covering of the thickened torus by `ℝ³` it is the periodic chart
`Skein.TorusChart.torusChart`, which is how the three properties are proved.

## Main definitions and results

* `Skein.TorusChart.thickTorusEmbedding`: the map.
* `Skein.TorusChart.thickTorusCover`: the covering of the thickened torus by `ℝ³`, with
  `Skein.TorusChart.thickTorusEmbedding_comp_cover`: the composite is the periodic chart.
* `Skein.TorusChart.contMDiff_thickTorusEmbedding`,
  `Skein.TorusChart.injective_thickTorusEmbedding`,
  `Skein.TorusChart.preserves_thickTorusEmbedding`: the map is smooth, injective and
  orientation-preserving.
-/

open Set Function
open scoped Manifold ContDiff Real

noncomputable section

namespace Skein.TorusChart

/-- The embedding of the thickened torus into `ℝ³`: the point `((a, b), t)` goes to the point
with meridian `a`, longitude `b` and tube radius `radius t` of the solid torus of revolution
about the first coordinate axis with core radius `4`. -/
def thickTorusEmbedding (q : (Circle × Circle) × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[radius q.2 * (q.1.1 : ℂ).im,
    (4 + radius q.2 * (q.1.1 : ℂ).re) * (q.1.2 : ℂ).im,
    (4 + radius q.2 * (q.1.1 : ℂ).re) * (q.1.2 : ℂ).re]

/-- The embedding of the thickened torus in terms of the angles of the two circle
coordinates. -/
theorem thickTorusEmbedding_exp (s u t : ℝ) :
    thickTorusEmbedding ((Circle.exp s, Circle.exp u), t) =
      !₂[radius t * Real.sin s, (4 + radius t * Real.cos s) * Real.sin u,
        (4 + radius t * Real.cos s) * Real.cos u] := by
  unfold thickTorusEmbedding
  simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- Composed with the covering of the torus by the plane, suitably scaled, the embedding of the
thickened torus is the periodic chart of the thickened torus. -/
theorem thickTorusEmbedding_cover (p : EuclideanSpace ℝ (Fin 3)) :
    thickTorusEmbedding ((Circle.exp (π * p 0 / 5), Circle.exp (π * p 1 / 5)), p 2) =
      torusChart p := by
  rw [thickTorusEmbedding_exp]
  rfl

/-- The embedding of the thickened torus is smooth. -/
theorem contMDiff_thickTorusEmbedding :
    ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ thickTorusEmbedding := by
  have hr : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun q : (Circle × Circle) × ℝ => radius q.2) :=
    contDiff_radius.contMDiff.comp contMDiff_snd
  have ha : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞
      (fun q : (Circle × Circle) × ℝ => (q.1.1 : ℂ)) :=
    PlanarDomain.contMDiff_coe_circle.comp (contMDiff_fst.comp contMDiff_fst)
  have hb : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞
      (fun q : (Circle × Circle) × ℝ => (q.1.2 : ℂ)) :=
    PlanarDomain.contMDiff_coe_circle.comp (contMDiff_snd.comp contMDiff_fst)
  have hare : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun q : (Circle × Circle) × ℝ => (q.1.1 : ℂ).re) :=
    Complex.reCLM.contDiff.contMDiff.comp ha
  have haim : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun q : (Circle × Circle) × ℝ => (q.1.1 : ℂ).im) :=
    Complex.imCLM.contDiff.contMDiff.comp ha
  have hbre : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun q : (Circle × Circle) × ℝ => (q.1.2 : ℂ).re) :=
    Complex.reCLM.contDiff.contMDiff.comp hb
  have hbim : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun q : (Circle × Circle) × ℝ => (q.1.2 : ℂ).im) :=
    Complex.imCLM.contDiff.contMDiff.comp hb
  have hpi : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Fin 3 → ℝ) ∞
      (fun q : (Circle × Circle) × ℝ => ![radius q.2 * (q.1.1 : ℂ).im,
        (4 + radius q.2 * (q.1.1 : ℂ).re) * (q.1.2 : ℂ).im,
        (4 + radius q.2 * (q.1.1 : ℂ).re) * (q.1.2 : ℂ).re]) := by
    refine contMDiff_pi_space.2 fun i => ?_
    fin_cases i
    · exact hr.mul haim
    · exact (contMDiff_const.add (hr.mul hare)).mul hbim
    · exact (contMDiff_const.add (hr.mul hare)).mul hbre
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.contMDiff.comp hpi

/-- The embedding of the thickened torus at a point given by two angles is the periodic chart
at the correspondingly scaled point. -/
theorem thickTorusEmbedding_exp_eq_torusChart (s u t : ℝ) :
    thickTorusEmbedding ((Circle.exp s, Circle.exp u), t) =
      torusChart !₂[5 * s / π, 5 * u / π, t] := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [← thickTorusEmbedding_cover]
  have h0 : π * ((!₂[5 * s / π, 5 * u / π, t] : EuclideanSpace ℝ (Fin 3)) 0) / 5 = s := by
    simp
    field_simp
  have h1 : π * ((!₂[5 * s / π, 5 * u / π, t] : EuclideanSpace ℝ (Fin 3)) 1) / 5 = u := by
    simp
    field_simp
  rw [h0, h1]
  rfl

/-- The embedding of the thickened torus is injective. -/
theorem injective_thickTorusEmbedding : Injective thickTorusEmbedding := by
  rintro ⟨⟨a, b⟩, t⟩ ⟨⟨a', b'⟩, t'⟩ h
  obtain ⟨s, rfl⟩ := Circle.exp_surjective a
  obtain ⟨u, rfl⟩ := Circle.exp_surjective b
  obtain ⟨s', rfl⟩ := Circle.exp_surjective a'
  obtain ⟨u', rfl⟩ := Circle.exp_surjective b'
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [thickTorusEmbedding_exp_eq_torusChart, thickTorusEmbedding_exp_eq_torusChart,
    torusChart_eq_iff] at h
  obtain ⟨⟨m, hm⟩, ⟨n, hn⟩, h2⟩ := h
  simp at hm hn h2
  have hs : s' = s + m * (2 * π) := by
    field_simp at hm
    linarith
  have hu : u' = u + n * (2 * π) := by
    field_simp at hn
    linarith
  rw [hs, hu, h2]
  simp [Circle.exp_add]

/-- The covering of the thickened torus by `ℝ³` whose composite with the embedding is the
periodic chart. -/
def thickTorusCover (p : EuclideanSpace ℝ (Fin 3)) : (Circle × Circle) × ℝ :=
  (Prod.map Circle.exp Circle.exp (π / 5 * p 0 + 0 * p 1, 0 * p 0 + π / 5 * p 1), p 2)

/-- The embedding of the thickened torus composed with the covering by `ℝ³` is the periodic
chart. -/
theorem thickTorusEmbedding_comp_cover : thickTorusEmbedding ∘ thickTorusCover = torusChart := by
  funext p
  rw [← thickTorusEmbedding_cover]
  have h0 : π / 5 * p 0 + 0 * p 1 = π * p 0 / 5 := by ring
  have h1 : 0 * p 0 + π / 5 * p 1 = π * p 1 / 5 := by ring
  simp only [comp_apply, thickTorusCover, Prod.map_apply, h0, h1]

/-- The covering of the thickened torus by `ℝ³` is surjective. -/
theorem surjective_thickTorusCover : Surjective thickTorusCover := by
  rintro ⟨⟨a, b⟩, t⟩
  obtain ⟨s, rfl⟩ := Circle.exp_surjective a
  obtain ⟨u, rfl⟩ := Circle.exp_surjective b
  have hpi : π ≠ 0 := Real.pi_ne_zero
  refine ⟨!₂[5 * s / π, 5 * u / π, t], ?_⟩
  have h0 : π / 5 * (5 * s / π) = s := by field_simp
  have h1 : π / 5 * (5 * u / π) = u := by field_simp
  simp [thickTorusCover, h0, h1]

/-- The covering of the thickened torus by `ℝ³` preserves orientation. -/
theorem preserves_thickTorusCover :
    (Manifold.Orientation.euclidean 3).Preserves
      (Surface.torusOrientation.prod Manifold3.realLine) thickTorusCover :=
  Skein.preserves_planeChart_linear (o := Surface.torusOrientation)
    (ψ := Prod.map Circle.exp Circle.exp) (fun q => Manifold.mdifferentiableAt_torusCover q)
    Surface.preserves_torusCover (a := π / 5) (b := 0) (c := 0) (d := π / 5)
    (by have := Real.pi_pos; simp only [mul_zero, sub_zero]; positivity)

/-- The covering of the thickened torus by `ℝ³` is smooth. -/
theorem contMDiff_thickTorusCover :
    ContMDiff (𝓡 3) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞ thickTorusCover := by
  have h0 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞
      (fun p : EuclideanSpace ℝ (Fin 3) => π / 5 * p 0 + 0 * p 1) :=
    ContDiff.contMDiff (by fun_prop)
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞
      (fun p : EuclideanSpace ℝ (Fin 3) => 0 * p 0 + π / 5 * p 1) :=
    ContDiff.contMDiff (by fun_prop)
  have h2 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun p : EuclideanSpace ℝ (Fin 3) => p 2) :=
    ContDiff.contMDiff (by fun_prop)
  exact ((contMDiff_circleExp.comp h0).prodMk (contMDiff_circleExp.comp h1)).prodMk h2

/-- The embedding of the thickened torus carries the orientation of the thickened torus, torus
first and line second, to the standard orientation of `ℝ³`. -/
theorem preserves_thickTorusEmbedding :
    (Surface.torusOrientation.prod Manifold3.realLine).Preserves
      (Manifold.Orientation.euclidean 3) thickTorusEmbedding := by
  intro q
  obtain ⟨p, rfl⟩ := surjective_thickTorusCover q
  refine Manifold.Orientation.PreservesAt.of_comp_right (preserves_thickTorusCover p) ?_
    (contMDiff_thickTorusEmbedding.mdifferentiableAt (by simp))
    (contMDiff_thickTorusCover.mdifferentiableAt (by simp))
  rw [thickTorusEmbedding_comp_cover]
  exact Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl mfderiv_eq_fderiv
    (det_fderiv_torusChart_pos _)

end Skein.TorusChart
