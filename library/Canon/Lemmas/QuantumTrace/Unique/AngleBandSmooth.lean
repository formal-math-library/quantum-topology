/-
Angle bands over a curve of a face, in plane coordinates of the face: smoothness with a
parameter, boundary points.
-/
import Canon.Lemmas.QuantumTrace.Unique.AngleBandShadow
import Canon.Lemmas.QuantumTrace.Unique.ArcParam
import Canon.Lemmas.QuantumTrace.Unique.BaryGermDict
import Canon.Lemmas.Skein.TangleStack

/-!
# Angle bands in plane coordinates

Let the surface have plane coordinates `par`, `pl` on the plane triangle without its vertices
in which `par` parametrises the face `f` in barycentric coordinates.  Over a point of the ideal
triangle the angle band `Skein.angleBand lam f y η φ` is at the plane point of its shadow
(`Skein.angleBand_eq_par`).  Hence the angle bands whose angles depend smoothly on a parameter
are jointly smooth in the parameter and the variables of the band
(`Skein.IsPlaneCoordinates.contMDiffOn_angleBand_param`), and a point of an angle band is a
boundary point of the thickened surface exactly when a coordinate of the point of the curve
under it vanishes (`Skein.IsPlaneCoordinates.angleBand_mem_boundary_iff`).
-/

open scoped Manifold ContDiff
open Set Surface

noncomputable section

namespace Skein

open KRel

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {F E : Type*}
  {lam : Surface.IdealTriangulation S F E} {f : F} {par : EuclideanSpace ℝ (Fin 2) → S}
  {pl : S → EuclideanSpace ℝ (Fin 2)} {y : ℝ → Fin 3 → ℝ} {η φ : ℝ → ℝ} {p : ℝ × ℝ}

omit [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- Over a point of the ideal triangle an angle band is, in plane coordinates of the face, at
the plane point of its shadow. -/
theorem angleBand_eq_par
    (hpar : ∀ (x : Fin 3 → ℝ) (hx : x ∈ idealTriangle),
      par (triangleToPlane x) = lam.faceMap f ⟨x, hx⟩)
    (η φ : ℝ → ℝ) (hy : y p.1 ∈ idealTriangle) :
    angleBand lam f y η φ p =
      (par (triangleToPlane (angleShadow y φ p)), η p.1 + p.2 * Real.cos (φ p.1)) := by
  have hm := angleShadow_mem_idealTriangle φ hy
  unfold angleBand
  rw [lam.arcCurve_of_mem f (x := fun _ => angleShadow y φ p) (τ := 0) hm, hpar _ hm]

/-- The shadows of the angle bands over a smooth curve whose angles depend smoothly on a
parameter are jointly smooth in the parameter and the two variables of the band. -/
theorem contDiff_angleShadow_param {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (hy : ∀ i, ContDiff ℝ ∞ fun τ => y τ i) {Φ : P × ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) :
    ContDiff ℝ ∞ fun q : P × ℝ × ℝ => angleShadow y (fun τ => Φ (q.1, τ)) q.2 := by
  have hy' : ContDiff ℝ ∞ y := contDiff_pi.2 hy
  have hdy : ContDiff ℝ ∞ (deriv y) := (contDiff_infty_iff_deriv.1 hy').2
  have hτ : ContDiff ℝ ∞ fun q : P × ℝ × ℝ => q.2.1 := contDiff_fst.comp contDiff_snd
  have hs : ContDiff ℝ ∞ fun q : P × ℝ × ℝ => q.2.2 := contDiff_snd.comp contDiff_snd
  have hyq : ContDiff ℝ ∞ fun q : P × ℝ × ℝ => y q.2.1 := hy'.comp hτ
  have hcoord : ∀ i, ContDiff ℝ ∞ fun q : P × ℝ × ℝ => y q.2.1 i := fun i => (hy i).comp hτ
  have hdcoord : ∀ i, ContDiff ℝ ∞ fun q : P × ℝ × ℝ => deriv y q.2.1 i := fun i =>
    (contDiff_pi.1 (hdy.comp hτ)) i
  have hturn : ContDiff ℝ ∞ fun q : P × ℝ × ℝ => baryTurn (deriv y q.2.1) :=
    contDiff_pi.2 fun i => (hdcoord (i + 2)).sub (hdcoord (i + 1))
  have hden : ContDiff ℝ ∞ fun q : P × ℝ × ℝ => 4 * (1 + ∑ i, deriv y q.2.1 i ^ 2) :=
    contDiff_const.mul (contDiff_const.add (ContDiff.sum fun i _ => (hdcoord i).pow 2))
  have hden0 : ∀ q : P × ℝ × ℝ, 4 * (1 + ∑ i, deriv y q.2.1 i ^ 2) ≠ 0 := fun q => by
    have : 0 ≤ ∑ i, deriv y q.2.1 i ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    positivity
  have hnum : ContDiff ℝ ∞ fun q : P × ℝ × ℝ =>
      bandClamp q.2.2 * Real.sin (Φ (q.1, q.2.1)) * (y q.2.1 0 * y q.2.1 1 * y q.2.1 2) :=
    ((contDiff_bandClamp.comp hs).mul
      (Real.contDiff_sin.comp (hΦ.comp (contDiff_fst.prodMk hτ)))).mul
      (((hcoord 0).mul (hcoord 1)).mul (hcoord 2))
  exact hyq.add ((hnum.div hden hden0).fun_smul hturn)

/-- **Smoothness of angle bands with a parameter.**  Over a surface with plane coordinates of
the face `f`, the angle bands over a smooth curve `y` of barycentric coordinates, with smooth
heights and with angles `Φ (u, τ)` depending smoothly on a parameter `u`, are jointly smooth in
the parameter and the two variables of the band, over the times at which the curve is in the
ideal triangle. -/
theorem IsPlaneCoordinates.contMDiffOn_angleBand_param
    (hpc : IsPlaneCoordinates openPlaneTriangle (planeToTriangle ⁻¹' idealTriangle) par pl)
    (hpar : ∀ (x : Fin 3 → ℝ) (hx : x ∈ idealTriangle),
      par (triangleToPlane x) = lam.faceMap f ⟨x, hx⟩)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (hy : ∀ i, ContDiff ℝ ∞ fun τ => y τ i) {D : Set ℝ} (hD : ∀ τ ∈ D, y τ ∈ idealTriangle)
    (hη : ContDiff ℝ ∞ η) {Φ : P × ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) :
    ContMDiffOn 𝓘(ℝ, P × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun q : P × ℝ × ℝ => angleBand lam f y η (fun τ => Φ (q.1, τ)) q.2)
      (univ ×ˢ (D ×ˢ univ)) := by
  have hτ : ContDiff ℝ ∞ fun q : P × ℝ × ℝ => q.2.1 := contDiff_fst.comp contDiff_snd
  have hs : ContDiff ℝ ∞ fun q : P × ℝ × ℝ => q.2.2 := contDiff_snd.comp contDiff_snd
  have hsh : ContDiff ℝ ∞ fun q : P × ℝ × ℝ =>
      triangleToPlane (angleShadow y (fun τ => Φ (q.1, τ)) q.2) :=
    contDiff_triangleToPlane.comp (contDiff_angleShadow_param hy hΦ)
  have hht : ContDiff ℝ ∞ fun q : P × ℝ × ℝ => η q.2.1 + q.2.2 * Real.cos (Φ (q.1, q.2.1)) :=
    (hη.comp hτ).add (hs.mul (Real.contDiff_cos.comp (hΦ.comp (contDiff_fst.prodMk hτ))))
  have h1 : ContMDiffOn 𝓘(ℝ, P × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun q : P × ℝ × ℝ => (par (triangleToPlane (angleShadow y (fun τ => Φ (q.1, τ)) q.2)),
        η q.2.1 + q.2.2 * Real.cos (Φ (q.1, q.2.1)))) (univ ×ˢ (D ×ˢ univ)) := by
    refine ContMDiffOn.prodMk ?_ hht.contMDiff.contMDiffOn
    refine hpc.contMDiffOn_par.comp hsh.contMDiff.contMDiffOn fun q hq => ?_
    show planeToTriangle (triangleToPlane (angleShadow y (fun τ => Φ (q.1, τ)) q.2)) ∈
      idealTriangle
    have hm := angleShadow_mem_idealTriangle (p := q.2) (fun τ => Φ (q.1, τ)) (hD _ hq.2.1)
    rw [planeToTriangle_triangleToPlane hm]
    exact hm
  exact h1.congr fun q hq => angleBand_eq_par hpar _ _ (hD _ hq.2.1)

/-- A point of an angle band over a point of the ideal triangle is a boundary point of the
thickened surface exactly when a barycentric coordinate of the point of the curve vanishes. -/
theorem IsPlaneCoordinates.angleBand_mem_boundary_iff
    (hpc : IsPlaneCoordinates openPlaneTriangle (planeToTriangle ⁻¹' idealTriangle) par pl)
    (hpar : ∀ (x : Fin 3 → ℝ) (hx : x ∈ idealTriangle),
      par (triangleToPlane x) = lam.faceMap f ⟨x, hx⟩)
    (η φ : ℝ → ℝ) (hy : y p.1 ∈ idealTriangle) :
    angleBand lam f y η φ p ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔ ∃ i, y p.1 i = 0 := by
  have hm := angleShadow_mem_idealTriangle φ hy
  rw [angleBand_eq_par hpar η φ hy, TangleStack.mem_boundary_prod_real_iff,
    hpc.mem_boundary_iff]
  have hD : triangleToPlane (angleShadow y φ p) ∈ planeToTriangle ⁻¹' idealTriangle := by
    show planeToTriangle (triangleToPlane (angleShadow y φ p)) ∈ idealTriangle
    rw [planeToTriangle_triangleToPlane hm]
    exact hm
  show pl (par (triangleToPlane (angleShadow y φ p))) ∉ openPlaneTriangle ↔ _
  rw [hpc.pl_par _ hD]
  show ¬ (∀ i, 0 < planeToTriangle (triangleToPlane (angleShadow y φ p)) i) ↔ _
  rw [planeToTriangle_triangleToPlane hm]
  constructor
  · intro h
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact ⟨i, (angleShadow_eq_zero_iff φ hy i).1 (le_antisymm hi (hm.1.1 i))⟩
  · rintro ⟨i, hi⟩ h
    have := h i
    rw [(angleShadow_eq_zero_iff φ hy i).2 hi] at this
    exact lt_irrefl _ this

end Skein
