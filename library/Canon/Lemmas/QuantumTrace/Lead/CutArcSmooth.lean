/-
The pieces of a cut curve, read in the model triangle, are smooth regular arcs.
-/
import Canon.Lemmas.QuantumTrace.Lead.CutArc
import Canon.Lemmas.QuantumTrace.Unique.BaryGermDict
import Canon.Lemmas.Surface.TriangleDiffeomorph

/-!
# The arcs of a cut curve are smooth and regular

The piece `j` of a closed curve with a cut structure for an ideal triangulation, read in the
model triangle (`Surface.cutArc`), is smooth on `[0, 1]`, ends included: on the ideal triangle
the point with given barycentric coordinates is the face map of the model triangle read in the
plane, which is smooth up to the sides, after a linear map.  If the curve is regular, so is the
arc: the characteristic map of the face of the piece is smooth and sends the arc to the piece of
the curve, whose velocity does not vanish.

## Main results

* `Surface.IdealTriangulation.IsCutStructure.mapsTo_Icc`,
  `Surface.IdealTriangulation.IsCutStructure.mem_idealTriangle`: the times of a piece and its
  barycentric coordinates.
* `Surface.IdealTriangulation.IsCutStructure.contMDiffOn_cutArc`: the arc of a piece is smooth.
* `Surface.IdealTriangulation.IsCutStructure.mfderivWithin_cutArc_ne`: the arc of a piece of a
  regular curve is regular.
-/

open scoped Manifold ContDiff
open Set Surface

universe u v w

noncomputable section

namespace Surface

namespace IdealTriangulation

variable {S : Type u} [TopologicalSpace S] {F : Type v} {E : Type w}
  {lam : IdealTriangulation S F E} {χ : F → ModelTriangle.{u} → S} {γ : ℝ → S} {m : ℕ}
  {t : ℤ → ℝ} {f : ℤ → F} {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ}

/-- The affine parameter of the piece `j` of a cut structure sends `[0, 1]` to the interval of
the times of the piece. -/
theorem IsCutStructure.mapsTo_Icc (hc : lam.IsCutStructure γ m t f a b y) (j : ℤ) :
    MapsTo (fun τ : ℝ => t j + τ * (t (j + 1) - t j)) (Icc 0 1) (Icc (t j) (t (j + 1))) := by
  intro τ hτ
  have hd : 0 < t (j + 1) - t j := sub_pos.2 (hc.strictMono (lt_add_one j))
  constructor
  · nlinarith [hτ.1]
  · nlinarith [hτ.2]

/-- The barycentric coordinates of the points of the piece `j` of a cut structure are those of
points of the ideal triangle. -/
theorem IsCutStructure.mem_idealTriangle (hc : lam.IsCutStructure γ m t f a b y) (j : ℤ)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) : y j (t j + τ * (t (j + 1) - t j)) ∈ idealTriangle := by
  obtain ⟨h, -⟩ := hc.lift j _ (hc.mapsTo_Icc j hτ)
  exact h

/-- **The arc of a piece is smooth** on `[0, 1]`, the two ends included. -/
theorem IsCutStructure.contMDiffOn_cutArc (hc : lam.IsCutStructure γ m t f a b y) (j : ℤ) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (cutArc.{u} t y j) (Icc 0 1) := by
  have hs : ContDiff ℝ ∞ fun τ : ℝ => t j + τ * (t (j + 1) - t j) := by fun_prop
  have hg : ContDiffOn ℝ ∞
      (fun τ : ℝ => triangleToPlane (y j (t j + τ * (t (j + 1) - t j)))) (Icc 0 1) :=
    contDiff_triangleToPlane.comp_contDiffOn
      ((hc.contDiffOn j).comp hs.contDiffOn (hc.mapsTo_Icc j))
  have hcomp : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞
      (IdealRealization.planeFace modelTriangleSide.{u} PUnit.unit ∘
        fun τ : ℝ => triangleToPlane (y j (t j + τ * (t (j + 1) - t j)))) (Icc 0 1) := by
    refine (IdealRealization.contMDiffOn_planeFace PUnit.unit).comp hg.contMDiffOn fun τ hτ => ?_
    change planeToTriangle (triangleToPlane _) ∈ idealTriangle
    rw [planeToTriangle_triangleToPlane (hc.mem_idealTriangle j hτ)]
    exact hc.mem_idealTriangle j hτ
  refine hcomp.congr fun τ hτ => ?_
  change cutArc t y j τ =
    IdealRealization.planeFace modelTriangleSide.{u} PUnit.unit (triangleToPlane _)
  rw [cutArc, IdealRealization.planeFace, planeToTriangle_triangleToPlane
    (hc.mem_idealTriangle j hτ)]

variable [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S}

/-- **The arc of a piece of a regular curve is regular**: its velocity within `[0, 1]` does not
vanish, at the ends either. -/
theorem IsCutStructure.mfderivWithin_cutArc_ne (h : lam.IsSmooth (𝓡∂ 2) o)
    (hχ : lam.IsFaceMapFamily ModelTriangle.triangulation.{u} χ)
    (hc : lam.IsCutStructure γ m t f a b y) (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ)
    (hγ' : ∀ s, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ s ≠ 0) (j : ℤ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (cutArc.{u} t y j) (Icc 0 1) τ ≠ 0 := by
  intro h0
  have hd : t (j + 1) - t j ≠ 0 := (sub_pos.2 (hc.strictMono (lt_add_one j))).ne'
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) τ :=
    (uniqueDiffOn_Icc zero_lt_one τ hτ).uniqueMDiffWithinAt
  -- the characteristic map of the face sends the arc to the piece of the curve
  have hmap : ∀ τ' ∈ Icc (0 : ℝ) 1,
      (χ (f j) ∘ cutArc.{u} t y j) τ' = (γ ∘ fun τ : ℝ => t j + τ * (t (j + 1) - t j)) τ' := by
    intro τ' hτ'
    obtain ⟨hy, e⟩ := hc.lift j _ (hc.mapsTo_Icc j hτ')
    change χ (f j) (cutArc t y j τ') = γ _
    rw [cutArc, IdealRealization.mkOfPlane_of_mem PUnit.unit hy, ← e,
      ← ModelTriangle.triangulation_faceMap, hχ (f j)]
  have hcut : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (cutArc.{u} t y j) (Icc 0 1) τ :=
    (hc.contMDiffOn_cutArc j τ hτ).mdifferentiableWithinAt (by simp)
  have hχs : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (χ (f j)) (cutArc.{u} t y j τ) :=
    (hχ.contMDiff ModelTriangle.isSmooth_triangulation h (f j)).mdifferentiableAt (by simp)
  have hsd : HasDerivAt (fun τ : ℝ => t j + τ * (t (j + 1) - t j)) (t (j + 1) - t j) τ := by
    simpa using ((hasDerivAt_id τ).mul_const (t (j + 1) - t j)).const_add (t j)
  -- the velocity of the piece of the curve, computed in two ways
  have e1 : mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (χ (f j) ∘ cutArc.{u} t y j) (Icc 0 1) τ = 0 := by
    rw [mfderiv_comp_mfderivWithin τ hχs hcut hu, h0, ContinuousLinearMap.comp_zero]
  have e2 : mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ ∘ fun τ : ℝ => t j + τ * (t (j + 1) - t j))
      (Icc 0 1) τ = (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (t j + τ * (t (j + 1) - t j))).comp
        (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun τ : ℝ => t j + τ * (t (j + 1) - t j))
          (Icc 0 1) τ) :=
    mfderiv_comp_mfderivWithin τ (hγ.mdifferentiableAt (by simp))
      hsd.differentiableAt.differentiableWithinAt.mdifferentiableWithinAt hu
  have e3 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun τ : ℝ => t j + τ * (t (j + 1) - t j))
      (Icc 0 1) τ (1 : ℝ) = t (j + 1) - t j := by
    have h1 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun τ : ℝ => t j + τ * (t (j + 1) - t j))
        (Icc 0 1) τ = fderivWithin ℝ (fun τ : ℝ => t j + τ * (t (j + 1) - t j)) (Icc 0 1) τ :=
      mfderivWithin_eq_fderivWithin
    have h2 : fderivWithin ℝ (fun τ : ℝ => t j + τ * (t (j + 1) - t j)) (Icc 0 1) τ (1 : ℝ) =
        t (j + 1) - t j := by
      rw [fderivWithin_derivWithin,
        hsd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one τ hτ)]
    exact (congrArg (fun M : ℝ →L[ℝ] ℝ => M (1 : ℝ)) h1).trans h2
  let L : ℝ →L[ℝ] TangentSpace (𝓡∂ 2) (γ (t j + τ * (t (j + 1) - t j))) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (t j + τ * (t (j + 1) - t j))
  have e4 : L (t (j + 1) - t j) = 0 := by
    have e : (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (t j + τ * (t (j + 1) - t j))).comp
        (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun τ : ℝ => t j + τ * (t (j + 1) - t j))
          (Icc 0 1) τ) = 0 :=
      e2.symm.trans ((mfderivWithin_congr hmap (hmap τ hτ)).symm.trans e1)
    have e' : L (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun τ : ℝ => t j + τ * (t (j + 1) - t j))
        (Icc 0 1) τ (1 : ℝ)) = 0 := congrArg (fun M => M (1 : ℝ)) e
    exact (congrArg L e3).symm.trans e'
  have e5 : (t (j + 1) - t j) • L 1 = 0 := by
    rw [← L.map_smul, smul_eq_mul, mul_one]
    exact e4
  exact hγ' _ (ContinuousLinearMap.ext_ring ((smul_eq_zero.1 e5).resolve_left hd))

end IdealTriangulation

end Surface
