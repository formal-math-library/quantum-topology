/-
The framed boundary of a curve in a thickened surface, in the skein of the surface.
-/
import Canon.Geometry.SkeinCount.Curve
import Canon.Lemmas.FurtherProofs.SkeinCount.BoundaryLink
import Canon.Lemmas.SkeinStructure.AnnulusBridge.Bridge

/-!
# The boundary of a curve in a thickened surface

For a brane that is parametrised by a thickened surface, the boundary of a curve is a framed link in
two ways: by bands in the direction of the field, and by closed curves with the field along them.
They have one value in the framed skein of the surface.

## Main result

* `SkeinsOnBranes.NodalMap.IsBoundaryBand.linkValue_eq`: the value of the bands.
-/

open Set Function Homfly Skein SkeinStructure.BandBridge
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {R : Set ℂ}
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : RadialBraneFamily σ (𝓡 3) (SkeinCount.thickening R)}
  {u : NodalMap E X} {s : ℝ} {n : ℕ} {b : Fin n → ℝ × ℝ → SkeinCount.thickening R}

/-- The derivatives of a band in an open subset of three-space. -/
theorem mfderiv_band_opens {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    {b : ℝ × ℝ → U} (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ b) (p w : ℝ × ℝ) :
    fderiv ℝ (fun p => (b p : EuclideanSpace ℝ (Fin 3))) p w =
      (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) b p w) := by
  have h1 := (contMDiff_subtype_val (I := 𝓡 3) (n := 1) (M := EuclideanSpace ℝ (Fin 3))
    (U := U)).mdifferentiableAt one_ne_zero (x := b p)
  have h2 := mfderiv_comp p h1 (hb.mdifferentiableAt (by simp) (x := p))
  rw [Manifold.mfderiv_opens_subtype_val] at h2
  rw [← mfderiv_eq_fderiv]
  exact DFunLike.congr_fun h2 w

/-- The framed points of the placed bands are those of the boundary of the curve. -/
theorem NodalMap.IsBoundaryBand.points_eq (h : u.IsBoundaryBand B.toBraneFamily s b)
    (hj : IsPlacement R B.orientation ((↑) : SkeinCount.thickening R → EuclideanSpace ℝ (Fin 3))) :
    (closedCurves (fun k t => (b k (t, 0) : EuclideanSpace ℝ (Fin 3))) fun k t =>
      fderiv ℝ (fun p => (b k p : EuclideanSpace ℝ (Fin 3))) (t, 0) (0, 1)).points =
      SkeinCount.boundaryPoints (E := E) (B.map s) (B.vectorField s) u.toFun := by
  have hb := hj.isBandsIn h.1
  obtain ⟨hbf, γ, hγ, hγu, hcore⟩ := h
  have hL := (B.isLagrangian s).1
  let c (k : Fin n) (t : ℝ) : EuclideanSpace ℝ (Fin 3) := b k (t, 0)
  let f (k : Fin n) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
    fderiv ℝ (fun p => (b k p : EuclideanSpace ℝ (Fin 3))) (t, 0) (0, 1)
  let ξ (k : Fin n) (t : ℝ) : EuclideanSpace ℝ (Fin 3) := B.vectorField s (b k (t, 0))
  let D (k : Fin n) (t : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] E :=
    mfderiv (𝓡 3) 𝓘(ℝ, E) (B.map s) (b k (t, 0))
  let ρ (k : Fin n) (t : ℝ) : ℝ := BorderedRiemannSurface.boundarySpeed (γ k) univ t
  have hρ (k t) : 0 < ρ k t := ((hγ k).2 t).2.2
  have hT (k t) : D k t (deriv (c k) t) = ρ k t • u.partialDeriv (γ k t) 1 :=
    SkeinCount.mfderiv_of_boundaryLoop (hL.contMDiff.mdifferentiable (by simp))
      (u.contMDiff_toFun.mdifferentiable (by simp)) ((hγ k).1.mdifferentiable (by simp))
      (fun t => ((hγ k).2 t).2.1) (c := fun t => b k (t, 0))
      (((hb.isCurvesIn_level abs_zero_le_one).1.contDiff k).differentiable (by simp))
      (fun t => (hcore k t).1) t
  have hf (k t) : ∃ r q : ℝ, 0 < r ∧ f k t = r • ξ k t + q • deriv (c k) t := by
    obtain ⟨r, q, hr, hq⟩ := (hcore k t).2
    refine ⟨r, q, hr, (mfderiv_band_opens (hbf.1 k) (t, 0) (0, 1)).trans (hq.trans ?_)⟩
    rw [← mfderiv_band_opens (hbf.1 k) (t, 0) (1, 0)]
    exact congrArg (fun v => r • ξ k t + q • v) (hb.deriv_level k t 0).symm
  refine (points_closedCurves c f).trans (Set.ext fun q => ⟨fun hq => ?_, ?_⟩)
  · obtain ⟨k, t, -, a, e, x, ha, he, rfl⟩ := mem_iUnion.1 hq
    obtain ⟨r, y, hr, h⟩ := hf k t
    refine ⟨γ k t, ((hγ k).2 t).2.1, b k (t, 0), (ρ k t)⁻¹ • deriv (c k) t, a * ρ k t, e * r,
      (e * y + x) * ρ k t, (hcore k t).1, mul_pos ha (hρ k t), mul_pos he hr, ?_, ?_⟩
    · exact (map_smul (D k t) _ _).trans ((congrArg ((ρ k t)⁻¹ • ·) (hT k t)).trans
        (inv_smul_smul₀ (hρ k t).ne' _))
    · have h1 : ρ k t * (ρ k t)⁻¹ = 1 := mul_inv_cancel₀ (hρ k t).ne'
      rw [h, smul_smul, smul_smul, mul_assoc, mul_assoc, h1, mul_one, mul_one, smul_add, smul_smul,
        smul_smul, add_assoc, ← add_smul]
  · rintro ⟨p, hp, m, w, a, e, x, hm, ha, he, hw, rfl⟩
    obtain ⟨⟨k, t⟩, ⟨-, rfl⟩, -⟩ := hγu p hp
    obtain rfl : m = b k (t, 0) := hL.isEmbedding.injective (hm.trans (hcore k t).1.symm)
    obtain ⟨r, y, hr, h⟩ := hf k t
    have hw' : deriv (c k) t = ρ k t • w := hL.injective_mfderiv (b k (t, 0)) ((hT k t).trans
      ((congrArg (ρ k t • ·) hw.symm).trans (map_smul (D k t) _ _).symm))
    refine mem_iUnion.2 ⟨k, t, mem_univ _, a / ρ k t, e / r, x / ρ k t - e / r * y,
      div_pos ha (hρ k t), div_pos he hr, ?_⟩
    have h1 : (x / ρ k t) • ρ k t • w = x • w := by
      rw [smul_smul, div_mul_cancel₀ _ (hρ k t).ne']
    have h2 : (a / ρ k t) • ρ k t • w = a • w := by
      rw [smul_smul, div_mul_cancel₀ _ (hρ k t).ne']
    have h3 : (e / r) • r • ξ k t = e • ξ k t := by
      rw [smul_smul, div_mul_cancel₀ _ hr.ne']
    rw [h, hw', h2, smul_add, h3, sub_smul, h1, mul_smul]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    rw [add_assoc, add_sub_cancel]

/-- **The value of the boundary of a curve** in the framed skein of the surface. -/
theorem NodalMap.IsBoundaryBand.linkValue_eq (h : u.IsBoundaryBand B.toBraneFamily s b)
    (hj : IsPlacement R B.orientation ((↑) : SkeinCount.thickening R → EuclideanSpace ℝ (Fin 3)))
    {D : ClosedLink R} (hD : SkeinCount.IsBoundaryLink (B.map s) (B.vectorField s) u.toFun D)
    {K : Type*} [CommRing K] (v : Kˣ) (z : K) :
    linkValue hj v z (OrientedLinkClass.mk b h.1) = ClosedSkein.mk 1 v z D := by
  have hL := B.isLagrangian s
  refine Eq.trans (b := ClosedSkein.mk 1 v z ⟨closedCurves _ _,
    ((hj.isBandsIn h.1).isCurvesIn_level abs_zero_le_one).isSurfaceTangle⟩) rfl ?_
  rw [ClosedSkein.mk, ClosedSkein.mk,
    AnnulusLoop.mk_eq_of_points_eq ((h.points_eq hj).trans (hD.points_eq
      (hL.1.contMDiff.mdifferentiable (by simp)) hL.1.isEmbedding.injective hL.1.injective_mfderiv
      (u.contMDiff_toFun.mdifferentiable (by simp))).symm)]

end SkeinsOnBranes
