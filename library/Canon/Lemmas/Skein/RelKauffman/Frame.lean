/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Kauffman.StandardCrossingBasic
import Canon.Lemmas.Skein.BandFamilyMap
import Canon.Lemmas.Diagram.StraightenCrossing
import Canon.Lemmas.Diagram.PlaneIsotopyLink
import Canon.Lemmas.Manifold.Orientation.EuclideanLinear
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold3.FlatCrossing

/-!
# Lifting a diffeomorphism of the plane to space

A diffeomorphism `g` of the plane acts on `ℝ³` by `(x, y, z) ↦ (g (x, y), z)`.  This lift keeps
heights, carries families of bands to families of bands and their vertical projections to the
images of the projections under `g`; if `g` is the end of a smooth family of diffeomorphisms
starting at the identity, the lift preserves the orientation of `ℝ³`.

The lift is `Diagram.liftPlane`.

## Main results

* `Manifold.Orientation.euclidean_preserves_of_isotopy`: the end of a smooth family of invertible
  maps of `ℝⁿ` starting at the identity preserves the standard orientation.
* `Skein.KauffmanSphere.preserves_liftPlane_of_isotopy`: the lift preserves the orientation.
* `Skein.KauffmanSphere.isBandFamily_liftPlane`: bands go to bands.
* `Skein.KauffmanSphere.isProjectionOf_liftPlane`: projections go to projections.
* `Diagram.PlaneDiagram.crossingNumber_mapDiffeo`: the number of crossings is kept.
-/

open scoped Manifold ContDiff

open Set Diagram

noncomputable section

namespace Manifold

/-- The determinant of the images of the standard basis vectors of `ℝⁿ` under a linear map is
the determinant of the map. -/
theorem basisFun_det_apply_single {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det fun j =>
      A (EuclideanSpace.single j (1 : ℝ))) = A.det := by
  have h := Module.Basis.det_comp (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  rw [Module.Basis.det_self, mul_one] at h
  refine Eq.trans (congrArg _ (funext fun j => ?_)) h
  simp

/-- **The end of an isotopy of `ℝⁿ` preserves the standard orientation.**  Let `F u` be a family
of maps of `ℝⁿ`, jointly smooth in the parameter and the point, each with a differentiable left
inverse, and starting at the identity.  Then `F 1` preserves the standard orientation: at a fixed
point the Jacobian determinant of `F u` is continuous in `u`, never zero, and `1` at `u = 0`. -/
theorem Orientation.euclidean_preserves_of_isotopy {n : ℕ}
    {F G : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin n) => F p.1 p.2)
    (hG : ∀ u, Differentiable ℝ (G u)) (hGF : ∀ u p, G u (F u p) = p) (hF0 : ∀ p, F 0 p = p) :
    (Orientation.euclidean n).Preserves (Orientation.euclidean n) (F 1) := by
  intro x
  rw [Orientation.euclidean_preservesAt_iff_det_pos, basisFun_det_apply_single]
  have hFu : ∀ u, HasFDerivAt (F u)
      ((fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin n) => F p.1 p.2) (u, x)).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))) x := fun u =>
    (hF.differentiable (by simp) (u, x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right u x)
  have hcont : Continuous fun u => (fderiv ℝ (F u) x).det := by
    have h1 : Continuous fun u => fderiv ℝ (F u) x := by
      simp_rw [fun u => (hFu u).fderiv]
      exact ((hF.continuous_fderiv (by simp)).comp
        (continuous_id.prodMk continuous_const)).clm_comp continuous_const
    exact ContinuousLinearMap.continuous_det.comp h1
  have hne : ∀ u, (fderiv ℝ (F u) x).det ≠ 0 := by
    intro u h0
    have h1 : fderiv ℝ (G u ∘ F u) x = (fderiv ℝ (G u) (F u x)).comp (fderiv ℝ (F u) x) :=
      fderiv_comp x (hG u (F u x)) (hFu u).differentiableAt
    have h2 : G u ∘ F u = id := funext (hGF u)
    rw [h2, fderiv_id] at h1
    have h3 : LinearMap.det
        ((fderiv ℝ (G u) (F u x) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ∘ₗ
          (fderiv ℝ (F u) x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) = 1 := by
      have h4 : ((fderiv ℝ (G u) (F u x) :
          EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ∘ₗ
          (fderiv ℝ (F u) x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) =
          LinearMap.id :=
        LinearMap.ext fun v => (DFunLike.congr_fun h1 v).symm
      rw [h4, LinearMap.det_id]
    rw [ContinuousLinearMap.det] at h0
    rw [LinearMap.det_comp, h0, mul_zero] at h3
    exact zero_ne_one h3
  have h0 : (fderiv ℝ (F 0) x).det = 1 := by
    have h1 : F 0 = id := funext hF0
    rw [h1, fderiv_id, ContinuousLinearMap.det]
    simp
  by_contra hcon
  have hlt : (fderiv ℝ (F 1) x).det ≤ 0 := not_lt.1 hcon
  obtain ⟨u, -, hu⟩ := intermediate_value_Icc' zero_le_one hcont.continuousOn
    (show (0 : ℝ) ∈ Icc ((fderiv ℝ (F 1) x).det) ((fderiv ℝ (F 0) x).det) from
      ⟨hlt, by rw [h0]; exact zero_le_one⟩)
  exact hne u hu

end Manifold

namespace Diagram

namespace PlaneDiagram

/-- The crossings of the image of a plane diagram under a diffeomorphism of the plane are the
images of the crossings. -/
theorem crossings_mapDiffeo {n : ℕ} (D : PlaneDiagram n)
    (g : EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2)) :
    (D.mapDiffeo g).crossings = g '' D.crossings := by
  ext p
  constructor
  · rintro ⟨i, j, s, t, h1, h2, hne⟩
    exact ⟨D i s, ⟨i, j, s, t, rfl, g.injective (h2.trans h1.symm), hne⟩, h1⟩
  · rintro ⟨q, ⟨i, j, s, t, h1, h2, hne⟩, rfl⟩
    exact ⟨i, j, s, t, congrArg g h1, congrArg g h2, hne⟩

/-- The image of a plane diagram under a diffeomorphism of the plane has as many crossings. -/
theorem crossingNumber_mapDiffeo {n : ℕ} (D : PlaneDiagram n)
    (g : EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2)) :
    (D.mapDiffeo g).crossingNumber = D.crossingNumber := by
  show (D.mapDiffeo g).crossings.ncard = D.crossings.ncard
  rw [crossings_mapDiffeo]
  exact Set.ncard_image_of_injective _ g.injective

end PlaneDiagram

end Diagram

namespace Skein

namespace KauffmanSphere

/-- The lift of a composition. -/
theorem liftPlane_liftPlane (g g' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : E3) : liftPlane g (liftPlane g' p) = liftPlane (g ∘ g') p := by
  have h : vertProj (liftPlane g' p) = g' (vertProj p) := vertProj_liftPlane g' p
  have h2 : liftPlane g' p 2 = p 2 := liftPlane_apply_two g' p
  show !₂[g (vertProj (liftPlane g' p)) 0, g (vertProj (liftPlane g' p)) 1, liftPlane g' p 2] =
    !₂[g (g' (vertProj p)) 0, g (g' (vertProj p)) 1, p 2]
  rw [h, h2]

/-- The lift of the inverse of a diffeomorphism is a left inverse of the lift. -/
theorem liftPlane_symm_liftPlane
    (g : EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2)) (p : E3) :
    liftPlane g.symm (liftPlane g p) = p := by
  have h : g.symm (vertProj (liftPlane g p)) = vertProj p := by
    rw [vertProj_liftPlane]
    exact g.symm_apply_apply _
  exact eq_of_vertProj_eq_of_height_eq ((vertProj_liftPlane _ _).trans h)
    ((liftPlane_apply_two _ _).trans (liftPlane_apply_two _ _))

/-- The lift of a diffeomorphism is a left inverse of the lift of its inverse. -/
theorem liftPlane_liftPlane_symm
    (g : EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2)) (p : E3) :
    liftPlane g (liftPlane g.symm p) = p := by
  have h : g (vertProj (liftPlane g.symm p)) = vertProj p := by
    rw [vertProj_liftPlane]
    exact g.apply_symm_apply _
  exact eq_of_vertProj_eq_of_height_eq ((vertProj_liftPlane _ _).trans h)
    ((liftPlane_apply_two _ _).trans (liftPlane_apply_two _ _))

/-- The lift of a smooth map of the plane is smooth. -/
theorem contDiff_liftPlane {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (liftPlane g) := by
  have h1 : ContDiff ℝ ∞ fun p : E3 => g (vertProj p) := hg.comp contDiff_vertProj
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · simpa [liftPlane] using (contDiff_euclidean.1 h1) 0
  · simpa [liftPlane] using (contDiff_euclidean.1 h1) 1
  · simpa [liftPlane] using (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := (2 : Fin 3)))

/-- The lift of a smooth family of maps of the plane is jointly smooth in the parameter of the
family and the point of space. -/
theorem contDiff_liftPlane_uncurry
    {ψ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hψ : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => ψ p.1 p.2) :
    ContDiff ℝ ∞ fun p : ℝ × E3 => liftPlane (ψ p.1) p.2 := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × E3 => ψ p.1 (vertProj p.2) :=
    hψ.comp (contDiff_fst.prodMk (contDiff_vertProj.comp contDiff_snd))
  have h2 : ContDiff ℝ ∞ fun p : ℝ × E3 => p.2 := contDiff_snd
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · simpa [liftPlane] using (contDiff_euclidean.1 h1) 0
  · simpa [liftPlane] using (contDiff_euclidean.1 h1) 1
  · simpa [liftPlane] using (contDiff_euclidean.1 h2) 2

/-- **The lift of the end of an isotopy of the plane preserves the orientation of `ℝ³`**, and so
does the lift of its inverse. -/
theorem preserves_liftPlane_of_isotopy
    (ψ : ℝ → EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2))
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => ψ p.1 p.2)
    (hψ0 : ψ 0 = Diffeomorph.refl 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ∞) :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
        (liftPlane (ψ 1)) ∧
      (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
        (liftPlane (ψ 1).symm) := by
  have hψc : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => ψ p.1 p.2 :=
    contDiff_of_contMDiff_line_prod_plane hψ
  have hsymm : ∀ u, ContDiff ℝ ∞ (liftPlane (ψ u).symm) := fun u =>
    contDiff_liftPlane (ψ u).symm.contDiff
  have h1 : (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
      (liftPlane (ψ 1)) :=
    Manifold.Orientation.euclidean_preserves_of_isotopy (F := fun u => liftPlane (ψ u))
      (G := fun u => liftPlane (ψ u).symm) (contDiff_liftPlane_uncurry (ψ := fun u => ⇑(ψ u)) hψc)
      (fun u => (hsymm u).differentiable (by simp)) (fun u p => liftPlane_symm_liftPlane (ψ u) p)
      (fun p => by
        show liftPlane (ψ 0) p = p
        rw [hψ0]
        exact liftPlane_id p)
  refine ⟨h1, fun y => ?_⟩
  have hid : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
      (liftPlane (ψ 1).symm ∘ liftPlane (ψ 1)) (liftPlane (ψ 1).symm y) := by
    have h : liftPlane (ψ 1).symm ∘ liftPlane (ψ 1) = id :=
      funext fun p => liftPlane_symm_liftPlane (ψ 1) p
    rw [h]
    exact (Manifold.Orientation.euclidean 3).preservesAt_id _
  have key := Manifold.Orientation.PreservesAt.of_comp_right (h1 (liftPlane (ψ 1).symm y)) hid
    ((hsymm 1).contMDiff.mdifferentiableAt (by simp))
    ((contDiff_liftPlane (ψ 1).contDiff).contMDiff.mdifferentiableAt (by simp))
  rwa [liftPlane_liftPlane_symm] at key

/-- The lift of a diffeomorphism of the plane carries a family of bands to a family of
bands. -/
theorem isBandFamily_liftPlane {n : ℕ} {b : Fin n → ℝ × ℝ → E3}
    (hb : IsBandFamily 𝓘(ℝ, E3) b)
    (g : EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2)) :
    IsBandFamily 𝓘(ℝ, E3) fun i p => liftPlane g (b i p) := by
  have hf : ContDiff ℝ ∞ (liftPlane g) := contDiff_liftPlane g.contDiff
  have hf' : ContDiff ℝ ∞ (liftPlane g.symm) := contDiff_liftPlane g.symm.contDiff
  refine hb.comp_of_injOn hf.contMDiff (fun p _ q _ h => ?_) (fun x _ => ?_)
    (fun x _ => BoundarylessManifold.isInteriorPoint)
  · have h' := congrArg (liftPlane g.symm) h
    rwa [liftPlane_symm_liftPlane, liftPlane_symm_liftPlane] at h'
  · exact injective_mfderiv_of_leftInverse (hf.contMDiff.mdifferentiableAt (by simp))
      (hf'.contMDiff.mdifferentiableAt (by simp)) (liftPlane_symm_liftPlane g)

/-- The vertical projection of the cores of the lifted bands is the image of the projection. -/
theorem isProjectionOf_liftPlane {n : ℕ} {b : Fin n → ℝ × ℝ → E3}
    (hb : IsBandFamily 𝓘(ℝ, E3) b) {D : PlaneDiagram n} (hD : D.IsProjectionOf (coreLink b hb))
    (g : EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2)) :
    (D.mapDiffeo g).IsProjectionOf
      (coreLink (fun i p => liftPlane g (b i p)) (isBandFamily_liftPlane hb g)) := by
  obtain ⟨h1, h2⟩ := hD
  refine ⟨fun i t => ?_, fun i j s t hst hne => ?_⟩
  · show g (D i t) = vertProj (liftPlane g (b i (t / (2 * Real.pi), 0)))
    rw [vertProj_liftPlane, h1 i t, coreLink_apply]
  · have hD' : D i s = D j t := g.injective hst
    show D.IsOver i s ↔ liftPlane g (b j (t / (2 * Real.pi), 0)) 2 <
      liftPlane g (b i (s / (2 * Real.pi), 0)) 2
    rw [liftPlane_apply_two, liftPlane_apply_two]
    exact h2 i j s t hD' hne

end KauffmanSphere

end Skein
