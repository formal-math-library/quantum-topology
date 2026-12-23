/-
Orientations of the torus `Circle × Circle` and its covering by the plane.
-/
import Canon.Lemmas.Manifold.Orientation.Circle
import Canon.Lemmas.Manifold.Orientation.Prod

/-!
# Orientations of the torus and the covering by the plane

The map `(s, t) ↦ (exp (i s), exp (i t))` from the plane `ℝ × ℝ` onto the torus
`Circle × Circle` is a surjective local diffeomorphism.  Whether a self-map `F` of the torus
preserves orientation can therefore be read from a lift `G` of `F` to the plane, and there from
the sign of the determinant of the derivative of `G`.  This file proves:

* `Manifold.hasMFDerivAt_plane`: derivatives of maps of the plane `ℝ × ℝ`, as a product
  manifold, are ordinary derivatives;
* `Manifold.det_plane_linear`: the determinant of the linear map with matrix rows `(a, b)` and
  `(c, d)` is `a * d - b * c`;
* `Manifold.Orientation.preservesAt_plane_of_det_pos`,
  `Manifold.Orientation.preservesAt_neg_plane_of_det_neg`: the determinant criterion in the
  plane;
* `Manifold.Orientation.preservesAt_torus_of_lift_pos`,
  `Manifold.Orientation.preservesAt_neg_torus_of_lift_neg`: descent to the torus;
* `Manifold.Orientation.preserves_torus_of_linear_lift_pos`,
  `Manifold.Orientation.preserves_neg_torus_of_linear_lift_neg`: the case of a linear lift
  `(s, t) ↦ (a s + b t, c s + d t)`;
* `Manifold.Orientation.eq_of_preserves_torusCover`: an orientation of the torus is determined
  by the fact that the covering preserves it.
-/

open Set Function Module
open scoped Manifold

noncomputable section

namespace Manifold

/-- A map of the plane `ℝ × ℝ` with derivative `D` at `p` has the same derivative when the
plane is viewed as a product of two lines. -/
theorem hasMFDerivAt_plane {G : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ} {D : ℝ × ℝ →L[ℝ] ℝ × ℝ}
    (hG : HasFDerivAt G D p) :
    HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) G p D := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact hG.hasMFDerivAt

/-- The linear map `(s, t) ↦ (a s + b t, c s + d t)` of the plane has determinant
`a * d - b * c`. -/
theorem det_plane_linear (a b c d : ℝ) :
    LinearMap.det (((a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ) :
        ℝ × ℝ →L[ℝ] ℝ × ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = a * d - b * c := by
  rw [← LinearMap.det_toMatrix (Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Basis.finTwoProd]

/-- The map `(s, t) ↦ (a s + b t, c s + d t)` of the plane has the corresponding linear map as
its derivative at every point. -/
theorem hasFDerivAt_plane_linear (a b c d : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => (a * q.1 + b * q.2, c * q.1 + d * q.2))
      ((a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
  ((a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ)).hasFDerivAt

variable {L L' : Orientation (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (ℝ × ℝ)}
  {w : _root_.Orientation ℝ (ℝ × ℝ) (Fin (finrank ℝ (ℝ × ℝ)))} {G : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}
  {D : ℝ × ℝ →L[ℝ] ℝ × ℝ}

/-- A map of the plane whose derivative at `p` has positive determinant preserves orientation
at `p`, for orientations of the plane that both read `w` at the relevant points. -/
theorem Orientation.preservesAt_plane_of_det_pos (hL : L.toFun p = w) (hL' : L'.toFun (G p) = w)
    (hG : HasFDerivAt G D p) (hdet : 0 < LinearMap.det (D : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ)) :
    L.PreservesAt L' G p :=
  Orientation.preservesAt_of_det_mfderiv_pos hL hL' (hasMFDerivAt_plane hG).mfderiv hdet

/-- A map of the plane whose derivative at `p` has negative determinant reverses orientation
at `p`. -/
theorem Orientation.preservesAt_neg_plane_of_det_neg (hL : L.toFun p = w)
    (hL' : L'.toFun (G p) = w) (hG : HasFDerivAt G D p)
    (hdet : LinearMap.det (D : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) < 0) : L.PreservesAt (-L') G p :=
  Orientation.preservesAt_neg_of_det_mfderiv_neg hL hL' (hasMFDerivAt_plane hG).mfderiv hdet

/-- The covering `(s, t) ↦ (exp (i s), exp (i t))` of the torus by the plane is
differentiable. -/
theorem mdifferentiableAt_torusCover (p : ℝ × ℝ) :
    MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod (𝓡 1))
      (Prod.map Circle.exp Circle.exp) p :=
  (mdifferentiableAt_circleExp p.1).prodMap (mdifferentiableAt_circleExp p.2)

/-- The covering `(s, t) ↦ (exp (i s), exp (i t))` of the torus by the plane is surjective. -/
theorem surjective_torusCover :
    Surjective (Prod.map Circle.exp Circle.exp : ℝ × ℝ → Circle × Circle) :=
  Circle.exp_surjective.prodMap Circle.exp_surjective

variable {o o' : Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)}
  {F : Circle × Circle → Circle × Circle}

/-- Let the covering `(s, t) ↦ (exp (i s), exp (i t))` preserve orientation from the plane,
with a constant orientation, to the torus with either of the orientations `o` and `o'`.  A
self-map `F` of the torus with a lift `G` to the plane whose derivative at `p` has positive
determinant preserves orientation from `o` to `o'` at the image of `p`. -/
theorem Orientation.preservesAt_torus_of_lift_pos (hL : ∀ q, L.toFun q = w)
    (ho : L.Preserves o (Prod.map Circle.exp Circle.exp))
    (ho' : L.Preserves o' (Prod.map Circle.exp Circle.exp))
    (hFG : ∀ q, F (Prod.map Circle.exp Circle.exp q) = Prod.map Circle.exp Circle.exp (G q))
    (hG : HasFDerivAt G D p) (hdet : 0 < LinearMap.det (D : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hF : MDifferentiableAt ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) F
      (Prod.map Circle.exp Circle.exp p)) :
    o.PreservesAt o' F (Prod.map Circle.exp Circle.exp p) :=
  Orientation.PreservesAt.of_semiconj
    (Orientation.preservesAt_plane_of_det_pos (hL p) (hL (G p)) hG hdet) (ho p) (ho' (G p)) hFG
    (hasMFDerivAt_plane hG).mdifferentiableAt (mdifferentiableAt_torusCover p)
    (mdifferentiableAt_torusCover (G p)) hF

/-- As `Manifold.Orientation.preservesAt_torus_of_lift_pos`, for a negative determinant: then
`F` reverses orientation at the image of `p`. -/
theorem Orientation.preservesAt_neg_torus_of_lift_neg (hL : ∀ q, L.toFun q = w)
    (ho : L.Preserves o (Prod.map Circle.exp Circle.exp))
    (ho' : L.Preserves o' (Prod.map Circle.exp Circle.exp))
    (hFG : ∀ q, F (Prod.map Circle.exp Circle.exp q) = Prod.map Circle.exp Circle.exp (G q))
    (hG : HasFDerivAt G D p) (hdet : LinearMap.det (D : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) < 0)
    (hF : MDifferentiableAt ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) F
      (Prod.map Circle.exp Circle.exp p)) :
    o.PreservesAt (-o') F (Prod.map Circle.exp Circle.exp p) :=
  Orientation.PreservesAt.of_semiconj
    (Orientation.preservesAt_neg_plane_of_det_neg (hL p) (hL (G p)) hG hdet) (ho p)
    (ho' (G p)).neg_neg hFG
    (hasMFDerivAt_plane hG).mdifferentiableAt (mdifferentiableAt_torusCover p)
    (mdifferentiableAt_torusCover (G p)) hF

/-- A differentiable self-map `F` of the torus that lifts to the linear map
`(s, t) ↦ (a s + b t, c s + d t)` of the plane with `a * d - b * c > 0` preserves orientation,
for orientations `o` and `o'` of the torus to which the covering is orientation preserving. -/
theorem Orientation.preserves_torus_of_linear_lift_pos (hL : ∀ q, L.toFun q = w)
    (ho : L.Preserves o (Prod.map Circle.exp Circle.exp))
    (ho' : L.Preserves o' (Prod.map Circle.exp Circle.exp)) {a b c d : ℝ}
    (hFG : ∀ q : ℝ × ℝ, F (Prod.map Circle.exp Circle.exp q) =
      Prod.map Circle.exp Circle.exp (a * q.1 + b * q.2, c * q.1 + d * q.2))
    (hdet : 0 < a * d - b * c)
    (hF : MDifferentiable ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) F) : o.Preserves o' F := by
  intro x
  obtain ⟨p, rfl⟩ := surjective_torusCover x
  exact Orientation.preservesAt_torus_of_lift_pos hL ho ho' hFG (hasFDerivAt_plane_linear a b c d p)
    ((det_plane_linear a b c d).symm ▸ hdet) (hF _)

/-- A differentiable self-map `F` of the torus that lifts to the linear map
`(s, t) ↦ (a s + b t, c s + d t)` of the plane with `a * d - b * c < 0` reverses orientation. -/
theorem Orientation.preserves_neg_torus_of_linear_lift_neg (hL : ∀ q, L.toFun q = w)
    (ho : L.Preserves o (Prod.map Circle.exp Circle.exp))
    (ho' : L.Preserves o' (Prod.map Circle.exp Circle.exp)) {a b c d : ℝ}
    (hFG : ∀ q : ℝ × ℝ, F (Prod.map Circle.exp Circle.exp q) =
      Prod.map Circle.exp Circle.exp (a * q.1 + b * q.2, c * q.1 + d * q.2))
    (hdet : a * d - b * c < 0)
    (hF : MDifferentiable ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) F) : o.Preserves (-o') F := by
  intro x
  obtain ⟨p, rfl⟩ := surjective_torusCover x
  exact Orientation.preservesAt_neg_torus_of_lift_neg hL ho ho' hFG
    (hasFDerivAt_plane_linear a b c d p) ((det_plane_linear a b c d).symm ▸ hdet) (hF _)

/-- An orientation of the torus is determined by the fact that the covering
`(s, t) ↦ (exp (i s), exp (i t))` preserves orientation from the plane to it. -/
theorem Orientation.eq_of_preserves_torusCover
    (ho : L.Preserves o (Prod.map Circle.exp Circle.exp))
    (ho' : L.Preserves o' (Prod.map Circle.exp Circle.exp)) : o = o' :=
  Orientation.eq_of_preserves_of_surjective surjective_torusCover ho ho'

end Manifold
