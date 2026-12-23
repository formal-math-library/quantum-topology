import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold.HalfLineDerivative

/-!
# The half plane parametrises the half cylinder over the circle

The map `(θ, t) ↦ (θ mod 1, t)` from the plane to `ℝ / ℤ × [0, ∞)` is smooth on the closed half
plane `t ≥ 0` and its derivative there sends the coordinate vectors to the horizontal and the
vertical unit vector, also at the boundary `t = 0`. So a differentiable function on the half
cylinder becomes, in the parameters, a function of two real variables that is differentiable
within the half plane, and first-order statements on the half cylinder near its boundary reduce
to calculus in the plane.

## Main results

* `Manifold.FlatTorus.hasMFDerivWithinAt_planeToHalfCylinder`,
  `Manifold.FlatTorus.contMDiffOn_planeToHalfCylinder`: the parametrisation is differentiable
  and smooth on the closed half plane.
* `Manifold.FlatTorus.hasFDerivWithinAt_comp_planeToHalfCylinder`: the chain rule for a function
  on the half cylinder read in the parameters.
* `Manifold.FlatTorus.continuousOn_mfderiv_comp_planeToHalfCylinder`: the derivative of a
  function of class `C¹` along the image of a fixed vector of the plane is continuous in the
  parameters.
-/

open Set Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

namespace FlatTorus

/-- The parametrisation `(θ, t) ↦ (θ mod 1, t)` of the half cylinder `ℝ / ℤ × [0, ∞)` by the
plane (the second coordinate clamped at `0`). -/
def planeToHalfCylinder (p : ℝ × ℝ) : FlatTorus 1 × EuclideanHalfSpace 1 :=
  (proj (EuclideanSpace.single 0 p.1), halfLineMk p.2)

/-- The differential of `planeToHalfCylinder`: a vector `(u, s)` of the plane goes to the tangent
vector with coordinates `u` along the circle and `s` along the half line. -/
def planeToHalfCylinderDeriv :
    ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).prodMap
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))

/-- The vector `single 0 u` of the line is `u` times the unit vector. -/
private theorem single_eq_smul (u : ℝ) : (EuclideanSpace.single (0 : Fin 1) u :
    EuclideanSpace ℝ (Fin 1)) = u • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  ext i
  rw [Subsingleton.elim i 0]
  simp

/-- The differential of `planeToHalfCylinder` on a vector `(u, s)` of the plane. -/
theorem planeToHalfCylinderDeriv_apply (u s : ℝ) :
    planeToHalfCylinderDeriv (u, s) =
      (EuclideanSpace.single (0 : Fin 1) u, EuclideanSpace.single (0 : Fin 1) s) := by
  rw [single_eq_smul u, single_eq_smul s]
  rfl

/-- On the closed upper half plane the parametrisation is differentiable, boundary included. -/
theorem hasMFDerivWithinAt_planeToHalfCylinder {p : ℝ × ℝ} (hp : 0 ≤ p.2) :
    HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡∂ 1)) planeToHalfCylinder
      (univ ×ˢ Ici (0 : ℝ)) p planeToHalfCylinderDeriv := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡 1)
      (fun x : ℝ × ℝ => (EuclideanSpace.single (0 : Fin 1) x.1 : EuclideanSpace ℝ (Fin 1))) p
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) := by
    rw [funext fun x : ℝ × ℝ => single_eq_smul x.1]
    exact ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).smul_const
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).hasMFDerivAt
  have h2 : HasMFDerivAt (𝓡 1) (𝓡 1) (proj : EuclideanSpace ℝ (Fin 1) → FlatTorus 1)
      (EuclideanSpace.single (0 : Fin 1) p.1)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) := by
    have h := ((contMDiff_proj (d := 1) 1 (EuclideanSpace.single (0 : Fin 1) p.1)
      ).mdifferentiableAt one_ne_zero).hasMFDerivAt
    rwa [mfderiv_proj] at h
  have hsnd : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (Prod.snd : ℝ × ℝ → ℝ) (univ ×ˢ Ici 0) p
      (ContinuousLinearMap.snd ℝ ℝ ℝ) :=
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).hasMFDerivAt.hasMFDerivWithinAt
  exact (h2.comp p h1).hasMFDerivWithinAt.prodMk
    ((hasMFDerivWithinAt_halfLineMk hp).comp p hsnd fun y hy => hy.2)

/-- On the closed upper half plane the parametrisation is smooth. -/
theorem contMDiffOn_planeToHalfCylinder :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡∂ 1)) ∞ planeToHalfCylinder
      (univ ×ˢ Ici (0 : ℝ)) := by
  intro x hx
  have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 1) ∞
      (fun x : ℝ × ℝ => proj (EuclideanSpace.single (0 : Fin 1) x.1)) := by
    refine (contMDiff_proj (d := 1) ∞).comp (ContDiff.contMDiff ?_)
    rw [funext fun x : ℝ × ℝ => single_eq_smul x.1]
    fun_prop
  have h2 : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 1) ∞ (fun x : ℝ × ℝ => halfLineMk x.2)
      (univ ×ˢ Ici 0) x := by
    rw [contMDiffWithinAt_iff_halfLineCoord_comp]
    have h3 : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (Prod.snd : ℝ × ℝ → ℝ) (univ ×ˢ Ici 0) x :=
      contDiff_snd.contMDiff.contMDiffAt.contMDiffWithinAt
    exact h3.congr (fun y hy => halfLineCoord_mk_of_nonneg hy.2) (halfLineCoord_mk_of_nonneg hx.2)
  exact h1.contMDiffAt.contMDiffWithinAt.prodMk h2

/-- A function on the half cylinder with differential `g'` at the point with parameters `p`,
read in the parameters `(θ, t)`, is differentiable at `p` within the closed half plane, with
derivative `g'` after `planeToHalfCylinderDeriv`. -/
theorem hasFDerivWithinAt_comp_planeToHalfCylinder {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : FlatTorus 1 × EuclideanHalfSpace 1 → F}
    {g' : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ] F} {p : ℝ × ℝ}
    (hp : 0 ≤ p.2)
    (hg : HasMFDerivAt ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, F) g (planeToHalfCylinder p) g') :
    HasFDerivWithinAt (g ∘ planeToHalfCylinder) (g'.comp planeToHalfCylinderDeriv)
      (univ ×ˢ Ici 0) p :=
  hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
    (hg.comp_hasMFDerivWithinAt p (hasMFDerivWithinAt_planeToHalfCylinder hp))

/-- A function on the half cylinder that is of class `Cⁿ` at the points with parameters in a
subset `s` of the closed half plane is of class `Cⁿ` on `s` in the parameters. -/
theorem contDiffOn_comp_planeToHalfCylinder {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : FlatTorus 1 × EuclideanHalfSpace 1 → F} {s : Set (ℝ × ℝ)} {n : ℕ∞}
    (hs : s ⊆ univ ×ˢ Ici 0)
    (hg : ∀ p ∈ s, ContMDiffAt ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, F) n g (planeToHalfCylinder p)) :
    ContDiffOn ℝ n (g ∘ planeToHalfCylinder) s := by
  refine contMDiffOn_iff_contDiffOn.1 fun p hp => ?_
  exact (hg p hp).comp_contMDiffWithinAt p
    (((contMDiffOn_planeToHalfCylinder p (hs hp)).mono hs).of_le (mod_cast le_top))

/-- For a function of class `C¹` on the collar `t < ε` of the half cylinder, the derivative
along the image of a fixed vector of the plane is continuous in the parameters on the strip
`0 ≤ t < ε`. -/
theorem continuousOn_mfderiv_comp_planeToHalfCylinder {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : FlatTorus 1 × EuclideanHalfSpace 1 → F} {ε : ℝ}
    (hg : ∀ p ∈ (univ : Set ℝ) ×ˢ Ico (0 : ℝ) ε,
      ContMDiffAt ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, F) 1 g (planeToHalfCylinder p)) (v : ℝ × ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => mfderiv ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, F) g (planeToHalfCylinder p)
      (planeToHalfCylinderDeriv v)) (univ ×ˢ Ico 0 ε) := by
  have hsub : (univ : Set ℝ) ×ˢ Ico (0 : ℝ) ε ⊆ univ ×ˢ Ici 0 :=
    prod_mono subset_rfl Ico_subset_Ici_self
  have hU : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ Ico (0 : ℝ) ε) :=
    uniqueDiffOn_univ.prod (uniqueDiffOn_Ico 0 ε)
  have hC : ContDiffOn ℝ 1 (g ∘ planeToHalfCylinder) (univ ×ˢ Ico 0 ε) :=
    contDiffOn_comp_planeToHalfCylinder (n := 1) hsub hg
  have hc := (hC.continuousOn_fderivWithin hU le_rfl).clm_apply
    (continuousOn_const (c := v))
  have key : ∀ p ∈ (univ : Set ℝ) ×ˢ Ico (0 : ℝ) ε,
      fderivWithin ℝ (g ∘ planeToHalfCylinder) (univ ×ˢ Ico 0 ε) p v =
        mfderiv ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, F) g (planeToHalfCylinder p)
          (planeToHalfCylinderDeriv v) := by
    intro p hp
    rw [((hasFDerivWithinAt_comp_planeToHalfCylinder (hsub hp).2
      ((hg p hp).mdifferentiableAt one_ne_zero).hasMFDerivAt).mono hsub).fderivWithin (hU p hp)]
    rfl
  exact hc.congr fun p hp => (key p hp).symm

end FlatTorus

end Manifold
