/-
The four-ball as a bounding manifold of the three-sphere.
-/
import Canon.Bordism.Signature
import Canon.Lemmas.Bordism.StableInvariance.Radial
import Canon.Lemmas.Manifold.LevelBicollar.LevelManifold
import Canon.Lemmas.Manifold.SignatureDiffeomorph
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Manifold.Models.ClosedBallSignature
import Canon.Manifold.ModelChangeEuclidean
import Canon.Manifold.Orientation.ModelChange

/-!
# The four-ball as a bounding manifold of the three-sphere

The closed unit ball of `ℝ⁴`, charted over `[0, ∞) × ℝ³`, bounds the unit sphere by the collar
`(t, z) ↦ z / (1 + t)`.

## Main definitions and results

* `BordismB.Bounding.fourBall`: the bounding manifold.
* `BordismB.Bounding.fourBallVal`: its inclusion into `ℝ⁴`, with the differential
  `BordismB.Bounding.fourBallDeriv`.
* `BordismB.Bounding.isSignature_fourBall`: its signature is zero.
-/

open Set Module
open scoped Manifold ContDiff

noncomputable section

namespace BordismB.Bounding

open Manifold

/-- The sphere of four-space. -/
abbrev Sphere3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The change of models from the half space of dimension four to `[0, ∞) × ℝ³`. -/
def fourModel : OpenPartialHomeomorph (EuclideanHalfSpace (3 + 1))
    (ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin 3))) :=
  (halfSpaceProdHomeomorph 3).symm.toOpenPartialHomeomorph

theorem contMDiffOn_fourModel (k : WithTop ℕ∞) :
    ContMDiffOn (𝓡∂ (3 + 1)) ((𝓡∂ 1).prod (𝓡 3)) k fourModel fourModel.source :=
  contMDiffOn_halfSpaceProdHomeomorph_symm 3 k _

theorem contMDiffOn_fourModel_symm (k : WithTop ℕ∞) :
    ContMDiffOn ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ (3 + 1)) k fourModel.symm fourModel.target :=
  contMDiffOn_halfSpaceProdHomeomorph 3 k _

theorem chartAt_mem_fourModel (x : ClosedBall (3 + 1)) :
    chartAt (EuclideanHalfSpace (3 + 1)) x x ∈ fourModel.source :=
  mem_univ _

/-- The points of the four-ball, charted over `[0, ∞) × ℝ³`. -/
abbrev FourBall : Type :=
  ModelChange fourModel (ClosedBall (3 + 1)) chartAt_mem_fourModel

instance : IsManifold ((𝓡∂ 1).prod (𝓡 3)) ∞ FourBall :=
  ModelChange.isManifold _ _ (contMDiffOn_fourModel ∞) (contMDiffOn_fourModel_symm ∞) _ _

/-- The identity of the points, as a diffeomorphism between the two models. -/
def fourDiffeomorph : ClosedBall (3 + 1) ≃ₘ^∞⟮𝓡∂ (3 + 1), (𝓡∂ 1).prod (𝓡 3)⟯ FourBall :=
  ModelChange.diffeomorph _ _ (contMDiffOn_fourModel ∞) (contMDiffOn_fourModel_symm ∞) _ _

/-- The orientation of the four-ball. -/
def fourOrientation : Manifold.Orientation ((𝓡∂ 1).prod (𝓡 3)) FourBall :=
  ModelChange.orientation (contMDiffOn_fourModel 1) (contMDiffOn_fourModel_symm 1)
    (ClosedBall.orientation (3 + 1))

/-- The inclusion of the four-ball into four-space. -/
def fourBallVal (x : FourBall) : EuclideanSpace ℝ (Fin 4) :=
  (fourDiffeomorph.symm x).val

theorem contMDiff_fourBallVal :
    ContMDiff ((𝓡∂ 1).prod (𝓡 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ fourBallVal :=
  ClosedBall.contMDiff_val.comp fourDiffeomorph.symm.contMDiff

theorem bijective_mvfderiv_fourBallVal (x : FourBall) :
    Function.Bijective (mvfderiv ((𝓡∂ 1).prod (𝓡 3)) fourBallVal x) := by
  show Function.Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
    (ClosedBall.val ∘ fourDiffeomorph.symm) x)
  rw [mfderiv_comp x ((ClosedBall.contMDiff_val _).mdifferentiableAt (by simp))
    ((fourDiffeomorph.symm.contMDiff _).mdifferentiableAt (by simp))]
  exact (ClosedBall.bijective_mfderiv_val _).comp
    ((fourDiffeomorph.symm.isLocalDiffeomorph x).bijective_mfderiv (by simp))

/-- The differential of the inclusion of the four-ball at a point. -/
def fourBallDeriv (x : FourBall) :
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3)) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearEquiv.toContinuousLinearEquiv (LinearEquiv.ofBijective
    (show EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) from
      (mvfderiv ((𝓡∂ 1).prod (𝓡 3)) fourBallVal x).toLinearMap)
    (bijective_mvfderiv_fourBallVal x))

theorem fourBallDeriv_apply (x : FourBall)
    (v : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3)) :
    fourBallDeriv x v = mvfderiv ((𝓡∂ 1).prod (𝓡 3)) fourBallVal x v :=
  rfl

/-- The reparametrisation `s ↦ 1 / (1 - s) - 1` of `(-∞, 1)`, with positive derivative. -/
def collarRadius (s : ℝ) : ℝ := (1 - s)⁻¹ - 1

theorem hasDerivAt_collarRadius {s : ℝ} (hs : 1 - s ≠ 0) :
    HasDerivAt collarRadius (((1 - s) ^ 2)⁻¹) s := by
  have h := (((hasDerivAt_id s).const_sub 1).fun_inv hs).sub_const 1
  exact h.congr_deriv (by simp)

/-- The collar `(t, z) ↦ z / (1 + t)` in four-space. -/
def fourCollarVec (q : EuclideanHalfSpace 1 × Sphere3) : EuclideanSpace ℝ (Fin 4) :=
  radial (collarRadius (-(q.1.1 0)), q.2)

theorem fourCollarVec_eq (q : EuclideanHalfSpace 1 × Sphere3) :
    fourCollarVec q = (1 + q.1.1 0)⁻¹ • (q.2 : EuclideanSpace ℝ (Fin 4)) := by
  simp [fourCollarVec, radial, collarRadius]

theorem norm_fourCollarVec (q : EuclideanHalfSpace 1 × Sphere3) :
    ‖fourCollarVec q‖ = (1 + q.1.1 0)⁻¹ := by
  have h : (0 : ℝ) ≤ q.1.1 0 := q.1.2
  rw [fourCollarVec_eq, norm_smul, norm_eq_of_mem_sphere, mul_one,
    Real.norm_of_nonneg (by positivity)]

theorem contMDiff_fourCollarVec :
    ContMDiff ((𝓡∂ 1).prod (𝓡 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ fourCollarVec := by
  intro q
  refine (contMDiff_radial (n := 3)).contMDiffAt.comp q (ContMDiffAt.prodMk ?_ contMDiffAt_snd)
  have h : (0 : ℝ) ≤ q.1.1 0 := q.1.2
  have hr : ContDiffAt ℝ ∞ (fun t : ℝ => collarRadius (-t)) (halfLineCoord q.1) := by
    show ContDiffAt ℝ ∞ (fun t : ℝ => (1 - -t)⁻¹ - 1) (q.1.1 0)
    exact ((contDiffAt_const.sub contDiffAt_id.neg).inv (by simp; linarith)).sub contDiffAt_const
  exact hr.comp_contMDiffAt (f := fun p : EuclideanHalfSpace 1 × _ => halfLineCoord p.1)
    ((contMDiff_halfLineCoord).contMDiffAt.comp q contMDiffAt_fst)

theorem norm_fourCollarVec_le (q : EuclideanHalfSpace 1 × Sphere3) : ‖fourCollarVec q‖ ≤ 1 := by
  have h : (0 : ℝ) ≤ q.1.1 0 := q.1.2
  rw [norm_fourCollarVec]
  exact inv_le_one_of_one_le₀ (by linarith)

/-- The collar of the four-ball. -/
def fourCollar (q : EuclideanHalfSpace 1 × Sphere3) : FourBall :=
  fourDiffeomorph (ClosedBall.mk (fourCollarVec q) (norm_fourCollarVec_le q))

theorem fourBallVal_fourCollar (q : EuclideanHalfSpace 1 × Sphere3) :
    fourBallVal (fourCollar q) = fourCollarVec q :=
  rfl

theorem contMDiff_fourCollar :
    ContMDiff ((𝓡∂ 1).prod (𝓡 3)) ((𝓡∂ 1).prod (𝓡 3)) ∞ fourCollar :=
  fourDiffeomorph.contMDiff.comp
    (ClosedBall.contMDiff_mk contMDiff_fourCollarVec norm_fourCollarVec_le)

/-- The collar covers the ball without its centre, where the radial coordinates invert it. -/
theorem isLocalDiffeomorph_fourCollar :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) ((𝓡∂ 1).prod (𝓡 3)) ∞ fourCollar := by
  have hpos : ∀ q : EuclideanHalfSpace 1 × Sphere3, fourCollarVec q ≠ 0 := fun q h => by
    have h0 : (0 : ℝ) ≤ q.1.1 0 := q.1.2
    have := norm_fourCollarVec q
    rw [h, norm_zero] at this
    have : (0 : ℝ) < (1 + q.1.1 0)⁻¹ := by positivity
    linarith
  have hle : ∀ x : FourBall, fourBallVal x ≠ 0 → 0 ≤ ‖fourBallVal x‖⁻¹ - 1 := fun x hx => by
    have := (one_le_inv₀ (norm_pos_iff.2 hx)).2 (fourDiffeomorph.symm x).norm_val_le
    linarith
  let g : FourBall → EuclideanHalfSpace 1 × Sphere3 := fun x =>
    (halfLineMk (‖fourBallVal x‖⁻¹ - 1), Schoenflies.sphereRetraction 3 (fourBallVal x))
  let Φ : PartialDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) ((𝓡∂ 1).prod (𝓡 3))
      (EuclideanHalfSpace 1 × Sphere3) FourBall ∞ :=
    { toFun := fourCollar
      invFun := g
      source := univ
      target := {x | fourBallVal x ≠ 0}
      map_source' := fun q _ => hpos q
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun q _ => by
        have h0 : (0 : ℝ) ≤ q.1.1 0 := q.1.2
        refine Prod.ext ?_ (Subtype.ext ?_)
        · show halfLineMk (‖fourCollarVec q‖⁻¹ - 1) = q.1
          rw [norm_fourCollarVec, inv_inv, add_sub_cancel_left]
          exact halfLineMk_coord q.1
        · show (Schoenflies.sphereRetraction 3 (fourCollarVec q) : EuclideanSpace ℝ (Fin 4)) = q.2
          rw [Schoenflies.coe_sphereRetraction (hpos q), norm_fourCollarVec, inv_inv,
            fourCollarVec_eq, smul_smul, mul_inv_cancel₀ (by linarith), one_smul]
      right_inv' := fun x hx => by
        refine (fourDiffeomorph.symm.injective ?_)
        refine ClosedBall.ext ?_
        show fourBallVal (fourCollar (g x)) = fourBallVal x
        rw [fourBallVal_fourCollar, fourCollarVec_eq]
        show (1 + halfLineCoord (halfLineMk (‖fourBallVal x‖⁻¹ - 1)))⁻¹ •
          (Schoenflies.sphereRetraction 3 (fourBallVal x) : EuclideanSpace ℝ (Fin 4)) = _
        rw [halfLineCoord_mk_of_nonneg (hle x hx), add_sub_cancel, inv_inv,
          Schoenflies.coe_sphereRetraction hx, smul_smul,
          mul_inv_cancel₀ (norm_ne_zero_iff.2 hx), one_smul]
      open_source := isOpen_univ
      open_target := isOpen_ne_fun contMDiff_fourBallVal.continuous continuous_const
      contMDiffOn_toFun := contMDiff_fourCollar.contMDiffOn
      contMDiffOn_invFun := fun x (hx : fourBallVal x ≠ 0) => by
        refine ContMDiffWithinAt.prodMk ?_
          (((Manifold.contMDiffAt_sphereRetraction hx).comp x
            (contMDiff_fourBallVal x)).contMDiffWithinAt)
        rw [contMDiffWithinAt_iff_halfLineCoord_comp]
        have h : ContMDiffAt ((𝓡∂ 1).prod (𝓡 3)) 𝓘(ℝ) ∞
            (fun y => ‖fourBallVal y‖⁻¹ - 1) x := by
          refine ((((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.2 hx)).sub
            contDiffAt_const).comp_contMDiffAt (contMDiff_fourBallVal x))
        exact h.contMDiffWithinAt.congr (fun y hy => halfLineCoord_mk_of_nonneg (hle y hy))
          (halfLineCoord_mk_of_nonneg (hle x hx)) }
  exact fun q => ⟨Φ, mem_univ q, fun _ _ => rfl⟩

theorem injective_fourCollar : Function.Injective fourCollar := by
  intro p q h
  have h' : fourCollarVec p = fourCollarVec q := congrArg fourBallVal h
  have hp : (0 : ℝ) ≤ p.1.1 0 := p.1.2
  have hn := congrArg (‖·‖) h'
  simp only [norm_fourCollarVec, inv_inj, add_right_inj] at hn
  refine Prod.ext (halfLine_ext hn) (Subtype.ext ?_)
  rw [fourCollarVec_eq, fourCollarVec_eq, hn] at h'
  exact smul_right_injective _ (inv_ne_zero (by linarith)) h'

theorem reverses_fourCollar :
    (BordismB.halfLine.prod (sphereOrientation 3)).Reverses fourOrientation fourCollar := by
  intro p
  have h0 : (0 : ℝ) ≤ p.1.1 0 := p.1.2
  have hs : 1 - -(p.1.1 0) ≠ 0 := by linarith
  have hr : -1 < collarRadius (-(p.1.1 0)) := by
    have : (0 : ℝ) < (1 - -(p.1.1 0))⁻¹ := inv_pos.2 (by linarith)
    unfold collarRadius
    linarith
  have hφ : lineOrientation.PreservesAt lineOrientation collarRadius (-(p.1.1 0)) := by
    refine Orientation.preservesAt_ofModel_of_det_pos _ ?_
    rw [(hasDerivAt_collarRadius hs).hasFDerivAt.fderiv]
    simp [ContinuousLinearMap.det, LinearMap.det_ring]
    positivity
  have hφd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) collarRadius (-(p.1.1 0)) :=
    (hasDerivAt_collarRadius hs).differentiableAt.mdifferentiableAt
  have hβ : (lineOrientation.prod (sphereOrientation 3)).PreservesAt (Orientation.euclidean (3 + 1))
      (radial ∘ Prod.map collarRadius id) (-(p.1.1 0), p.2) :=
    Orientation.PreservesAt.comp (preservesAt_radial (by norm_num) hr)
      (Orientation.PreservesAt.prodMap hφ (Orientation.preservesAt_id _ _) hφd
        mdifferentiableAt_id)
      ((contMDiff_radial _).mdifferentiableAt (by simp)) (hφd.prodMap mdifferentiableAt_id)
  have hvec : (BordismB.halfLine.prod (sphereOrientation 3)).PreservesAt
      (-Orientation.euclidean (3 + 1)) fourCollarVec p :=
    Orientation.PreservesAt.halfCollar_neg (β := radial ∘ Prod.map collarRadius id) hβ
      (((contMDiff_radial _).mdifferentiableAt (by simp)).comp _
        (hφd.prodMap mdifferentiableAt_id))
  have hval : fourOrientation.PreservesAt (Orientation.euclidean (3 + 1)) fourBallVal
      (fourCollar p) := by
    exact (ModelChange.preservesAt_comp_equiv_symm_iff _ _
      ((ClosedBall.contMDiff_val _).mdifferentiableAt (by simp))).2
      (ClosedBall.preserves_val _)
  exact Orientation.PreservesAt.of_comp_left (Orientation.preservesAt_neg_neg_iff.2 hval) hvec
    ((contMDiff_fourBallVal _).mdifferentiableAt (by simp))
    ((contMDiff_fourCollar _).mdifferentiableAt (by simp))

theorem boundary_fourBall :
    ((𝓡∂ 1).prod (𝓡 3)).boundary FourBall = fourCollar '' {p | p.1.1 0 = 0} := by
  rw [ModelChange.boundary_eq (contMDiffOn_fourModel ∞) (contMDiffOn_fourModel_symm ∞) (by simp)
    _ chartAt_mem_fourModel, ClosedBall.boundary_eq]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨(halfLineMk 0, ⟨y.val, mem_sphere_zero_iff_norm.2 hy⟩),
      halfLineCoord_mk_of_nonneg le_rfl, ?_⟩
    refine congrArg fourDiffeomorph (ClosedBall.ext ?_)
    show fourCollarVec _ = y.val
    rw [fourCollarVec_eq]
    show (1 + halfLineCoord (halfLineMk 0))⁻¹ • y.val = y.val
    rw [halfLineCoord_mk_of_nonneg le_rfl, add_zero, inv_one, one_smul]
  · rintro ⟨p, hp, rfl⟩
    refine ⟨ClosedBall.mk (fourCollarVec p) (norm_fourCollarVec_le p), ?_, rfl⟩
    show ‖fourCollarVec p‖ = 1
    rw [norm_fourCollarVec, hp, add_zero, inv_one]

/-- The closed unit ball of four-space, bounding its unit sphere. -/
def fourBall : Bounding (𝓡 3) Sphere3 (sphereOrientation 3) where
  carrier := FourBall
  orientation := fourOrientation
  collar := fourCollar
  isLocalDiffeomorph_collar := isLocalDiffeomorph_fourCollar
  injective_collar := injective_fourCollar
  reverses_collar := reverses_fourCollar
  boundary_eq := boundary_fourBall

/-- The four-ball has signature zero. -/
theorem isSignature_fourBall : IsSignature 1 fourBall.orientation 0 :=
  ((ClosedBall.isSignature_four_iff 0).2 rfl).map_diffeomorph fourDiffeomorph
    (ModelChange.preserves_equiv _ _ _) (by simp)

end BordismB.Bounding

end
