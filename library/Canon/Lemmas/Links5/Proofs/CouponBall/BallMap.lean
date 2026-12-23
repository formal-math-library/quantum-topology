/-
The ball of the source read as the unit ball of the proofs.
-/
import Canon.Bridge.Proofs.CGP.State.Reading
import Canon.CGP.Pants
import Canon.Lemmas.Bordism.SpaceBall
import Canon.Lemmas.RibbonGraph.SpaceChart
import Canon.Other.Proofs.Lemmas.Manifold.RangeDiffeomorph
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.CouponBall

/-!
# Balls of the source and the unit ball of the proofs

A bordism of the source that is modelled on the unit ball of space is diffeomorphic to the unit ball
of the proofs, through its model followed by any diffeomorphism of space that keeps the ball.

## Main results

* `Links5.exists_ballMap`: the diffeomorphism.
* `Links5.differential_val_ballMap`: its differential, in space.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric Module CGP
open Canon (collarModel IsOrientationPreserving PreservesOrientationAt standardOrientation
  unitBallDomain)
open Skein (ofCoords3 ofCoords3_apply)

noncomputable section

namespace Links5

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)}

/-- The differential of a map to the ball, in space. -/
theorem differential_val_ballMap {N N' : BordismB.ClosedOrientedManifold 2} {V : BordismB N N'}
    {κ : V.carrier → ℝ × ℝ × ℝ} {φ : V.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), collarModel 2⟯ unitBallDomain.Space}
    (hκ : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ κ)
    (hφ : ∀ x, unitBallDomain.val (φ x) = Φ (ofCoords3 (κ x)))
    (x : V.carrier) (v : EuclideanSpace ℝ (Fin (2 + 1))) :
    Canon.differential (collarModel 2) (𝓡 3) unitBallDomain.val (φ x)
        (mfderiv (𝓡∂ (2 + 1)) (collarModel 2) φ x v) =
      fderiv ℝ Φ (ofCoords3 (κ x))
        (ofCoords3 (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) κ x v)) := by
  have hG : ∀ q, HasFDerivAt (fun z ↦ Φ (ofCoords3 z))
      ((fderiv ℝ Φ (ofCoords3 q)).comp ofCoords3) q := fun q ↦
    ((Φ.contMDiff.contDiff.differentiable (by simp)) (ofCoords3 q)).hasFDerivAt.comp q
      ofCoords3.hasFDerivAt
  have h1 := mfderiv_comp x ((unitBallDomain.contMDiff_val _).mdifferentiableAt (by simp))
    (φ.mdifferentiable (by simp) x)
  have h2 := mfderiv_comp x (hG (κ x)).differentiableAt.mdifferentiableAt
    ((hκ x).mdifferentiableAt (by simp))
  rw [show unitBallDomain.val ∘ φ = (fun z ↦ Φ (ofCoords3 z)) ∘ κ from funext hφ, h2] at h1
  refine (DFunLike.congr_fun h1 v).symm.trans ?_
  rw [mfderiv_eq_fderiv, (hG (κ x)).fderiv]
  rfl

theorem ofCoords3_spherePoint (s : ℝ) (x : (BordismB.ClosedOrientedManifold.sphere 2).carrier) :
    ofCoords3 (spherePoint 0 s x) = s • (x.1 : EuclideanSpace ℝ (Fin 3)) := by
  ext i
  fin_cases i <;> simp [spherePoint, ofCoords3_apply]

variable {r : ℕ} [NeZero r] [r.AtLeastTwo] {S S' : DecoratedSurface r}
  {M : DecoratedCobordism S S'} {W : Canon.DecoratedCobordism S.toOther S'.toOther}
  {J : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), collarModel 2⟯ W.Carrier}
  {ι : M.toBordismB.carrier → ℝ × ℝ × ℝ}

/-- The closed unit ball in the two kinds of coordinates. -/
theorem image_ofCoords3_closedBall :
    ofCoords3 '' {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1} = closedBall 0 1 := by
  ext p
  simp only [mem_image, mem_closedBall_zero_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [← sq_le_one_iff₀ (norm_nonneg _), Skein.norm_sq_ofCoords3]
    exact hq
  · intro hp
    refine ⟨Knot.coords3 p, ?_, Skein.ofCoords3_coords3 p⟩
    rw [← Skein.norm_sq_ofCoords3, Skein.ofCoords3_coords3, sq_le_one_iff₀ (norm_nonneg _)]
    exact hp

/-- **A bordism modelled on the unit ball**, read in the other part of the library, is diffeomorphic to the unit
ball through its model followed by any diffeomorphism of space that keeps the ball. -/
theorem exists_ballMap (hW : M.IsPlainReading W J)
    (hι : IsSpaceModel M.toBordismB ι {p | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1})
    (hΦ : IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) Φ)
    (hle : ∀ v, ‖Φ v‖ ≤ 1 ↔ ‖v‖ ≤ 1) :
    ∃ φ : W.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ unitBallDomain.Space,
      (∀ x, unitBallDomain.val (φ (J x)) = Φ (ofCoords3 (ι x))) ∧
      IsOrientationPreserving W.bordism.orientation unitBallDomain.orientation φ := by
  obtain ⟨hs, hinj, hrange, hor⟩ := hι
  set g : W.Carrier → E3 := fun x ↦ Φ (ofCoords3 (ι (J.symm x))) with hg
  have hgs : ContMDiff (collarModel 2) (𝓡 3) ∞ g :=
    Φ.contMDiff.comp (ofCoords3.contMDiff.comp (hs.comp J.symm.contMDiff))
  have hgi : Injective g := fun a b e ↦
    J.symm.injective (hinj (RibbonGraphB.injective_ofCoords3 (Φ.injective e)))
  have hgo : IsOrientationPreserving W.bordism.orientation (standardOrientation 3) g := by
    have hJ : IsOrientationPreserving M.toBordismB.orientation.toOther W.bordism.orientation J := by
      have hid : IsOrientationPreserving M.toBordismB.orientation.toOther
          M.toBordismB.toOther.orientation M.toBordismB.toOtherDiffeomorph :=
        (Manifold.Orientation.preserves_toOther_iff _ _ _).2
          (Manifold.ModelChange.preserves_equiv _ _ M.toBordismB.orientation)
      have := hW.preserves.comp hid
        (Diffeomorph.mdifferentiable _ (by simp)) (Diffeomorph.mdifferentiable _ (by simp))
      exact (show ⇑(M.toBordismB.toOtherDiffeomorph.symm.trans J) ∘
          ⇑M.toBordismB.toOtherDiffeomorph = J from funext fun x ↦ congrArg J
            (M.toBordismB.toOtherDiffeomorph.symm_apply_apply x)) ▸ this
    have hι' : IsOrientationPreserving M.toBordismB.orientation.toOther
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation).toOther ι :=
      (Manifold.Orientation.preserves_toOther_iff _ _ _).2 hor
    have hc : IsOrientationPreserving
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation).toOther
        (standardOrientation 3) ofCoords3 := by
      rw [← Manifold.Orientation.toOther_euclidean]
      exact (Manifold.Orientation.preserves_toOther_iff _ _ _).2 RibbonGraphB.preserves_ofCoords3
    have h1 := hι'.comp hJ.symm_diffeomorph (hs.mdifferentiable (by simp))
      (J.symm.mdifferentiable (by simp))
    have h2 := hc.comp h1 (ofCoords3.contMDiff.mdifferentiable (n := ∞) (by simp))
      ((hs.comp J.symm.contMDiff).mdifferentiable (by simp))
    exact hΦ.comp h2 (Φ.mdifferentiable (by simp))
      ((ofCoords3.contMDiff.comp (hs.comp J.symm.contMDiff)).mdifferentiable (n := ∞) (by simp))
  have hgb : ∀ x, Bijective (mfderiv (collarModel 2) (𝓡 3) g x) := fun x ↦
    (Canon.PreservesOrientation.bijective
      (A := (Canon.differential (collarModel 2) (𝓡 3) g x).toLinearMap) (hgo x) :)
  have hgrange : range g = range unitBallDomain.val := by
    rw [unitBallDomain.range_val, show g = Φ ∘ ofCoords3 ∘ ι ∘ J.symm from rfl, range_comp,
      range_comp, range_comp,
      show range (J.symm : W.Carrier → M.toBordismB.carrier) = univ from
        J.symm.surjective.range_eq, image_univ, hrange, image_ofCoords3_closedBall]
    refine Subset.antisymm (image_subset_iff.2 fun v hv => ?_) fun v hv => ?_
    · exact mem_closedBall_zero_iff.2 ((hle v).2 (mem_closedBall_zero_iff.1 hv))
    · exact ⟨Φ.symm v, mem_closedBall_zero_iff.2 ((hle _).1 (by
        rw [Φ.apply_symm_apply]
        exact mem_closedBall_zero_iff.1 hv)), Φ.apply_symm_apply v⟩
  obtain ⟨φ, hφ⟩ := Canon.exists_diffeomorph_of_range_eq_of_bijective_mfderiv hgs hgi hgb
    unitBallDomain.contMDiff_val unitBallDomain.val_injective
      unitBallDomain.bijective_differential_val hgrange
  refine ⟨φ, fun x ↦ by rw [hφ, hg]; simp, fun x ↦ ?_⟩
  refine PreservesOrientationAt.of_comp_left (g := unitBallDomain.val)
    (o'' := standardOrientation 3) (unitBallDomain.isOrientationPreserving_val _) ?_
    ((unitBallDomain.contMDiff_val _).mdifferentiableAt (by simp)) (φ.mdifferentiable (by simp) x)
  rw [show unitBallDomain.val ∘ φ = g from funext hφ]
  exact hgo x

end Links5

end
