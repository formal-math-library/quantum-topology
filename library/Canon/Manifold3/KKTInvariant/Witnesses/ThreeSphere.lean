/-
The three-sphere, with Gauss's form and the translations, for tests of the configuration space
invariant.
-/
import Canon.Bordism.Basic
import Canon.Jacobi.ConfigurationSeries.Sanity
import Canon.Lemmas.Manifold.CutSurgeryModel
import Canon.Lemmas.Manifold.FramingNumberDiffeomorph
import Canon.Lemmas.Manifold3.KKT.EndGerm
import Canon.Manifold.FramingNumber.Sanity
import Canon.Manifold.OrientedDiffeomorphic
import Canon.Manifold.Propagator.Sanity
import Canon.Manifold3.RationalHomologySphere.Sanity

/-!
# The three-sphere as a test of the configuration space invariant

Three-space with a point at infinity is a closed oriented three-manifold diffeomorphic to the
round sphere.  Its frame of translations has Pontryagin number zero, carried over from the round
sphere by this diffeomorphism, and every configuration space integral of Gauss's form vanishes,
the integrand being pulled back from the configurations up to translation.
-/

noncomputable section

namespace Manifold3.KKTInvariantWitnesses

open Jacobi
open scoped Manifold ContDiff
open Set Filter Topology Manifold.PropagatorSanity Manifold.PropagatorWitnesses

attribute [local instance] Manifold.PropagatorWitnesses.chartedSpace
  Manifold.PropagatorWitnesses.isManifold

/-- The three-sphere, as three-space with a point at infinity. -/
def threeSphere : BordismB.ClosedOrientedManifold 3 where
  carrier := S
  orientation := Manifold.PropagatorWitnesses.orientation

/-- The inclusion of three-space is a local diffeomorphism. -/
theorem isLocalDiffeomorph_coe :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ((↑) : EuclideanSpace ℝ (Fin 3) → S) := fun x => by
  refine ⟨{ toPartialEquiv := chartX.toPartialEquiv.symm, open_source := chartX.open_target,
            open_target := chartX.open_source,
            contMDiffOn_toFun := contMDiffOn_chart_symm (x := (x : S)),
            contMDiffOn_invFun := contMDiffOn_chart (x := (x : S)) }, ?_, fun _ _ => rfl⟩
  show x ∈ chartX.target
  rw [← chartX_coe x]
  exact chartX.map_source (chartX_source ▸ mem_range_self x)

/-- The series of the configuration space integrals of Gauss's form is one. -/
theorem series_sphereForm :
    Space.IsConfigurationSeries Manifold.PropagatorWitnesses.orientation sphereForm 1 := by
  exact ConfigurationSeriesSanity.series_sphere

/-- The translations of `ℝ³ = S³ \ ∞` have Pontryagin number zero within the radius `r`, in the
coordinates with a point at infinity, if some framing of the round sphere has a number within a
radius `s ≤ r`, whose filling is used; and this manifold is diffeomorphic to the round sphere. -/
theorem framingNumber_and_diffeomorphic {r s p : ℝ} (hsr : s ≤ r) (hr1 : r ≤ 1)
    {e : EuclideanSpace ℝ (Fin 3) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {τ : (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
      EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    (hp : Manifold.IsAsymptoticFramingNumber (Manifold.sphereOrientation 3) e s τ p) :
    Manifold.IsAsymptoticFramingNumber Manifold.PropagatorWitnesses.orientation end₃ r sphereFrame
        0 ∧
      Manifold.PropagatorWitnesses.orientation.Diffeomorphic (Manifold.sphereOrientation 3) := by
  obtain ⟨-, ρ, h, e₀, φ₀, τ₀, τ₀', τ', q, q₀, hρ, hρs, he₀, hφ, hφi, hφr, hglue, hτ₀, -, hfill, -,
    hq₀, -⟩ := hp
  have hρr : ρ < r := hρs.trans_le hsr
  have hρ1 : ρ < 1 := hρr.trans_le hr1
  -- the diffeomorphism of the model with the round sphere
  let ψ : S → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun p => p.elim (e₀ 0) φ₀
  have hψe : EqOn (ψ ∘ end₃) e₀ (Metric.ball 0 1) := by
    intro w hw
    by_cases hw0 : w = 0
    · subst hw0
      simp [ψ, end₃_zero]
    · simp only [Function.comp_apply, end₃_apply hw0]
      exact hglue w hw0 (mem_ball_zero_iff.1 hw)
  have hψl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ := by
    intro p
    induction p using OnePoint.rec with
    | infty =>
      have hend := isLocalDiffeomorphOn_end₃ univ ⟨0, mem_univ _⟩
      obtain ⟨Θ, h0, heq⟩ := hend
      have hm : (OnePoint.infty : S) ∈ Θ.target := by
        rw [← end₃_zero, heq h0]
        exact Θ.map_source h0
      have hΘ0 : Θ.symm OnePoint.infty = 0 := by
        rw [← end₃_zero, heq h0]
        exact Θ.left_inv h0
      have hev : ∀ᶠ x in 𝓝 (OnePoint.infty : S), x ∈ Θ.target ∧ Θ.symm x ∈ Metric.ball 0 1 := by
        refine Filter.Eventually.and (Θ.open_target.mem_nhds hm) ?_
        refine (Θ.symm.contMDiffOn.continuousOn.continuousAt
          (Θ.open_target.mem_nhds hm)).preimage_mem_nhds ?_
        rw [hΘ0]
        exact Metric.ball_mem_nhds 0 one_pos
      refine IsLocalDiffeomorphAt.congr_of_eventuallyEq (f := e₀ ∘ Θ.symm)
        (IsLocalDiffeomorphAt.comp _ _ (Θ.symm.isLocalDiffeomorphAt _ _ _ hm) ?_) ?_
      · rw [hΘ0]
        exact he₀.1 ⟨0, Metric.mem_ball_self one_pos⟩
      · filter_upwards [hev] with x hx
        conv_lhs => rw [← Θ.right_inv hx.1, ← heq (Θ.map_target hx.1)]
        exact hψe hx.2
    | coe x =>
      obtain ⟨Θ, hx, heq⟩ := isLocalDiffeomorph_coe x
      have hm : (x : S) ∈ Θ.target := by rw [heq hx]; exact Θ.map_source hx
      refine IsLocalDiffeomorphAt.congr_of_eventuallyEq (f := φ₀ ∘ Θ.symm)
        (IsLocalDiffeomorphAt.comp _ _ (Θ.symm.isLocalDiffeomorphAt _ _ _ hm) (hφ _)) ?_
      filter_upwards [Θ.open_target.mem_nhds hm] with z hz
      conv_lhs => rw [← Θ.right_inv hz, ← heq (Θ.map_target hz)]
      rfl
  have hψb : Function.Bijective ψ := by
    constructor
    · intro a b hab
      induction a using OnePoint.rec with
      | infty =>
        induction b using OnePoint.rec with
        | infty => rfl
        | coe y => exact absurd hab.symm ((hφr ▸ mem_range_self y : φ₀ y ∈ ({e₀ 0}ᶜ : Set _)))
      | coe x =>
        induction b using OnePoint.rec with
        | infty => exact absurd hab ((hφr ▸ mem_range_self x : φ₀ x ∈ ({e₀ 0}ᶜ : Set _)))
        | coe y => exact congrArg OnePoint.some (hφi hab)
    · intro y
      by_cases hy : y = e₀ 0
      · exact ⟨OnePoint.infty, hy.symm⟩
      · obtain ⟨x, rfl⟩ : y ∈ range φ₀ := by
          rw [hφr]
          exact hy
        exact ⟨↑x, rfl⟩
  -- it preserves orientation, as `φ₀` does
  have hinv0 : ∀ {w : EuclideanSpace ℝ (Fin 3)}, w ≠ 0 → inv₃ w ≠ 0 := fun hw => by
    simpa [inv₃_eq_zero] using hw
  have hφo : ∀ x, (Manifold.Orientation.euclidean 3).PreservesAt
      (Manifold.sphereOrientation 3) φ₀ x := by
    let w : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 / 2)
    have hw : ‖w‖ = 1 / 2 := by simp [w]
    have hw0 : w ≠ 0 := fun h => by rw [h, norm_zero] at hw; linarith
    refine Manifold.TranslationFilling.preservesAt_of_exists hφ ⟨inv₃ w, ?_⟩
    have hwb : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      mem_ball_zero_iff.2 (by linarith)
    have hw' : inv₃ (inv₃ w) = w := inv₃_inv₃ w
    have hc := Manifold.Orientation.PreservesAt.comp (g := e₀) (f := inv₃)
      (o' := -Manifold.Orientation.euclidean 3) (o'' := Manifold.sphereOrientation 3)
      (x := inv₃ w) ?_ (Manifold.TranslationFilling.preservesAt_neg_inversion (hinv0 hw0))
      (by rw [hw']; exact ((he₀.1 ⟨w, hwb⟩).contMDiffAt.mdifferentiableAt (by simp)))
      ((contDiffAt_inv₃ (hinv0 hw0)).differentiableAt (by simp)).mdifferentiableAt
    · refine hc.congr_of_eventuallyEq ?_
      have hmem : inv₃ ⁻¹' Metric.ball 0 1 ∈ 𝓝 (inv₃ w) := by
        refine (contDiffAt_inv₃ (hinv0 hw0)).continuousAt.preimage_mem_nhds ?_
        rw [hw']
        exact Metric.isOpen_ball.mem_nhds hwb
      filter_upwards [hmem, isOpen_compl_singleton.mem_nhds (hinv0 hw0)] with z hz hz0
      have h := hglue (inv₃ z) (mt inv₃_eq_zero.1 hz0) (mem_ball_zero_iff.1 hz)
      exact h.symm.trans (congrArg φ₀ (inv₃_inv₃ z))
    · rw [hw']
      have h := Manifold.Orientation.preservesAt_neg_neg_iff.2 (he₀.2.2 w hwb)
      rwa [Manifold.Orientation.neg_neg] at h
  have hdψ : ∀ x : EuclideanSpace ℝ (Fin 3), ∀ v : EuclideanSpace ℝ (Fin 3),
      mfderiv (𝓡 3) (𝓡 3) ψ (x : S) v = mfderiv (𝓡 3) (𝓡 3) φ₀ x v := fun x v => by
    have h := mfderiv_comp x ((hψl _).contMDiffAt.mdifferentiableAt (by simp))
      (hasMFDerivAt_coe x).mdifferentiableAt
    rw [(hasMFDerivAt_coe x).mfderiv] at h
    exact (congrArg (fun L => L v) h).symm
  have hdψ0 : ∀ v : EuclideanSpace ℝ (Fin 3),
      mfderiv (𝓡 3) (𝓡 3) ψ (end₃ 0) v = mfderiv (𝓡 3) (𝓡 3) e₀ 0 v := fun v => by
    have h := mfderiv_comp 0 ((hψl (end₃ 0)).contMDiffAt.mdifferentiableAt (by simp))
      hasMFDerivAt_end₃_zero.mdifferentiableAt
    rw [hasMFDerivAt_end₃_zero.mfderiv, (hψe.eventuallyEq_of_mem
      (Metric.ball_mem_nhds 0 one_pos)).mfderiv_eq] at h
    exact (congrArg (fun L => L v) h).symm
  have hψo : Manifold.PropagatorWitnesses.orientation.Preserves
      (Manifold.sphereOrientation 3) ψ := by
    rw [Manifold.Orientation.preserves_iff]
    intro p
    induction p using OnePoint.rec with
    | infty =>
      obtain ⟨A, hA, hAo⟩ := he₀.2.2 0 (Metric.mem_ball_self one_pos)
      refine ⟨A, fun v => (hA v).trans ?_, ?_⟩
      · have h := hdψ0 v
        rw [end₃_zero] at h
        exact h.symm
      · have h := (Manifold.Orientation.reindex_finCongr_self _ _).symm.trans hAo
        exact (_root_.Orientation.map_neg A stdOrientation).trans
          ((congrArg Neg.neg h).trans (neg_neg ((Manifold.sphereOrientation 3).toFun (e₀ 0))))
    | coe x =>
      obtain ⟨A, hA, hAo⟩ := hφo x
      exact ⟨A, fun v => (hA v).trans (hdψ x v).symm,
        (Manifold.Orientation.reindex_finCongr_self _ _).symm.trans hAo⟩
  let Ψ := hψl.diffeomorphOfBijective hψb
  have hΦψ : ∀ p, Ψ.symm (ψ p) = p := Ψ.symm_apply_apply
  have hΦo : (Manifold.sphereOrientation 3).Preserves Manifold.PropagatorWitnesses.orientation
      Ψ.symm :=
    hψo.of_inverse Ψ.apply_symm_apply (Ψ.mdifferentiable (by simp))
      (Ψ.symm.mdifferentiable (by simp))
  let τS := Manifold.mapFraming Ψ.symm (by simp) τ₀'
  have hat : ∀ p v, τS p v = mfderiv (𝓡 3) (𝓡 3) Ψ.symm (ψ p) (τ₀' (ψ p) v) := fun p v => by
    have hc : ∀ p', p' = p → (show EuclideanSpace ℝ (Fin 3) from τS p' v) = τS p v := by
      rintro _ rfl
      rfl
    exact (hc _ (hΦψ p)).symm.trans (Manifold.mapFraming_apply Ψ.symm (by simp) τ₀' (ψ p) v)
  have hfillS : Manifold.IsFilledFraming end₃ ρ h sphereFrame τS := by
    constructor
    · intro p hp
      induction p using OnePoint.rec with
      | infty =>
        exact absurd ⟨0, Metric.mem_closedBall_self hρ.le, end₃_zero⟩ hp
      | coe x =>
        ext1 v
        rw [hat]
        have hout : φ₀ x ∉ e₀ '' Metric.closedBall 0 ρ := by
          rintro ⟨w, hw, hwe⟩
          refine hp ⟨w, hw, hψb.1 ?_⟩
          exact (hψe (Metric.closedBall_subset_ball hρ1 hw)).trans hwe
        show mfderiv (𝓡 3) (𝓡 3) Ψ.symm (φ₀ x) (τ₀' (φ₀ x) v) = v
        rw [hfill.1 _ hout, hτ₀, ← hdψ]
        exact Manifold.mfderiv_symm_mfderiv Ψ (by simp) (x : S) _ rfl v
    · intro w hw v
      have hwb : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
        Metric.closedBall_subset_ball hρ1 hw
      have hc : ∀ z, z = e₀ w →
          (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡 3) (𝓡 3) Ψ.symm z (τ₀' z v)) =
            mfderiv (𝓡 3) (𝓡 3) Ψ.symm (e₀ w) (τ₀' (e₀ w) v) := by
        rintro _ rfl
        rfl
      refine (hat _ v).trans ((hc _ (hψe hwb)).trans ?_)
      rw [hfill.2 w hw v]
      have hc' := mfderiv_comp w (g := Ψ.symm) (f := e₀) (Ψ.symm.mdifferentiable (by simp) _)
        ((he₀.1 ⟨w, hwb⟩).contMDiffAt.mdifferentiableAt (by simp))
      have hev : Ψ.symm ∘ e₀ =ᶠ[𝓝 w] end₃ := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hwb] with z hz
        exact ((congrArg Ψ.symm (hψe hz)).symm.trans (hΦψ (end₃ z)))
      exact (congrArg (fun L => L (h w v)) (hev.mfderiv_eq.symm.trans hc')).symm
  refine ⟨?_, ⟨Ψ, hψo⟩⟩
  exact ⟨isStandardAtInfinity_sphere.of_eqOn isStandardAtInfinity_sphere.1 (hρ.trans hρr) hr1
      fun _ _ => rfl, ρ, h, e₀, φ₀, τ₀, τ₀', τS, q₀, q₀, hρ, hρr, he₀, hφ, hφi, hφr, hglue, hτ₀,
    hfillS, hfill, hq₀.mapFraming hΦo, hq₀, (sub_self q₀).symm⟩

/-- Three-space with a point at infinity is the round sphere, up to a diffeomorphism that keeps
the orientation. -/
theorem diffeomorphic_threeSphere :
    threeSphere.orientation.Diffeomorphic (Manifold.sphereOrientation 3) := by
  obtain ⟨e, -, r, τ, -, h⟩ := Manifold.FramingNumberTest.exists_isAsymptoticFramingNumber_zero
  exact (framingNumber_and_diffeomorphic h.1.2.2.1 le_rfl h).2

/-- The round sphere is a rational homology sphere. -/
theorem isRationalHomologySphere_roundSphere :
    IsRationalHomologySphere (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  RationalHomologySphereSanity.isRationalHomologySphere_sphere.1

/-- Three-space with a point at infinity is a rational homology sphere. -/
theorem isRationalHomologySphere_threeSphere :
    IsRationalHomologySphere (𝓡 3) threeSphere.carrier := by
  obtain ⟨h1, -, -, -, h5, h6⟩ := isRationalHomologySphere_roundSphere
  refine ⟨h1, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · exact homeomorphSphere.symm.surjective.connectedSpace homeomorphSphere.symm.continuous
  · exact @Finite.of_equiv _ _ h6
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).mapIso (TopCat.isoOfHomeo (X := TopCat.of _)
          (Y := TopCat.of S) homeomorphSphere.symm)).toLinearEquiv.toEquiv

end Manifold3.KKTInvariantWitnesses

end
