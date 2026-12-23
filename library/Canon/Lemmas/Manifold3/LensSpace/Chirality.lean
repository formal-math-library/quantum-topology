/-
Mirror images of oriented lens spaces, and a chiral lens space.
-/
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold3.LensSpace.CoordSphere
import Canon.Lemmas.Manifold3.LensSpace.HomeomorphLift
import Canon.Lemmas.Manifold3.LensSpace.HomotopyClassification
import Canon.Lemmas.Manifold3.LensSpace.Oriented
import Canon.Lemmas.Manifold3.LensSpace.ProjectionConj
import Canon.Lemmas.Topology.SphereOrientationHomotopy
import Canon.Lemmas.Topology.SphereSmoothOrientation

/-!
# Mirror images of oriented lens spaces

Conjugation of the second coordinate reverses the sphere, so `L(p, q)` with the opposite
orientation is `L(p, -q)`.  The lens space `L(3, 1)` differs from its mirror image: the lift of an
orientation-preserving identification with `L(3, 2)` would have degree one, against the congruence
of the degree of an equivariant map.

## Main results

* `Manifold3.exists_projection_neg`: the mirror image of `L(p, q)` is `L(p, -q)`.
* `Manifold3.false_of_projections_three`: `L(3, 1)` is chiral.
-/

open Metric
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

universe u

namespace Manifold3

attribute [local instance] finrank_real_complexPlane_eq_three_add_one

/-- `ℝ⁴` has dimension `3 + 1`. -/
private theorem fact_finrank_four : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

attribute [local instance] fact_finrank_four

/-- The reflection of `ℝ⁴` in the last coordinate. -/
def mirror : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (Submodule.span ℝ {EuclideanSpace.single (3 : Fin 4) (1 : ℝ)})ᗮ.reflection

/-- The reflection changes the sign of the last coordinate alone. -/
theorem mirror_apply (x : EuclideanSpace ℝ (Fin 4)) :
    mirror x = !₂[x 0, x 1, x 2, -x 3] := by
  ext i
  fin_cases i <;>
    simp [mirror, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
      EuclideanSpace.inner_single_left]
  ring

/-- The reflection reverses the orientation of the sphere. -/
theorem reverses_mirror :
    (Manifold.sphereOrientation 3).Reverses (Manifold.sphereOrientation 3)
      (Manifold.sphereEquiv mirror) := by
  rw [Manifold.reverses_sphereEquiv_iff]
  have hv : EuclideanSpace.single (3 : Fin 4) (1 : ℝ) ≠ 0 := by simp
  have h1 := (Submodule.span ℝ {EuclideanSpace.single (3 : Fin 4) (1 : ℝ)})ᗮ.det_reflection
  rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hv, pow_one] at h1
  have h2 : LinearMap.det (mirror.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = -1 := h1
  rw [h2]
  norm_num

/-- In complex coordinates the reflection is conjugation of the second coordinate. -/
theorem sphereEquiv_mirror_coordSphere (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    Manifold.sphereEquiv mirror (coordSphere x) =
      coordSphere (ComplexSphere.conjSnd x) := by
  apply Subtype.ext
  change mirror (coordSphere x : EuclideanSpace ℝ (Fin 4)) = _
  rw [mirror_apply, coe_coordSphere, coe_coordSphere]
  ext i
  fin_cases i <;> simp

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The mirror image of the oriented lens space `L(p, q)` is `L(p, q')` for `q' ≡ -q`: a
projection onto `L(p, q)` preserving orientations, preceded by the reflection, is one onto
`L(p, q')` for the opposite orientation of the target. -/
theorem exists_projection_neg {p : ℕ} {q q' : ℤ} {o : Manifold.Orientation I M}
    {π : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hπ : IsLensSpaceProjection I p q (π ∘ coordSphere))
    (ho : (Manifold.sphereOrientation 3).Preserves o π) (hq : q' ≡ -q [ZMOD p]) :
    ∃ π' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M,
      IsLensSpaceProjection I p q' (π' ∘ coordSphere) ∧
        (Manifold.sphereOrientation 3).Preserves (-o) π' := by
  refine ⟨π ∘ Manifold.sphereEquiv mirror, ?_, fun x => ?_⟩
  · have e : (π ∘ Manifold.sphereEquiv mirror) ∘ coordSphere =
        (π ∘ coordSphere) ∘ ComplexSphere.conjSnd :=
      funext fun x => congrArg π (sphereEquiv_mirror_coordSphere x)
    rw [e]
    exact hπ.comp_conjSnd hq
  · exact (ho (Manifold.sphereEquiv mirror x)).neg_neg.comp (reverses_mirror x)
      (((isLocalDiffeomorph_of_comp_coordSphere hπ).contMDiff _).mdifferentiableAt (by simp))
      ((Manifold.contMDiff_sphereEquiv mirror x).mdifferentiableAt (by simp))

/-- A continuous map of the sphere between two local diffeomorphisms onto one manifold is smooth. -/
theorem contMDiff_of_comp_eq {π₀ π₁ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (h₀ : IsLocalDiffeomorph (𝓡 3) I ∞ π₀) (h₁ : IsLocalDiffeomorph (𝓡 3) I ∞ π₁)
    {F : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hF : Continuous F) (h : ∀ x, π₁ (F x) = π₀ x) : ContMDiff (𝓡 3) (𝓡 3) ∞ F := by
  intro x
  have h2 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ ((h₁ (F x)).localInverse ∘ π₀) x := by
    refine ContMDiffAt.comp x ?_ (h₀.contMDiff x)
    rw [← h x]
    exact (h₁ (F x)).localInverse_contMDiffAt
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [hF.continuousAt.eventually (h₁ (F x)).localInverse_eventuallyEq_left] with y hy
  change F y = (h₁ (F x)).localInverse (π₀ y)
  rw [← h y]
  exact hy.symm

/-- **The lens space `L(3, 1)` is chiral.**  One manifold has no two projections onto `L(3, 1)`
which carry the orientation of the sphere to opposite orientations. -/
theorem false_of_projections_three {o : Manifold.Orientation I M}
    {π₀ π₂ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hπ₀ : IsLensSpaceProjection I 3 1 (π₀ ∘ coordSphere))
    (ho₀ : (Manifold.sphereOrientation 3).Preserves o π₀)
    (hπ₂ : IsLensSpaceProjection I 3 1 (π₂ ∘ coordSphere))
    (ho₂ : (Manifold.sphereOrientation 3).Preserves (-o) π₂) : False := by
  obtain ⟨π₁, hπ₁, ho₁⟩ := exists_projection_neg hπ₂ ho₂ (q' := 2) (by decide)
  have ho₁' : (Manifold.sphereOrientation 3).Preserves o π₁ := by
    simpa only [Manifold.Orientation.neg_neg] using ho₁
  obtain ⟨H, k, hH, hrot⟩ := ComplexSphere.exists_homeomorph_lift_of_cyclic
    hπ₀.isQuotientMap hπ₁.isQuotientMap (Circle.isPrimitiveRoot_exp_two_pi_div 3 (by norm_num))
    (by norm_num) ⟨0, 1, by norm_num⟩ ⟨1, -1, by norm_num⟩ hπ₀.eq_iff_exists_zpow
    hπ₁.eq_iff_exists_zpow (Homeomorph.refl M)
  let F : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun y => coordSphere (H (coordSphere.symm y))
  have hFc : Continuous F :=
    coordSphere.continuous.comp (H.continuous.comp coordSphere.symm.continuous)
  have hFinj : Function.Injective F :=
    coordSphere.toEquiv.injective.comp (H.injective.comp coordSphere.symm.toEquiv.injective)
  have hπF : ∀ y, π₁ (F y) = π₀ y := fun y => by
    refine (hH (coordSphere.symm y)).trans ?_
    exact congrArg π₀ (coordSphere.toEquiv.apply_symm_apply y)
  have hd₀ := isLocalDiffeomorph_of_comp_coordSphere hπ₀
  have hd₁ := isLocalDiffeomorph_of_comp_coordSphere hπ₁
  have hFs := contMDiff_of_comp_eq hd₀ hd₁ hFc hπF
  have hFd : ∀ x, MDifferentiableAt (𝓡 3) (𝓡 3) F x := fun x =>
    (hFs x).mdifferentiableAt (by simp)
  have hπd : ∀ x, MDifferentiableAt (𝓡 3) I π₁ x := fun x =>
    (hd₁.contMDiff x).mdifferentiableAt (by simp)
  have hbij : ∀ x, Function.Bijective (mfderiv (𝓡 3) (𝓡 3) F x) := fun x => by
    have e := mfderiv_comp x (hπd (F x)) (hFd x)
    rw [show π₁ ∘ F = π₀ from funext hπF] at e
    have hb := (hd₀ x).bijective_mfderiv (by simp)
    rw [e] at hb
    exact (Function.Bijective.of_comp_iff' ((hd₁ (F x)).bijective_mfderiv (by simp)) _).1 hb
  have hpres : ∀ x, (Manifold.sphereOrientation 3).PreservesAt (Manifold.sphereOrientation 3) F x :=
    fun x => by
      rcases Manifold.Orientation.preservesAt_or_neg (Manifold.sphereOrientation 3)
          (Manifold.sphereOrientation 3) (hbij x) with hx | hx
      · exact hx
      · exfalso
        have h2 := (ho₁' (F x)).neg_neg.comp hx (hπd _) (hFd x)
        rw [show π₁ ∘ F = π₀ from funext hπF] at h2
        exact (ho₀ x).not_neg h2
  have hhom : ContinuousMap.Homotopic
      (⟨F, hFc⟩ : C(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (ContinuousMap.id _) :=
    Sphere.homotopic_id_of_isOrientationPreserving _ hFinj
      (f := (Set.mapsTo_univ F Set.univ).restrict F _ _) (fun _ => rfl)
      ((Sphere.isOrientationPreserving_restrict_iff_forall_preservesAt 3 _
        (fun x _ => hFd x) (fun x _ => (hbij x).1)).2 fun x _ => hpres x)
  have hdeg : ComplexSphere.degree (H : C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
      sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)) = 1 := by
    refine ComplexSphere.degree_eq_one_of_homotopic_id ?_
    have h2 := ((ContinuousMap.Homotopic.refl
      (⟨coordSphere.symm, coordSphere.symm.continuous⟩ : C(_, _))).comp hhom).comp
      (ContinuousMap.Homotopic.refl (⟨coordSphere, coordSphere.continuous⟩ : C(_, _)))
    convert h2 using 1
    · ext1 x
      exact ((coordSphere.toEquiv.symm_apply_apply _).trans
        (congrArg H (coordSphere.toEquiv.symm_apply_apply x))).symm
    · ext1 x
      exact (coordSphere.toEquiv.symm_apply_apply x).symm
  have hd := ComplexSphere.degree_mul_modEq (p := 3) (q := 1) (q' := 2) (j := (k : ℤ))
    (by norm_num) ⟨0, 1, by norm_num⟩ (H := (H : C(_, _))) fun x => by
      refine (hrot x).trans ?_
      rw [← zpow_natCast, ComplexSphere.rot_zpow, ← zpow_mul]
      rfl
  rw [hdeg] at hd
  have h3 : (1 : ZMod 3) = (k : ZMod 3) ^ 2 * 2 := by
    have := (ZMod.intCast_eq_intCast_iff _ _ 3).2 hd
    push_cast at this
    simpa using this
  revert h3
  generalize (k : ZMod 3) = r
  revert r
  decide

end Manifold3
