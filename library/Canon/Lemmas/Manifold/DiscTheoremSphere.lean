/-
The disc theorem in spheres.
-/
import Canon.Lemmas.Knot.SliceIsotopy
import Canon.Lemmas.Manifold.DiscTheoremIsotopy
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Manifold.SphereConnected

/-!
# The disc theorem in spheres

Any two balls in a sphere correspond under a diffeomorphism of the sphere, which extends to the
space.  It may reverse the orientation, so nothing is assumed on the orientations of the balls.

## Main results

* `Manifold.isLocalDiffeomorph_codRestrict_sphere`: immersions into the sphere.
* `Manifold.IsSmoothlyIsotopicRefl.exists_diffeomorph_smul`: ends of isotopies extend to the space.
* `Manifold.exists_diffeomorph_sphere_eqOn_ball`: the disc theorem.
-/

open Set Function Metric Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- An immersion of the Euclidean space into the sphere is a local diffeomorphism. -/
theorem isLocalDiffeomorph_codRestrict_sphere {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} (hf : ContDiff ℝ ∞ f)
    (hs : ∀ v, f v ∈ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (hd : ∀ v, Injective (fderiv ℝ f v)) :
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (codRestrict f (sphere 0 1) hs) := fun v => by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  have h : ContMDiff (𝓡 n) (𝓡 n) ∞ (codRestrict f (sphere 0 1) hs) :=
    hf.contMDiff.codRestrict_sphere hs
  have h1 : Injective (mfderiv (𝓡 n) (𝓡 n) (codRestrict f (sphere 0 1) hs) v) := by
    refine .of_comp (f := mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → _) _) ?_
    rw [← ContinuousLinearMap.coe_comp, ← mfderiv_comp v
      ((contMDiff_coe_sphere (m := 1)).mdifferentiable one_ne_zero _)
      (h.mdifferentiable (by simp) v)]
    exact mfderiv_eq_fderiv (𝕜 := ℝ) (f := f) (x := v) ▸ hd v
  exact isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (.of_forall h) ⟨h1, LinearMap.surjective_of_injective (f := (show EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 n) (𝓡 n) _ v).toLinearMap) h1⟩

open Manifold.SphereCone Knot in
/-- The end of an isotopy of the sphere extends to the space; the extension keeps the norm and is
radial outside the ball. -/
theorem IsSmoothlyIsotopicRefl.exists_diffeomorph_smul {n : ℕ}
    {g : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} (hg : IsSmoothlyIsotopicRefl g) :
    ∃ H : EuclideanSpace ℝ (Fin (n + 1)) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin (n + 1)),
      (∀ x, ‖H x‖ = ‖x‖) ∧ ∀ (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (r : ℝ), 1 ≤ r →
        H (r • (u : EuclideanSpace ℝ (Fin (n + 1)))) = r • (g u : EuclideanSpace ℝ _) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  obtain ⟨ψ, hψ, h0, h1⟩ := hg.exists_family
  let v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hl (s y) : (ψ s).symm (ψ s y) = y := (ψ s).symm_apply_apply y
  have hr (s y) : ψ s ((ψ s).symm y) = y := (ψ s).apply_symm_apply y
  obtain ⟨H, hH⟩ : ∃ H : EuclideanSpace ℝ (Fin (n + 1)) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin (n + 1)),
      ⇑H = radialExtension v fun s => ψ s :=
    ⟨{toFun := radialExtension v fun s => ψ s
      invFun := radialExtension v fun s => (ψ s).symm
      left_inv := radialExtension_leftInverse v _ _ hl
      right_inv := radialExtension_leftInverse v _ _ hr
      contMDiff_toFun := (contDiff_radialExtension v (fun s => ψ s) hψ h0).contMDiff
      contMDiff_invFun := (contDiff_radialExtension_symm v (fun s => ψ s)
        (fun s => (ψ s).symm) hψ h0 (fun s => (ψ s).symm.contMDiff) hl hr).contMDiff}, rfl⟩
  refine ⟨H, fun x => hH ▸ norm_radialExtension v _ x, fun u r hr => ?_⟩
  have hr0 : 0 < r := one_pos.trans_le hr
  rw [hH, radialExtension, norm_smul, norm_eq_of_mem_sphere, mul_one,
    Real.norm_of_nonneg hr0.le, radialTime_of_ge (by linarith),
    Manifold.SphereCone.radial_smul v hr0, h1]

/-- **The disc theorem in spheres.**  The diffeomorphism extends to the space; the extension keeps
the norm and is radial outside the ball. -/
theorem exists_diffeomorph_sphere_eqOn_ball {n : ℕ} [NeZero n]
    {i i' : EuclideanSpace ℝ (Fin n) → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hi : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ i) (hinj : Injective i)
    (hi' : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ i') (hinj' : Injective i') :
    ∃ (g : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯
        sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
      (H : EuclideanSpace ℝ (Fin (n + 1)) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin (n + 1))),
      (∀ v ∈ closedBall 0 1, g (i v) = i' v) ∧ (∀ x, ‖H x‖ = ‖x‖) ∧
      ∀ (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (r : ℝ), 1 ≤ r →
        H (r • (u : EuclideanSpace ℝ (Fin (n + 1)))) = r • (g u : EuclideanSpace ℝ _) := by
  have := connectedSpace_sphere n
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  -- a reflection of the sphere
  let A := (Submodule.span ℝ
    {(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (n + 1)))})ᗮ.reflection
  let R : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    ⟨sphereEquiv A, (contMDiff_sphereEquiv (n := n) A).of_le le_top,
      (contMDiff_sphereEquiv (n := n) A.symm).of_le le_top⟩
  have hR : (sphereOrientation n).Preserves (-sphereOrientation n) R := by
    have h := (Submodule.span ℝ
      {(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (n + 1)))})ᗮ.det_reflection
    rw [Submodule.orthogonal_orthogonal, finrank_span_singleton (by simp), pow_one] at h
    exact (reverses_sphereEquiv_iff n A).2 (h.trans_lt (by norm_num))
  have hs {i : EuclideanSpace ℝ (Fin n) → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
      (hi : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ i)
      (o : Orientation (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :
      (Orientation.euclidean n).Preserves o i ∨ (Orientation.euclidean n).Preserves (-o) i :=
    ((Orientation.euclidean n).forall_preservesAt_or_forall_neg o (n := ∞) (by simp)
      isPreconnected_univ fun x _ => hi x).imp (fun h x => h x (mem_univ x)) fun h x =>
        h x (mem_univ x)
  obtain ⟨o, ho, hRo⟩ : ∃ o, (Orientation.euclidean n).Preserves o i' ∧ (-o).Preserves o R :=
    (hs hi' (sphereOrientation n)).elim
      (fun h => ⟨_, h, Orientation.neg_preserves_iff.2 hR⟩) fun h =>
        ⟨_, h, Orientation.neg_preserves_iff.2 (Orientation.neg_reverses_iff.2 hR)⟩
  rcases hs hi o with h | h
  · obtain ⟨g, hg, hgi⟩ := exists_isSmoothlyIsotopicRefl_eqOn_ball hi hinj h hi' hinj' ho
    obtain ⟨H, hH⟩ := hg.exists_diffeomorph_smul
    exact ⟨g, H, hgi, hH⟩
  · obtain ⟨g, hg, hgi⟩ := exists_isSmoothlyIsotopicRefl_eqOn_ball (i := R ∘ i)
      (fun x => (hi x).comp _ _ (R.isLocalDiffeomorph _)) (R.injective.comp hinj)
      (fun x => (hRo _).comp (h x) (R.mdifferentiable (by simp) _)
        ((hi x).contMDiffAt.mdifferentiableAt (by simp))) hi' hinj' ho
    obtain ⟨H, hHn, hH⟩ := hg.exists_diffeomorph_smul
    refine ⟨R.trans g, A.toContinuousLinearEquiv.toDiffeomorph.trans H, hgi,
      fun x => (hHn _).trans (A.norm_map x), fun u r hr => (congrArg H ?_).trans (hH (R u) r hr)⟩
    exact A.map_smul r u

end Manifold
