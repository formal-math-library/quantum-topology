import Canon.Other.Proofs.Lemmas.Knot.SphereCurves
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CompactIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Surface
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Classification

/-!
# Spheres with tangent vectors at finitely many points

In a connected oriented surface non-zero tangent vectors at finitely many points are carried to
any others by a diffeomorphism isotopic to the identity. A closed oriented simply connected
surface is diffeomorphic, with its orientation, to the round sphere, so such surfaces with
non-zero vectors at equally many points are all diffeomorphic.

## Main results

* `Canon.exists_isCompactlyIsotopicToId_vectors`: moving finitely many tangent vectors;
* `Canon.ClosedOrientedManifold.exists_diffeomorph_sphere_vectors`: the sphere with given vectors.
-/

noncomputable section

open Set Function Module Topology
open scoped Manifold ContDiff

namespace Canon

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- For every non-zero vector some orientation-preserving linear map of the plane takes the first
unit vector to it. -/
theorem exists_det_pos_apply_single {u : E2} (hu : u ≠ 0) :
    ∃ A : E2 ≃L[ℝ] E2, A (EuclideanSpace.single 0 1) = u ∧
      0 < LinearMap.det (A : E2 →ₗ[ℝ] E2) := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![u 0, -u 1; u 1, u 0]
  have hdet : 0 < M.det := by
    have h : 0 < u 0 * u 0 + u 1 * u 1 := by
      by_contra h
      refine hu (PiLp.ext fun i => ?_)
      fin_cases i <;> simp <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    simpa [M, Matrix.det_fin_two_of] using h
  have hM : LinearMap.det (Matrix.toLin b b M) = M.det := LinearMap.det_toLin b M
  let A := (LinearMap.equivOfDetNeZero (Matrix.toLin b b M)
    (by rw [hM]; exact hdet.ne')).toContinuousLinearEquiv
  refine ⟨A, ?_, by simpa [A, hM] using hdet⟩
  show Matrix.toLin b b M (EuclideanSpace.single 0 1) = u
  rw [show EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = b 0 by simp [b], Matrix.toLin_self]
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [b, M, Fin.sum_univ_two]

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace E2 F] [IsManifold (𝓡 2) ∞ F]

omit [T2Space F] in
/-- A non-zero tangent vector is the image of the first unit vector under a positive
parametrisation. -/
theorem exists_germ_apply_single {o : ManifoldOrientation (𝓡 2) F}
    (p : TangentBundle (𝓡 2) F) (hp : (p.2 : E2) ≠ 0) :
    ∃ j : E2 → F, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ j 0 ∧
      PreservesOrientationAt (standardOrientation 2) o j 0 ∧ j 0 = p.proj ∧
      (differential (𝓡 2) (𝓡 2) j 0 (EuclideanSpace.single 0 1) : E2) = p.2 := by
  obtain ⟨e, he, -, -, he0⟩ :=
    exists_modelSpace_embedding_subset (E := E2) isOpen_univ (mem_univ p.proj)
  have hb : Bijective (differential (𝓡 2) (𝓡 2) e 0) := bijective_differential (he 0) (by simp)
  obtain ⟨u, hu⟩ := hb.2 p.2
  have hu0 : u ≠ 0 := fun h =>
    hp (hu.symm.trans ((congrArg _ h).trans (map_zero _)))
  obtain ⟨R, hR, hRd⟩ : ∃ R : E2 ≃L[ℝ] E2, R (EuclideanSpace.single 0 1) = u ∧
      PreservesOrientationAt (standardOrientation 2) o (e ∘ R) 0 := by
    obtain ⟨A, hA, hAd⟩ := exists_det_pos_apply_single hu0
    have key : ∀ R : E2 ≃L[ℝ] E2, ∀ q, PreservesOrientation R.toLinearMap (euclideanOrientation 2) q →
        PreservesOrientationAt (ManifoldOrientation.ofVectorSpace q) o e 0 →
        PreservesOrientationAt (standardOrientation 2) o (e ∘ R) 0 := fun R q h₁ h₂ => by
      refine PreservesOrientationAt.comp (o' := ManifoldOrientation.ofVectorSpace q) ?_ ?_
        ((he _).contMDiffAt.mdifferentiableAt (by simp)) R.differentiableAt.mdifferentiableAt
      · rwa [map_zero]
      · unfold PreservesOrientationAt differential
        rw [mfderiv_eq_fderiv, R.fderiv]
        exact h₁
    rcases preservesOrientationAt_or_neg (o := standardOrientation 2) (o' := o) hb with h | h
    · exact ⟨A, hA, key A _ ((preservesOrientation_self_iff_det_pos _ _).2 hAd) h⟩
    · -- precompose with the reflection in the first axis
      obtain ⟨B, hB, hBd⟩ : ∃ B : E2 ≃L[ℝ] E2,
          B (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 ∧
            LinearMap.det (B : E2 →ₗ[ℝ] E2) < 0 := by
        let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        let M : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
        have hM : LinearMap.det (Matrix.toLin b b M) = M.det := LinearMap.det_toLin b M
        have hd : M.det = -1 := by simp [M, Matrix.det_fin_two_of]
        let B := (LinearMap.equivOfDetNeZero (Matrix.toLin b b M)
          (by rw [hM, hd]; norm_num)).toContinuousLinearEquiv
        refine ⟨B, ?_, by simp [B, hM, hd]⟩
        show Matrix.toLin b b M _ = _
        rw [show EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = b 0 by simp [b], Matrix.toLin_self]
        simp [M, Fin.sum_univ_two]
      refine ⟨B.trans A, by simp [hB, hA], key _ (-euclideanOrientation 2) ?_ ?_⟩
      · refine (preservesOrientation_or_neg (A := (B.trans A).toLinearMap) (B.trans A).bijective
          (euclideanOrientation 2) (euclideanOrientation 2)).resolve_left fun h => ?_
        have h' := (preservesOrientation_self_iff_det_pos _ _).1 h
        rw [show ((B.trans A).toLinearMap : E2 →ₗ[ℝ] E2) = A.toLinearMap ∘ₗ B.toLinearMap from rfl,
          LinearMap.det_comp] at h'
        exact absurd h' (mul_neg_of_pos_of_neg hAd hBd).not_gt
      · rw [show ManifoldOrientation.ofVectorSpace (-euclideanOrientation 2) =
          -standardOrientation 2 by ext x; rfl]
        exact preservesOrientationAt_neg_left_iff.2 h
  refine ⟨e ∘ R, R.toDiffeomorph.isLocalDiffeomorph 0 |>.comp (g := e) (hg := he _), hRd,
    by simp [he0], ?_⟩
  rw [differential_comp ((he _).contMDiffAt.mdifferentiableAt (by simp))
    R.differentiableAt.mdifferentiableAt, ContinuousLinearMap.comp_apply]
  rw [show differential (𝓡 2) (𝓡 2) (R : E2 → E2) 0 (EuclideanSpace.single 0 1) = u by
    unfold differential; rw [mfderiv_eq_fderiv, R.fderiv]; exact hR]
  rw [map_zero]
  exact hu

/-- In a connected oriented surface non-zero tangent vectors at finitely many points are carried to
any others by one diffeomorphism isotopic to the identity with compact support. -/
theorem exists_isCompactlyIsotopicToId_vectors [ConnectedSpace F]
    (o : ManifoldOrientation (𝓡 2) F) {ι : Type*} [Finite ι] {p q : ι → TangentBundle (𝓡 2) F}
    (hp : Injective fun i => (p i).proj) (hq : Injective fun i => (q i).proj)
    (hp0 : ∀ i, ((p i).2 : E2) ≠ 0) (hq0 : ∀ i, ((q i).2 : E2) ≠ 0) :
    ∃ g, IsCompactlyIsotopicToId (𝓡 2) g ∧
      ∀ i, q i = ⟨g (p i).proj, differential (𝓡 2) (𝓡 2) g (p i).proj (p i).2⟩ := by
  choose j hj hjo hj0 hjv using fun i => exists_germ_apply_single (o := o) (p i) (hp0 i)
  choose j' hj' hjo' hj0' hjv' using fun i => exists_germ_apply_single (o := o) (q i) (hq0 i)
  obtain ⟨g, hg, hgj⟩ := exists_isCompactlyIsotopicToId_germs le_rfl (o := o) hj hj' hjo hjo'
    (show Injective fun i => j i 0 by simpa only [hj0] using hp)
    (show Injective fun i => j' i 0 by simpa only [hj0'] using hq)
  refine ⟨g, hg, fun i => ?_⟩
  have h0 : g (p i).proj = (q i).proj := by
    rw [← hj0, ← hj0']; exact (hgj i).eq_of_nhds
  have hd : (differential (𝓡 2) (𝓡 2) g (p i).proj (p i).2 : E2) = (q i).2 := by
    have h := congrArg (fun L : E2 →L[ℝ] E2 => L (EuclideanSpace.single 0 1))
      (show differential (𝓡 2) (𝓡 2) (g ∘ j i) 0 = differential (𝓡 2) (𝓡 2) (j' i) 0 from
        (hgj i).mfderiv_eq)
    rw [differential_comp (hg.isIsotopicToIdIn_univ.contMDiff.mdifferentiableAt (by simp))
      ((hj i).contMDiffAt.mdifferentiableAt (by simp))] at h
    rw [← hjv', ← h, ContinuousLinearMap.comp_apply, hj0, hjv]
  exact Bundle.TotalSpace.ext h0.symm (heq_of_eq hd.symm)

namespace ClosedOrientedManifold

open SphereCurves (sphere₂)

/-- A closed oriented simply connected surface is diffeomorphic, with its orientation, to the
round sphere. -/
theorem exists_diffeomorph_sphere_of_simplyConnected (S : ClosedOrientedManifold 2)
    [SimplyConnectedSpace S.carrier] :
    ∃ D : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ sphere₂.carrier,
      IsOrientationPreserving S.orientation sphere₂.orientation D := by
  have type : ∀ T : ClosedOrientedManifold 2, SimplyConnectedSpace T.carrier →
      IsSurfaceOfType 0 0 T.carrier := fun T _ => by
    have hb : manifoldBoundary 2 T.carrier = ∅ :=
      manifoldBoundary_eq_empty_iff.2 manifoldInterior_eq_univ_of_chartedSpace
    refine ⟨isOrientableManifold_of_manifoldOrientation T.orientation, inferInstance,
      inferInstance, ⟨?_⟩, fun x => ?_⟩
    · have : IsEmpty (manifoldBoundary 2 T.carrier) := by rw [hb]; infer_instance
      have : IsEmpty (ConnectedComponents (manifoldBoundary 2 T.carrier)) :=
        ⟨fun a => by obtain ⟨y, -⟩ := ConnectedComponents.surjective_coe a; exact isEmptyElim y⟩
      exact Equiv.equivOfIsEmpty _ _
    · have : Subsingleton (AbelianizedFundamentalGroup T.carrier x) :=
        Surjective.subsingleton (f := abelianizedClass)
          fun a => by obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective (Additive.toMul a); exact ⟨b, hb⟩
      have : IsEmpty (Fin (2 * 0 + (0 - 1))) := inferInstanceAs (IsEmpty (Fin 0))
      exact ⟨AddEquiv.ofBijective (0 : _ →+ _)
        ⟨fun _ _ _ => Subsingleton.elim _ _, fun b => ⟨0, Subsingleton.elim _ b⟩⟩⟩
  obtain ⟨e, he⟩ := StandardSurface.exists_diffeomorph_of_isSurfaceOfType S (type S ‹_›)
  obtain ⟨e', he'⟩ := StandardSurface.exists_diffeomorph_of_isSurfaceOfType sphere₂
    (type sphere₂ (simplyConnectedSpace_sphere (by simp)))
  exact ⟨e.trans e'.symm, he'.symm_diffeomorph.comp he (e'.symm.mdifferentiable (by simp))
    (e.mdifferentiable (by simp))⟩

/-- A closed oriented simply connected surface with non-zero tangent vectors at finitely many
points is diffeomorphic, with its orientation, to the round sphere with any others. -/
theorem exists_diffeomorph_sphere_vectors (S : ClosedOrientedManifold 2)
    [SimplyConnectedSpace S.carrier] {ι : Type*} [Finite ι]
    {p : ι → TangentBundle (𝓡 2) S.carrier} {q : ι → TangentBundle (𝓡 2) sphere₂.carrier}
    (hp : Injective fun i => (p i).proj) (hq : Injective fun i => (q i).proj)
    (hp0 : ∀ i, ((p i).2 : E2) ≠ 0) (hq0 : ∀ i, ((q i).2 : E2) ≠ 0) :
    ∃ D : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ sphere₂.carrier,
      IsOrientationPreserving S.orientation sphere₂.orientation D ∧
        ∀ i, q i = ⟨D (p i).proj, differential (𝓡 2) (𝓡 2) D (p i).proj (p i).2⟩ := by
  obtain ⟨D, hD⟩ := S.exists_diffeomorph_sphere_of_simplyConnected
  have : ConnectedSpace sphere₂.carrier :=
    D.toHomeomorph.surjective.connectedSpace D.continuous
  let p' : ι → TangentBundle (𝓡 2) sphere₂.carrier :=
    fun i => ⟨D (p i).proj, differential (𝓡 2) (𝓡 2) D (p i).proj (p i).2⟩
  have hp' : ∀ i, ((p' i).2 : E2) ≠ 0 := fun i h => hp0 i
    ((bijective_differential (D.isLocalDiffeomorph (p i).proj) (by simp)).1
      (h.trans (map_zero (differential (𝓡 2) (𝓡 2) D (p i).proj)).symm))
  obtain ⟨g, hg, hgq⟩ := exists_isCompactlyIsotopicToId_vectors sphere₂.orientation (p := p')
    (D.injective.comp hp) hq hp' hq0
  obtain ⟨φ, rfl⟩ := hg.isIsotopicToIdIn_univ.exists_diffeomorph
  refine ⟨D.trans φ, hg.isOrientationPreserving.comp hD (φ.mdifferentiable (by simp))
    (D.mdifferentiable (by simp)), fun i => (hgq i).trans ?_⟩
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  show differential (𝓡 2) (𝓡 2) φ (D (p i).proj) _ = differential (𝓡 2) (𝓡 2) (φ ∘ D) _ _
  rw [differential_comp (φ.mdifferentiable (by simp) _) (D.mdifferentiable (by simp) _)]
  rfl

end ClosedOrientedManifold

end Canon

end
