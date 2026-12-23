import Canon.Geometry.Manifold.VectorBundle.Tangent
import Canon.Lemmas.Manifold.LieGroupTangentTrivialization
import Mathlib.Analysis.Quaternion
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Parallelizable manifolds

* `Manifold.isParallelizable_iff_exists_homeomorph`: a manifold is parallelizable if and only if
  its tangent bundle is isomorphic to the product bundle.
* `Manifold.IsParallelizable.of_diffeomorph`: a manifold diffeomorphic to a parallelizable one is
  parallelizable.
* `Manifold.isParallelizable_of_lieGroup`: a Lie group is parallelizable, by left translation.
* `Manifold.isParallelizable_sphere_three`: the sphere `S³` is parallelizable, being diffeomorphic
  to the Lie group of the unit quaternions.
-/

open Bundle Set Metric
open scoped Manifold ContDiff Quaternion

namespace Manifold

section Homeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H)

/-- A manifold is parallelizable if and only if the total space of its tangent bundle is
homeomorphic to the product of the manifold and the model fibre, by a homeomorphism over the
manifold which is linear on every tangent space: an isomorphism of the tangent bundle with the
product bundle. -/
theorem isParallelizable_iff_exists_homeomorph {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] :
    IsParallelizable I M ↔ ∃ h : TangentBundle I M ≃ₜ M × E,
      (∀ p, (h p).1 = p.1) ∧ ∀ x : M, IsLinearMap ℝ fun v : TangentSpace I x => (h ⟨x, v⟩).2 := by
  constructor
  · rintro ⟨e, he, hl⟩
    have hs : e.source = univ := by rw [e.source_eq, he, preimage_univ]
    have ht : e.target = univ := by rw [e.target_eq, he, univ_prod_univ]
    exact ⟨e.toOpenPartialHomeomorph.toHomeomorphOfSourceEqUnivTargetEqUniv hs ht,
      fun p => e.coe_fst (hs ▸ mem_univ p), fun x => hl.linear x (he ▸ mem_univ x)⟩
  · rintro ⟨h, h1, h2⟩
    exact ⟨{  toFun := h
              invFun := h.symm
              source := univ
              target := univ
              map_source' := fun _ _ => mem_univ _
              map_target' := fun _ _ => mem_univ _
              left_inv' := fun p _ => h.symm_apply_apply p
              right_inv' := fun q _ => h.apply_symm_apply q
              open_source := isOpen_univ
              open_target := isOpen_univ
              continuousOn_toFun := h.continuous.continuousOn
              continuousOn_invFun := h.symm.continuous.continuousOn
              baseSet := univ
              open_baseSet := isOpen_univ
              source_eq := preimage_univ.symm
              target_eq := univ_prod_univ.symm
              proj_toFun := fun p _ => h1 p }, rfl, ⟨fun x _ => h2 x⟩⟩

/-- A Lie group is parallelizable: left translation trivializes its tangent bundle. -/
theorem isParallelizable_of_lieGroup (G : Type*) [TopologicalSpace G] [ChartedSpace H G]
    [Group G] [LieGroup I 1 G] : IsParallelizable I G :=
  (LieGroup.exists_trivialization_tangentBundle (I := I) (G := G)).imp fun _ h => ⟨h.1, h.2.1⟩

end Homeomorph

section Diffeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

theorem tangentMap_symm_tangentMap (φ : M ≃ₘ^1⟮I, I⟯ N) (p : TangentBundle I M) :
    tangentMap I I φ.symm (tangentMap I I φ p) = p := by
  rw [← tangentMap_comp_at p (φ.symm.mdifferentiable one_ne_zero _)
    (φ.mdifferentiable one_ne_zero _)]
  have : (φ.symm : N → M) ∘ (φ : M → N) = id := funext φ.symm_apply_apply
  rw [this, tangentMap_id]
  rfl

theorem tangentMap_tangentMap_symm (φ : M ≃ₘ^1⟮I, I⟯ N) (p : TangentBundle I N) :
    tangentMap I I φ (tangentMap I I φ.symm p) = p := by
  rw [← tangentMap_comp_at p (φ.mdifferentiable one_ne_zero _)
    (φ.symm.mdifferentiable one_ne_zero _)]
  have : (φ : M → N) ∘ (φ.symm : N → M) = id := funext φ.apply_symm_apply
  rw [this, tangentMap_id]
  rfl

variable [IsManifold I 1 M] [IsManifold I 1 N]

/-- Parallelizability is invariant under diffeomorphism: a manifold diffeomorphic to a
parallelizable manifold is parallelizable. -/
theorem IsParallelizable.of_diffeomorph (φ : M ≃ₘ^1⟮I, I⟯ N) (hN : IsParallelizable I N) :
    IsParallelizable I M := by
  obtain ⟨h, h1, h2⟩ := (isParallelizable_iff_exists_homeomorph I).1 hN
  refine (isParallelizable_iff_exists_homeomorph I).2 ⟨
    { toFun := fun p => (p.1, (h (tangentMap I I φ p)).2)
      invFun := fun q => tangentMap I I φ.symm (h.symm (φ q.1, q.2))
      left_inv := fun p => ?_
      right_inv := fun q => ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }, fun p => rfl, fun x => ?_⟩
  · have e : (φ p.1, (h (tangentMap I I φ p)).2) = h (tangentMap I I φ p) :=
      Prod.ext (h1 (tangentMap I I φ p)).symm rfl
    show tangentMap I I φ.symm (h.symm (φ p.1, (h (tangentMap I I φ p)).2)) = p
    rw [e, h.symm_apply_apply, tangentMap_symm_tangentMap]
  · have e1 : (h.symm (φ q.1, q.2)).1 = φ q.1 := by
      rw [← h1, h.apply_symm_apply]
    have e2 : tangentMap I I φ (tangentMap I I φ.symm (h.symm (φ q.1, q.2))) =
        h.symm (φ q.1, q.2) := tangentMap_tangentMap_symm φ _
    refine Prod.ext ?_ ?_
    · show φ.symm (h.symm (φ q.1, q.2)).1 = q.1
      rw [e1, φ.symm_apply_apply]
    · show (h (tangentMap I I φ (tangentMap I I φ.symm (h.symm (φ q.1, q.2))))).2 = q.2
      rw [e2, h.apply_symm_apply]
  · exact (FiberBundle.continuous_proj E (TangentSpace I : M → Type _)).prodMk
      ((h.continuous.comp (φ.contMDiff.continuous_tangentMap le_rfl)).snd)
  · exact (φ.symm.contMDiff.continuous_tangentMap le_rfl).comp
      (h.symm.continuous.comp (((φ.continuous.comp continuous_fst).prodMk continuous_snd)))
  · exact ⟨fun v w => (congrArg (fun u => (h ⟨φ x, u⟩).2) (map_add (mfderiv I I φ x) v w)).trans
      ((h2 (φ x)).map_add _ _), fun c v =>
      (congrArg (fun u => (h ⟨φ x, u⟩).2) (map_smul (mfderiv I I φ x) c v)).trans
        ((h2 (φ x)).map_smul _ _)⟩

end Diffeomorph

section Sphere

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
  [Fact (Module.finrank ℝ F = n + 1)]

/-- A linear isometry of inner product spaces restricts to a diffeomorphism of their unit
spheres. -/
noncomputable def linearIsometryEquivSphereDiffeomorph (L : E ≃ₗᵢ[ℝ] F) :
    sphere (0 : E) 1 ≃ₘ^1⟮𝓡 n, 𝓡 n⟯ sphere (0 : F) 1 where
  toFun := Set.codRestrict (fun x : sphere (0 : E) 1 => L x) (sphere (0 : F) 1) fun x => by
    simp
  invFun := Set.codRestrict (fun y : sphere (0 : F) 1 => L.symm y) (sphere (0 : E) 1) fun y => by
    simp
  left_inv x := Subtype.ext (L.symm_apply_apply x)
  right_inv y := Subtype.ext (L.apply_symm_apply y)
  contMDiff_toFun := ContMDiff.codRestrict_sphere
    (L.toContinuousLinearEquiv.contDiff.contMDiff.comp contMDiff_coe_sphere) _
  contMDiff_invFun := ContMDiff.codRestrict_sphere
    (L.symm.toContinuousLinearEquiv.contDiff.contMDiff.comp contMDiff_coe_sphere) _

end Sphere

section Quaternion

/-- The real dimension of the quaternions is `3 + 1`. -/
theorem finrank_real_quaternion_fact : Fact (Module.finrank ℝ ℍ = 3 + 1) :=
  ⟨Quaternion.finrank_eq_four⟩

attribute [local instance] finrank_real_quaternion_fact

theorem contDiff_quaternion_star : ContDiff ℝ ω (star : ℍ → ℍ) :=
  IsBoundedLinearMap.contDiff
    { map_add := star_add
      map_smul := fun c x => by simp
      bound := ⟨1, one_pos, fun x => by simp⟩ }

theorem coe_inv_unitSphere_quaternion (x : sphere (0 : ℍ) 1) :
    ((x⁻¹ : sphere (0 : ℍ) 1) : ℍ) = star (x : ℍ) := by
  have hx : ‖(x : ℍ)‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
  rw [Metric.unitSphere.coe_inv, Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self, hx]
  simp

/-- The unit quaternions, a `3`-sphere, are a Lie group. -/
theorem lieGroup_unitSphere_quaternion : LieGroup (𝓡 3) ω (sphere (0 : ℍ) 1) where
  contMDiff_mul := by
    apply ContMDiff.codRestrict_sphere
    have h₂ : ContMDiff (𝓘(ℝ, ℍ).prod 𝓘(ℝ, ℍ)) 𝓘(ℝ, ℍ) ω fun z : ℍ × ℍ => z.fst * z.snd := by
      rw [contMDiff_iff]
      exact ⟨continuous_mul, fun x y => contDiff_mul.contDiffOn⟩
    suffices h₁ : ContMDiff _ _ _
        (Prod.map ((↑) : sphere (0 : ℍ) 1 → ℍ) ((↑) : sphere (0 : ℍ) 1 → ℍ)) from h₂.comp h₁
    apply ContMDiff.prodMap <;> exact contMDiff_coe_sphere
  contMDiff_inv := by
    apply ContMDiff.codRestrict_sphere
    exact (contDiff_quaternion_star.contMDiff.comp contMDiff_coe_sphere).congr
      coe_inv_unitSphere_quaternion

/-- The sphere `S³`, the unit sphere of `ℝ⁴`, is parallelizable: it is diffeomorphic to the Lie
group of the unit quaternions. -/
theorem isParallelizable_sphere_three :
    IsParallelizable (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have : LieGroup (𝓡 3) 1 (sphere (0 : ℍ) 1) :=
    lieGroup_unitSphere_quaternion.of_le (by simp)
  exact (isParallelizable_of_lieGroup (𝓡 3) (sphere (0 : ℍ) 1)).of_diffeomorph
    (linearIsometryEquivSphereDiffeomorph Quaternion.linearIsometryEquivTuple.symm)

end Quaternion

end Manifold
