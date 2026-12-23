/-
The quotient of the sphere by a finite group of isometries acting freely.
-/
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Manifold.LocalDiffeomorphFibres
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Lemmas.Manifold.QuotientManifold
import Canon.Riemannian.SphericalSpaceForm
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Homotopy.Lifting

/-!
# Quotients of the sphere by finite free groups of orthogonal maps

A finite group `Γ` of orthogonal maps of `ℝⁿ⁺¹` that acts freely on `Sⁿ` has an orbit space which
is a closed manifold with the projection a local diffeomorphism, and every spherical space form of
group `Γ` is diffeomorphic to it.  For `n ≥ 2` the fundamental group of such a form is `Γ`, and for
odd `n` the group preserves the orientation of the sphere, so that the form is orientable.

## Main results

* `Riemannian.exists_orbitSpace`: the orbit space as a closed manifold.
* `Riemannian.nonempty_diffeomorph_of_orbit_fibres`: two presentations by the same group give
  diffeomorphic manifolds.
* `Riemannian.isQuotientCoveringMap_of_orbit_fibres`: the projection is a covering map with deck
  group `Γ`.
* `Riemannian.IsSphericalSpaceForm.of_diffeomorph`, `.t2Space`, `.finite_fundamentalGroup`,
  `.nonempty_diffeomorph_sphere`, `.isOrientable`.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Module

noncomputable section

namespace Riemannian

variable {n : ℕ}

variable (Γ : Subgroup (EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))))

/-- The action of a group of orthogonal maps on the unit sphere, by restriction. -/
@[reducible] def sphereAction : MulAction Γ (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    where
  smul γ p := Manifold.sphereEquiv γ.1 p
  one_smul _ := Subtype.ext rfl
  mul_smul _ _ _ := Subtype.ext rfl

/-- The action of a group of orthogonal maps on the unit sphere is by continuous maps. -/
theorem continuousConstSMul_sphereAction :
    letI := sphereAction Γ
    ContinuousConstSMul Γ (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  let := sphereAction Γ
  ⟨fun γ => (γ.1.continuous.comp continuous_subtype_val).subtype_mk _⟩

variable {Γ}

/-- A group with no fixed points on the sphere acts freely. -/
theorem isCancelSMul_sphereAction (hfree : ∀ γ ∈ Γ, ∀ p : (Metric.sphere (0 : EuclideanSpace ℝ (Fin
    (n + 1))) 1), γ p = p → γ = 1) :
    letI := sphereAction Γ
    IsCancelSMul Γ (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  let := sphereAction Γ
  isCancelSMul_iff_eq_one_of_smul_eq.2 fun γ p h =>
    Subtype.ext (hfree γ γ.2 p (congrArg Subtype.val h))

/-- **The orbit space.** The quotient of the sphere by a finite group of orthogonal maps without
fixed points is a closed manifold whose projection is a local diffeomorphism. -/
theorem exists_orbitSpace [Finite Γ] (hfree : ∀ γ ∈ Γ, ∀ p : (Metric.sphere (0 : EuclideanSpace ℝ
    (Fin (n + 1))) 1), γ p = p → γ = 1) :
    ∃ (Q : Type) (_ : TopologicalSpace Q) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) Q),
      IsManifold (𝓡 n) ∞ Q ∧ T2Space Q ∧ CompactSpace Q ∧
      ∃ π : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) → Q, Surjective π ∧
          IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ π ∧
        ∀ p q, π p = π q ↔ ∃ γ ∈ Γ, γ p = q := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  let := sphereAction Γ
  have := continuousConstSMul_sphereAction Γ
  have := isCancelSMul_sphereAction hfree
  have hsmul : ∀ γ : Γ, ContMDiff (𝓡 n) (𝓡 n) ∞ (fun p : (Metric.sphere (0 : EuclideanSpace ℝ (Fin
      (n + 1))) 1) => γ • p) :=
    fun γ => (Manifold.contMDiff_sphereEquiv γ.1).of_le le_top
  refine ⟨MulAction.orbitRel.Quotient Γ (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      inferInstance, inferInstance,
    MulAction.isManifold_orbitRelQuotient hsmul, inferInstance,
    inferInstanceAs (CompactSpace (Quotient _)), Quotient.mk _, Quotient.mk_surjective,
    MulAction.isLocalDiffeomorph_quotientMk hsmul, fun p q => ?_⟩
  refine Quotient.eq''.trans ?_
  constructor
  · rintro ⟨γ, rfl⟩
    exact ⟨(γ⁻¹).1, (γ⁻¹).2, congrArg Subtype.val (inv_smul_smul γ q)⟩
  · rintro ⟨γ, hγ, h⟩
    refine ⟨⟨γ, hγ⟩⁻¹, ?_⟩
    show (⟨γ, hγ⟩ : Γ)⁻¹ • q = p
    rw [inv_smul_eq_iff]
    exact Subtype.ext h.symm

section Presentation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  {π : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → M}

/-- Two manifolds presented as quotients of the sphere by one group are diffeomorphic. -/
theorem nonempty_diffeomorph_of_orbit_fibres
    {π' : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) → N} (hsurj : Surjective π) (hsurj'
        : Surjective π')
    (hπ : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ π) (hπ' : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ π')
    (hfib : ∀ p q, π p = π q ↔ ∃ γ ∈ Γ, γ p = q)
    (hfib' : ∀ p q, π' p = π' q ↔ ∃ γ ∈ Γ, γ p = q) :
    Nonempty (M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N) :=
  let ⟨e, _⟩ := hπ.exists_diffeomorph_comp_eq hπ' hsurj hsurj'
    fun p q => (hfib p q).trans (hfib' p q).symm
  ⟨e⟩

/-- The projection of a spherical space form is a covering map with deck group `Γ`. -/
theorem isQuotientCoveringMap_of_orbit_fibres (hfree : ∀ γ ∈ Γ, ∀ p : (Metric.sphere (0 :
    EuclideanSpace ℝ (Fin (n + 1))) 1), γ p = p → γ = 1)
    (hsurj : Surjective π) (hπ : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ π)
    (hfib : ∀ p q, π p = π q ↔ ∃ γ ∈ Γ, γ p = q) :
    letI := sphereAction Γ
    IsQuotientCoveringMap π Γ := by
  let := sphereAction Γ
  refine
    { toIsQuotientMap := hπ.isOpenMap.isQuotientMap hπ.contMDiff.continuous hsurj
      toContinuousConstSMul := continuousConstSMul_sphereAction Γ
      apply_eq_iff_mem_orbit := fun {p q} => ?_
      disjoint := fun p => ?_ }
  · rw [eq_comm, hfib]
    constructor
    · rintro ⟨γ, hγ, h⟩
      exact ⟨⟨γ, hγ⟩, Subtype.ext h⟩
    · rintro ⟨γ, h⟩
      exact ⟨γ.1, γ.2, congrArg Subtype.val h⟩
  · obtain ⟨Φ, hp, hΦ⟩ := hπ p
    refine ⟨Φ.source, Φ.open_source.mem_nhds hp, fun γ hγ => ?_⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, hγx⟩ := hγ
    have hxx : π x = π (γ • x) := (hfib _ _).2 ⟨γ.1, γ.2, rfl⟩
    rw [hΦ hx, hΦ hγx] at hxx
    exact Subtype.ext (hfree γ γ.2 x (congrArg Subtype.val (Φ.toPartialEquiv.injOn hx hγx
        hxx).symm))

end Presentation

namespace IsSphericalSpaceForm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]

/-- Being a spherical space form passes along diffeomorphisms. -/
theorem of_diffeomorph (h : IsSphericalSpaceForm n M) (e : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N) :
    IsSphericalSpaceForm n N := by
  obtain ⟨Γ, hfin, hfree, π, hsurj, hπ, hfib⟩ := h
  exact ⟨Γ, hfin, hfree, e ∘ π, e.surjective.comp hsurj,
    fun p => IsLocalDiffeomorphAt.comp (hf := hπ p) (hg := e.isLocalDiffeomorph (π p)),
    fun p q => e.injective.eq_iff.trans (hfib p q)⟩

/-- A spherical space form is a Hausdorff space. -/
theorem t2Space (h : IsSphericalSpaceForm n M) : T2Space M := by
  obtain ⟨Γ, hfin, hfree, π, hsurj, hπ, hfib⟩ := h
  obtain ⟨Q, _, _, -, hQ, -, π', hsurj', hπ', hfib'⟩ := exists_orbitSpace hfree
  obtain ⟨e⟩ := nonempty_diffeomorph_of_orbit_fibres hsurj' hsurj hπ' hπ hfib' hfib
  exact e.toHomeomorph.t2Space

/-- In dimension at least two the fundamental group of a spherical space form is finite. -/
theorem finite_fundamentalGroup (hn : 2 ≤ n) (h : IsSphericalSpaceForm n M) (x : M) :
    Finite (FundamentalGroup M x) := by
  obtain ⟨Γ, hfin, hfree, π, hsurj, hπ, hfib⟩ := h
  have := EuclideanSpace.simplyConnectedSpace_sphere hn
  let := sphereAction Γ
  obtain ⟨p, rfl⟩ := hsurj x
  have : Finite Γᵐᵒᵖ := Finite.of_equiv Γ MulOpposite.opEquiv
  exact Finite.of_equiv _
    ((isQuotientCoveringMap_of_orbit_fibres hfree hsurj hπ hfib).fundamentalGroupEquiv
      ⟨p, rfl⟩).toEquiv.symm

/-- A simply connected spherical space form of dimension at least two is the sphere. -/
theorem nonempty_diffeomorph_sphere [SimplyConnectedSpace M] (hn : 2 ≤ n)
    (h : IsSphericalSpaceForm n M) : Nonempty (M ≃ₘ⟮𝓡 n, 𝓡 n⟯ (Metric.sphere (0 : EuclideanSpace ℝ
        (Fin (n + 1))) 1)) := by
  obtain ⟨Γ, hfin, hfree, π, hsurj, hπ, hfib⟩ := h
  have := EuclideanSpace.simplyConnectedSpace_sphere hn
  let := sphereAction Γ
  have p : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := ⟨EuclideanSpace.single 0 1, by
      simp⟩
  have : Subsingleton Γᵐᵒᵖ :=
    ((isQuotientCoveringMap_of_orbit_fibres hfree hsurj hπ hfib).fundamentalGroupEquiv
      ⟨p, rfl⟩).toEquiv.symm.subsingleton
  have : Subsingleton Γ := MulOpposite.opEquiv.subsingleton
  refine ⟨(hπ.diffeomorphOfBijective ⟨fun p q hpq => ?_, hsurj⟩).symm⟩
  obtain ⟨γ, hγ, h⟩ := (hfib p q).1 hpq
  have h1 : γ = 1 := congrArg Subtype.val (Subsingleton.elim (⟨γ, hγ⟩ : Γ) 1)
  rw [h1] at h
  exact Subtype.ext h

end IsSphericalSpaceForm

/-- The sphere is a spherical space form. -/
theorem isSphericalSpaceForm_sphere (n : ℕ) :
    IsSphericalSpaceForm n (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  ⟨⊥, inferInstance, fun _ hγ _ _ => Subgroup.mem_bot.1 hγ, id, Function.surjective_id,
    (Diffeomorph.refl (𝓡 n) _ ∞).isLocalDiffeomorph, fun _ _ =>
      ⟨fun h => ⟨1, Subgroup.one_mem _, congrArg Subtype.val h⟩, fun ⟨γ, hγ, h⟩ =>
        Subtype.ext (by rw [Subgroup.mem_bot.1 hγ] at h; exact h)⟩⟩

/-- An orthogonal map of an even-dimensional space with no fixed vector but zero has positive
determinant. -/
theorem det_pos_of_no_fixed_vector {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (hV : Even (finrank ℝ V)) (γ : V ≃ₗᵢ[ℝ] V)
    (hfix : ∀ v, γ v = v → v = 0) :
    0 < LinearMap.det (γ.toLinearEquiv : V →ₗ[ℝ] V) := by
  let f : V →ₗ[ℝ] V := γ.toLinearEquiv.toLinearMap
  have hadj : LinearMap.adjoint f ∘ₗ f = 1 := by
    refine LinearMap.ext fun v => ext_inner_right ℝ fun w => ?_
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left]
    exact γ.inner_map_map v w
  have hne : LinearMap.det (f - 1) ≠ 0 := fun h0 => by
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
    exact hv0 (hfix v (sub_eq_zero.1 hv))
  have hstar : LinearMap.adjoint (f - 1) ∘ₗ f = (-1 : ℝ) • (f - 1) := by
    rw [map_sub, LinearMap.sub_comp, hadj,
      show LinearMap.adjoint (1 : V →ₗ[ℝ] V) = 1 from star_one _]
    simp [Module.End.one_eq_id]
  have hdadj : LinearMap.det (LinearMap.adjoint (f - 1)) = LinearMap.det (f - 1) := by
    let b := stdOrthonormalBasis ℝ V
    rw [← LinearMap.det_toMatrix b.toBasis, ← LinearMap.det_toMatrix b.toBasis (f - 1),
      LinearMap.toMatrix_adjoint b b, Matrix.det_conjTranspose, star_trivial]
  have h := congrArg LinearMap.det hstar
  rw [LinearMap.det_comp, LinearMap.det_smul, hV.neg_one_pow, one_mul,
    hdadj] at h
  show 0 < LinearMap.det f
  rw [(mul_eq_left₀ hne).1 h]
  exact one_pos

/-- A spherical space form of odd dimension is orientable. -/
theorem IsSphericalSpaceForm.isOrientable {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) 1 M] (hn : Odd n)
    (h : IsSphericalSpaceForm n M) : Manifold.IsOrientableB (𝓡 n) M := by
  obtain ⟨Γ, hfin, hfree, π, hsurj, hπ, hfib⟩ := h
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  refine ⟨(Manifold.Orientation.existsUnique_preserves_of_isLocalDiffeomorph (n := ∞) (by simp)
    (Manifold.sphereOrientation n) hπ hsurj fun p q hpq => ?_).exists.choose⟩
  obtain ⟨γ, hγ, h⟩ := (hfib p q).1 hpq
  refine ⟨Manifold.sphereEquiv γ, Subtype.ext h, Filter.Eventually.of_forall fun z =>
    ((hfib z (Manifold.sphereEquiv γ z)).2 ⟨γ, hγ, rfl⟩).symm,
    (Manifold.contMDiff_sphereEquiv γ p).mdifferentiableAt (by simp),
    (Manifold.preserves_sphereEquiv_iff n γ).2 ?_ p⟩
  by_cases h1 : γ = 1
  · subst h1
    rw [show ((1 : (EuclideanSpace ℝ (Fin (n + 1))) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin (n +
        1)))).toLinearEquiv : (EuclideanSpace ℝ (Fin (n + 1))) →ₗ[ℝ] (EuclideanSpace ℝ (Fin (n +
        1)))) = LinearMap.id from rfl,
      LinearMap.det_id]
    exact one_pos
  refine det_pos_of_no_fixed_vector ?_ γ fun v hv => ?_
  · rw [finrank_euclideanSpace_fin]
    exact hn.add_one
  · by_contra hv0
    refine h1 (hfree γ hγ ⟨‖v‖⁻¹ • v, ?_⟩ ?_)
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)]
    · show γ (‖v‖⁻¹ • v) = ‖v‖⁻¹ • v
      rw [map_smul, hv]

end Riemannian
