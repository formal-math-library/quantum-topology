/-
Smooth quotients of spaces of representations along an isomorphism of groups.
-/
import Canon.Goldman.RepresentationSpace

/-!
# Smooth quotients along an isomorphism of groups

An isomorphism `e : π' ≃* π` carries the representations of `π` to those of `π'`, with their smooth
points and the smooth quotients by conjugation.

## Main results

* `StatementNotions.isSmoothQuotient_comp_mulEquiv`: the smooth quotient of the carried set.
-/

noncomputable section

open Goldman TopologicalSpace
open scoped Manifold ContDiff Topology

namespace StatementNotions

section Topology

variable {G π π' : Type*} [TopologicalSpace G] [Group G] [Group π] [Group π']

/-- Composition with a homomorphism is continuous on the representations. -/
theorem continuous_comp_mulEquiv (e : π' ≃* π) :
    Continuous[homTopology π G, homTopology π' G] fun φ : π →* G => φ.comp e.toMonoidHom := by
  let _ := homTopology π G
  let _ := homTopology π' G
  exact continuous_induced_rng.2 (continuous_pi fun γ =>
    (continuous_apply (A := fun _ : π => G) (e γ)).comp continuous_induced_dom)

omit [TopologicalSpace G] in
/-- Composition with an isomorphism and then with its inverse changes nothing. -/
theorem comp_mulEquiv_comp_symm (e : π' ≃* π) (φ : π →* G) :
    (φ.comp e.toMonoidHom).comp e.symm.toMonoidHom = φ :=
  MonoidHom.ext fun γ => congrArg φ (e.apply_symm_apply γ)

end Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {π π' : Type*} [Group π] [Group π']

/-- An isomorphism carries local parametrisations to local parametrisations. -/
theorem isLocalParametrization_comp_mulEquiv (e : π' ≃* π) {n : ℕ}
    {V : Opens (EuclideanSpace 𝕜 (Fin n))} {ψ : V → (π →* G)} (h : IsLocalParametrization I ψ) :
    IsLocalParametrization I fun x => (ψ x).comp e.toMonoidHom := by
  let _ := homTopology π G
  let _ := homTopology π' G
  let F : (π →* G) ≃ₜ (π' →* G) :=
    { toFun := fun φ => φ.comp e.toMonoidHom
      invFun := fun φ => φ.comp e.symm.toMonoidHom
      left_inv := comp_mulEquiv_comp_symm e
      right_inv := comp_mulEquiv_comp_symm e.symm
      continuous_toFun := continuous_comp_mulEquiv e
      continuous_invFun := continuous_comp_mulEquiv e.symm }
  refine ⟨F.isEmbedding.comp h.isEmbedding, ?_, fun γ => h.contMDiff (e γ), fun x v hv =>
    h.immersion x v fun γ => ?_⟩
  · have h1 := F.isOpenMap _ h.isOpen_range
    rwa [← Set.range_comp] at h1
  · have h1 := hv (e.symm γ)
    have h2 : (fun y => ((ψ y).comp e.toMonoidHom) (e.symm γ)) = fun y => ψ y γ :=
      funext fun y => congrArg (ψ y) (e.apply_symm_apply γ)
    rwa [h2] at h1

variable [LieGroup I ∞ G]

/-- An isomorphism carries smooth points to smooth points. -/
theorem isSmoothPoint_comp_mulEquiv (e : π' ≃* π) {φ : π →* G} (h : IsSmoothPoint I φ) :
    IsSmoothPoint I (φ.comp e.toMonoidHom) := by
  obtain ⟨n, V, ψ, hψ, x, hx, ht⟩ := h
  refine ⟨n, V, _, isLocalParametrization_comp_mulEquiv e hψ, x, by rw [hx], fun u hu => ?_⟩
  obtain ⟨v, hv⟩ := ht (fun γ => u (e.symm γ)) fun a b => by
    rw [map_mul, hu]
    congr 2
    exact congrArg (fun γ => LieGroup.adRepresentation I G (φ γ)) (e.apply_symm_apply a)
  refine ⟨v, fun γ => ?_⟩
  have h1 := hv (e γ)
  rwa [e.symm_apply_apply] at h1

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] {HM : Type*} [TopologicalSpace HM]
  {J : ModelWithCorners 𝕜 EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold J ∞ M] [T2Space M]

/-- **The quotient.**  An isomorphism `e` carries the smooth quotient of `U` to that of the set of
the representations `φ` with `φ ∘ e⁻¹` in `U`. -/
theorem isSmoothQuotient_comp_mulEquiv (e : π' ≃* π) {U : Set (π →* G)} {p : U → M}
    (h : IsSmoothQuotient I J U p) :
    IsSmoothQuotient I J {φ : π' →* G | φ.comp e.symm.toMonoidHom ∈ U}
      fun φ => p ⟨φ.1.comp e.symm.toMonoidHom, φ.2⟩ where
  isOpen := by
    let _ := homTopology π G
    let _ := homTopology π' G
    exact h.isOpen.preimage (continuous_comp_mulEquiv e.symm)
  conj_mem g φ hφ := h.conj_mem g _ hφ
  isSmoothPoint φ hφ := (congrArg (IsSmoothPoint I) (comp_mulEquiv_comp_symm e.symm φ)).mp
    (isSmoothPoint_comp_mulEquiv e (h.isSmoothPoint _ hφ))
  surjective y := by
    obtain ⟨φ, rfl⟩ := h.surjective y
    refine ⟨⟨φ.1.comp e.toMonoidHom, ?_⟩, congrArg p (Subtype.ext (comp_mulEquiv_comp_symm e φ.1))⟩
    show (φ.1.comp e.toMonoidHom).comp e.symm.toMonoidHom ∈ U
    rw [comp_mulEquiv_comp_symm]
    exact φ.2
  eq_iff φ φ' := (h.eq_iff _ _).trans (exists_congr fun g =>
    ⟨fun h1 => by
      rw [← comp_mulEquiv_comp_symm e.symm φ.1, ← comp_mulEquiv_comp_symm e.symm φ'.1]
      exact congrArg (fun χ : π →* G => χ.comp e.toMonoidHom) h1,
    fun h1 => congrArg (fun χ : π' →* G => χ.comp e.symm.toMonoidHom) h1⟩)
  submersion n V ψ hψ := h.submersion n V
    (fun x => ⟨(ψ x).1.comp e.symm.toMonoidHom, (ψ x).2⟩)
    (isLocalParametrization_comp_mulEquiv e.symm hψ)

end StatementNotions

end
