/-
Principal bundles as fibre bundles with a structure group.
-/
import Canon.Lemmas.Topology.PrincipalBundle

/-!
# Principal bundles as fibre bundles with a structure group

A principal bundle of a topological group is a fibre bundle whose fibre is the group and whose
structure group is the group, acting on itself by left translations.  The charts determine the right
action of the group on the total space, and the library takes this action as given.

## Main results

* `isPrincipalBundle_iff_exists_structureGroup`: the charts and their transition functions.
-/

/-- **A principal bundle is a fibre bundle with fibre `G` and structure group `G` acting by left
translations**: there are charts `P ⊇ π⁻¹(U) ≃ U × G` about all points of the base whose transition
functions are `g ↦ θ(x) g` for continuous maps `θ` to `G`, and the right action `p · g = g⁻¹ • p` is
the right multiplication of `G` in every chart. -/
theorem isPrincipalBundle_iff_exists_structureGroup {G : Type*} [Group G] [TopologicalSpace G]
    {P X : Type*} [TopologicalSpace P] [TopologicalSpace X] [MulAction G P] {π : P → X} :
    IsPrincipalBundle G π ↔ ∃ A : Set (Bundle.Trivialization G π),
      (∀ x, ∃ e ∈ A, x ∈ e.baseSet) ∧
      (∀ e ∈ A, ∀ e' ∈ A, ∃ θ : X → G, ContinuousOn θ (e.baseSet ∩ e'.baseSet) ∧
        ∀ x ∈ e.baseSet ∩ e'.baseSet, ∀ p ∈ π ⁻¹' {x}, (e' p).2 = θ x * (e p).2) ∧
      ∀ e ∈ A, ∀ p ∈ e.source, ∀ g : G, π (g⁻¹ • p) = π p ∧ (e (g⁻¹ • p)).2 = (e p).2 * g := by
  refine ⟨fun h => ⟨{e | ∀ p ∈ e.source, ∀ g : G, g • p ∈ e.source ∧
    e (g • p) = ((e p).1, (e p).2 * g⁻¹)}, fun x => (h x).imp fun e he => ⟨he.2, he.1⟩,
    fun e he e' he' => ⟨fun x => (e' (e.toOpenPartialHomeomorph.symm (x, 1))).2, ?_, ?_⟩,
    fun e he p hp g => ?_⟩, fun ⟨A, h1, _, h2⟩ x => ?_⟩
  · refine continuous_snd.comp_continuousOn (e'.toOpenPartialHomeomorph.continuousOn.comp
      (e.toOpenPartialHomeomorph.continuousOn_symm.comp
        (Continuous.prodMk_left (1 : G)).continuousOn fun x hx => ?_) fun x hx => ?_)
    · exact e.mem_target.2 hx.1
    · rw [e'.mem_source, e.proj_symm_apply' hx.1]
      exact hx.2
  · rintro x ⟨hx, hx'⟩ p rfl
    have hp : p ∈ e.source := e.mem_source.2 hx
    set q := e.toOpenPartialHomeomorph.symm (π p, 1)
    have hq : e q = (π p, 1) := e.apply_symm_apply' hx
    have hqs : q ∈ e.source := e.mem_source.2 (by rwa [e.proj_symm_apply' hx])
    obtain ⟨h1, h2⟩ := he q hqs (e p).2⁻¹
    have h3 : (e p).2⁻¹ • q = p := e.injOn h1 hp (by
      change e _ = e p
      rw [h2, hq, inv_inv, one_mul, e.mk_proj_snd hp])
    have h4 := (he' q (e'.mem_source.2 (by rwa [e.proj_symm_apply' hx])) (e p).2⁻¹).2
    rw [h3, inv_inv] at h4
    rw [h4]
  · obtain ⟨h1, h2⟩ := he p hp g⁻¹
    rw [h2, inv_inv, ← e.coe_fst h1, h2, e.coe_fst hp]
    exact ⟨rfl, rfl⟩
  · obtain ⟨e, he, hx⟩ := h1 x
    refine ⟨e, hx, fun p hp g => ?_⟩
    obtain ⟨h3, h4⟩ := h2 e he p hp g⁻¹
    rw [inv_inv] at h3 h4
    have h5 : g • p ∈ e.source := e.mem_source.2 (h3 ▸ e.mem_source.1 hp)
    exact ⟨h5, Prod.ext (by rw [e.coe_fst h5, h3, e.coe_fst hp]) h4⟩
