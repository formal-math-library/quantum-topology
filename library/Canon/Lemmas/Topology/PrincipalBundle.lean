import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Maps.OpenQuotient
import Canon.Topology.PrincipalBundle

/-!
# Basic properties of principal bundles

For a principal `G`-bundle `π : P → X` in the sense of `IsPrincipalBundle`: the projection is
invariant, continuous, open and surjective, the action is free and the fibres of `π` are the
orbits. A space equivariantly homeomorphic to `X × G` is a principal bundle over `X`, and a
principal bundle stays one when the group is replaced by an isomorphic topological group.
A homomorphism along which a continuous map of principal bundles is equivariant is continuous.
For a discrete group the principal bundles are the quotient covering maps of Mathlib
(`IsQuotientCoveringMap`).
-/

namespace IsPrincipalBundle

open Topology Filter

variable {G : Type*} [Group G] [TopologicalSpace G] {P X : Type*}
  [TopologicalSpace P] [TopologicalSpace X] [MulAction G P] {π : P → X}

/-- The projection of a principal bundle is invariant under the group. -/
theorem map_smul (h : IsPrincipalBundle G π) (g : G) (p : P) : π (g • p) = π p := by
  obtain ⟨e, hx, he⟩ := h (π p)
  have hp : p ∈ e.source := e.mem_source.mpr hx
  obtain ⟨hgp, heq⟩ := he p hp g
  rw [← e.coe_fst hgp, heq, e.coe_fst hp]

/-- The group acts freely on the total space of a principal bundle. -/
theorem eq_one_of_smul_eq (h : IsPrincipalBundle G π) {g : G} {p : P} (hg : g • p = p) :
    g = 1 := by
  obtain ⟨e, hx, he⟩ := h (π p)
  have hp : p ∈ e.source := e.mem_source.mpr hx
  have heq := (he p hp g).2
  rw [hg] at heq
  have h2 : (e p).2 = (e p).2 * g⁻¹ := congrArg Prod.snd heq
  exact inv_eq_one.mp (mul_eq_left.mp h2.symm)

/-- Two points of a principal bundle over the same point of the base differ by a group
element. -/
theorem exists_smul_eq (h : IsPrincipalBundle G π) {p q : P} (hpq : π p = π q) :
    ∃ g : G, g • p = q := by
  obtain ⟨e, hx, he⟩ := h (π p)
  have hp : p ∈ e.source := e.mem_source.mpr hx
  have hq : q ∈ e.source := e.mem_source.mpr (hpq ▸ hx)
  refine ⟨((e q).2)⁻¹ * (e p).2, ?_⟩
  obtain ⟨hgp, heq⟩ := he p hp (((e q).2)⁻¹ * (e p).2)
  refine e.injOn hgp hq ?_
  change e _ = e q
  rw [heq, mul_inv_rev, inv_inv, mul_inv_cancel_left, e.coe_fst hp, hpq, e.mk_proj_snd hq]

/-- The fibres of a principal bundle are the orbits of the group. -/
theorem apply_eq_iff (h : IsPrincipalBundle G π) {p q : P} :
    π p = π q ↔ ∃ g : G, g • p = q :=
  ⟨h.exists_smul_eq, fun ⟨g, hg⟩ => by rw [← hg, h.map_smul]⟩

/-- The projection of a principal bundle is surjective. -/
theorem surjective (h : IsPrincipalBundle G π) : Function.Surjective π := by
  intro x
  obtain ⟨e, hx, -⟩ := h x
  exact ⟨e.toOpenPartialHomeomorph.symm (x, 1), e.proj_symm_apply' hx⟩

/-- The projection of a principal bundle is continuous. -/
theorem continuous (h : IsPrincipalBundle G π) : Continuous π := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨e, hx, -⟩ := h (π p)
  exact e.continuousAt_proj (e.mem_source.mpr hx)

/-- The projection of a principal bundle is an open map. -/
theorem isOpenMap (h : IsPrincipalBundle G π) : IsOpenMap π := by
  rw [isOpenMap_iff_nhds_le]
  intro p
  obtain ⟨e, hx, -⟩ := h (π p)
  exact (e.map_proj_nhds (e.mem_source.mpr hx)).ge

/-- The projection of a principal bundle is an open quotient map: the base is the space of
orbits. -/
theorem isOpenQuotientMap (h : IsPrincipalBundle G π) : IsOpenQuotientMap π :=
  ⟨h.surjective, h.continuous, h.isOpenMap⟩

/-- A space with a homeomorphism onto `X × G` that carries the action to left multiplication
on the second factor is a principal bundle over `X`, for a group with continuous
inversion. -/
theorem of_homeomorph [ContinuousInv G] (f : P ≃ₜ X × G)
    (hf : ∀ (g : G) (p : P), f (g • p) = ((f p).1, g * (f p).2)) :
    IsPrincipalBundle G (fun p => (f p).1) := by
  refine IsPrincipalBundle.of_leftChart fun x => ?_
  refine ⟨{ toOpenPartialHomeomorph := f.toOpenPartialHomeomorph
            baseSet := Set.univ
            open_baseSet := isOpen_univ
            source_eq := rfl
            target_eq := by simp
            proj_toFun := fun _ _ => rfl }, Set.mem_univ x, fun p _ g => ⟨Set.mem_univ _, hf g p⟩⟩

/-- A principal `G`-bundle is a principal `H`-bundle for every group `H` with an isomorphism
of topological groups `φ : H ≃ₜ* G`, the group `H` acting through `φ`. -/
theorem compHom {H : Type*} [Group H] [TopologicalSpace H] (h : IsPrincipalBundle G π)
    (φ : H ≃ₜ* G) :
    @IsPrincipalBundle H _ _ P X _ _ (MulAction.compHom P (φ : H →* G)) π := by
  intro x
  obtain ⟨e, hx, he⟩ := h x
  refine ⟨e.transFiberHomeomorph φ.symm.toHomeomorph, hx, fun p hp g => ?_⟩
  obtain ⟨h1, h2⟩ := he p hp (φ g)
  refine ⟨h1, ?_⟩
  change ((e (φ g • p)).1, φ.symm (e (φ g • p)).2) = ((e p).1, φ.symm (e p).2 * g⁻¹)
  rw [h2]
  simp

/-- A homomorphism `χ : G → H` of topological groups along which a continuous map between the
total spaces of a principal `G`-bundle and a principal `H`-bundle is equivariant is
continuous, when the first total space is not empty. -/
theorem continuous_hom_of_map_smul [ContinuousMul G] [ContinuousInv G] {H Q Y : Type*}
    [Group H] [TopologicalSpace H] [ContinuousMul H] [ContinuousInv H] [TopologicalSpace Q]
    [TopologicalSpace Y] [MulAction H Q] {π' : Q → Y} (h : IsPrincipalBundle G π)
    (h' : IsPrincipalBundle H π') [Nonempty P] (χ : G →* H) {φ : P → Q} (hφ : Continuous φ)
    (hχ : ∀ (g : G) (p : P), φ (g • p) = χ g • φ p) : Continuous χ := by
  obtain ⟨p₀⟩ := ‹Nonempty P›
  obtain ⟨e, hx, he⟩ := h'.exists_leftChart (π' (φ p₀))
  have hp₀ : φ p₀ ∈ e.source := e.mem_source.mpr hx
  have hsmul : ContinuousSMul G P := h.continuousSMul
  have hformula : ∀ g, χ g = (e (φ (g • p₀))).2 * ((e (φ p₀)).2)⁻¹ := by
    intro g
    rw [hχ, (he _ hp₀ (χ g)).2, mul_inv_cancel_right]
  have hφ₀ : Continuous (fun g : G => φ (g • p₀)) :=
    hφ.comp (continuous_id.smul continuous_const)
  have hcont : Continuous (fun g : G => e (φ (g • p₀))) := by
    refine e.continuousOn_toFun.comp_continuous hφ₀ (fun g => ?_)
    rw [hχ]
    exact (he _ hp₀ (χ g)).1
  rw [show (χ : G → H) = fun g => (e (φ (g • p₀))).2 * ((e (φ p₀)).2)⁻¹ from funext hformula]
  exact (continuous_snd.comp hcont).mul continuous_const

/-- For a discrete group, the projection of a principal bundle is a quotient covering map in
the sense of Mathlib: the quotient by a free action in which every point has a neighbourhood
disjoint from its other translates. -/
theorem isQuotientCoveringMap [DiscreteTopology G] (h : IsPrincipalBundle G π) :
    IsQuotientCoveringMap π G := by
  have : ContinuousMul G := ⟨continuous_of_discreteTopology⟩
  have : ContinuousInv G := ⟨continuous_of_discreteTopology⟩
  have := h.continuousSMul
  refine
    { toIsQuotientMap := h.isOpenQuotientMap.isQuotientMap
      continuous_const_smul := fun g => continuous_const_smul g
      apply_eq_iff_mem_orbit := ?_
      disjoint := ?_ }
  · intro e₁ e₂
    rw [eq_comm, h.apply_eq_iff]
    rfl
  · intro p
    obtain ⟨e, hx, he⟩ := h (π p)
    have hp : p ∈ e.source := e.mem_source.mpr hx
    refine ⟨e.source ∩ e ⁻¹' (Prod.snd ⁻¹' {(e p).2}), ?_, ?_⟩
    · exact Filter.inter_mem (e.open_source.mem_nhds hp)
        ((e.continuousAt hp).preimage_mem_nhds
          (((isOpen_discrete _).preimage continuous_snd).mem_nhds rfl))
    · rintro g ⟨_, ⟨q, ⟨hq, hq2⟩, rfl⟩, -, hgq2⟩
      have h1 := congrArg Prod.snd (he q hq g).2
      have h2 : (e q).2 = (e p).2 := hq2
      have h3 : (e (g • q)).2 = (e p).2 := hgq2
      rw [h3, h2] at h1
      exact inv_eq_one.mp (mul_eq_left.mp h1.symm)

end IsPrincipalBundle

namespace IsQuotientCoveringMap

open Topology Filter

variable {G : Type*} [Group G] [TopologicalSpace G] {P X : Type*}
  [TopologicalSpace P] [TopologicalSpace X] [MulAction G P] {f : P → X}

/-- Mathlib's trivialisation of a quotient covering map over the image of an open set `U`
disjoint from its other translates sends a point `p` to the group element that moves `p` into
`U`. -/
theorem trivializationOfSMulDisjoint_snd_smul_mem [DiscreteTopology G]
    (hf : IsQuotientCoveringMap f G) (U : Set P) (open_U : IsOpen U)
    (disjoint : ∀ g : G, ((g • ·) '' U ∩ U).Nonempty → g = 1) (p : P) (hp : f p ∈ f '' U) :
    haveI := hf.toContinuousConstSMul
    ((hf.toIsQuotientMap.trivializationOfSMulDisjoint hf.apply_eq_iff_mem_orbit U open_U
      disjoint) p).2 • p ∈ U := by
  classical
  have := hf.toContinuousConstSMul
  unfold Topology.IsQuotientMap.trivializationOfSMulDisjoint
  unfold IsOpen.trivializationDiscrete
  simp only []
  change (dite (f p ∈ f '' U) _ _ : G) • p ∈ U
  rw [dif_pos hp]
  exact Classical.choose_spec (p := fun i : G => p ∈ (fun x => i • x) ⁻¹' U) _

/-- For a discrete group, a quotient covering map in the sense of Mathlib is a principal
bundle: it has local trivialisations that carry the action to left multiplication. -/
theorem isPrincipalBundle [DiscreteTopology G] (hf : IsQuotientCoveringMap f G) :
    IsPrincipalBundle G f := by
  have := hf.toContinuousConstSMul
  have : ContinuousInv G := ⟨continuous_of_discreteTopology⟩
  refine IsPrincipalBundle.of_leftChart fun x => ?_
  obtain ⟨e₀, rfl⟩ := hf.surjective x
  obtain ⟨U₀, hU₀, hdisj₀⟩ := hf.disjoint e₀
  have hdisj : ∀ g : G, ((g • ·) '' interior U₀ ∩ interior U₀).Nonempty → g = 1 := fun g hg =>
    hdisj₀ g (hg.mono (Set.inter_subset_inter (Set.image_mono interior_subset) interior_subset))
  let t := hf.toIsQuotientMap.trivializationOfSMulDisjoint hf.apply_eq_iff_mem_orbit
    (interior U₀) isOpen_interior hdisj
  have hkey : ∀ p, f p ∈ f '' interior U₀ → (t p).2 • p ∈ interior U₀ := fun p hp =>
    hf.trivializationOfSMulDisjoint_snd_smul_mem (interior U₀) isOpen_interior hdisj p hp
  refine ⟨t.transFiberHomeomorph (Homeomorph.inv G),
    ⟨e₀, mem_interior_iff_mem_nhds.mpr hU₀, rfl⟩, fun p hp g => ?_⟩
  have hp' : f p ∈ f '' interior U₀ := hp
  have hgp : f (g • p) ∈ f '' interior U₀ := by rwa [hf.map_smul]
  refine ⟨hgp, ?_⟩
  rw [Bundle.Trivialization.transFiberHomeomorph_apply,
    Bundle.Trivialization.transFiberHomeomorph_apply]
  refine Prod.ext ?_ ?_
  · change (t (g • p)).1 = (t p).1
    rw [t.coe_fst' hgp, t.coe_fst' hp', hf.map_smul]
  · change ((t (g • p)).2)⁻¹ = g * ((t p).2)⁻¹
    have h1 := hkey p hp'
    have h2 := hkey (g • p) hgp
    have h3 : (t (g • p)).2 * g * ((t p).2)⁻¹ = 1 := by
      refine hdisj _ ⟨(t (g • p)).2 • g • p, ⟨(t p).2 • p, h1, ?_⟩, h2⟩
      simp only [mul_smul, inv_smul_smul]
    exact inv_eq_of_mul_eq_one_right (by rw [← mul_assoc]; exact h3)

end IsQuotientCoveringMap

/-- For a discrete group, the principal bundles are exactly the quotient covering maps of
Mathlib. -/
theorem isPrincipalBundle_iff_isQuotientCoveringMap {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] {P X : Type*} [TopologicalSpace P] [TopologicalSpace X] [MulAction G P]
    {f : P → X} : IsPrincipalBundle G f ↔ IsQuotientCoveringMap f G :=
  ⟨fun h => h.isQuotientCoveringMap, fun h => h.isPrincipalBundle⟩
