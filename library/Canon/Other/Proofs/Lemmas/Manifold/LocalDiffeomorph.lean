import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Maps into and out of local diffeomorphisms

Smoothness of a map may be tested after composing with a local diffeomorphism, on either side.
Products of local diffeomorphisms, inclusions of open subsets and of summands are local
diffeomorphisms.
-/

open scoped Manifold Topology ContDiff
open Function Set

namespace Canon

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] {H'' : Type*} [TopologicalSpace H'']
  {K : ModelWithCorners 𝕜 E'' H''} {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]
  {n : ℕ∞ω} {f : M → N}

/-- A map agreeing near a point with a local diffeomorphism at that point is one itself. -/
theorem _root_.IsLocalDiffeomorphAt.congr_of_eventuallyEq {x : M} {f' : M → N}
    (hf : IsLocalDiffeomorphAt I J n f x) (h : f' =ᶠ[𝓝 x] f) :
    IsLocalDiffeomorphAt I J n f' x := by
  obtain ⟨Φ, hx, heq⟩ := hf
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.mp h
  let e := Φ.toOpenPartialHomeomorph.restr U
  refine ⟨{ toPartialEquiv := e.toPartialEquiv
            open_source := e.open_source
            open_target := e.open_target
            contMDiffOn_toFun := Φ.contMDiffOn.mono inter_subset_left
            contMDiffOn_invFun := Φ.contMDiffOn_invFun.mono inter_subset_left }, ?_, ?_⟩
  · exact ⟨hx, hUo.interior_eq.symm ▸ hxU⟩
  · rintro y ⟨hy, hyU⟩
    exact (hU y (interior_subset hyU)).trans (heq hy)

/-- A map that a local diffeomorphism turns into a `C^n` map is `C^n` itself where it is
continuous. -/
theorem _root_.IsLocalDiffeomorphAt.contMDiffAt_of_comp_o {g : P → M} {z : P}
    (hf : IsLocalDiffeomorphAt I J n f (g z)) (hg : ContinuousAt g z)
    (h : ContMDiffAt K J n (f ∘ g) z) : ContMDiffAt K I n g z := by
  have h₁ : ContMDiffAt J I n hf.localInverse ((f ∘ g) z) := hf.localInverse_contMDiffAt
  refine (h₁.comp z h).congr_of_eventuallyEq ?_
  have h₂ : ∀ᶠ w in 𝓝 z, g w ∈ hf.localInverse.target :=
    hg.preimage_mem_nhds (hf.localInverse.open_target.mem_nhds hf.localInverse_mem_target)
  filter_upwards [h₂] with w hw
  exact (hf.localInverse_left_inv hw).symm

/-- A map out of the target of a local diffeomorphism is `C^n` exactly when its composite with
the local diffeomorphism is. -/
theorem _root_.IsLocalDiffeomorphAt.contMDiffAt_comp_iff_o {h : N → P} {x : M}
    (hf : IsLocalDiffeomorphAt I J n f x) :
    ContMDiffAt I K n (h ∘ f) x ↔ ContMDiffAt J K n h (f x) := by
  refine ⟨fun hh ↦ ?_, fun hh ↦ hh.comp x hf.contMDiffAt⟩
  have h₁ : ContMDiffAt I K n (h ∘ f) (hf.localInverse (f x)) := by
    rwa [hf.localInverse_left_inv hf.localInverse_mem_target]
  refine (h₁.comp (f x) hf.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [hf.localInverse_eventuallyEq_right] with y hy
  exact congrArg h hy.symm

/-- Being a local diffeomorphism may be tested after composing with a local diffeomorphism. -/
theorem _root_.IsLocalDiffeomorphAt.of_comp {g : P → M} {z : P}
    (hf : IsLocalDiffeomorphAt I J n f (g z)) (hg : ContinuousAt g z)
    (h : IsLocalDiffeomorphAt K J n (f ∘ g) z) : IsLocalDiffeomorphAt K I n g z := by
  refine (h.comp (K := I) (P := M) hf.localInverse_isLocalDiffeomorphAt).congr_of_eventuallyEq ?_
  filter_upwards [hg.preimage_mem_nhds
    (hf.localInverse.open_target.mem_nhds hf.localInverse_mem_target)] with w hw
  exact (hf.localInverse_left_inv hw).symm

/-- If a map composed with a local diffeomorphism is a local diffeomorphism, so is the map. -/
theorem _root_.IsLocalDiffeomorphAt.of_comp_right {h : N → P} {x : M}
    (hf : IsLocalDiffeomorphAt I J n f x) (hh : IsLocalDiffeomorphAt I K n (h ∘ f) x) :
    IsLocalDiffeomorphAt J K n h (f x) := by
  have h₁ : IsLocalDiffeomorphAt I K n (h ∘ f) (hf.localInverse (f x)) := by
    rwa [hf.localInverse_left_inv hf.localInverse_mem_target]
  refine (hf.localInverse_isLocalDiffeomorphAt.comp (K := K) (P := P)
    h₁).congr_of_eventuallyEq ?_
  filter_upwards [hf.localInverse_eventuallyEq_right] with y hy
  exact congrArg h hy.symm

/-- The product of two local diffeomorphisms is a local diffeomorphism. -/
theorem _root_.IsLocalDiffeomorphAt.prodMap {E₁ H₁ P₁ E₂ H₂ P₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [TopologicalSpace H₁]
    {I₁ : ModelWithCorners 𝕜 E₁ H₁} [TopologicalSpace P₁] [ChartedSpace H₁ P₁]
    [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] [TopologicalSpace H₂]
    {I₂ : ModelWithCorners 𝕜 E₂ H₂} [TopologicalSpace P₂] [ChartedSpace H₂ P₂]
    {x : M} {g : P₁ → P₂} {z : P₁}
    (hf : IsLocalDiffeomorphAt I J n f x) (hg : IsLocalDiffeomorphAt I₁ I₂ n g z) :
    IsLocalDiffeomorphAt (I.prod I₁) (J.prod I₂) n (Prod.map f g) (x, z) := by
  obtain ⟨Φ, hx, hΦ⟩ := hf
  obtain ⟨Ψ, hz, hΨ⟩ := hg
  exact ⟨{ toPartialEquiv := Φ.toPartialEquiv.prod Ψ.toPartialEquiv
           open_source := Φ.open_source.prod Ψ.open_source
           open_target := Φ.open_target.prod Ψ.open_target
           contMDiffOn_toFun := Φ.contMDiffOn_toFun.prodMap Ψ.contMDiffOn_toFun
           contMDiffOn_invFun := Φ.contMDiffOn_invFun.prodMap Ψ.contMDiffOn_invFun },
    ⟨hx, hz⟩, fun _ hy ↦ Prod.ext (hΦ hy.1) (hΨ hy.2)⟩

/-- The inclusion of an open subset is a local diffeomorphism. -/
theorem _root_.TopologicalSpace.Opens.isLocalDiffeomorph_val (U : TopologicalSpace.Opens M) :
    IsLocalDiffeomorph I I n (Subtype.val : U → M) := by
  intro u
  have : Nonempty U := ⟨u⟩
  let e := U.isOpenEmbedding'.toOpenPartialHomeomorph Subtype.val
  refine ⟨{ toPartialEquiv := e.toPartialEquiv
            open_source := e.open_source
            open_target := e.open_target
            contMDiffOn_toFun := contMDiff_subtype_val.contMDiffOn
            contMDiffOn_invFun := fun q hq ↦ ?_ }, mem_univ u, fun _ _ ↦ rfl⟩
  refine ContMDiffAt.contMDiffWithinAt ?_
  obtain ⟨w, -, rfl⟩ := hq
  have hw : ContMDiffAt I I n (e.symm ∘ Subtype.val) w :=
    contMDiffAt_id.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦
      e.left_inv (mem_univ v))
  exact (contMDiffAt_subtype_iff (U := U) (f := e.symm) (x := w)).mp hw

/-- A local diffeomorphism into an open subset lifts to that subset. -/
theorem _root_.TopologicalSpace.Opens.exists_isLocalDiffeomorphAt_lift
    (U : TopologicalSpace.Opens N) {x : M} {u : U} (hf : IsLocalDiffeomorphAt I J n f x)
    (hu : f x = u) :
    ∃ g : M → U, IsLocalDiffeomorphAt I J n g x ∧ g x = u ∧ Subtype.val ∘ g =ᶠ[𝓝 x] f := by
  classical
  refine ⟨fun z ↦ if h : f z ∈ U then ⟨f z, h⟩ else u, ?_, by simp [hu], ?_⟩
  · have h₁ : Subtype.val ∘ (fun z ↦ if h : f z ∈ U then ⟨f z, h⟩ else u) =ᶠ[𝓝 x] f := by
      filter_upwards [hf.contMDiffAt.continuousAt.preimage_mem_nhds
        (U.isOpen.mem_nhds (hu ▸ u.2))] with z (hz : f z ∈ U)
      simp [hz]
    refine (U.isLocalDiffeomorph_val _).of_comp ?_ (hf.congr_of_eventuallyEq h₁)
    exact Topology.IsInducing.subtypeVal.continuousAt_iff.2
      (hf.contMDiffAt.continuousAt.congr h₁.symm)
  · filter_upwards [hf.contMDiffAt.continuousAt.preimage_mem_nhds
      (U.isOpen.mem_nhds (hu ▸ u.2))] with z (hz : f z ∈ U)
    simp [hz]

variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']

/-- The inclusion of the first summand is a local diffeomorphism. -/
theorem isLocalDiffeomorph_inl : IsLocalDiffeomorph I I n (@Sum.inl M M') := by
  intro x
  exact ⟨{ toFun := Sum.inl
           invFun := Sum.elim id fun _ ↦ x
           source := univ
           target := range Sum.inl
           map_source' := fun z _ ↦ mem_range_self z
           map_target' := fun _ _ ↦ mem_univ _
           left_inv' := fun _ _ ↦ rfl
           right_inv' := by rintro _ ⟨z, rfl⟩; rfl
           open_source := isOpen_univ
           open_target := isOpen_range_inl
           contMDiffOn_toFun := ContMDiff.inl.contMDiffOn
           contMDiffOn_invFun := (contMDiff_id.sumElim contMDiff_const).contMDiffOn },
    mem_univ x, fun _ _ ↦ rfl⟩

/-- The inclusion of the second summand is a local diffeomorphism. -/
theorem isLocalDiffeomorph_inr : IsLocalDiffeomorph I I n (@Sum.inr M' M) := by
  intro x
  exact ⟨{ toFun := Sum.inr
           invFun := Sum.elim (fun _ ↦ x) id
           source := univ
           target := range Sum.inr
           map_source' := fun z _ ↦ mem_range_self z
           map_target' := fun _ _ ↦ mem_univ _
           left_inv' := fun _ _ ↦ rfl
           right_inv' := by rintro _ ⟨z, rfl⟩; rfl
           open_source := isOpen_univ
           open_target := isOpen_range_inr
           contMDiffOn_toFun := ContMDiff.inr.contMDiffOn
           contMDiffOn_invFun := (contMDiff_const.sumElim contMDiff_id).contMDiffOn },
    mem_univ x, fun _ _ ↦ rfl⟩

end Canon
