/-
Transport of the notions of surfaces in 3-manifolds along a homeomorphism of the ambient space.
-/
import Canon.Lemmas.Manifold3.BicollarNhd
import Canon.Manifold3.Irreducible
import Canon.Manifold3.Incompressible
import Canon.Lemmas.Manifold3.LoopContractible
import Canon.Manifold3.BoundaryParallel
import Canon.Manifold3.BoundaryIncompressible
import Canon.Manifold3.TwoSided
import Canon.Lemmas.Surface.Curve
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Homeomorphisms of the ambient space preserve the surface notions

Let `e : M ≃ₜ N` be a homeomorphism.  A subset `S` of `M` bounds a ball, is incompressible, is
two-sided, is parallel into `B`, or is boundary-incompressible with respect to `B`, exactly when
its image `e '' S` has the same property in `N` (with respect to `e '' B`).  All statements are
in the namespace `Manifold3.Transport`.

* `boundsBall_image`, `boundsBall_image_iff`
* `boundsDisk_preimage_image_iff`, `isLoopIncompressible_image`,
  `isLoopIncompressible_image_iff`
* `isLoopContractible_image`, `isLoopContractible_image_iff`
* `isBoundaryParallelRel_image`, `isBoundaryParallelRel_image_iff`
* `isBicollared_image`, `isBicollared_image_iff`
* `isBoundaryIncompressibleRel_image`, `isBoundaryIncompressibleRel_image_iff`,
  `isBoundaryIncompressibleRel_of_preimage`, `isBoundaryIncompressibleRel_preimage_iff`
* `isTwoSidedRel_image`, `isTwoSidedRel_image_iff`
-/

open Set Topology

namespace Manifold3

namespace Transport

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- Applying a homeomorphism and then its inverse gives a set back. -/
theorem symm_image_image (e : M ≃ₜ N) (S : Set M) : e.symm '' (e '' S) = S := by
  rw [← image_comp, e.symm_comp_self, image_id]

/-- The image under a homeomorphism of a set bounding a ball bounds a ball. -/
theorem boundsBall_image (e : M ≃ₜ N) {S : Set M} (h : BoundsBall S) : BoundsBall (e '' S) := by
  obtain ⟨f, hf, hopen, himg⟩ := h
  refine ⟨e ∘ f, e.isEmbedding.comp hf, ?_, ?_⟩
  · rw [image_comp]
    exact e.isOpenMap _ hopen
  · rw [image_comp, himg]

/-- Bounding a ball is invariant under homeomorphisms of the ambient space. -/
theorem boundsBall_image_iff (e : M ≃ₜ N) {S : Set M} : BoundsBall (e '' S) ↔ BoundsBall S := by
  refine ⟨fun h => ?_, boundsBall_image e⟩
  have h' := boundsBall_image e.symm h
  rwa [symm_image_image] at h'

/-- Curves that bound discs in a subset, carried along an embedding `f` of the ambient space: the
part of `f '' C` on `f '' S` bounds a disc in `f '' S` exactly when the part of `C` on `S` bounds
a disc in `S`. -/
theorem boundsDisk_preimage_image_iff {f : M → N} (hf : IsEmbedding f) (S C : Set M) :
    Surface.BoundsDisk (X := ↥(f '' S)) (Subtype.val ⁻¹' (f '' C)) ↔
      Surface.BoundsDisk (X := ↥S) (Subtype.val ⁻¹' C) := by
  rw [← Surface.boundsDisk_image_homeomorph (hf.homeomorphImage S)]
  have hset : hf.homeomorphImage S '' (Subtype.val ⁻¹' C) =
      (Subtype.val : ↥(f '' S) → N) ⁻¹' (f '' C) := by
    ext y
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s, hs, rfl⟩
    · rintro ⟨c, hc, hcy⟩
      obtain ⟨s, hs, hsy⟩ := y.2
      have hsc : s = c := hf.injective (hsy.trans hcy.symm)
      exact ⟨⟨s, hs⟩, show s ∈ C from hsc ▸ hc, Subtype.ext hsy⟩
  rw [hset]

/-- The image under a homeomorphism of a set that satisfies the loop condition of
incompressibility satisfies it. -/
theorem isLoopIncompressible_image (e : M ≃ₜ N) {S : Set M} (h : IsLoopIncompressible S) :
    IsLoopIncompressible (e '' S) := by
  intro d hd hdS
  have hpre : (e.symm ∘ d) ⁻¹' S = {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by
    rw [← hdS]
    ext z
    simp only [mem_preimage, Function.comp_apply]
    constructor
    · intro hz
      exact ⟨e.symm (d z), hz, e.apply_symm_apply _⟩
    · rintro ⟨s, hs, hsz⟩
      rw [← hsz, e.symm_apply_apply]
      exact hs
  have himg : d '' {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} =
      e '' ((e.symm ∘ d) '' {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1}) := by
    rw [← image_comp]
    exact image_congr fun z _ => (e.apply_symm_apply (d z)).symm
  rw [himg]
  exact (boundsDisk_preimage_image_iff e.isEmbedding S _).2
    (h (e.symm ∘ d) (e.symm.isEmbedding.comp hd) hpre)

/-- The loop condition of incompressibility is invariant under homeomorphisms of the ambient
space. -/
theorem isLoopIncompressible_image_iff (e : M ≃ₜ N) {S : Set M} :
    IsLoopIncompressible (e '' S) ↔ IsLoopIncompressible S := by
  refine ⟨fun h => ?_, isLoopIncompressible_image e⟩
  have h' := isLoopIncompressible_image e.symm h
  rwa [symm_image_image] at h'

/-- The image under a homeomorphism of a set that satisfies the loop condition in its homotopy
form satisfies it. -/
theorem isLoopContractible_image (e : M ≃ₜ N) {S : Set M} (h : IsLoopContractible S) :
    IsLoopContractible (e '' S) := by
  intro d hd hdS
  have hpre : (e.symm ∘ d) ⁻¹' S = {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by
    rw [← hdS]
    ext z
    simp only [mem_preimage, Function.comp_apply]
    constructor
    · intro hz
      exact ⟨e.symm (d z), hz, e.apply_symm_apply _⟩
    · rintro ⟨s, hs, hsz⟩
      rw [← hsz, e.symm_apply_apply]
      exact hs
  obtain ⟨g, hg, hgS, hgd⟩ := h (e.symm ∘ d) (e.symm.isEmbedding.comp hd) hpre
  refine ⟨e ∘ g, e.continuous.comp hg, ?_, fun z hz => ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact ⟨g z, hgS (mem_range_self z), rfl⟩
  · change e (g z) = d z
    rw [hgd z hz]
    exact e.apply_symm_apply _

/-- The loop condition in its homotopy form is invariant under homeomorphisms of the ambient
space. -/
theorem isLoopContractible_image_iff (e : M ≃ₜ N) {S : Set M} :
    IsLoopContractible (e '' S) ↔ IsLoopContractible S := by
  refine ⟨fun h => ?_, isLoopContractible_image e⟩
  have h' := isLoopContractible_image e.symm h
  rwa [symm_image_image] at h'

/-- The image under a homeomorphism of a set parallel into `B` is parallel into the image of
`B`. -/
theorem isBoundaryParallelRel_image (e : M ≃ₜ N) {B S : Set M} (h : IsBoundaryParallelRel B S) :
    IsBoundaryParallelRel (e '' B) (e '' S) := by
  obtain ⟨h, hh, h0, h1, hB⟩ := h
  have hφ : ∀ s : ↥(e '' S), ((e.image S).symm s : M) = e.symm s := fun s => by
    have h1 : e ((e.image S).symm s : M) = s := congrArg Subtype.val ((e.image S).apply_symm_apply s)
    rw [← h1, e.symm_apply_apply]
  refine ⟨fun p => e (h ((e.image S).symm p.1, p.2)),
    e.isEmbedding.comp (hh.comp ((e.image S).symm.isEmbedding.prodMap IsEmbedding.id)),
    fun s => ?_, fun s => ?_, fun s hs t => ?_⟩
  · change e (h ((e.image S).symm s, 0)) = s
    rw [h0, hφ, e.apply_symm_apply]
  · exact ⟨_, h1 _, rfl⟩
  · refine ⟨_, hB ((e.image S).symm s) ?_ t, rfl⟩
    rw [hφ]
    obtain ⟨b, hb, hbs⟩ := hs
    rw [← hbs, e.symm_apply_apply]
    exact hb

/-- Being parallel into the boundary is invariant under homeomorphisms of the ambient space. -/
theorem isBoundaryParallelRel_image_iff (e : M ≃ₜ N) {B S : Set M} :
    IsBoundaryParallelRel (e '' B) (e '' S) ↔ IsBoundaryParallelRel B S := by
  refine ⟨fun h => ?_, isBoundaryParallelRel_image e⟩
  have h' := isBoundaryParallelRel_image e.symm h
  rwa [symm_image_image, symm_image_image] at h'

/-- The image under a homeomorphism of a bicollared subset is a bicollared subset. -/
theorem isBicollared_image (e : M ≃ₜ N) {S : Set M}
    (h : Topology.IsBicollared (Subtype.val : ↥S → M)) :
    Topology.IsBicollared (Subtype.val : ↥(e '' S) → N) := by
  obtain ⟨b, hb, hb0⟩ := h
  refine ⟨fun p => e (b ((e.image S).symm p.1, p.2)),
    e.isEmbedding.comp (hb.comp ((e.image S).symm.isEmbedding.prodMap IsEmbedding.id)),
    fun s t ht => ?_⟩
  change e (b ((e.image S).symm s, t)) = s
  rw [hb0 _ t ht]
  exact congrArg Subtype.val ((e.image S).apply_symm_apply s)

/-- Being a bicollared subset is invariant under homeomorphisms of the ambient space. -/
theorem isBicollared_image_iff (e : M ≃ₜ N) {S : Set M} :
    Topology.IsBicollared (Subtype.val : ↥(e '' S) → N) ↔
      Topology.IsBicollared (Subtype.val : ↥S → M) := by
  refine ⟨fun h => ?_, isBicollared_image e⟩
  have h' := isBicollared_image e.symm h
  have key : ∀ T : Set M, T = S → Topology.IsBicollared (Subtype.val : ↥T → M) →
      Topology.IsBicollared (Subtype.val : ↥S → M) := by
    rintro _ rfl hT
    exact hT
  exact key _ (symm_image_image e S) h'

/-- A subset whose preimage under a homeomorphism is boundary-incompressible is
boundary-incompressible. -/
theorem isBoundaryIncompressibleRel_of_preimage (e : M ≃ₜ N) {B S : Set N}
    (h : IsBoundaryIncompressibleRel (e ⁻¹' B) (e ⁻¹' S)) : IsBoundaryIncompressibleRel B S := by
  rintro x y α hx hy ⟨β, hβ, hαβ⟩
  have hmem : ∀ s : S, e.symm s ∈ e ⁻¹' S := fun s => by
    show e (e.symm s) ∈ S
    rw [e.apply_symm_apply]
    exact s.2
  let ψ : C(S, (e ⁻¹' S : Set M)) :=
    ⟨fun s => ⟨e.symm s, hmem s⟩,
      Continuous.subtype_mk (e.symm.continuous.comp continuous_subtype_val) hmem⟩
  let χ : C((e ⁻¹' S : Set M), S) :=
    ⟨fun z => ⟨e z, z.2⟩, Continuous.subtype_mk (e.continuous.comp continuous_subtype_val) _⟩
  have hχψ : ∀ s : S, χ (ψ s) = s := fun s => Subtype.ext (e.apply_symm_apply s)
  have hx' : ((ψ x : (e ⁻¹' S : Set M)) : M) ∈ e ⁻¹' B := by
    show e (e.symm x) ∈ B
    rwa [e.apply_symm_apply]
  have hy' : ((ψ y : (e ⁻¹' S : Set M)) : M) ∈ e ⁻¹' B := by
    show e (e.symm y) ∈ B
    rwa [e.apply_symm_apply]
  obtain ⟨β', hβ', hαβ'⟩ := h (ψ x) (ψ y) (α.map ψ.continuous) hx' hy'
    ⟨β.map e.symm.continuous, by
      rintro _ ⟨t, rfl⟩
      show e (e.symm (β t)) ∈ B
      rw [e.apply_symm_apply]
      exact hβ ⟨t, rfl⟩, hαβ.map ⟨e.symm, e.symm.continuous⟩⟩
  refine ⟨(β'.map χ.continuous).cast (hχψ x).symm (hχψ y).symm, fun t => hβ' t, ?_⟩
  have h1 : ((α.map ψ.continuous).map χ.continuous).Homotopic (β'.map χ.continuous) :=
    hαβ'.map χ
  have h2 := h1.pathCast (hχψ x).symm (hχψ y).symm
  have h3 : ((α.map ψ.continuous).map χ.continuous).cast (hχψ x).symm (hχψ y).symm = α := by
    ext t
    exact congrArg Subtype.val (hχψ (α t))
  rwa [h3] at h2

/-- The image under a homeomorphism of a boundary-incompressible set is boundary-incompressible
with respect to the image of the boundary. -/
theorem isBoundaryIncompressibleRel_image (e : M ≃ₜ N) {B S : Set M}
    (h : IsBoundaryIncompressibleRel B S) : IsBoundaryIncompressibleRel (e '' B) (e '' S) := by
  apply isBoundaryIncompressibleRel_of_preimage e
  rwa [e.preimage_image, e.preimage_image]

/-- Boundary-incompressibility is invariant under homeomorphisms of the ambient space. -/
theorem isBoundaryIncompressibleRel_image_iff (e : M ≃ₜ N) {B S : Set M} :
    IsBoundaryIncompressibleRel (e '' B) (e '' S) ↔ IsBoundaryIncompressibleRel B S := by
  refine ⟨fun h => ?_, isBoundaryIncompressibleRel_image e⟩
  have h' := isBoundaryIncompressibleRel_image e.symm h
  have key : ∀ T : Set M, e.symm '' (e '' T) = T := fun T => by
    rw [← image_comp, e.symm_comp_self, image_id]
  rwa [key, key] at h'

/-- Boundary-incompressibility of a subset and of its preimage under a homeomorphism are
equivalent. -/
theorem isBoundaryIncompressibleRel_preimage_iff (e : M ≃ₜ N) {B S : Set N} :
    IsBoundaryIncompressibleRel (e ⁻¹' B) (e ⁻¹' S) ↔ IsBoundaryIncompressibleRel B S := by
  refine ⟨isBoundaryIncompressibleRel_of_preimage e, fun h => ?_⟩
  have h' := isBoundaryIncompressibleRel_image e.symm h
  rwa [e.symm.image_eq_preimage_symm, e.symm.image_eq_preimage_symm, e.symm_symm] at h'

/-- The image under a homeomorphism of a two-sided subset is two-sided with respect to the image
of the boundary. -/
theorem isTwoSidedRel_image (e : M ≃ₜ N) {B S : Set M} (h : IsTwoSidedRel B S) :
    IsTwoSidedRel (e '' B) (e '' S) := by
  obtain ⟨b, hb, hb0, hnhds, hB⟩ := h
  have hφ : ∀ s : ↥(e '' S), ((e.image S).symm s : M) = e.symm s := fun s => by
    have h1 : e ((e.image S).symm s : M) = s :=
      congrArg Subtype.val ((e.image S).apply_symm_apply s)
    rw [← h1, e.symm_apply_apply]
  have hrange : range (fun p : ↥(e '' S) × Icc (-1 : ℝ) 1 => e (b ((e.image S).symm p.1, p.2))) =
      e '' range b := by
    ext y
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨_, mem_range_self _, rfl⟩
    · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
      refine ⟨(e.image S q.1, q.2), ?_⟩
      show e (b ((e.image S).symm (e.image S q.1), q.2)) = e (b q)
      rw [Homeomorph.symm_apply_apply]
  refine ⟨fun p => e (b ((e.image S).symm p.1, p.2)),
    e.isEmbedding.comp (hb.comp ((e.image S).symm.isEmbedding.prodMap IsEmbedding.id)),
    fun s t ht => ?_, ?_, ?_⟩
  · change e (b ((e.image S).symm s, t)) = s
    rw [hb0 _ t ht]
    exact congrArg Subtype.val ((e.image S).apply_symm_apply s)
  · rw [hrange]
    obtain ⟨U, hU, hSU, hUb⟩ := mem_nhdsSet_iff_exists.1 hnhds
    exact mem_nhdsSet_iff_exists.2 ⟨e '' U, e.isOpenMap U hU, image_mono hSU, image_mono hUb⟩
  · rw [hrange]
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hpB : (((e.image S).symm p.1 : S) : M) ∈ B := by
        rw [hφ]
        obtain ⟨x, hx, hxp⟩ := hp
        rw [← hxp, e.symm_apply_apply]
        exact hx
      have hmem : b ((e.image S).symm p.1, p.2) ∈ range b ∩ B := by
        rw [← hB]
        exact ⟨_, hpB, rfl⟩
      exact ⟨⟨_, hmem.1, rfl⟩, ⟨_, hmem.2, rfl⟩⟩
    · rintro ⟨⟨x, hx, rfl⟩, ⟨x', hx', hxx⟩⟩
      have hxB : x ∈ B := by
        rwa [e.injective hxx] at hx'
      have hmem : x ∈ b '' {q | (q.1 : M) ∈ B} := by
        rw [hB]
        exact ⟨hx, hxB⟩
      obtain ⟨q, hq, rfl⟩ := hmem
      refine ⟨(e.image S q.1, q.2), ⟨q.1, hq, rfl⟩, ?_⟩
      show e (b ((e.image S).symm (e.image S q.1), q.2)) = e (b q)
      rw [Homeomorph.symm_apply_apply]

/-- Two-sidedness is invariant under homeomorphisms of the ambient space. -/
theorem isTwoSidedRel_image_iff (e : M ≃ₜ N) {B S : Set M} :
    IsTwoSidedRel (e '' B) (e '' S) ↔ IsTwoSidedRel B S := by
  refine ⟨fun h => ?_, isTwoSidedRel_image e⟩
  have h' := isTwoSidedRel_image e.symm h
  rwa [symm_image_image, symm_image_image] at h'

end Transport

end Manifold3
