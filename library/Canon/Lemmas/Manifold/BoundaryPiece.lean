/-
Boundary points seen from a piece of the manifold.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDimension

/-!
# Boundary points of a piece

Let a compact set `S` of a vector space be mapped injectively onto a neighbourhood in a manifold of
the same dimension.  By invariance of domain the points of `S` which are not in its interior go to
the boundary of the manifold.

## Main results

* `Manifold.isBoundaryPoint_of_notMem_interior`.
-/

open Set Topology Module

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Points at the edge of a piece of a manifold are boundary points.** -/
theorem isBoundaryPoint_of_notMem_interior (hdim : finrank ℝ F = finrank ℝ E) {S : Set F}
    (hS : IsCompact S) {f : F → M} (hf : ContinuousOn f S) (hi : InjOn f S) {q : F} (hq : q ∈ S)
    (hn : f '' S ∈ 𝓝 (f q)) (hq' : q ∉ interior S) : I.IsBoundaryPoint (f q) := by
  refine (I.isInteriorPoint_or_isBoundaryPoint (f q)).resolve_left fun hint => hq' ?_
  obtain ⟨Φ, hΦ⟩ := (Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph I _).1 hint
  have : Nonempty F := ⟨q⟩
  -- the inverse of the map on the piece
  set g : M → F := Function.invFunOn f S
  have hg : ∀ p ∈ S, g (f p) = p := fun p hp => hi.leftInvOn_invFunOn hp
  have hgc : ContinuousOn g (f '' S) := by
    refine continuousOn_iff_isClosed.2 fun C hC => ⟨f '' (S ∩ C),
      ((hS.inter_right hC).image_of_continuousOn (hf.mono inter_subset_left)).isClosed, ?_⟩
    ext y
    constructor
    · rintro ⟨hy, p, hp, rfl⟩
      exact ⟨⟨p, ⟨hp, by rwa [mem_preimage, hg p hp] at hy⟩, rfl⟩, p, hp, rfl⟩
    · rintro ⟨⟨p, ⟨hp, hpC⟩, rfl⟩, h⟩
      exact ⟨by rwa [mem_preimage, hg p hp], h⟩
  set U : Set E := Φ.target ∩ Φ.symm ⁻¹' interior (f '' S)
  have hU : IsOpen U := Φ.isOpen_inter_preimage_symm isOpen_interior
  have hUS : ∀ u ∈ U, Φ.symm u ∈ f '' S := fun u hu => interior_subset hu.2
  have hopen : IsOpen ((g ∘ Φ.symm) '' U) := by
    refine Brouwer.isOpen_image_of_injOn_of_finrank_eq hdim.symm hU
      (hgc.comp (Φ.continuousOn_symm.mono inter_subset_left) hUS) fun u hu v hv e => ?_
    obtain ⟨p, hp, hpu⟩ := hUS u hu
    obtain ⟨p', hp', hpv⟩ := hUS v hv
    refine Φ.symm.injOn hu.1 hv.1 ?_
    rw [Function.comp_apply, Function.comp_apply, ← hpu, ← hpv, hg p hp, hg p' hp'] at e
    rw [← hpu, ← hpv, e]
  refine mem_interior.2 ⟨_, ?_, hopen, Φ (f q), ⟨Φ.map_source hΦ, ?_⟩, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨p, hp, hpu⟩ := hUS u hu
    rw [Function.comp_apply, ← hpu, hg p hp]
    exact hp
  · rw [mem_preimage, Φ.left_inv hΦ]
    exact mem_interior_iff_mem_nhds.2 hn
  · rw [Function.comp_apply, Φ.left_inv hΦ, hg q hq]

end Manifold

end
