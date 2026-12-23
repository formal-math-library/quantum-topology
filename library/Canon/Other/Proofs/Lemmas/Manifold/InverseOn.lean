import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Local diffeomorphisms from inverses on open sets

A map which is smooth on an open set and has on it a smooth inverse, defined on an open set, is a
local diffeomorphism at every point of that set. An injective local diffeomorphism on an open set
carries its open subsets homeomorphically onto open sets.
-/

open Set
open scoped Manifold ContDiff

namespace Canon

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {n : ℕ∞ω} {f : M → N} {g : N → M} {U : Set M} {V : Set N}

/-- A map with a smooth inverse between open sets is a local diffeomorphism there. -/
theorem _root_.Set.InvOn.isLocalDiffeomorphAt (h : InvOn g f U V) (hU : IsOpen U) (hV : IsOpen V)
    (hfV : MapsTo f U V) (hgU : MapsTo g V U) (hf : ContMDiffOn I J n f U)
    (hg : ContMDiffOn J I n g V) {x : M} (hx : x ∈ U) : IsLocalDiffeomorphAt I J n f x :=
  ⟨{ toFun := f
     invFun := g
     source := U
     target := V
     map_source' := hfV
     map_target' := hgU
     left_inv' := fun _ ha ↦ h.1 ha
     right_inv' := fun _ hb ↦ h.2 hb
     open_source := hU
     open_target := hV
     contMDiffOn_toFun := hf
     contMDiffOn_invFun := hg }, hx, fun _ _ ↦ rfl⟩

/-- A local diffeomorphism on a set carries its open subsets to open sets. -/
theorem _root_.IsLocalDiffeomorphOn.isOpen_image {W s : Set M}
    (hf : IsLocalDiffeomorphOn I J n f W) (hs : IsOpen s) (hsW : s ⊆ W) : IsOpen (f '' s) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [← hf.isLocalHomeomorphOn.map_nhds_eq (hsW hx)]
  exact Filter.image_mem_map (hs.mem_nhds hx)

/-- An injective local diffeomorphism on a set is a homeomorphism of each open subset onto its
image. -/
theorem _root_.IsLocalDiffeomorphOn.exists_homeomorph_image {W s : Set M}
    (hf : IsLocalDiffeomorphOn I J n f W) (hinj : InjOn f W) (hs : IsOpen s) (hsW : s ⊆ W) :
    ∃ φ : s ≃ₜ (f '' s : Set N), ∀ x : s, (φ x : N) = f x := by
  have hemb : Topology.IsOpenEmbedding (s.domRestrict f) := by
    refine .of_continuous_injective_isOpenMap ?_ ?_ fun t ht ↦ ?_
    · exact continuousOn_iff_continuous_domRestrict.1
        fun x hx ↦ (hf.isLocalHomeomorphOn.continuousAt (hsW hx)).continuousWithinAt
    · exact fun x y h ↦ Subtype.ext (hinj (hsW x.2) (hsW y.2) h)
    · rw [show s.domRestrict f '' t = f '' (Subtype.val '' t) from
        (image_comp f Subtype.val t)]
      exact hf.isOpen_image (hs.isOpenMap_subtype_val _ ht) (by
        rintro _ ⟨y, -, rfl⟩
        exact hsW y.2)
  exact ⟨hemb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (range_domRestrict f s)),
    fun _ ↦ rfl⟩

end Canon
