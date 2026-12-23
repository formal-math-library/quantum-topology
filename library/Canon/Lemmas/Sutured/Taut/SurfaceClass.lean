/-
The class of a surface in relative homology, and surfaces that are moved into each other.
-/
import Canon.Lemmas.AlgebraicTopology.ChainSupport
import Canon.Lemmas.Checks.Manifold3.HomologicalDual.FundamentalChain
import Canon.Lemmas.SingularHomology.RelativeHomotopy
import Canon.Lemmas.Sutured.Taut.Class
import Canon.Lemmas.TopManifold.Boundary

/-!
# The class of a surface

The class `[S, ∂S]` of a surface in a 3-manifold is that of a chain of `S` which generates the local
homology at the interior points.  It does not change when the surface moves and its boundary stays
in the given part of the boundary of the manifold.

## Main results

* `Sutured.isClassOfSurface_iff`: the class of a surface by chains.
* `Sutured.IsClassOfSurface.of_homotopy`: surfaces that are moved into each other.
-/

open AlgebraicTopology Checks.HomologicalDual Set TopManifold Topology unitInterval

noncomputable section

namespace Sutured

variable {M : Type} [TopologicalSpace M] {N : Set M} {S T : Set M}
  {s : relativeHomology ℤ (univ : Set M) N (subset_univ N) 2}

/-- A homeomorphism carries a chain that generates the local homology at a point to one that does so
at the image. -/
theorem span_relChainClass_homeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {z : singularChain X 2} {x : X}
    (hz : singularChainBoundary X 2 z ∈ singularChainsIn X {x}ᶜ 1)
    (h : Submodule.span ℤ {relChainClass {x}ᶜ 2 z} = ⊤) :
    Submodule.span ℤ {relChainClass {e x}ᶜ 2 (singularChainPush 2 (e : C(X, Y)) z)} = ⊤ := by
  have h1 : MapsTo (e : C(X, Y)) {x}ᶜ {e x}ᶜ := fun y hy h => hy (e.injective h)
  have h2 : ∀ y ∈ ({e x}ᶜ : Set Y), (e.symm : C(Y, X)) y ∈ ({x}ᶜ : Set X) := fun y hy h =>
    hy (e.symm_apply_eq.1 h)
  rw [← map_relChainClass (n := 2) (e : C(X, Y)) h1 hz]
  refine LinearMap.span_singleton_apply_eq_top _ (fun κ => ?_) h
  obtain ⟨c, hc, rfl⟩ := exists_relChainClass_eq ({e x}ᶜ : Set Y) 1 κ
  refine ⟨relChainClass {x}ᶜ 2 (singularChainPush 2 (e.symm : C(Y, X)) c), ?_⟩
  rw [map_relChainClass (n := 2) (e : C(X, Y)) h1]
  · rw [← singularChainPush_comp, Homeomorph.toContinuousMap_comp_symm]
    exact congrArg _ Finsupp.mapDomain_id
  · rw [singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn 1 _ h2 hc

/-- **The class of a surface by chains.**  The class `[S, ∂S]` for some orientation of `S` is that
of a chain of `S`, with boundary in the boundary of `S`, which generates the local homology at the
interior points of `S`. -/
theorem isClassOfSurface_iff [T3Space M] (hB : IsClosed (boundary 2 ↥S)) :
    IsClassOfSurface S s ↔ MapsTo Subtype.val (boundary 2 ↥S) N ∧ ∃ z : singularChain ↥S 2,
      singularChainBoundary ↥S 2 z ∈ singularChainsIn ↥S (boundary 2 ↥S) 1 ∧
        (∀ x ∈ (boundary 2 ↥S)ᶜ, Submodule.span ℤ {relChainClass {x}ᶜ 2 z} = ⊤) ∧
          relChainClass N 2 (singularChainPush 2 ⟨Subtype.val, continuous_subtype_val⟩ z) = s := by
  constructor
  · rintro ⟨hS, ν, ζ, hζ, rfl⟩
    obtain ⟨z, hz, rfl, hgen⟩ := exists_relChainClass_eq_of_isRelativeFundamentalClass hB hζ
    exact ⟨hS, z, hz, hgen, (map_relChainClass (n := 2) _ hS hz).symm⟩
  · rintro ⟨hS, z, hz, hgen, rfl⟩
    obtain ⟨ν, hν⟩ := exists_isRelativeFundamentalClass_relChainClass hB hz hgen
    exact ⟨hS, ν, _, hν, map_relChainClass (n := 2) _ hS hz⟩

/-- **Surfaces that are moved into each other have the same class**, when the boundary stays in the
given part of the boundary of the manifold. -/
theorem IsClassOfSurface.of_homotopy [T3Space M] (hB : IsClosed (boundary 2 ↥S))
    (hs : IsClassOfSurface S s) (e : S ≃ₜ T) (H : C(S × I, M)) (h0 : ∀ x, H (x, 0) = x)
    (h1 : ∀ x, H (x, 1) = e x) (hH : ∀ x ∈ boundary 2 ↥S, ∀ t, H (x, t) ∈ N) :
    IsClassOfSurface T s := by
  have heB : ∀ x, e x ∈ boundary 2 ↥T ↔ x ∈ boundary 2 ↥S :=
    mem_boundary_iff_of_isOpenEmbedding e.isOpenEmbedding
  have hpre : e.symm ⁻¹' boundary 2 ↥S = boundary 2 ↥T := by
    ext y
    rw [mem_preimage, ← heB, e.apply_symm_apply]
  obtain ⟨hS, z, hz, hgen, rfl⟩ := (isClassOfSurface_iff hB).1 hs
  have he : MapsTo (e : C(S, T)) (boundary 2 ↥S) (boundary 2 ↥T) := fun x => (heB x).2
  refine (isClassOfSurface_iff (hpre ▸ hB.preimage e.symm.continuous)).2
    ⟨fun y hy => ?_, singularChainPush 2 (e : C(S, T)) z, ?_, fun y hy => ?_, ?_⟩
  · have h := hH (e.symm y) (hpre.superset hy) 1
    rwa [h1, e.apply_symm_apply] at h
  · rw [singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn 1 _ he hz
  · obtain ⟨x, rfl⟩ := e.surjective y
    have hx : x ∉ boundary 2 ↥S := fun h => hy ((heB x).2 h)
    have hsub : boundary 2 ↥S ⊆ {x}ᶜ := fun w hw h => hx ((show w = x from h) ▸ hw)
    exact span_relChainClass_homeomorph e (singularChainsIn_mono hsub 1 hz) (hgen x hx)
  · let ι : C(↥S, M) := ⟨Subtype.val, continuous_subtype_val⟩
    let κ : C(↥S, M) := (⟨Subtype.val, continuous_subtype_val⟩ : C(↥T, M)).comp (e : C(S, T))
    have hκ : MapsTo κ (boundary 2 ↥S) N := fun x hx => by
      have h := hH x hx 1
      rwa [h1] at h
    have h := relativeHomology.map_eq_of_homotopy ℤ (f := ι) (g := κ) hS hκ H h0 h1
      (fun x hx t => hH x hx t) 2
    have h2 := map_relChainClass (n := 2) κ hκ hz
    rw [← h, map_relChainClass (n := 2) ι hS hz] at h2
    rw [← singularChainPush_comp]
    exact h2.symm

end Sutured
