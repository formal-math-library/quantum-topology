/-
The locally finite fundamental chains of disjoint unions.
-/
import Canon.Lemmas.Manifold.LocalCyclePush
import Canon.Lemmas.Manifold.LocallyFiniteFundamental

/-!
# Fundamental chains of disjoint unions

The images in a disjoint union of locally finite fundamental chains of the two summands add up to
a fundamental chain.

## Main results

* `AlgebraicTopology.HomologousAt.push`: the part of a chain at a point, under an injective map.
* `Manifold.IsFundamentalChain.sum`: fundamental chains of disjoint unions.
-/

open CategoryTheory Simplicial Opposite Module AlgebraicTopology Set
open scoped Manifold ContDiff

noncomputable section

namespace AlgebraicTopology

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ}

/-- Sums of chains at a point. -/
theorem HomologousAt.add {c c' : locallyFiniteChains X k} {z z' : singularChain X k} {x : X}
    (h : HomologousAt c z x) (h' : HomologousAt c' z' x) : HomologousAt (c + c') (z + z') x := by
  obtain ⟨w, hw, hwz⟩ := h
  obtain ⟨w', hw', hwz'⟩ := h'
  exact ⟨w + w', fun s hs => congrArg₂ (· + ·) (hw s hs) (hw' s hs), hwz.add hwz'⟩

/-- A chain carried by the complement of a point is trivial at the point. -/
theorem homologousAt_zero_of_mem {c : locallyFiniteChains X k} {x : X}
    (hc : c ∈ locallyFiniteChainsIn {x}ᶜ k) : HomologousAt c 0 x :=
  ⟨0, fun s ⟨t, ht⟩ => by
    by_contra h
    exact hc s (Ne.symm h) t ht, HomologousRel.refl _ _⟩

/-- The part of a chain at a point and its image under a proper map which sends no other point to
the image of that point. -/
theorem HomologousAt.push {c : locallyFiniteChains X k} {z : singularChain X k} {x : X}
    (h : HomologousAt c z x) {f : C(X, Y)} (hf : IsProperMap f) (hfx : ∀ y, f y = f x → y = x) :
    HomologousAt (locallyFinitePush k hf c) (singularChainPush k f z) (f x) := by
  obtain ⟨w, hw, e, u, hu, he⟩ := h
  refine ⟨singularChainPush k f w, fun t ht => (extendChainMap_apply_eq _ (K' := {x})
    (fun s t hst ⟨p, hp⟩ => ?_) hw ht).symm, singularChainPush (k + 1) f e,
    singularChainPush k f u, singularChainPush_mem_singularChainsIn k f (S := {x}ᶜ) (T := {f x}ᶜ)
      (fun y (hy : y ≠ x) (h : f y = f x) => hy (hfx y h)) hu, ?_⟩
  · obtain ⟨q, ⟨r, rfl⟩, hr⟩ := (mem_singularChainsIn_iff _).1
      (singularChainPush_mem_singularChainsIn k f (fun _ h => mem_image_of_mem f h)
        (single_mem_singularChainsIn_of_forall_mem s (fun t => mem_range_self t) 1)) t
      (Finsupp.mem_support_iff.2 hst) p
    exact ⟨r, hfx _ (hr.trans hp)⟩
  · refine (singularChainBoundary_singularChainPush (k + 1) f e).trans ?_
    change singularChainPush k f (singularChainBoundary X (k + 1) e) = _
    rw [he, map_sub, map_sub]

end AlgebraicTopology

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {M' : Type} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I 1 M'] {k : ℕ}

theorem isProperMap_sumInl (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :
    IsProperMap (ContinuousMap.sumInl : C(X, X ⊕ Y)) :=
  Topology.IsClosedEmbedding.inl.isProperMap

theorem isProperMap_sumInr (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :
    IsProperMap (ContinuousMap.sumInr : C(Y, X ⊕ Y)) :=
  Topology.IsClosedEmbedding.inr.isProperMap

/-- **The fundamental chains of a disjoint union** of manifolds without boundary. -/
theorem IsFundamentalChain.sum [BoundarylessManifold I M] [BoundarylessManifold I M']
    (hk : finrank ℝ E = k + 1) {o : Orientation I M} {o' : Orientation I M'}
    {p : Orientation I (M ⊕ M')} (ho : o.Preserves p Sum.inl) (ho' : o'.Preserves p Sum.inr)
    {c : locallyFiniteChains M (k + 1)} {c' : locallyFiniteChains M' (k + 1)}
    (hc : IsFundamentalChain o 1 c) (hc' : IsFundamentalChain o' 1 c') :
    IsFundamentalChain p 1 (locallyFinitePush (k + 1) (isProperMap_sumInl M M') c +
      locallyFinitePush (k + 1) (isProperMap_sumInr M M') c') := by
  refine ⟨?_, ?_⟩
  · rw [map_add, locallyFiniteBoundary_push, locallyFiniteBoundary_push, hc.boundary_eq_zero,
      hc'.boundary_eq_zero, map_zero, map_zero, add_zero]
    exact zero_mem _
  rintro (x | x) hx
  · obtain ⟨z, hz, h⟩ := hc.2 x BoundarylessManifold.isInteriorPoint
    rw [Pi.one_apply, one_smul] at h
    refine ⟨_, hz.push hk ContinuousMap.sumInl BoundarylessManifold.isInteriorPoint hx
      ((ContMDiff.inl (n := 1)).mdifferentiableAt (by simp)) (ho x)
      (fun y h => Sum.inl_injective h), ?_⟩
    have h1 := (h.push (isProperMap_sumInl M M') fun y h => Sum.inl_injective h).add
      (homologousAt_zero_of_mem (x := Sum.inl x) (c := locallyFinitePush (k + 1)
        (isProperMap_sumInr M M') c') (locallyFinitePush_mem _ (S := univ) (S' := {Sum.inl x}ᶜ)
          (fun y _ h => Sum.inr_ne_inl h) fun _ _ _ => mem_univ _))
    rwa [add_zero, ← one_smul ℤ (singularChainPush _ _ _)] at h1
  · obtain ⟨z, hz, h⟩ := hc'.2 x BoundarylessManifold.isInteriorPoint
    rw [Pi.one_apply, one_smul] at h
    refine ⟨_, hz.push hk ContinuousMap.sumInr BoundarylessManifold.isInteriorPoint hx
      ((ContMDiff.inr (n := 1)).mdifferentiableAt (by simp)) (ho' x)
      (fun y h => Sum.inr_injective h), ?_⟩
    have h1 := (homologousAt_zero_of_mem (x := Sum.inr x) (c := locallyFinitePush (k + 1)
        (isProperMap_sumInl M M') c) (locallyFinitePush_mem _ (S := univ) (S' := {Sum.inr x}ᶜ)
          (fun y _ h => Sum.inl_ne_inr h) fun _ _ _ => mem_univ _)).add
      (h.push (isProperMap_sumInr M M') fun y h => Sum.inr_injective h)
    rwa [zero_add, ← one_smul ℤ (singularChainPush _ _ _)] at h1

end Manifold
