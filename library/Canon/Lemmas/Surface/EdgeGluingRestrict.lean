/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.OpensDiffeomorph
import Canon.Lemmas.Surface.EdgeGluingSeam

/-!
# Restricting an edge gluing to an open subsurface

Let `pr : S₀ → S` glue the boundary edges `a` and `b` of the surface `S₀`
(`Surface.IsEdgeGluing`), and let `V` be an open subset of `S` whose preimage `V₀` contains the
two edges.  Then the restriction of `pr` glues the two edges of the open subsurface `V₀` and
gives `V`, as soon as `V₀` is a punctured bordered surface.  This is how an edge gluing passes to
the complement of finitely many interior points and to a union of components of the surface.

## Main statements

* `Surface.connectedComponentIn_preimage_val`: a connected component of a set, seen in a
  subspace which contains it.
* `Surface.IsEdgeGluing.restrictOpens`: the restriction of an edge gluing to a saturated open
  subset which contains the two glued edges.
-/

open scoped Manifold ContDiff
open Set TopologicalSpace

universe u

namespace Surface

/-- A connected component of a set `B` that lies in a subspace `s` is a connected component of
the part of `B` in the subspace. -/
theorem connectedComponentIn_preimage_val {X : Type*} [TopologicalSpace X] {s B : Set X} (x : s)
    (hs : connectedComponentIn B (x : X) ⊆ s) :
    connectedComponentIn ((Subtype.val : s → X) ⁻¹' B) x =
      (Subtype.val : s → X) ⁻¹' connectedComponentIn B (x : X) := by
  by_cases hx : (x : X) ∈ B
  · refine Subset.antisymm (fun y hy => ?_) ?_
    · have hC : IsPreconnected
          ((Subtype.val : s → X) '' connectedComponentIn ((Subtype.val : s → X) ⁻¹' B) x) :=
        isPreconnected_connectedComponentIn.image _ continuous_subtype_val.continuousOn
      exact hC.subset_connectedComponentIn
        ⟨x, mem_connectedComponentIn (show x ∈ (Subtype.val : s → X) ⁻¹' B from hx), rfl⟩
        (by
          rintro _ ⟨z, hz, rfl⟩
          exact connectedComponentIn_subset ((Subtype.val : s → X) ⁻¹' B) x hz) ⟨y, hy, rfl⟩
    · have hD : IsPreconnected ((Subtype.val : s → X) ⁻¹' connectedComponentIn B (x : X)) := by
        rw [← Topology.IsInducing.subtypeVal.isPreconnected_image,
          Subtype.image_preimage_coe, inter_eq_right.2 hs]
        exact isPreconnected_connectedComponentIn
      exact hD.subset_connectedComponentIn (mem_connectedComponentIn hx)
        (preimage_mono (connectedComponentIn_subset _ _))
  · rw [connectedComponentIn_eq_empty hx, connectedComponentIn_eq_empty (by exact hx),
      preimage_empty]

namespace IsEdgeGluing

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₀ : Manifold.Orientation (𝓡∂ 2) S₀}
  {o : Manifold.Orientation (𝓡∂ 2) S} {a b : Set S₀} {pr : S₀ → S}

/-- **The restriction of an edge gluing to an open subsurface.**  Let `pr : S₀ → S` glue the
boundary edges `a` and `b` of `S₀`, let `V` be an open subset of `S` and `V₀` its preimage, an
open subset of `S₀` which contains `a` and `b` and which is a punctured bordered surface for the
restricted orientation.  Then the restriction `prV : V₀ → V` of `pr` glues the edges `a` and `b`
of `V₀`, for the restricted orientations. -/
theorem restrictOpens (h : IsEdgeGluing o₀ o a b pr) {V₀ : Opens S₀} {V : Opens S}
    {prV : V₀ → V} (hpr : ∀ x, (prV x : S) = pr x) (hV : pr ⁻¹' (V : Set S) = V₀)
    (hab : a ∪ b ⊆ V₀) (hpb : IsPuncturedBordered (o₀.restrictOpens V₀)) :
    IsEdgeGluing (o₀.restrictOpens V₀) (o.restrictOpens V)
      ((Subtype.val : V₀ → S₀) ⁻¹' a) ((Subtype.val : V₀ → S₀) ⁻¹' b) prV := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hbdV : (𝓡∂ 2).boundary V₀ = (Subtype.val : V₀ → S₀) ⁻¹' (𝓡∂ 2).boundary S₀ :=
    (IsLocalDiffeomorph.preimage_boundary (I := 𝓡∂ 2) (I' := 𝓡∂ 2) (n := ∞) hn
      (Manifold.isLocalDiffeomorph_subtype_val V₀)).symm
  -- an edge of `S₀` inside `V₀` is an edge of `V₀`
  have hedge : ∀ c : Set S₀, c ⊆ V₀ →
      (∃ x ∈ (𝓡∂ 2).boundary S₀, c = connectedComponentIn ((𝓡∂ 2).boundary S₀) x) →
      ∃ x ∈ (𝓡∂ 2).boundary V₀, (Subtype.val : V₀ → S₀) ⁻¹' c =
        connectedComponentIn ((𝓡∂ 2).boundary V₀) x := by
    rintro c hc ⟨x, hx, rfl⟩
    have hxV : x ∈ V₀ := hc (mem_connectedComponentIn hx)
    refine ⟨⟨x, hxV⟩, by rw [hbdV]; exact hx, ?_⟩
    rw [hbdV]
    exact (connectedComponentIn_preimage_val (s := (V₀ : Set S₀)) ⟨x, hxV⟩ hc).symm
  have hval : (Subtype.val : V → S) ∘ prV = pr ∘ (Subtype.val : V₀ → S₀) := funext hpr
  have hsm : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ prV := by
    refine (ContMDiff.subtypeVal_comp_iff V prV).1 ?_
    rw [hval]
    exact h.contMDiff.comp contMDiff_subtype_val
  have hvc : ∀ c : Set S₀, c ⊆ V₀ →
      (Subtype.val : V₀ → S₀) '' ((Subtype.val : V₀ → S₀) ⁻¹' c) = c := by
    intro c hc
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · exact fun hz => ⟨⟨z, hc hz⟩, hz, rfl⟩
  have himage : ∀ c : Set S₀, c ⊆ V₀ →
      (Subtype.val : V → S) '' (prV '' ((Subtype.val : V₀ → S₀) ⁻¹' c)) = pr '' c := by
    intro c hc
    rw [← image_comp, hval, image_comp, hvc c hc]
  have ha : a ⊆ V₀ := subset_union_left.trans hab
  have hb : b ⊆ V₀ := subset_union_right.trans hab
  refine ⟨hedge a ha h.1, hedge b hb h.2.1, fun hne => h.2.2.1 ?_, hsm, ?_, ?_, ?_, ?_, ?_,
    fun x y hxy => ?_, ?_⟩
  · have h1 := congrArg (fun c => (Subtype.val : V₀ → S₀) '' c) hne
    simpa only [hvc a ha, hvc b hb] using h1
  · exact Manifold.Orientation.preserves_restrictOpens_of_comp hpr
      (fun v => (hsm v).mdifferentiableAt hn)
      (fun x _ => (h.contMDiff x).mdifferentiableAt hn) fun x _ => h.2.2.2.2.1 x
  · -- the restriction of a quotient map to the preimage of an open set
    have hq := h.isQuotientMap.restrictPreimage_isOpen V.isOpen
    let e : V₀ ≃ₜ pr ⁻¹' (V : Set S) :=
      Homeomorph.setCongr (show ((V₀ : Set S₀)) = pr ⁻¹' (V : Set S) from hV.symm)
    have hcomp : prV = (V : Set S).restrictPreimage pr ∘ e :=
      funext fun x => Subtype.ext (hpr x)
    rw [hcomp]
    exact hq.comp e.isQuotientMap
  · exact Subtype.val_injective.image_injective ((himage a ha).trans
      (h.image_eq.trans (himage b hb).symm))
  · intro x hx y hy hxy
    exact Subtype.ext (h.injOn_left hx hy
      (by rw [← hpr x, ← hpr y, hxy]))
  · intro x hx y hy hxy
    exact Subtype.ext (h.symm.injOn_left hx hy
      (by rw [← hpr x, ← hpr y, hxy]))
  · have hxy' : pr x = pr y := by rw [← hpr x, ← hpr y, hxy]
    rcases h.eq_or_mem_of_eq hxy' with h' | h' | h'
    · exact Or.inl (Subtype.ext h')
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr h')
  · exact ⟨V₀, inferInstance, inferInstance, inferInstance, o₀.restrictOpens V₀,
      Diffeomorph.refl (𝓡∂ 2) V₀ ∞, hpb, Manifold.Orientation.Preserves.id _⟩

end IsEdgeGluing

end Surface
