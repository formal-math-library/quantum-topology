/-
The double cover of a surface by the boundary of its tubular neighbourhood.
-/
import Canon.Manifold3.TubularBoundary
import Canon.Lemmas.Manifold3.MoebiusInessential
import Canon.Lemmas.TopManifold.SubmanifoldBoundary
import Mathlib.Topology.Covering.Basic

/-!
# The double cover of a surface by the boundary of its tubular neighbourhood

Let `D` be the boundary of a tubular neighbourhood of a surface `S`, given by a fixed point free
involution `τ` of `D` and the map `h : D × [0, 1] → M` that sweeps the neighbourhood by segments
from `D` to `S` (`Manifold3.IsTubularBoundary`).  The foot `x ↦ h (x, 0)` of the segments is a
two-fold covering map of `D` onto `S` whose fibres are the pairs `{x, τ x}`.

## Main results

* `Manifold3.TubularBoundary.proj`: the foot map `D → S`.
* `Manifold3.TubularBoundary.tau_tau`: `τ` is an involution.
* `Manifold3.TubularBoundary.proj_eq_proj_iff`: the fibres of the foot map are the pairs
  `{x, τ x}`.
* `Manifold3.TubularBoundary.isCoveringMap_proj`: in a compact Hausdorff space the foot map is a
  covering map.
* `Manifold3.TubularBoundary.disjoint`: `S` and `D` are disjoint.
* `Manifold3.TubularBoundary.coe_mem_boundary_iff`: for proper surfaces `S` and `D` of a
  3-manifold, a point of `D` lies on the boundary of the manifold exactly when its foot does.
-/

open Set Topology unitInterval

namespace Manifold3.TubularBoundary

variable {M : Type*} {S D : Set M} {τ : D → D} {h : D × unitInterval → M}

/-- The foot map of a tubular boundary: a point `x` of `D` is sent to the end `h (x, 0)` on the
surface `S` of the segment through `x`. -/
def proj (h : D × unitInterval → M) (hS : range (fun x => h (x, 0)) = S) (x : D) : S :=
  ⟨h (x, 0), hS ▸ mem_range_self x⟩

/-- The foot of `x`, as a point of the ambient space, is `h (x, 0)`. -/
@[simp]
theorem coe_proj (hS : range (fun x => h (x, 0)) = S) (x : D) : (proj h hS x : M) = h (x, 0) :=
  rfl

/-- The exchange `τ` of the two end points of the fibres is an involution. -/
theorem tau_tau (hfix : ∀ x, τ x ≠ x)
    (hinj : ∀ x y s t, h (x, s) = h (y, t) ↔ s = t ∧ (x = y ∨ (s = 0 ∧ y = τ x))) (x : D) :
    τ (τ x) = x := by
  have h1 : h (x, 0) = h (τ x, 0) := (hinj x (τ x) 0 0).2 ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
  rcases ((hinj (τ x) x 0 0).1 h1.symm).2 with h2 | ⟨-, h2⟩
  · exact absurd h2 (hfix x)
  · exact h2.symm

/-- Two points of `D` have the same foot exactly when they are equal or exchanged by `τ`. -/
theorem proj_eq_proj_iff
    (hinj : ∀ x y s t, h (x, s) = h (y, t) ↔ s = t ∧ (x = y ∨ (s = 0 ∧ y = τ x)))
    (hS : range (fun x => h (x, 0)) = S) {x y : D} :
    proj h hS x = proj h hS y ↔ y = x ∨ y = τ x := by
  rw [Subtype.ext_iff, coe_proj, coe_proj, hinj]
  constructor
  · rintro ⟨-, h2 | ⟨-, h2⟩⟩
    · exact Or.inl h2.symm
    · exact Or.inr h2
  · rintro (h2 | h2)
    · exact ⟨rfl, Or.inl h2.symm⟩
    · exact ⟨rfl, Or.inr ⟨rfl, h2⟩⟩

/-- The two end points of a fibre have the same foot. -/
theorem proj_tau (hinj : ∀ x y s t, h (x, s) = h (y, t) ↔ s = t ∧ (x = y ∨ (s = 0 ∧ y = τ x)))
    (hS : range (fun x => h (x, 0)) = S) (x : D) : proj h hS (τ x) = proj h hS x :=
  ((proj_eq_proj_iff hinj hS).2 (Or.inr rfl)).symm

/-- The foot map is onto the surface. -/
theorem surjective_proj (hS : range (fun x => h (x, 0)) = S) :
    Function.Surjective (proj h hS) := by
  rintro ⟨s, hs⟩
  have hs' := hs
  rw [← hS] at hs'
  obtain ⟨x, rfl⟩ := hs'
  exact ⟨x, rfl⟩

/-- A surface is disjoint from the boundary of its tubular neighbourhood. -/
theorem disjoint (h1 : ∀ x, h (x, 1) = x)
    (hinj : ∀ x y s t, h (x, s) = h (y, t) ↔ s = t ∧ (x = y ∨ (s = 0 ∧ y = τ x)))
    (hS : range (fun x => h (x, 0)) = S) : Disjoint S D := by
  refine disjoint_left.2 fun p hpS hpD => ?_
  rw [← hS] at hpS
  obtain ⟨x, rfl⟩ := hpS
  have hx : h (x, 0) = h (⟨h (x, 0), hpD⟩, 1) := (h1 ⟨h (x, 0), hpD⟩).symm
  exact zero_ne_one ((hinj x ⟨_, hpD⟩ 0 1).1 hx).1

variable [TopologicalSpace M]

/-- The foot map is continuous. -/
theorem continuous_proj (hh : Continuous h) (hS : range (fun x => h (x, 0)) = S) :
    Continuous (proj h hS) :=
  Continuous.subtype_mk (by fun_prop) _

/-- The foot map is a closed map. -/
theorem isClosedMap_proj (hcl : IsClosedMap h) (hS : range (fun x => h (x, 0)) = S) :
    IsClosedMap (proj h hS) := by
  intro C hC
  have himg : (Subtype.val : S → M) '' (proj h hS '' C) =
      h '' {p : D × unitInterval | p.1 ∈ C ∧ p.2 = 0} := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨(x, 0), ⟨hx, rfl⟩, rfl⟩
    · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      have ht' : t = 0 := ht
      exact ⟨_, ⟨x, hx, rfl⟩, by rw [ht']; rfl⟩
  have hcl' : IsClosed (h '' {p : D × unitInterval | p.1 ∈ C ∧ p.2 = 0}) :=
    hcl _ ((hC.preimage continuous_fst).inter (isClosed_eq continuous_snd continuous_const))
  rw [← himg] at hcl'
  exact (Topology.IsInducing.subtypeVal.isClosed_iff).2 ⟨_, hcl', by
    rw [preimage_image_eq _ Subtype.val_injective]⟩

/-- The foot map is an open map. -/
theorem isOpenMap_proj (hτ : Continuous τ) (hfix : ∀ x, τ x ≠ x) (hh : Continuous h)
    (hcl : IsClosedMap h)
    (hinj : ∀ x y s t, h (x, s) = h (y, t) ↔ s = t ∧ (x = y ∨ (s = 0 ∧ y = τ x)))
    (hS : range (fun x => h (x, 0)) = S) : IsOpenMap (proj h hS) := by
  intro U hU
  have hq : IsQuotientMap (proj h hS) :=
    (isClosedMap_proj hcl hS).isQuotientMap (continuous_proj hh hS) (surjective_proj hS)
  rw [← hq.isOpen_preimage]
  have hpre : proj h hS ⁻¹' (proj h hS '' U) = U ∪ τ ⁻¹' U := by
    ext d
    constructor
    · rintro ⟨u, hu, hud⟩
      rcases (proj_eq_proj_iff hinj hS).1 hud with rfl | rfl
      · exact Or.inl hu
      · refine Or.inr ?_
        rw [mem_preimage, tau_tau hfix hinj]
        exact hu
    · rintro (hd | hd)
      · exact ⟨d, hd, rfl⟩
      · exact ⟨τ d, hd, proj_tau hinj hS d⟩
  rw [hpre]
  exact hU.union (hU.preimage hτ)

/-- The foot map is a local homeomorphism. -/
theorem isLocalHomeomorph_proj [T2Space M] (hτ : Continuous τ) (hfix : ∀ x, τ x ≠ x)
    (hh : Continuous h) (hcl : IsClosedMap h)
    (hinj : ∀ x y s t, h (x, s) = h (y, t) ↔ s = t ∧ (x = y ∨ (s = 0 ∧ y = τ x)))
    (hS : range (fun x => h (x, 0)) = S) : IsLocalHomeomorph (proj h hS) := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro x
  obtain ⟨V, W, hV, hW, hxV, hxW, hVW⟩ := t2_separation (hfix x).symm
  refine ⟨V ∩ τ ⁻¹' W, (hV.inter (hW.preimage hτ)).mem_nhds ⟨hxV, hxW⟩, ?_⟩
  refine .of_continuous_injective_isOpenMap ((continuous_proj hh hS).comp continuous_subtype_val)
    ?_ ((isOpenMap_proj hτ hfix hh hcl hinj hS).comp
      (hV.inter (hW.preimage hτ)).isOpenMap_subtype_val)
  rintro ⟨y, hyV, hyW⟩ ⟨y', hy'V, hy'W⟩ hyy'
  rcases (proj_eq_proj_iff hinj hS).1 hyy' with h2 | h2
  · exact Subtype.ext h2.symm
  · have h3 : y' = τ y := h2
    subst h3
    exact absurd hyW (disjoint_left.1 hVW hy'V)

/-- In a compact Hausdorff space the foot map of a closed tubular boundary is a covering map. -/
theorem isCoveringMap_proj [T2Space M] [CompactSpace M] (hD : IsClosed D) (hτ : Continuous τ)
    (hfix : ∀ x, τ x ≠ x) (hh : Continuous h) (hcl : IsClosedMap h)
    (hinj : ∀ x y s t, h (x, s) = h (y, t) ↔ s = t ∧ (x = y ∨ (s = 0 ∧ y = τ x)))
    (hS : range (fun x => h (x, 0)) = S) : IsCoveringMap (proj h hS) := by
  have : CompactSpace ↥D := isCompact_iff_compactSpace.1 hD.isCompact
  exact isLocalHomeomorph_iff_isCoveringMap.1 (isLocalHomeomorph_proj hτ hfix hh hcl hinj hS)

/-- For proper surfaces `S` and `D` of a 3-manifold, a point of the tubular boundary `D` lies on
the boundary of the manifold exactly when its foot on `S` does. -/
theorem coe_mem_boundary_iff [T2Space M] (hSp : TopManifold.IsProperSubmanifold 3 2 S)
    (hDp : TopManifold.IsProperSubmanifold 3 2 D) (hτ : Continuous τ) (hfix : ∀ x, τ x ≠ x)
    (hh : Continuous h) (hcl : IsClosedMap h)
    (hinj : ∀ x y s t, h (x, s) = h (y, t) ↔ s = t ∧ (x = y ∨ (s = 0 ∧ y = τ x)))
    (hS : range (fun x => h (x, 0)) = S) (x : D) :
    (x : M) ∈ TopManifold.boundary 3 M ↔ h (x, 0) ∈ TopManifold.boundary 3 M := by
  rw [← hDp.mem_boundary_subtype_iff x, ← coe_proj hS x, ← hSp.mem_boundary_subtype_iff,
    TopManifold.mem_boundary_iff_of_isLocalHomeomorph
      (isLocalHomeomorph_proj hτ hfix hh hcl hinj hS)]

end Manifold3.TubularBoundary
