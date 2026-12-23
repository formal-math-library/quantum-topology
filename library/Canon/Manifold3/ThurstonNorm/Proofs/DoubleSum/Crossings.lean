/-
The crossings of two sheets.
-/
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.Sheet
import Canon.Other.Proofs.Lemmas.Manifold.LevelCurves

/-!
# The crossings of two sheets

Crossing sheets in a side meet in finitely many circles and arcs. The number of components of a
set does not change along homeomorphisms and drops when a non-empty closed and relatively open
part is taken out.

## Main definitions

* `Manifold3.DoubleSum.componentSet`, `Manifold3.DoubleSum.crossingCount`

## Main results

* `Manifold3.DoubleSum.IsCrossing.finite_componentSet`
* `Manifold3.DoubleSum.componentSet_ssubset`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Manifold3.DoubleSum

open Canon Canon.Sutured

variable {N : Type} [TopologicalSpace N]

/-- The components of a subset. -/
def componentSet (X : Set N) : Set (Set N) := connectedComponentIn X '' X

/-- The components of a subset are the images of those of the subspace. -/
theorem componentSet_eq_image (X : Set N) :
    componentSet X = image Subtype.val '' range (connectedComponent : X → Set X) := by
  ext K
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨⟨x, hx⟩, rfl⟩, (connectedComponentIn_eq_image hx).symm⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x.1, x.2, connectedComponentIn_eq_image x.2⟩

/-- Homeomorphic subsets have equally many components. -/
theorem ncard_componentSet_eq {X Y : Set N} (e : X ≃ₜ Y) :
    (componentSet X).ncard = (componentSet Y).ncard := by
  rw [componentSet_eq_image, componentSet_eq_image,
    ncard_image_of_injective _ Subtype.val_injective.image_injective,
    ncard_image_of_injective _ Subtype.val_injective.image_injective]
  have he : ∀ x : X, e '' connectedComponent x = connectedComponent (e x) := fun x => by
    simpa [connectedComponentIn_univ, image_univ, e.range_coe] using
      e.image_connectedComponentIn (s := univ) (mem_univ x)
  rw [show range (connectedComponent : Y → Set Y) =
    image e '' range (connectedComponent : X → Set X) by
      ext K
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨_, ⟨e.symm y, rfl⟩, by rw [he, e.apply_symm_apply]⟩
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨e x, (he x).symm⟩, ncard_image_of_injective _ e.injective.image_injective]

/-- Taking out a non-empty closed and relatively open part loses a component. -/
theorem componentSet_ssubset {X A U : Set N} (hA : IsClosed A) (hU : IsOpen U) (hAU : A = X ∩ U)
    (hne : A.Nonempty) : componentSet (X \ A) ⊂ componentSet X := by
  have hcomp : ∀ x ∈ X \ A, connectedComponentIn (X \ A) x = connectedComponentIn X x := by
    intro x hx
    refine Subset.antisymm (connectedComponentIn_mono x fun y hy => hy.1) ?_
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hx.1) fun y hy => ⟨connectedComponentIn_subset _ _ hy,
        fun hyA => ?_⟩
    obtain ⟨z, hz, hzU, hzA⟩ := isPreconnected_connectedComponentIn U Aᶜ hU hA.isOpen_compl
      (fun z hz => (em (z ∈ U)).imp id fun hn h' => hn (hAU.subset h').2)
      ⟨y, hy, (hAU.subset hyA).2⟩ ⟨x, mem_connectedComponentIn hx.1, hx.2⟩
    exact hzA (hAU.superset ⟨connectedComponentIn_subset _ _ hz, hzU⟩)
  refine ssubset_iff_exists.2 ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx.1, (hcomp x hx).symm⟩
  · obtain ⟨a, ha⟩ := hne
    have haX : a ∈ X := (hAU.subset ha).1
    refine ⟨connectedComponentIn X a, mem_image_of_mem _ haX, ?_⟩
    rintro ⟨x, hx, he⟩
    have : a ∈ connectedComponentIn (X \ A) x := he ▸ mem_connectedComponentIn haX
    exact (connectedComponentIn_subset _ _ this).2 ha

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N]

/-- The number of curves in which two sheets meet. -/
def crossingCount (h : N → ℝ) (φ ψ : N → ℂ) : ℕ := (componentSet (sheet h φ ∩ sheet h ψ)).ncard

/-- The crossing of two sheets has finitely many components. -/
theorem IsCrossing.finite_componentSet {h : N → ℝ} {φ ψ : N → ℂ} (hc : IsCrossing h φ ψ) :
    (componentSet (sheet h φ ∩ sheet h ψ)).Finite := by
  set C := sheet h φ ∩ sheet h ψ
  have hCc : IsCompact C := hc.left.isCompact_sheet.inter_right hc.right.isClosed_sheet
  have := isCompact_iff_compactSpace.1 hCc
  have hone := oneManifoldBoundary_pairLevel (C := C) hc.left.contMDiff_nearTurn
    hc.right.contMDiff_nearTurn hc.left.isCompactSide.contMDiff
    (O := {x | 3 / 4 < (φ x).re} ∩ {x | 3 / 4 < (ψ x).re})
    ((isOpen_lt continuous_const (Complex.continuous_re.comp hc.left.contMDiff.continuous)).inter
      (isOpen_lt continuous_const (Complex.continuous_re.comp hc.right.contMDiff.continuous)))
    (by
      show sheet h φ ∩ sheet h ψ = _
      rw [hc.left.sheet_eq, hc.right.sheet_eq]
      ext x
      exact ⟨fun ⟨⟨a, b, c⟩, d, _, e⟩ => ⟨⟨a, d⟩, c, e, b⟩,
        fun ⟨⟨a, d⟩, c, e, b⟩ => ⟨⟨a, b, c⟩, d, b, e⟩⟩)
    hc.pair fun x hx => hc.triple x hx
  rw [componentSet_eq_image]
  exact hone.finite_components.image _

end Manifold3.DoubleSum

end
