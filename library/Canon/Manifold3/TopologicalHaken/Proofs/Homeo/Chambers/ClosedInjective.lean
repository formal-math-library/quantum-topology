/-
The preimage in a double of an injective set off the seam.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Mirror.Basic
import Canon.Manifold3.Incompressible
import Canon.Other.Proofs.Manifold.ThreeManifold.Incompressible
import Mathlib.Topology.Connected.Clopen

/-!
# Preimages off the seam

A set off the seam has as preimage two disjoint copies, so when it is injective on fundamental
groups so is the preimage, the fold carrying loops back.

## Main results

* `LowDimensionalTopology.Doubling.isPi1Injective_preimage_of_disjoint`: the preimage is injective.
-/

noncomputable section

open Set Topology Function
open scoped unitInterval

namespace LowDimensionalTopology.Doubling

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] [T2Space M] (D : Doubling X M)

/-- The preimage of an injective set that misses the seam is injective. -/
theorem isPi1Injective_preimage_of_disjoint {a : Set X} (ha : Canon.IsPi1Injective a)
    (hd : Disjoint a D.seam) : Manifold3.IsPi1Injective (D.fold ⁻¹' a) := by
  intro y
  obtain ⟨b, x, hx⟩ := D.exists_copy (y : M)
  let A := D.fold ⁻¹' a
  let F : C(A, a) := ⟨fun z => ⟨D.fold z, z.2⟩, by fun_prop⟩
  let back : C(a, A) := ⟨fun z => ⟨D.copy b z, by
    show D.fold (D.copy b z) ∈ a
    rw [D.fold_copy]
    exact z.2⟩, by fun_prop⟩
  -- the copy of the point is clopen in the preimage
  have hclopen : IsClopen (Subtype.val ⁻¹' range (D.copy b) : Set A) := by
    refine ⟨(D.isClosed_range_copy b).preimage continuous_subtype_val, ?_⟩
    rw [show (Subtype.val ⁻¹' range (D.copy b) : Set A) =
      (Subtype.val ⁻¹' range (D.copy (!b)))ᶜ by
      ext z
      obtain ⟨b', x', hz⟩ := D.exists_copy (z : M)
      constructor
      · rintro ⟨x₁, h₁⟩ ⟨x₂, h₂⟩
        have hx₁ : x₁ ∈ a := by
          have h2 : D.fold (z : M) ∈ a := z.2
          rwa [← h₁, D.fold_copy] at h2
        exact Bool.not_ne_self b (D.eq_of_copy_eq (h₁.trans h₂.symm)
          (disjoint_left.1 hd hx₁)).symm
      · intro hz'
        have hb : b' = b := by
          by_contra hne
          exact hz' ⟨x', by rw [← Bool.eq_not.2 hne]; exact hz⟩
        exact ⟨x', hb ▸ hz⟩]
    exact ((D.isClosed_range_copy _).preimage continuous_subtype_val).isOpen_compl
  refine (injective_iff_map_eq_one _).2 fun g hg => ?_
  induction g using Path.Homotopic.Quotient.ind with | mk p => ?_
  have hmem : ∀ t, (p t : M) ∈ range (D.copy b) := fun t =>
    (isPreconnected_range p.continuous).subset_isClopen hclopen
      ⟨y, ⟨0, p.source⟩, x, hx⟩ (mem_range_self t)
  obtain ⟨H⟩ : (p.map continuous_subtype_val).Homotopic (Path.refl (y : M)) :=
    Path.Homotopic.Quotient.exact hg
  have hF : ((p.map F.continuous).map continuous_subtype_val).Homotopic
      (Path.refl ((F y : a) : X)) := ⟨(H.map D.fold).cast (Path.ext rfl) (Path.ext rfl)⟩
  obtain ⟨G⟩ : (p.map F.continuous).Homotopic (Path.refl (F y)) := Path.Homotopic.Quotient.exact
    ((injective_iff_map_eq_one _).1 (ha (F y))
      (FundamentalGroup.fromPath (.mk (p.map F.continuous)))
      (Path.Homotopic.Quotient.eq.2 hF))
  have hbk : back (F y) = y := Subtype.ext (by
    show D.copy b (D.fold (y : M)) = y
    rw [← hx, D.fold_copy])
  have hsF : ∀ t, back (F (p t)) = p t := fun t => Subtype.ext (by
    obtain ⟨x', h⟩ := hmem t
    show D.copy b (D.fold (p t : M)) = p t
    rw [← h, D.fold_copy])
  refine Path.Homotopic.Quotient.eq.2 ⟨((G.map back).pathCast hbk.symm hbk.symm).cast
    (Path.ext (funext fun t => hsF t)) (Path.ext (funext fun t => hbk))⟩

end LowDimensionalTopology.Doubling

end
