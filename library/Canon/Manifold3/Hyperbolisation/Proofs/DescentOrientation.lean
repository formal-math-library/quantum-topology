/-
The descended representation preserves orientation when the deck transformations do.
-/
import Canon.Hyperbolic.BlochInvariant.Proofs.Cusps
import Canon.Hyperbolic.BlochInvariant.Proofs.Orientation
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.Existence
import Canon.Manifold3.Hyperbolisation.Proofs.Descent

/-!
# Orientation of a descended representation

In `Hyperbolic.exists_completeStructure_extension` suppose that every element of the group acts
on hyperbolic space by a homeomorphism that preserves the standard orientation and conjugates the
group of the structure as the element conjugates the subgroup, as the deck transformations of the
universal covering of an orientable manifold do.  Then the extended representation takes values
in the Möbius transformations: the isometry of an element and its homeomorphism conjugate the
group in the same way, so they have the same degree.

## Main results

* `Hyperbolic.range_le_moebius_range_of_preservesOrientation`.
-/

noncomputable section

open Set TopManifold
open scoped MatrixGroups

namespace Hyperbolic

/-- A representation extending the group of an oriented structure of finite volume takes values in
the Möbius transformations when every element of the extended group is realised by an orientation
preserving homeomorphism that conjugates the group of the structure in the same way. -/
theorem range_le_moebius_range_of_preservesOrientation {X : Type*} [TopologicalSpace X]
    (S : CompleteStructure X) (hS : S.IsOriented) (hvol : S.volume < ⊤) {G : Type*} [Group G]
    (H : Subgroup G) [H.Normal] (e : H ≃* S.Γ)
    (ρ : G →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)) (hρ : ∀ h : H, ρ h = e h)
    (F : G → UpperHalfSpace ≃ₜ UpperHalfSpace)
    (hF : ∀ g (h : H) x, F g ((e h).1 x) = (e (MulAut.conjNormal g h)).1 (F g x))
    (hpres : ∀ g, PreservesStandardOrientation (coordMap (F g))
      (range UpperHalfSpace.coordinates)) :
    ρ.range ≤ moebius.range := by
  obtain ⟨k, m, l, c, a, b, hc⟩ := CompleteStructure.exists_isCuspCoordinates hS hvol
  obtain ⟨D⟩ := CompleteStructure.exists_admissibleData hS hc
  rintro _ ⟨g, rfl⟩
  obtain ⟨A, hA⟩ := hc.exists_moebius_eq hS D (F g) (ρ g) (fun γ hγ x => by
    obtain ⟨h, hh⟩ := e.surjective ⟨γ, hγ⟩
    have hγ' : (e h).1 = γ := congrArg Subtype.val hh
    have hconj : ρ g * γ * (ρ g)⁻¹ = (e (MulAut.conjNormal g h)).1 := by
      rw [← hγ', ← hρ, ← hρ, MulAut.conjNormal_apply, map_mul, map_mul, map_inv]
    rw [← hγ', hF, ← hconj, ← hγ']
    rfl) (hpres g)
  exact ⟨A, hA.symm⟩

end Hyperbolic

end
