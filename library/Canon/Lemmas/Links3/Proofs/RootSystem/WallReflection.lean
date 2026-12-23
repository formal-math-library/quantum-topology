import Canon.Bridge.Proofs.QuantumLie.Datum
import Canon.Lemmas.SharedLemmasB.WallReflection
import Canon.Lemmas.RootSystem.Walls.Pullback
import Canon.Other.Proofs.Lemmas.QuantumGroup.Alcove.Walls

/-!
# Reflections in the walls of the alcoves: two versions that agree

A proof in the library reflects the weight lattice in the hyperplane `(w x) i = c`, for an element
`w` of the Weyl group and an index `i`. For a Cartan datum of finite type these are the official
affine reflections `s_{β,c}`, where `β` is the root that `w` sends to the `i`-th simple root.
-/

namespace Published3.Links.WallReflection

open QuantumGroup QuantumGroup.CartanDatum FurtherNotions FurtherNotions.QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- The reflection in the hyperplane `(w x) i = c` is the affine reflection `s_{β,c}` for a root `β`
with `w β = α_i`. -/
theorem exists_wallReflection_eq (hC : C.IsFiniteType) {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)}
    (hw : w ∈ C.weylGroup) (i : I) :
    ∃ β : C.roots, w ((IsFiniteType.rootPairing ℤ hC).root β) = C.simpleRoot i ∧ ∀ c,
      C.toOther.wallReflection w i c = (IsFiniteType.rootPairing ℤ hC).affineReflection β c := by
  obtain ⟨β, hβ, hwβ, -, hp⟩ := exists_mem_roots_corootPairing_apply hw (C.single_mem_roots i)
  rw [toWeight_single] at hwβ
  have hr : (IsFiniteType.rootPairing ℤ hC).root ⟨β, hβ⟩ = C.toWeight β :=
    funext (IsFiniteType.rootPairing_root_apply hC ⟨β, hβ⟩)
  refine ⟨⟨β, hβ⟩, hr ▸ hwβ, fun c => AffineEquiv.ext fun v => ?_⟩
  have hi : w⁻¹ (C.toOther.weightLattice.root i) = C.toWeight β := by
    rw [show C.toOther.weightLattice.root i = C.simpleRoot i from rfl, ← hwβ,
      ← LinearEquiv.mul_apply, inv_mul_cancel, LinearEquiv.coe_one, id]
  rw [SharedLemmasB.affineReflection_rootPairing_apply, Canon.CartanDatum.wallReflection_apply, hi,
    CartanDatum.wallReflection, ← hp, corootPairing_single_left]

/-- Every affine reflection `s_{β,c}` is the reflection in a hyperplane `(w x) i = c`, for an
element `w` of the Weyl group with `w β = α_i`. -/
theorem exists_affineReflection_eq (hC : C.IsFiniteType) (β : C.roots) :
    ∃ w ∈ C.weylGroup, ∃ i, w ((IsFiniteType.rootPairing ℤ hC).root β) = C.simpleRoot i ∧ ∀ c,
      (IsFiniteType.rootPairing ℤ hC).affineReflection β c = C.toOther.wallReflection w i c := by
  obtain ⟨w, hw, i, h⟩ := C.exists_weylGroup_of_mem_roots β.2
  obtain ⟨γ, hγ, hs⟩ := exists_wallReflection_eq hC (inv_mem hw) i
  have hr : (IsFiniteType.rootPairing ℤ hC).root β = C.toWeight β :=
    funext (IsFiniteType.rootPairing_root_apply hC β)
  have hβ : w⁻¹ ((IsFiniteType.rootPairing ℤ hC).root β) = C.simpleRoot i := by
    rw [hr, h, ← LinearEquiv.mul_apply, inv_mul_cancel, LinearEquiv.coe_one, id]
  obtain rfl : γ = β :=
    (IsFiniteType.rootPairing ℤ hC).root.injective (w⁻¹.injective (hγ.trans hβ.symm))
  exact ⟨w⁻¹, inv_mem hw, i, hβ, fun c => (hs c).symm⟩

end Published3.Links.WallReflection
