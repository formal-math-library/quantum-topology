import Mathlib.LinearAlgebra.RootSystem.WeylGroup

/-!
# The Weyl group of a root pairing: coroots and faithfulness

* `RootPairing.Equiv.toLinearMap_smul_coroot`: the pairing of the image of a weight under an
  automorphism with a coroot is the pairing of the weight with the inverse image of the coroot.
* `RootPairing.weylGroup_ext`: an element of the Weyl group is determined by its action on the
  weights.
* `RootPairing.weylGroup_mul_smul`, `RootPairing.weylGroup_mul_one_smul`,
  `RootPairing.root_weylGroup_smul`: the action of a product on the weights, and the action on
  the roots and on their indices.
-/

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N)

/-- The pairing of the image of a weight under an automorphism with a coroot is the pairing of
the weight with the coroot of the inverse image of the index. -/
theorem Equiv.toLinearMap_smul_coroot (g : P.Aut) (μ : M) (i : ι) :
    P.toLinearMap (g • μ) (P.coroot i) = P.toLinearMap μ (P.coroot (g.indexEquiv.symm i)) := by
  have h := congrArg (fun f => f μ) (Hom.weight_coweight_transpose_apply P P (P.coroot i) g.toHom)
  simp only [LinearMap.dualMap_apply] at h
  rw [← Hom.coroot_coweightMap_apply P P i g.toHom]
  exact h

/-- An element of the Weyl group is determined by its action on the weights. -/
theorem weylGroup_ext {v w : P.weylGroup} (h : ∀ μ : M, v • μ = w • μ) : v = w :=
  Subtype.ext (Equiv.weightHom_injective P (LinearEquiv.ext h))

/-- The action of a product of two elements of the Weyl group on a weight. -/
theorem weylGroup_mul_smul (v w : P.weylGroup) (μ : M) : (v * w) • μ = v • w • μ :=
  mul_smul v w μ

/-- The action of the product of an element of the Weyl group with `1` on a weight. -/
theorem weylGroup_mul_one_smul (w : P.weylGroup) (μ : M) : (w * 1) • μ = w • μ := by
  rw [mul_one]

/-- The root of the image of an index under an element of the Weyl group is the image of the
root. -/
theorem root_weylGroup_smul (w : P.weylGroup) (i : ι) : P.root (w • i) = w • P.root i :=
  (P.weylGroup_apply_root w i).symm

end RootPairing
