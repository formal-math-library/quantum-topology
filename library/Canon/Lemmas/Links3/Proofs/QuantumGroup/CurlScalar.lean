/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.QuantumLie.Datum
import Canon.CategoryTheory.Linear.TwistEigenvalue
import Canon.Lemmas.QuantumGroup.LusztigRep.RibbonForm
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleModule.Operator

/-!
# The scalar of a positive curl is the twist eigenvalue

`Canon.LusztigSpecialisation.curlScalar` is the scalar by which a positive curl acts on a simple
module of the quantum group with a given greatest weight. It is compared with the twist
eigenvalue `CategoryTheory.simpleTwistEigenvalue` of the same module in the ribbon category of
the representations of the quantum group.

## Main statements

* `Published3.Links.CurlScalar.simpleTwistEigenvalue_eq_curlScalar`
-/

noncomputable section

open CategoryTheory QuantumGroup

namespace Published3.Links.CurlScalar

universe u

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ)

/-- The labels of a weight: its values on the simple coroots. -/
def labels : Λ →+ (I → ℤ) :=
  AddMonoidHom.mk' (fun x i => G.coroot i x) fun x y => funext fun _ => map_add _ x y

/-- The invariant form on the weights, in units of `1 / d` for the denominator `d` of the form on
the labels. -/
def labelForm : Λ →+ Λ →+ ℤ :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y =>
    (G.cartan.toOther.symmetriserGcd : ℤ) *
      G.cartan.toOther.weightExponent (labels G x) (labels G y)) fun y y' => by
        rw [map_add, Canon.CartanDatum.weightExponent_add_right, mul_add]) fun x x' =>
    AddMonoidHom.ext fun y => by
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]
      rw [map_add, Canon.CartanDatum.weightExponent_add_left, mul_add]

theorem labelForm_apply (x y : Λ) : labelForm G x y =
    (G.cartan.toOther.symmetriserGcd : ℤ) *
      G.cartan.toOther.weightExponent (labels G x) (labels G y) :=
  rfl

theorem labelForm_comm (x y : Λ) : labelForm G x y = labelForm G y x := by
  rw [labelForm_apply, labelForm_apply, Canon.CartanDatum.weightExponent_comm]

/-- The labels of a simple root are a column of the Cartan matrix. -/
theorem labels_root (i : I) :
    labels G (G.root i) = G.cartan.toOther.weightLattice.rootHom (Finsupp.single i 1) := by
  funext j
  rw [Canon.RootDatum.rootHom_single]
  simp [labels, G.coroot_root, Canon.CartanDatum.weightLattice]

theorem labelForm_root (x : Λ) (i : I) : labelForm G x (G.root i) =
    (G.cartan.toOther.weightDenominator : ℤ) * G.rootPairing i x := by
  classical
  rw [labelForm_apply, labels_root,
    (G.cartan.isFiniteType_toOther G.isFiniteType).gcd_mul_weightExponent_root]
  rfl

/-- The pairing of the labels of a weight with the sum of the positive roots is the pairing of the
weight with the coweight of the pivotal element. -/
theorem weightPairing_labels_twoRho (x : Λ) :
    G.cartan.toOther.weightPairing (labels G x) G.cartan.toOther.twoRho = G.twoRhoCoweight x := by
  rw [G.cartan.twoRho_toOther G.isFiniteType, G.twoRhoCoweight_apply,
    Canon.CartanDatum.weightPairing, Finsupp.linearCombination_apply,
    Finsupp.sum_fintype _ _ (by simp)]
  rfl

variable {G} {k : Type u} [Field k] {s ζ : kˣ}

/-- At a parameter `ζ` that is not a root of unity, with a root `s` of `ζ` for the values of the
invariant form, the scalar of a positive curl on a simple representation is its twist eigenvalue:
the twist is that of the trivial signs, and the greatest weight of the representation is the one
with a nonzero vector killed by the raising operators. -/
theorem simpleTwistEigenvalue_eq_curlScalar (hζ : ∀ n : ℕ, n ≠ 0 → ζ ^ n ≠ 1)
    (hs : s ^ (G.cartan.toOther.weightDenominator : ℤ) = ζ) (h2 : (2 : k) ≠ 0)
    (X : FreeLusztigRep G k ζ) (hX : Function.Bijective fun c : k => c • 𝟙 X) {x : Λ}
    {v : X.obj.V} (hv : v ∈ X.obj.weight x) (hv0 : v ≠ 0)
    (hE : ∀ i, X.obj.ρ (RestrictedUq.E G.latticeDatum k ζ i 1) v = 0) :
    letI := FreeLusztigRep.braidedCategory hζ
      (ReductiveDatum.isBraidingForm_zpow hs (labelForm_root G) (labelForm_comm G))
    simpleTwistEigenvalue k ⟨FreeLusztigRep.twist 0 fun _ => rfl,
        FreeLusztigRep.isRibbon_twist_braidedCategory_zpow hζ hs (labelForm_comm G)
          (labelForm_root G) 0 (fun _ => rfl) h2⟩ X hX =
      Canon.LusztigSpecialisation.curlScalar G.cartan.toOther s ζ (labels G x) := by
  let _ := FreeLusztigRep.braidedCategory hζ
    (ReductiveDatum.isBraidingForm_zpow hs (labelForm_root G) (labelForm_comm G))
  have h1 : ∀ θ : {θ : 𝟭 (FreeLusztigRep G k ζ) ≅ 𝟭 _ // TensorCat.IsRibbon θ},
      simpleTwistEigenvalue k θ X hX • v = (θ.1.hom.app X).hom.1 v := fun θ =>
    congrArg (fun f : X ⟶ X => f.hom.1 v) ((Equiv.ofBijective _ hX).apply_symm_apply _)
  have h3 := FreeLusztigRep.twist_braidedCategory_hom_app_apply hζ
    (ReductiveDatum.isBraidingForm_zpow hs (labelForm_root G) (labelForm_comm G)) 0
    (fun _ => rfl) X hv hE
  refine smul_left_injective k hv0
    ((h1 _).trans (h3.trans (congrArg (fun u : kˣ => (u : k) • v) ?_)))
  rw [ReductiveDatum.pivotUnit, weightSign, AddMonoidHom.zero_apply, ZMod.val_zero, pow_zero,
    one_mul, mul_comm, labelForm_apply, ← weightPairing_labels_twoRho]
  rfl

end Published3.Links.CurlScalar
