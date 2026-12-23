import Canon.Other.Proofs.Manifold.FirstHomology

/-!
# Classes of curves on the boundary of a manifold

A slope is a primitive class on the boundary torus of a 3-manifold up to inversion; it is the
class of a simple closed curve, which is determined up to sign.
-/

noncomputable section

namespace Canon.CharacterVariety

/-- An element of a group is a primitive class when it is nontrivial and is no proper power.


-/
def IsPrimitiveClass {A : Type*} [Group A] (a : A) : Prop :=
  a ≠ 1 ∧ ∀ (b : A) (n : ℤ), b ^ n = a → n = 1 ∨ n = -1

/-- A subset `C` of a space is a simple closed curve of class `a` up to sign: it is the image
of an embedded circle whose class, moved to the base point along some path, is `a` or `a⁻¹`.


-/
def HasClassUpToSign {T : Type*} [TopologicalSpace T] {x₀ : T} (C : Set T)
    (a : FundamentalGroup T x₀) : Prop :=
  ∃ c : C(Circle, T), Topology.IsEmbedding c ∧ Set.range c = C ∧ ∃ γ : Path x₀ (c 1),
    (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm (curveClass c) = a ∨
      (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm (curveClass c) = a⁻¹

end Canon.CharacterVariety
