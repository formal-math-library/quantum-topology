import Canon.Other.Proofs.Category.GradedProjective.Pairing
import Mathlib.Algebra.Module.Submodule.Bilinear

/-!
# The tensor product of graded algebras and outer tensor products of projectives

The tensor product of two graded algebras is graded by the sum of the degrees, and the outer
tensor product of projective modules is induction along the identity of `A ⊗ B`.
-/

noncomputable section

namespace Canon

open TensorProduct

variable {k A B : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  (𝒜 : ℤ → Submodule k A) (ℬ : ℤ → Submodule k B)

/-- The part of degree `n` of `A ⊗ B`: the span of the `a ⊗ b` with `a` of degree `i` and `b` of
degree `n - i`. -/
def tensorPiece (n : ℤ) : Submodule k (A ⊗[k] B) :=
  ⨆ i, Submodule.map₂ (TensorProduct.mk k A B) (𝒜 i) (ℬ (n - i))

variable {𝒜 ℬ}

lemma tmul_mem_tensorPiece ⦃i j : ℤ⦄ ⦃a : A⦄ ⦃b : B⦄ (ha : a ∈ 𝒜 i) (hb : b ∈ ℬ j) :
    a ⊗ₜ b ∈ tensorPiece 𝒜 ℬ (i + j) :=
  Submodule.mem_iSup_of_mem i
    (Submodule.apply_mem_map₂ (TensorProduct.mk k A B) ha (by rwa [add_sub_cancel_left]))

lemma tensorPiece_le {n : ℤ} {S : Submodule k (A ⊗[k] B)}
    (h : ∀ ⦃i a b⦄, a ∈ 𝒜 i → b ∈ ℬ (n - i) → a ⊗ₜ b ∈ S) : tensorPiece 𝒜 ℬ n ≤ S :=
  iSup_le fun _ => Submodule.map₂_le.2 fun _ ha _ hb => h ha hb

variable (𝒜 ℬ) [SetLike.GradedMonoid 𝒜] [SetLike.GradedMonoid ℬ]

instance : SetLike.GradedMonoid (tensorPiece 𝒜 ℬ) where
  one_mem := by
    rw [Algebra.TensorProduct.one_def, ← add_zero (0 : ℤ)]
    exact tmul_mem_tensorPiece (SetLike.GradedOne.one_mem (A := 𝒜))
      (SetLike.GradedOne.one_mem (A := ℬ))
  mul_mem m n x y hx hy := by
    suffices hle : tensorPiece 𝒜 ℬ m ≤
        (tensorPiece 𝒜 ℬ (m + n)).comap ((LinearMap.mul k _).flip y) from hle hx
    refine tensorPiece_le fun i a b ha hb => ?_
    suffices hle : tensorPiece 𝒜 ℬ n ≤
        (tensorPiece 𝒜 ℬ (m + n)).comap (LinearMap.mul k _ (a ⊗ₜ b)) from hle hy
    refine tensorPiece_le fun j a' b' ha' hb' => ?_
    rw [Submodule.mem_comap, LinearMap.mul_apply_apply]
    rw [Algebra.TensorProduct.tmul_mul_tmul, show m + n = i + j + (m - i + (n - j)) by ring]
    exact tmul_mem_tensorPiece (SetLike.GradedMul.mul_mem ha ha')
      (SetLike.GradedMul.mul_mem hb hb')

namespace GradedProjective

/-- The outer tensor product of Grothendieck groups, `[P] ⊗ [Q] ↦ [P ⊠ Q]`, where `P ⊠ Q` is
`P ⊗_k Q` as a module over `A ⊗ B`. -/
def K0.tensorHom : TensorProduct (LaurentPolynomial ℤ) (K0 𝒜) (K0 ℬ) →ₗ[LaurentPolynomial ℤ]
    K0 (tensorPiece 𝒜 ℬ) :=
  TensorProduct.lift <| K0.pair (NonUnitalAlgHom.id k (A ⊗[k] B))
    fun _ _ _ _ ha hb => tmul_mem_tensorPiece ha hb

@[simp] lemma K0.tensorHom_tmul (X : GradedProjective 𝒜) (Y : GradedProjective ℬ) :
    K0.tensorHom 𝒜 ℬ (K0.of X ⊗ₜ K0.of Y) =
      K0.of (pairObj (NonUnitalAlgHom.id k (A ⊗[k] B))
        (fun _ _ _ _ ha hb => tmul_mem_tensorPiece ha hb) X Y) := by
  exact (TensorProduct.lift.tmul _ _).trans (K0.pair_of _ _ X Y)

end GradedProjective

end Canon
