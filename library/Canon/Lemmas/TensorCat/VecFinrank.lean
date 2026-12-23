/-
Dimension in the category of finite-dimensional vector spaces.
-/
import Canon.Lemmas.CategoryTheory.ShortExactAdditive
import Canon.Lemmas.TensorCat.Vec
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Monoidal.Skeleton
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Dimension of finite-dimensional vector spaces as objects of a tensor category

The dimension over `k` of the objects of `FGModuleCat k` is additive on short exact
sequences, multiplicative on tensor products, equal to one on the unit object, and it
classifies the objects up to isomorphism. These are the facts that identify the Grothendieck
ring of `FGModuleCat k` with `ℤ`.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

universe u

variable {k : Type u} [Field k]

/-- The dimension is additive on short exact sequences of finite-dimensional vector
spaces. -/
theorem fgModuleCat_finrank_shortExact {S : ShortComplex (FGModuleCat.{u} k)}
    (hS : S.ShortExact) : finrank k S.X₂ = finrank k S.X₁ + finrank k S.X₃ := by
  have hf : Function.Injective S.f.hom.hom :=
    (fgModuleCat_mono_iff_injective S.f).1 hS.mono_f
  have hg : Function.Surjective S.g.hom.hom :=
    (fgModuleCat_epi_iff_surjective S.g).1 hS.epi_g
  have hex : LinearMap.range S.f.hom.hom = LinearMap.ker S.g.hom.hom :=
    (ShortComplex.moduleCat_exact_iff_range_eq_ker _).1
      (hS.exact.map (forget₂ (FGModuleCat k) (ModuleCat.{u} k)))
  have h₁ := LinearMap.finrank_range_add_finrank_ker S.g.hom.hom
  rw [LinearMap.range_eq_top.2 hg, finrank_top, ← hex, LinearMap.finrank_range_of_inj hf] at h₁
  rw [← h₁, add_comm]

/-- The dimension of a tensor product of finite-dimensional vector spaces is the product of
the dimensions. -/
theorem fgModuleCat_finrank_tensorObj (V W : FGModuleCat.{u} k) :
    finrank k ↥(V ⊗ W) = finrank k V * finrank k W :=
  Module.finrank_tensorProduct

/-- The unit object of the category of finite-dimensional vector spaces has dimension one. -/
theorem fgModuleCat_finrank_tensorUnit : finrank k ↥(𝟙_ (FGModuleCat.{u} k)) = 1 :=
  Module.finrank_self k

/-- Two finite-dimensional vector spaces are isomorphic exactly when they have the same
dimension. -/
theorem fgModuleCat_nonempty_iso_iff_finrank_eq (V W : FGModuleCat.{u} k) :
    Nonempty (V ≅ W) ↔ finrank k V = finrank k W := by
  constructor
  · rintro ⟨e⟩
    exact LinearEquiv.finrank_eq (FGModuleCat.isoToLinearEquiv e)
  · intro h
    exact ⟨(FiniteDimensional.nonempty_linearEquiv_of_finrank_eq h).some.toFGModuleCatIso⟩

variable (k) in
/-- The dimension, as a multiplicative map from the monoid of isomorphism classes of
finite-dimensional vector spaces under tensor product to the integers. -/
noncomputable def fgModuleCatFinrankHom : Skeleton (FGModuleCat.{u} k) →* ℤ where
  toFun := Quotient.lift (fun V : FGModuleCat.{u} k => (finrank k V : ℤ)) fun V W h =>
    congrArg Nat.cast ((fgModuleCat_nonempty_iso_iff_finrank_eq V W).1
      (show Nonempty (V ≅ W) from h))
  map_one' := by
    rw [Skeleton.one_eq]
    exact congrArg Nat.cast fgModuleCat_finrank_tensorUnit
  map_mul' := by
    intro x y
    induction x using Quotient.inductionOn with
    | _ V =>
      induction y using Quotient.inductionOn with
      | _ W =>
        rw [show (toSkeleton V * toSkeleton W : Skeleton (FGModuleCat.{u} k)) =
          toSkeleton (V ⊗ W) from (Skeleton.toSkeleton_tensorObj V W).symm]
        exact (congrArg Nat.cast (fgModuleCat_finrank_tensorObj V W)).trans (Nat.cast_mul _ _)

theorem fgModuleCatFinrankHom_toSkeleton (V : FGModuleCat.{u} k) :
    fgModuleCatFinrankHom k (toSkeleton V) = (finrank k V : ℤ) :=
  rfl

/-- The dimension map on isomorphism classes is additive on short exact sequences. -/
theorem fgModuleCatFinrankHom_shortExact (S : ShortComplex (FGModuleCat.{u} k))
    (hS : S.ShortExact) :
    fgModuleCatFinrankHom k (toSkeleton S.X₂) =
      fgModuleCatFinrankHom k (toSkeleton S.X₁) + fgModuleCatFinrankHom k (toSkeleton S.X₃) := by
  simp only [fgModuleCatFinrankHom_toSkeleton]
  rw [fgModuleCat_finrank_shortExact hS, Nat.cast_add]

/-- A function on finite-dimensional vector spaces that is additive on short exact sequences
is determined by its value on the ground field: its value on `V` is `finrank k V` times
that value. -/
theorem fgModuleCat_additive_eq_nsmul {A : Type*} [AddCancelCommMonoid A]
    (φ : FGModuleCat.{u} k → A)
    (hφ : ∀ S : ShortComplex (FGModuleCat.{u} k), S.ShortExact → φ S.X₂ = φ S.X₁ + φ S.X₃)
    (V : FGModuleCat.{u} k) : φ V = finrank k V • φ (FGModuleCat.of k k) := by
  have : HasFiniteBiproducts (FGModuleCat.{u} k) := HasFiniteBiproducts.of_hasFiniteProducts
  have h := AdditiveOnShortExact.map_bicone φ hφ (fgModuleCatBasisBicone V)
    (fgModuleCatBasisBiconeIsBilimit V)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h
  exact h

end TensorCat
