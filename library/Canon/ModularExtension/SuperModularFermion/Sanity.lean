import Canon.ModularExtension.SuperModularFermion
import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Basic.Sanity
import Canon.Lemmas.DrinfeldCenter.PointedBoson
import Canon.Lemmas.ModularExtension.Basic
import Canon.Lemmas.ModularExtension.FermionTwist
import Canon.Lemmas.ModularExtension.VecG
import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.TensorCat.PointedVecG
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.Lemmas.TensorCat.SubcategoryModular

/-!
# Tests for super-modular categories and their fermion

The notion agrees with `TensorCat.IsSuperModular`, which does not name the fermion. In a
super-modular category the fermion is transparent, its braiding with itself is `-𝟙`, its tensor
square is the unit object, it is not the unit object, and its dimension is `1`; the Müger
centre has two classes of simple objects; the unit object is not a fermion; the pre-modular
structure is unique and is not the identity.

Examples: super vector spaces, with the odd line as the fermion, and their product with the
toric code, which is larger than its Müger centre. Non-examples: the toric code, which has a
fermion that is not transparent; graded vector spaces with trivial braiding; the product of
super vector spaces with the representations of the group with two elements, which has a
transparent fermion and a Müger centre with four classes of simple objects; all unitary modular
categories.
-/

namespace TensorCat.SuperModularFermionSanity

open CategoryTheory MonoidalCategory VecG groupCohomology

universe v u

section General

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [RightRigidCategory B] [IsFusion ℂ B] [DaggerCategory B]
  [IsUnitaryBraidedFusion B] {θ : 𝟭 B ≅ 𝟭 B}

/-- Property. The notion agrees with `TensorCat.IsSuperModular`, which does not name the
fermion: a unitary pre-modular category whose Müger centre is braided equivalent to the category
of super vector spaces has a transparent fermion. -/
theorem isSuperModularCategory_iff : IsSuperModularCategory B θ ↔ IsSuperModular B θ := by
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  obtain ⟨X, hX, -, ⟨e⟩, -, ht, -⟩ := h.exists_fermion_twistScalar
  exact ⟨X, ⟨(exists_exactPairing_isIso_iff X).2 ⟨X, ⟨e⟩, ⟨e⟩⟩, ht⟩, hX⟩

/-- Property. A super-modular category has a fermion in its Müger centre whose braiding with
itself is `-𝟙`, whose tensor square is the unit object, which is not isomorphic to the unit
object, and whose dimension is `1`. -/
theorem exists_isFermion (h : IsSuperModularCategory B θ) :
    ∃ f : B, IsFermion θ f ∧ mugerCenter B f ∧ (β_ f f).hom = -𝟙 (f ⊗ f) ∧
      Nonempty (f ⊗ f ≅ 𝟙_ B) ∧ ¬ Nonempty (f ≅ 𝟙_ B) ∧ ribbonScalarDim ℂ θ f = 1 := by
  obtain ⟨X, hX, hβ, ⟨e⟩, hne, ht, hd⟩ := h.1.exists_fermion_twistScalar
  exact ⟨X, ⟨(exists_exactPairing_isIso_iff X).2 ⟨X, ⟨e⟩, ⟨e⟩⟩, ht⟩, hX, hβ, ⟨e⟩, hne, hd⟩

/-- Property. The Müger centre of a super-modular category has exactly two classes of simple
objects: those of the unit object and of the fermion. -/
theorem rank_mugerCenter (h : IsSuperModularCategory B θ) :
    rank (mugerCenter B).FullSubcategory = 2 :=
  h.1.rank_mugerCenter

/-- Property. The unit object of a super-modular category is not a fermion: its twist is `1`. -/
theorem not_isFermion_tensorUnit (h : IsSuperModularCategory B θ) : ¬ IsFermion θ (𝟙_ B) := by
  intro hf
  have h1 : twistScalar ℂ θ (𝟙_ B) = 1 := by
    have hb : Function.Bijective (algebraMap ℂ (End (𝟙_ B))) := IsFusion.unit_end
    have h2 := twistScalar_smul_id ℂ θ hb
    rw [h.1.twist_app_tensorUnit] at h2
    have h3 : algebraMap ℂ (End (𝟙_ B)) (twistScalar ℂ θ (𝟙_ B)) = algebraMap ℂ (End (𝟙_ B)) 1 := by
      rw [map_one, Algebra.algebraMap_eq_smul_one]
      exact h2
    exact hb.1 h3
  rw [hf.2] at h1
  norm_num at h1

/-- Property. The identity is never the pre-modular structure of a super-modular category. -/
theorem not_isSuperModularCategory_refl : ¬ IsSuperModularCategory B (Iso.refl (𝟭 B)) :=
  fun h => IsSuperModular.ne_refl h.1

/-- Property. The pre-modular structure is no choice: at most one automorphism of the identity
functor makes a unitary braided fusion category super-modular. -/
theorem eq_of_isSuperModularCategory {θ' : 𝟭 B ≅ 𝟭 B} (h : IsSuperModularCategory B θ)
    (h' : IsSuperModularCategory B θ') : θ = θ' :=
  h.1.eq_of_isSuperModular h'.1

end General

section Modular

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [RightRigidCategory B] [IsFusion ℂ B] [DaggerCategory B]
  [IsUnitaryModular B]

/-- Example. No unitary modular category is super-modular: its Müger centre is trivial. -/
theorem not_isSuperModularCategory_of_isUnitaryModular (θ : 𝟭 B ≅ 𝟭 B) :
    ¬ IsSuperModularCategory B θ :=
  fun h => h.1.not_hasTrivialMugerCenter IsUnitaryModular.hasTrivialMugerCenter

end Modular

section Models

/-- Example. In the pointed model of super vector spaces, with the twist of positive dimensions,
the odd line is a fermion: it is invertible, and its twist is `-1`. -/
theorem isFermion_sVec_single :
    IsFermion (VecG.twist (sVecCocycle ℂ))
      (single ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))
        (Multiplicative.ofAdd (1 : ZMod 2))) := by
  refine ⟨(exists_exactPairing_isIso_iff _).2 ⟨single ℂ _ (Multiplicative.ofAdd (1 : ZMod 2))⁻¹,
    ⟨VecG.monoIso (Equiv.prodPUnit PUnit) (fun _ => (mul_inv_cancel _).symm) (fun _ => 1)⟩,
    ⟨VecG.monoIso (Equiv.prodPUnit PUnit) (fun _ => (inv_mul_cancel _).symm) (fun _ => 1)⟩⟩, ?_⟩
  rw [VecG.twistScalar_twist_single, sVecCocycle_braid]
  change ((zsign ℂ (1 * 1) : ℂˣ) : ℂ) = -1
  rw [mul_one, zsign_one]
  rfl

/-- Example. Super vector spaces, in their pointed model with the twist of positive dimensions,
are super-modular: the Müger centre is the whole category, and the odd line is the fermion. -/
theorem isSuperModularCategory_sVec :
    IsSuperModularCategory (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ)))
      (VecG.twist (sVecCocycle ℂ)) :=
  ⟨VecG.isSuperModular_sVec, _, isFermion_sVec_single, by rw [mugerCenter_sVec]; trivial⟩

/-- Example. The product of super vector spaces and the toric code, with the twist of positive
dimensions, is super-modular; it is strictly larger than its Müger centre, since the line of
degree `(0, 1, 0)` is not transparent. -/
theorem isSuperModularCategory_sVecToric :
    IsSuperModularCategory (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecToricCocycle ℂ)))
        (VecG.twist (sVecToricCocycle ℂ)) ∧
      ¬ mugerCenter (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecToricCocycle ℂ)))
        (single ℂ _ (Multiplicative.ofAdd ((0, 1, 0) : ZMod 2 × ZMod 2 × ZMod 2))) :=
  ⟨isSuperModularCategory_iff.2 VecG.isSuperModular_sVecToric,
    not_mugerCenter_sVecToric_single ℂ two_ne_zero⟩

/-- Example. A fermion does not make a category super-modular: in the toric code, a unitary
modular category, the line of degree `(1, 1)` is a fermion for the twist of positive
dimensions, it is not transparent, and the toric code is not super-modular, whatever the
ribbon structure. -/
theorem not_isSuperModularCategory_toric :
    IsFermion (VecG.twist (toricCocycle ℂ))
        (single ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))
          (Multiplicative.ofAdd ((1, 1) : ZMod 2 × ZMod 2))) ∧
      ¬ mugerCenter (VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ)))
        (single ℂ _ (Multiplicative.ofAdd ((1, 1) : ZMod 2 × ZMod 2))) ∧
      ∀ θ, ¬ IsSuperModularCategory
        (VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))) θ := by
  refine ⟨⟨?_, ?_⟩, ?_, fun θ h => VecG.not_isSuperModular_toric θ h.1⟩
  · exact (exists_exactPairing_isIso_iff _).2
      ⟨single ℂ _ (Multiplicative.ofAdd ((1, 1) : ZMod 2 × ZMod 2))⁻¹,
        ⟨VecG.monoIso (Equiv.prodPUnit PUnit) (fun _ => (mul_inv_cancel _).symm) (fun _ => 1)⟩,
        ⟨VecG.monoIso (Equiv.prodPUnit PUnit) (fun _ => (inv_mul_cancel _).symm) (fun _ => 1)⟩⟩
  · rw [VecG.twistScalar_twist_single, toricCocycle_braid_self, toAdd_ofAdd, if_pos rfl]
    rfl
  · intro h
    have h1 := toricCocycle_nondegenerate (k := ℂ) two_ne_zero
      (Multiplicative.ofAdd ((1, 1) : ZMod 2 × ZMod 2))
      (fun g => (VecG.mugerCenter_iff _).1 h PUnit.unit g)
    exact absurd (congrArg (fun p : Multiplicative (ZMod 2 × ZMod 2) => p.toAdd.1) h1)
      (by decide)

/-- Example. Graded vector spaces on the group with two elements with trivial braiding are not
super-modular: every object is transparent, but there is no fermion. -/
theorem not_isSuperModularCategory_trivialBraiding
    (θ : 𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle
      (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))) ≅ 𝟭 _) :
    ¬ IsSuperModularCategory (VecG ℂ (mulAbelianCocycles₃.toCocycle
      (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))) θ :=
  fun h => VecG.not_isSuperModular_one θ h.1

/-- Example. A transparent fermion does not make a category super-modular: the product of super
vector spaces and the representations of the group with two elements has one, for its twist of
positive dimensions, but its Müger centre has four classes of simple objects, and the product
is not super-modular for any ribbon structure. -/
theorem not_isSuperModularCategory_sVecRep :
    (∃ f : VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecRepCocycle ℂ)),
        IsFermion (VecG.twist (sVecRepCocycle ℂ)) f ∧ mugerCenter _ f) ∧
      ∀ θ, ¬ IsSuperModularCategory
        (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecRepCocycle ℂ))) θ := by
  refine ⟨⟨single ℂ _ (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2)), ⟨?_, ?_⟩, ?_⟩,
    fun θ h => VecG.not_isSuperModular_sVecRep θ h.1⟩
  · exact (exists_exactPairing_isIso_iff _).2
      ⟨single ℂ _ (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2))⁻¹,
        ⟨VecG.monoIso (Equiv.prodPUnit PUnit) (fun _ => (mul_inv_cancel _).symm) (fun _ => 1)⟩,
        ⟨VecG.monoIso (Equiv.prodPUnit PUnit) (fun _ => (inv_mul_cancel _).symm) (fun _ => 1)⟩⟩
  · rw [VecG.twistScalar_twist_single, sVecRepCocycle_braid]
    change ((zsign ℂ ((1 : ZMod 2) * 1) : ℂˣ) : ℂ) = -1
    rw [mul_one, zsign_one]
    rfl
  · rw [mugerCenter_sVecRep]
    trivial

end Models

end TensorCat.SuperModularFermionSanity
