/-
A modular category whose unit object need not be simple is a finite direct sum of modular categories
with simple unit object.
-/
import Canon.Lemmas.TensorCat.ComponentProjection
import Canon.Lemmas.TensorCat.UnitFactor.FiniteSum
import Canon.Lemmas.TensorCat.UnitFactor.Invariance
import Canon.Lemmas.TensorCat.UnitFactor.SimpleUnit
import Canon.TensorCat.ModularCat

/-!
# Modular categories whose unit object need not be simple are direct sums

The definition `TensorCat.IsMultimodular` reads modularity factor by factor.  Over an algebraically
closed field it says that the category is the direct sum of finitely many modular categories with
simple unit object: `TensorCat.isMultimodular_iff_exists_isRibbonEquivalent`.  The summands are the
components of the factors, and the equivalence sends an object `X` to the family of the `s ⊗ X`.
-/

universe w v u

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

attribute [local instance] PiAbelian.preadditive FiniteSum.linear FiniteSum.rightRigid

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

omit [IsAlgClosed k] [BraidedCategory C] [RightRigidCategory C] in
/-- The unit object of a multifusion category is the direct sum of its factors. -/
theorem UnitFactor.exists_retracts [IsMultifusion k C] :
    ∃ (n : ℕ) (s : Fin n → UnitFactor C) (R : ∀ i, Retract ((s i).subobject : C) (𝟙_ C)),
      (∀ i j, i ≠ j → (R i).i ≫ (R j).r = 0) ∧ ∑ i, (R i).r ≫ (R i).i = 𝟙 (𝟙_ C) := by
  have := IsLocallyFinite.hasKernels k C
  have h := exists_bicone_simple k (𝟙_ C)
  have := UnitFactor.finite h
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (UnitFactor C)
  choose r hr using UnitFactor.exists_arrow_comp_eq_id h
  refine ⟨n, e.symm, fun i => ⟨(e.symm i).subobject.arrow, r (e.symm i), hr (e.symm i)⟩,
    fun i j hij => UnitFactor.arrow_comp_eq_zero_of_ne h (fun h => hij (e.symm.injective h)) _, ?_⟩
  have := Fintype.ofFinite (UnitFactor C)
  rw [← UnitFactor.finsum_comp_arrow_eq_id h r hr, finsum_eq_sum_of_fintype]
  exact Equiv.sum_comp e.symm fun s => r s ≫ s.subobject.arrow

/-- **A modular category whose unit object need not be simple is the same as a finite direct sum of
modular categories with simple unit object.**  Over an algebraically closed field, `C` with the
twist `θ` is modular in the sense of `TensorCat.IsMultimodular` exactly when there are modular
categories `D 0, …, D (n - 1)` with simple unit object, in the sense of `TensorCat.IsModular`, such
that `C` is ribbon equivalent to their direct sum: the category of families with one object of each
`D i`, in which morphisms, scalars, tensor product, braiding, duals and the twist `θ'` are taken
member by member. -/
theorem isMultimodular_iff_exists_isRibbonEquivalent (θ : 𝟭 C ≅ 𝟭 C) :
    IsMultimodular k θ ↔ ∃ (n : ℕ) (D : Fin n → ModularCat.{w, v, u} k)
      (θ' : 𝟭 (∀ i, (D i).carrier) ≅ 𝟭 (∀ i, (D i).carrier)), IsRibbonEquivalent k θ θ' ∧
        ∀ i, IsModular k (D i).twist ∧ ∀ X, θ'.hom.app X i = (D i).twist.hom.app (X i) := by
  constructor
  · intro hm
    have := hm.1
    have : MonoidalPreadditive C := hm.1.monoidalPreadditiveB
    have := IsLocallyFinite.hasFiniteBiproducts k C
    obtain ⟨n, s, R, h₀, h₁⟩ := UnitFactor.exists_retracts (k := k) (C := C)
    have hf (j : Fin n) := isFusion_component k (R j) (s j).simple
    let _ (j : Fin n) := ComponentProjection.braidedCategory (R j)
    let _ (j : Fin n) := ComponentProjection.rightRigid (R j)
    let _ (j : Fin n) := ComponentProjection.braided (R j)
    let F := ComponentProjection.family R
    have : F.Additive := ⟨fun {X Y f g} => funext fun j => ObjectProperty.hom_ext _
      (MonoidalPreadditive.whiskerLeft_add f g)⟩
    have := hm.1.monoidalLinear
    have : F.Linear k := ⟨fun f r => funext fun j => ObjectProperty.hom_ext _
      (MonoidalLinear.whiskerLeft_smul _ r f)⟩
    have : F.IsEquivalence :=
      { faithful := ComponentProjection.faithful_family R h₁
        full := ComponentProjection.full_family R h₀
        essSurj := ComponentProjection.essSurj_family R h₀ }
    have hF : PreservesTwist F θ (FiniteSum.twist fun j => ComponentProjection.twist (R j) θ) :=
      fun X => funext fun j => ComponentProjection.preservesTwist_functor (R j) θ X
    have hD := (FiniteSum.isMultimodular_twist_iff k _).1 (hm.of_preservesTwist k F hF)
    exact ⟨n, fun j =>
      { carrier := _
        twist := ComponentProjection.twist (R j) θ
        isMultimodular := (hD j).isMultimodular k }, _,
      .of_preservesTwist F (IsTensorFunctor.of_isEquivalence F) hm.2.1 hF,
      fun j => ⟨hD j, fun _ => rfl⟩⟩
  · rintro ⟨n, D, θ', h, hD⟩
    have (i : Fin n) : IsFusion k (D i).carrier := (hD i).1.1.1
    obtain rfl : θ' = FiniteSum.twist fun i => (D i).twist :=
      Iso.ext (NatTrans.ext (funext fun X => funext fun i => (hD i).2 X))
    exact h.isMultimodular_iff.2 ((FiniteSum.isMultimodular_twist_iff k _).2 fun i => (hD i).1)

end TensorCat
