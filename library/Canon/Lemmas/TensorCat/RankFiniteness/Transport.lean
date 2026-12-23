/-
Transport of braidings and twists along tensor equivalences.
-/
import Canon.Lemmas.TensorCat.Equivalence.Modular
import Mathlib.Combinatorics.Pigeonhole

/-!
# Braidings and twists pulled back along a tensor equivalence

A fully faithful monoidal functor `F : C ⥤ D` into a braided category pulls the braiding back
(Mathlib's `BraidedCategory.ofFullyFaithful`), and an automorphism `θ'` of the identity functor
of `D` back to the automorphism `X ↦ F⁻¹ (θ'_{F X})` of the identity functor of `C`.  For a
tensor equivalence the pulled back structures make `C` ribbon equivalent to `D`.  Hence the
braided categories with twists on a given tensor equivalence class are, up to ribbon
equivalence, the pairs of a braiding and a twist on one member of the class.

## Main definitions

* `TensorCat.braidedOfFullyFaithful F`: `F` is braided for the pulled back braiding.
* `TensorCat.pullbackTwist F θ'`: the pulled back automorphism of the identity functor.

## Main results

* `TensorCat.IsTensorEquivalent.exists_braided_isRibbonEquivalent`: transport of a braiding and
  a twist along a tensor equivalence.
* `TensorCat.exists_isRibbonEquivalent_of_card_le`: if one category has at most `K₁` braidings
  and, for each of them, at most `K₂` twists, then among `K₁ K₂ + 1` braided categories with
  twists that are tensor equivalent to it, two are ribbon equivalent.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u v₁ u₁ v₂ u₂

section Braiding

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
  (F : C ⥤ D) [F.Monoidal] [F.Full] [F.Faithful]

/-- A fully faithful monoidal functor to a braided category is braided for the braiding pulled
back along it. -/
@[instance_reducible]
noncomputable def braidedOfFullyFaithful :
    @Functor.Braided C _ _ (BraidedCategory.ofFullyFaithful F) D _ _ _ F :=
  letI : BraidedCategory C := BraidedCategory.ofFullyFaithful F
  { braided := fun X Y => by
      simp +instances [BraidedCategory.ofFullyFaithful, BraidedCategory.ofFaithful] }

end Braiding

section Twist

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  (F : C ⥤ D) [F.Full] [F.Faithful]

/-- The automorphism of the identity functor of the source of a fully faithful functor `F`
pulled back from an automorphism `θ'` of the identity functor of the target: its component at
`X` is the preimage of `θ'_{F X}`. -/
noncomputable def pullbackTwist (θ' : 𝟭 D ≅ 𝟭 D) : 𝟭 C ≅ 𝟭 C :=
  NatIso.ofComponents (fun X => F.preimageIso (θ'.app (F.obj X))) fun {X Y} f => by
    apply F.map_injective
    have h := θ'.hom.naturality (F.map f)
    simpa using h

/-- The functor carries the pulled back automorphism to the given one. -/
theorem map_pullbackTwist_app (θ' : 𝟭 D ≅ 𝟭 D) (X : C) :
    F.map ((pullbackTwist F θ').hom.app X) = θ'.hom.app (F.obj X) := by
  simp [pullbackTwist]

end Twist

section F1

variable (k : Type w) [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]

/-- **Transport of structure.**  A braiding and a twist pull back along a tensor equivalence:
if `C` has duals and is tensor equivalent to a ribbon category `D` with twist `θ'`, then `C` has a
braiding and a twist `θ` for which it is ribbon equivalent to `D`. -/
theorem IsTensorEquivalent.exists_braided_isRibbonEquivalent [BraidedCategory D]
    [RightRigidCategory C] [RightRigidCategory D]
    (h : IsTensorEquivalent k C D) {θ' : 𝟭 D ≅ 𝟭 D} (hθ' : IsRibbon θ') :
    ∃ (_ : BraidedCategory C) (θ : 𝟭 C ≅ 𝟭 C), IsRibbonEquivalent k θ θ' := by
  obtain ⟨F, hM, hF, hE⟩ := h
  let _ : BraidedCategory C := BraidedCategory.ofFullyFaithful F
  let _ : F.Braided := braidedOfFullyFaithful F
  have hp : PreservesTwist F (pullbackTwist F θ') θ' := map_pullbackTwist_app F θ'
  exact ⟨inferInstance, pullbackTwist F θ', IsRibbonEquivalent.of_preservesTwist F hF
    ((isRibbon_iff_of_preservesTwist F hp).2 hθ') hp⟩

end F1

/-- **Pigeonhole on the pulled back structures.**  If the category `D 0` has at most `K₁`
braidings and, for each of them, at most `K₂` twists, then among `K₁ K₂ + 1` ribbon categories,
all tensor equivalent to `D 0`, two are ribbon equivalent. -/
theorem exists_isRibbonEquivalent_of_card_le (k : Type w) [Field k] (K₁ K₂ : ℕ)
    (D : Fin (K₁ * K₂ + 1) → Type u) [∀ i, Category.{v} (D i)]
    [∀ i, Preadditive (D i)] [∀ i, Linear k (D i)] [∀ i, MonoidalCategory (D i)]
    [∀ i, BraidedCategory (D i)] [∀ i, RightRigidCategory (D i)]
    (θ : ∀ i, 𝟭 (D i) ≅ 𝟭 (D i)) (hθ : ∀ i, IsRibbon (θ i))
    (hD : ∀ i, IsTensorEquivalent k (D 0) (D i))
    (h₁ : Finite (BraidedCategory (D 0)) ∧ Nat.card (BraidedCategory (D 0)) ≤ K₁)
    (h₂ : ∀ b : BraidedCategory (D 0), {θ₀ : 𝟭 (D 0) ≅ 𝟭 (D 0) | @IsTwist _ _ _ b θ₀}.Finite ∧
      {θ₀ : 𝟭 (D 0) ≅ 𝟭 (D 0) | @IsTwist _ _ _ b θ₀}.ncard ≤ K₂) :
    ∃ i j, i ≠ j ∧ IsRibbonEquivalent k (θ i) (θ j) := by
  classical
  have key : ∀ (c : BraidedCategory (D 0)) (θc : 𝟭 (D 0) ≅ 𝟭 (D 0)) (i j : Fin (K₁ * K₂ + 1)),
      @IsRibbonEquivalent k _ (D 0) _ _ _ _ c (D i) _ _ _ _ _ _ _ θc (θ i) →
      @IsRibbonEquivalent k _ (D 0) _ _ _ _ c (D j) _ _ _ _ _ _ _ θc (θ j) →
      IsRibbonEquivalent k (θ i) (θ j) := fun c θc i j hi hj => hi.symm.trans hj
  choose b θ₀ hb using fun i => (hD i).exists_braided_isRibbonEquivalent k (hθ i)
  have := h₁.1
  have := Fintype.ofFinite (BraidedCategory (D 0))
  -- a braiding of `D 0` that is pulled back from more than `K₂` of the categories
  obtain ⟨c, hc⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (f := b) (n := K₂) (by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_right K₂ h₁.2))
  -- two of these with the same pulled back twist
  obtain ⟨i, hi, j, hj, hij, hθij⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (t := (h₂ c).1.toFinset) (f := θ₀)
    (lt_of_le_of_lt ((Set.ncard_eq_toFinset_card _ (h₂ c).1).symm.trans_le (h₂ c).2) hc)
    (fun i hi => by
      rw [Finset.mem_coe, Finset.mem_filter] at hi
      rw [Set.Finite.coe_toFinset, Set.mem_ofPred_eq, ← hi.2]
      exact (hb i).1.1)
  rw [Finset.mem_filter] at hi hj
  have h1 := hb i
  have h2 := hb j
  rw [hi.2] at h1
  rw [hj.2, ← hθij] at h2
  exact ⟨i, j, hij, key c (θ₀ i) i j h1 h2⟩

end TensorCat
