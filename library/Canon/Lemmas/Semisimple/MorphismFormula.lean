import Canon.Lemmas.Semisimple.Split

/-!
# Dimensions of morphism spaces of finite direct sums of split simple objects

Let `C` be a linear category over a field `k` and `X : I → C` a Hom-orthogonal family of nonzero
objects all of whose endomorphisms are scalars. For an object `Z` with a finite direct sum
decomposition `D` into members of the family:

* `Decomposition.homEquiv`, `Decomposition.finrank_hom_eq_sum`: morphisms out of `Z` are the
  families of morphisms out of the summands;
* `Decomposition.finrank_hom_to`, `Decomposition.finrank_hom_comm`: the dimension of `Z ⟶ X i`
  is the number of summands of type `i`, which is also the dimension of `X i ⟶ Z`;
* `Decomposition.exists_retract_of_finrank_ne_zero`: if there is a non-zero morphism
  `X i ⟶ Z`, then `X i` is a retract of `Z`;
* `Decomposition.finrank_hom_eq_sum_mul`: the morphism formula
  `dim (Z ⟶ B) = ∑ i, dim (Z ⟶ X i) * dim (X i ⟶ B)`;
* `Decomposition.finrank_hom_symm`: `dim (Z ⟶ B) = dim (B ⟶ Z)` for two decomposed objects.
-/

namespace CategoryTheory.Semisimple

open Module

universe v u w

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
variable {I : Type w} {X : I → C} {Z : C}

namespace Decomposition

/-- Morphisms out of a decomposed object are the families of morphisms out of its summands,
as a linear equivalence. -/
def homEquiv (D : Decomposition X Z) (B : C) : (Z ⟶ B) ≃ₗ[k] (∀ j, X (D.idx j) ⟶ B) where
  toFun f j := D.ι j ≫ f
  map_add' f g := by
    funext j
    exact Preadditive.comp_add _ _ _ _ _ _
  map_smul' r f := by
    funext j
    exact Linear.comp_smul _ _ _ _ _ _
  invFun g := ∑ j, D.π j ≫ g j
  left_inv f := D.total_comp f
  right_inv g := by
    funext j
    change D.ι j ≫ ∑ j', D.π j' ≫ g j' = g j
    rw [Preadditive.comp_sum, Finset.sum_eq_single j]
    · rw [← Category.assoc, D.ι_π, Category.id_comp]
    · intro j' _ hj'
      rw [← Category.assoc, D.ι_π_ne j j' (Ne.symm hj'), Limits.zero_comp]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- The dimension of the space of morphisms out of a decomposed object is the sum of the
dimensions of the spaces of morphisms out of its summands. -/
theorem finrank_hom_eq_sum (D : Decomposition X Z) (B : C) [∀ i, Module.Finite k (X i ⟶ B)] :
    finrank k (Z ⟶ B) = ∑ j, finrank k (X (D.idx j) ⟶ B) := by
  rw [(D.homEquiv (k := k) B).finrank_eq, finrank_pi_fintype]

/-- The dimension of `Z ⟶ X i` is the number of summands of type `i` in a decomposition
of `Z`. -/
theorem finrank_hom_to [DecidableEq I] (D : Decomposition X Z) (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) (h0 : ∀ i, 𝟙 (X i) ≠ 0) (i : I) :
    finrank k (Z ⟶ X i) = Fintype.card {j : Fin D.n // D.idx j = i} := by
  have hfin : ∀ i' : I, Module.Finite k (X i' ⟶ X i) := fun i' => by
    by_cases h : i' = i
    · subst h
      refine Module.Finite.of_surjective (LinearMap.toSpanSingleton k _ (𝟙 (X i'))) fun f => ?_
      obtain ⟨c, rfl⟩ := hs i' f
      exact ⟨c, rfl⟩
    · have := o h
      infer_instance
  rw [D.finrank_hom_eq_sum, Fintype.card_subtype, Finset.card_filter]
  exact Finset.sum_congr rfl fun j _ => finrank_hom_family o hs h0 (D.idx j) i

/-- A member of the family occurs in a decomposed object with the same multiplicity whether
counted by morphisms to it or from it. -/
theorem finrank_hom_comm (D : Decomposition X Z) (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) (h0 : ∀ i, 𝟙 (X i) ≠ 0) (i : I) :
    finrank k (Z ⟶ X i) = finrank k (X i ⟶ Z) := by
  classical
  rw [D.finrank_hom_to o hs h0 i, D.finrank_hom o hs h0 i]

/-- If the space of morphisms from a member `X i` of the family to a decomposed object `Z` is
not zero, then `X i` is a retract of `Z`. -/
theorem exists_retract_of_finrank_ne_zero (D : Decomposition X Z) (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) (h0 : ∀ i, 𝟙 (X i) ≠ 0) {i : I}
    (h : finrank k (X i ⟶ Z) ≠ 0) : ∃ (s : X i ⟶ Z) (r : Z ⟶ X i), s ≫ r = 𝟙 (X i) := by
  classical
  rw [D.finrank_hom o hs h0 i] at h
  obtain ⟨t⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero h)
  exact ⟨D.incl i t, D.proj i t, by rw [D.incl_proj, if_pos rfl]⟩

/-- **The morphism formula.** The dimension of the space of morphisms from a decomposed object
`Z` to `B` is the sum over the family of the products of the dimensions of `Z ⟶ X i` and of
`X i ⟶ B`. -/
theorem finrank_hom_eq_sum_mul [Fintype I] (D : Decomposition X Z) (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) (h0 : ∀ i, 𝟙 (X i) ≠ 0) (B : C)
    [∀ i, Module.Finite k (X i ⟶ B)] :
    finrank k (Z ⟶ B) = ∑ i, finrank k (Z ⟶ X i) * finrank k (X i ⟶ B) := by
  rw [D.finrank_hom_eq_sum, D.sum_idx o hs h0 fun i => finrank k (X i ⟶ B)]
  exact Finset.sum_congr rfl fun i _ => by rw [D.finrank_hom_comm o hs h0 i, smul_eq_mul]

/-- The spaces of morphisms between two decomposed objects, in the two directions, have the
same dimension. -/
theorem finrank_hom_symm {B : C} (D : Decomposition X Z) (E : Decomposition X B)
    (o : HomOrthogonal X) (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    (h0 : ∀ i, 𝟙 (X i) ≠ 0) : finrank k (Z ⟶ B) = finrank k (B ⟶ Z) := by
  classical
  have hB : ∀ i, Module.Finite k (X i ⟶ B) := E.finite_hom o hs h0
  have hZ : ∀ i, Module.Finite k (X i ⟶ Z) := D.finite_hom o hs h0
  rw [D.finrank_hom_eq_sum, E.finrank_hom_eq_sum,
    Finset.sum_congr rfl fun j _ => E.finrank_hom o hs h0 (D.idx j),
    Finset.sum_congr rfl fun j _ => D.finrank_hom o hs h0 (E.idx j)]
  simp_rw [Fintype.card_subtype, Finset.card_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ =>
    if_congr eq_comm rfl rfl

end Decomposition

end CategoryTheory.Semisimple
