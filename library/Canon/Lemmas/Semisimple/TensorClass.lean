import Canon.Lemmas.Semisimple.Fusion

/-!
# Multiplicity functions of tensor products

Let `C` be a monoidal linear category over a field `k` and `V : I → C` a finite family of
objects.  The multiplicity function of an object `X` is `j ↦ finrank k (V j ⟶ X)`.  As in the
other files of this folder no class of semisimple categories is used; the lemmas take as a
hypothesis the *morphism formula*

`finrank k (A ⟶ B) = ∑ i, finrank k (A ⟶ V i) * finrank k (V i ⟶ B)`,

which holds when `A` is a finite biproduct of members of `V` and
`finrank k (V i ⟶ V j) = if i = j then 1 else 0`.

## Main results

* `CategoryTheory.Semisimple.finrank_hom_eq_sum_mul_of_iso_biproduct`,
  `finrank_hom_eq_sum_mul_of_iso_biproduct_simple`: the morphism formula.
* `CategoryTheory.Semisimple.finrank_hom_tensor_eq_sum`: the multiplicity function of `X ⊗ Y`
  is the product of those of `X` and `Y` for the structure constants
  `finrank k (V j ⟶ V a ⊗ V b)`.
* `CategoryTheory.Semisimple.finrank_hom_biproduct_eq_sum`: the multiplicity function of a
  finite biproduct is the sum of those of the summands.
* `CategoryTheory.Semisimple.finrank_hom_of_iso_self`: the multiplicity function of a member of
  the family.
-/

open CategoryTheory CategoryTheory.Limits Module MonoidalCategory

universe w v u

namespace CategoryTheory.Semisimple

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

section Biproduct

variable {ι : Type w} [Fintype ι] (S : ι → C) [HasBiproduct S]

/-- The dimension of the space of morphisms into a finite biproduct is the sum of the
dimensions of the spaces of morphisms into the summands. -/
theorem finrank_hom_biproduct_eq_sum (W : C) [∀ i, Module.Finite k (W ⟶ S i)] :
    finrank k (W ⟶ ⨁ S) = ∑ i, finrank k (W ⟶ S i) := by
  let e : (W ⟶ ⨁ S) ≃ₗ[k] (∀ i, W ⟶ S i) :=
    { toFun := fun f i => f ≫ biproduct.π S i
      invFun := fun g => biproduct.lift g
      map_add' := fun f g => by ext i; simp
      map_smul' := fun r f => by ext i; simp
      left_inv := fun f => by ext; simp
      right_inv := fun g => by ext i; simp }
  rw [e.finrank_eq, finrank_pi_fintype]

/-- The dimension of the space of morphisms out of a finite biproduct is the sum of the
dimensions of the spaces of morphisms out of the summands. -/
theorem finrank_biproduct_hom_eq_sum (W : C) [∀ i, Module.Finite k (S i ⟶ W)] :
    finrank k (⨁ S ⟶ W) = ∑ i, finrank k (S i ⟶ W) := by
  let e : (⨁ S ⟶ W) ≃ₗ[k] (∀ i, S i ⟶ W) :=
    { toFun := fun f i => biproduct.ι S i ≫ f
      invFun := fun g => biproduct.desc g
      map_add' := fun f g => by ext i; simp
      map_smul' := fun r f => by ext i; simp
      left_inv := fun f => by ext; simp
      right_inv := fun g => by ext i; simp }
  rw [e.finrank_eq, finrank_pi_fintype]

end Biproduct

section MorphismFormula

variable {I : Type*} [Fintype I] (V : I → C)

/-- **The morphism formula.** Let `V` be a family of objects with
`finrank k (V i ⟶ V j) = if i = j then 1 else 0`, and let `A` be isomorphic to a finite biproduct
of members of `V`.  Then the dimension of `A ⟶ B` is
`∑ i, finrank k (A ⟶ V i) * finrank k (V i ⟶ B)`. -/
theorem finrank_hom_eq_sum_mul_of_iso_biproduct [DecidableEq I]
    [∀ X Y : C, Module.Finite k (X ⟶ Y)]
    (hV : ∀ i j, finrank k (V i ⟶ V j) = if i = j then 1 else 0)
    {ι : Type w} [Fintype ι] (f : ι → I) [HasBiproduct fun a => V (f a)] {A : C}
    (e : A ≅ ⨁ fun a => V (f a)) (B : C) :
    finrank k (A ⟶ B) = ∑ i, finrank k (A ⟶ V i) * finrank k (V i ⟶ B) := by
  have h1 : ∀ Z : C, finrank k (A ⟶ Z) = ∑ a, finrank k (V (f a) ⟶ Z) := fun Z => by
    rw [(Linear.homCongr k e (Iso.refl Z)).finrank_eq, finrank_biproduct_hom_eq_sum]
  rw [h1 B]
  simp_rw [h1 (V _), hV, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp

/-- The morphism formula for a family `rep` of pairwise non-isomorphic simple objects containing
every simple object up to isomorphism, over an algebraically closed field: if `A` is isomorphic
to a finite biproduct of simple objects, then the dimension of `A ⟶ B` is
`∑ w, finrank k (A ⟶ rep w) * finrank k (rep w ⟶ B)`. -/
theorem finrank_hom_eq_sum_mul_of_iso_biproduct_simple [IsAlgClosed k] [HasKernels C]
    [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
    (rep : I → C) [∀ w, Simple (rep w)]
    (hcomplete : ∀ X : C, Simple X → ∃ w, Nonempty (X ≅ rep w))
    (hirred : ∀ w w', Nonempty (rep w ≅ rep w') → w = w')
    {ι : Type} [Fintype ι] {S : ι → C} [HasBiproduct S] [∀ i, Simple (S i)] {A : C}
    (e : A ≅ ⨁ S) (B : C) :
    finrank k (A ⟶ B) = ∑ w, finrank k (A ⟶ rep w) * finrank k (rep w ⟶ B) := by
  classical
  choose w hw using fun i => hcomplete (S i) inferInstance
  have hmult : ∀ v, finrank k (A ⟶ rep v) = (Finset.univ.filter fun i => w i = v).card := by
    intro v
    rw [finrank_hom_of_iso_biproduct' e]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j⟩
      exact hirred _ _ ⟨(hw i).some.symm ≪≫ j.symm⟩
    · rintro rfl
      exact ⟨(hw i).some.symm⟩
  calc finrank k (A ⟶ B) = ∑ i, finrank k (S i ⟶ B) := by
        rw [(Linear.homCongr k e (Iso.refl B)).finrank_eq, finrank_biproduct_hom_eq_sum]
    _ = ∑ i, finrank k (rep (w i) ⟶ B) :=
        Finset.sum_congr rfl fun i _ =>
          (Linear.homCongr k (hw i).some (Iso.refl B)).finrank_eq
    _ = ∑ v, ∑ i ∈ Finset.univ.filter (fun i => w i = v), finrank k (rep v ⟶ B) :=
        (Finset.sum_fiberwise' Finset.univ w fun v => finrank k (rep v ⟶ B)).symm
    _ = ∑ v, finrank k (A ⟶ rep v) * finrank k (rep v ⟶ B) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_const, hmult, smul_eq_mul]

omit [Fintype I] in
/-- The multiplicity function of an object isomorphic to a member `V i₀` of a family with
`finrank k (V i ⟶ V j) = if i = j then 1 else 0` is the indicator function of `i₀`. -/
theorem finrank_hom_of_iso_self [DecidableEq I]
    (hV : ∀ i j, finrank k (V i ⟶ V j) = if i = j then 1 else 0) {X : C} {i₀ : I}
    (e : X ≅ V i₀) (j : I) :
    finrank k (V j ⟶ X) = (Pi.single i₀ 1 : I → ℕ) j := by
  rw [(Linear.homCongr k (Iso.refl (V j)) e).finrank_eq, hV, Pi.single_apply]

end MorphismFormula

section Tensor

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
variable {I : Type*} [Fintype I] (V : I → C)

/-- **Multiplicities in a tensor product.** Assume the morphism formula
`finrank k (A ⟶ B) = ∑ i, finrank k (A ⟶ V i) * finrank k (V i ⟶ B)` for all `A` and `B`.  If
`X` has a right dual and every `V b` has a left dual, then the dimension of `V j ⟶ X ⊗ Y` is the
sum over `a` and `b` of the product of the dimensions of `V a ⟶ X`, of `V b ⟶ Y` and of
`V j ⟶ V a ⊗ V b`. -/
theorem finrank_hom_tensor_eq_sum
    (hH : ∀ A B : C, finrank k (A ⟶ B) = ∑ i, finrank k (A ⟶ V i) * finrank k (V i ⟶ B))
    (X Y : C) [HasRightDual X] [∀ b, HasLeftDual (V b)] (j : I) :
    finrank k (V j ⟶ X ⊗ Y)
      = ∑ a, ∑ b, finrank k (V a ⟶ X) * finrank k (V b ⟶ Y) * finrank k (V j ⟶ V a ⊗ V b) := by
  have h1 : ∀ Z : C, finrank k (Xᘁ ⊗ V j ⟶ Z) = finrank k (V j ⟶ X ⊗ Z) := fun Z =>
    (tensorLeftHomLinearEquiv (k := k) (V j) X Xᘁ Z).finrank_eq
  have h2 : ∀ (b : I) (Z : C),
      finrank k (V j ⊗ (ᘁ(V b) : C) ⟶ Z) = finrank k (V j ⟶ Z ⊗ V b) := fun b Z =>
    (tensorRightHomLinearEquiv (k := k) (V j) (ᘁ(V b)) (V b) Z).finrank_eq
  rw [← h1 Y, hH (Xᘁ ⊗ V j) Y, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [h1 (V b), ← h2 b X, hH (V j ⊗ (ᘁ(V b) : C)) X, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [h2 b (V a)]
  ring

end Tensor

end CategoryTheory.Semisimple
