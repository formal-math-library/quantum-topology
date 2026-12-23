/-
Changing the colour of an edge by an isomorphism or by duality; the bubble sum.
-/
import Canon.Lemmas.TensorCat.Ambidexterity.TetrahedralIdentities

/-!
# Edge colours, and the bubble sum

* `PivotalCategoryB.ptrRight_unit`: the partial trace over the unit object does nothing.
* `FurtherTheory.IsTrivalentAmbidextrous.value_conj`,
  `FurtherTheory.IsTrivalentAmbidextrous.dim_eq_of_iso`: the value of an endomorphism is unchanged
  when an isomorphism of objects of `A` is inserted.
* `FurtherTheory.IsTrivalentAmbidextrous.value_rightAdjointMate`: the value of the dual of an
  endomorphism.
* `FurtherTheory.IsTrivalentAmbidextrous.bubble`: the orthonormality relation contracted along a
  third face, weighted by a function `b` that is additive on multiplicities.
-/


open CategoryTheory MonoidalCategory

universe w v u

namespace CategoryTheory

namespace PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

attribute [local instance] leftDualPairing

attribute [local instance 2000] RightRigidCategory.rightDual

/-- The right partial trace over the unit object undoes the right unitor. -/
theorem ptrRight_unit {V V' : C} (a : V ⟶ V') :
    ptrRight (𝟙_ C) ((ρ_ V).hom ≫ a ≫ (ρ_ V').inv) = a := by
  dsimp only [ptrRight]
  rw [← Pivotal.rightPartialTrace_eq_of_matesAgree (𝟙_ C) (𝟙_ C) ((𝟙_ C)ᘁ : C)
    matesAgree_id_unit]
  have hε : ε_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).hom := rfl
  have hη : η_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).inv := rfl
  dsimp only [Pivotal.rightPartialTrace]
  rw [hε, hη]
  monoidal

end PivotalCategoryB

end CategoryTheory

namespace FurtherTheory

open PivotalCategoryB

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

namespace IsTrivalentAmbidextrous

variable {A : ObjectProperty C} {d : C → k} (h : IsTrivalentAmbidextrous k A d)

include h in
/-- The function `d` is constant on isomorphism classes of objects of `A`. -/
theorem dim_eq_of_iso {U V : C} (hU : A U) (hV : A V) (e : U ≅ V) : d V = d U := by
  have e' := e.symm
  have h₁ : Nonempty (U ≅ V) := ⟨e⟩
  have h₂ : Nonempty (V ≅ U) := ⟨e'⟩
  cases h
  solve_by_elim

/-- The value is unchanged by an isomorphism of objects of `A`. -/
theorem value_conj {U V : C} (hU : A U) (hV : A V) (e : U ≅ V) (f : U ⟶ U) :
    h.value hV (e.inv ≫ f ≫ e.hom) = h.value hU f := by
  obtain ⟨a, rfl⟩ := h.exists_smul_id hU f
  have h1 : e.inv ≫ (a • 𝟙 U) ≫ e.hom = a • 𝟙 V := by simp
  rw [h1, h.value_smul_id, h.value_smul_id, h.dim_eq_of_iso hU hV e]

/-- The value of the dual of an endomorphism is the value of the endomorphism. -/
theorem value_rightAdjointMate {U : C} (hU : A U) (f : U ⟶ U) :
    h.value (by first | exact h.dual_mem U hU | (cases h; solve_by_elim))
      (rightAdjointMate f) = h.value hU f := by
  obtain ⟨a, rfl⟩ := h.exists_smul_id hU f
  have h1 : rightAdjointMate (a • 𝟙 U) = a • 𝟙 (Uᘁ) := by
    rw [← rightAdjointMate_id]
    simp only [rightAdjointMate, MonoidalLinear.smul_whiskerRight,
      MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]
  have hd : d (Uᘁ) = d U := by
    first
      | exact h.dual_eq U hU
      | exact (h.dual_eq U hU).symm
      | (cases h; solve_by_elim)
      | (cases h; symm; solve_by_elim)
  rw [h1, h.value_smul_id, h.value_smul_id, hd]

variable {h}

/-- The bubble sum: the orthonormality relation contracted along the face `(e, L, M)` and summed
over `L` and `M` with the weight `b`. -/
theorem bubble {i j e : C} (he : A e) (f₂ : e ⟶ i ⊗ j) (g₂ : i ⊗ j ⟶ e) (b : C → k)
    {μ : Type*} [Fintype μ] {ρ : Type*} [Fintype ρ] {L : ρ → C} {M : μ → C} (hM : ∀ q, A (M q))
    (F : ∀ o q, h.DualBases (hM q) (e ⊗ L o))
    (hb : ∑ o, ∑ q, b (L o) * b (M q) * (Module.finrank k (M q ⟶ e ⊗ L o) : k) = b e)
    {ν : Type*} [Fintype ν] {S : ν → C} (hS : ∀ n, A (S n))
    (D : ∀ o n, h.DualBases (hS n) (j ⊗ L o))
    (hres : ∀ o, ∑ n, d (S n) • ∑ r, (D o n).out r ≫ (D o n).into r = 𝟙 (j ⊗ L o))
    (D' : ∀ q n, h.DualBases (hM q) (i ⊗ S n)) :
    d e * ∑ o, ∑ q, b (L o) * b (M q) * ∑ t, ∑ n, d (S n) * ∑ r, ∑ s,
        h.value (hM q) (tetraComp ((F o q).into t) f₂ ((D o n).out r) ((D' q n).out s)) *
          h.value (hM q) (tetraCompMirror ((D' q n).into s) ((D o n).into r) g₂
            ((F o q).out t)) =
      b e * h.value he (f₂ ≫ g₂) := by
  have same : ∀ o q t, d e * ∑ n, d (S n) * ∑ r, ∑ s,
      h.value (hM q) (tetraComp ((F o q).into t) f₂ ((D o n).out r) ((D' q n).out s)) *
        h.value (hM q) (tetraCompMirror ((D' q n).into s) ((D o n).into r) g₂
          ((F o q).out t)) =
      h.value he (f₂ ≫ g₂) * h.value (hM q) ((F o q).into t ≫ (F o q).out t) := by
    intro o q t
    rw [h.orthonormality (hM q) ((F o q).into t) f₂ g₂ ((F o q).out t) hS (D o) (hres o) (D' q)]
    obtain ⟨a, ha⟩ := h.exists_smul_id he (f₂ ≫ g₂)
    rw [ha, MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp,
      Category.id_comp, Linear.comp_smul, map_smul, h.value_smul_id, smul_eq_mul]
    ring
  have key : ∀ o q, d e * ∑ t, ∑ n, d (S n) * ∑ r, ∑ s,
      h.value (hM q) (tetraComp ((F o q).into t) f₂ ((D o n).out r) ((D' q n).out s)) *
        h.value (hM q) (tetraCompMirror ((D' q n).into s) ((D o n).into r) g₂
          ((F o q).out t)) =
      (Module.finrank k (M q ⟶ e ⊗ L o) : k) * h.value he (f₂ ≫ g₂) := by
    intro o q
    rw [Finset.mul_sum, Finset.sum_congr rfl fun t _ => same o q t]
    simp [DualBases.value_comp, (F o q).card_eq_finrank]
  calc _ = ∑ o, ∑ q, b (L o) * b (M q) * (d e * ∑ t, ∑ n, d (S n) * ∑ r, ∑ s,
        h.value (hM q) (tetraComp ((F o q).into t) f₂ ((D o n).out r) ((D' q n).out s)) *
          h.value (hM q) (tetraCompMirror ((D' q n).into s) ((D o n).into r) g₂
            ((F o q).out t))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ => mul_left_comm _ _ _
    _ = (∑ o, ∑ q, b (L o) * b (M q) * (Module.finrank k (M q ⟶ e ⊗ L o) : k)) *
          h.value he (f₂ ≫ g₂) := by
        simp only [key, Finset.sum_mul, mul_assoc]
    _ = _ := by rw [hb]

end IsTrivalentAmbidextrous

end FurtherTheory
