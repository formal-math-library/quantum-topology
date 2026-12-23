/-
The Biedenharn–Elliott identity and the orthonormality relation for tetrahedral composites.
-/
import Canon.Lemmas.TensorCat.Ambidexterity.DualBases
import Canon.Lemmas.TensorCat.Ambidexterity.TetrahedralComposite

/-!
# The Biedenharn–Elliott identity and orthonormality

The values of tetrahedral composites of a trivalent-ambidextrous pair satisfy the
Biedenharn–Elliott identity and the orthonormality relation. The contractions of the multiplicity
spaces are sums over dual bases (`IsTrivalentAmbidextrous.DualBases`).

* `FurtherTheory.IsTrivalentAmbidextrous.biedenharnElliott`: both decompositions of a closed graph
  with five internal strands, in two and in three tetrahedra.
* `FurtherTheory.IsTrivalentAmbidextrous.orthonormality`: two tetrahedra glued along two faces.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace FurtherTheory

open PivotalCategoryB

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

namespace IsTrivalentAmbidextrous

variable {A : ObjectProperty C} {d : C → k} (h : IsTrivalentAmbidextrous k A d)

/-- The orthonormality relation: gluing two tetrahedral composites along the faces `(j, l, n)`
and `(i, n, m)` and summing over `n` gives the composite of the other two faces. -/
theorem orthonormality {i j e e' l m : C} (hm : A m) (f₁ : m ⟶ e ⊗ l) (f₂ : e ⟶ i ⊗ j)
    (g₂ : i ⊗ j ⟶ e') (g₁ : e' ⊗ l ⟶ m) {ν : Type*} [Fintype ν] {S : ν → C}
    (hS : ∀ n, A (S n)) (D : ∀ n, h.DualBases (hS n) (j ⊗ l))
    (hres : ∑ n, d (S n) • ∑ r, (D n).out r ≫ (D n).into r = 𝟙 (j ⊗ l))
    (D' : ∀ n, h.DualBases hm (i ⊗ S n)) :
    ∑ n, d (S n) * ∑ r, ∑ s,
        h.value hm (tetraComp f₁ f₂ ((D n).out r) ((D' n).out s)) *
          h.value hm (tetraCompMirror ((D' n).into s) ((D n).into r) g₂ g₁) =
      h.value hm (f₁ ≫ (f₂ ≫ g₂) ▷ l ≫ g₁) := by
  have hw : f₁ ≫ (f₂ ≫ g₂) ▷ l ≫ g₁ = ∑ n, d (S n) • ∑ r,
      (f₁ ≫ f₂ ▷ l ≫ (α_ i j l).hom ≫ i ◁ (D n).out r) ≫
        (i ◁ (D n).into r ≫ (α_ i j l).inv ≫ g₂ ▷ l ≫ g₁) := by
    calc _ = (f₁ ≫ f₂ ▷ l ≫ (α_ i j l).hom) ≫
          i ◁ (∑ n, d (S n) • ∑ r, (D n).out r ≫ (D n).into r) ≫
            ((α_ i j l).inv ≫ g₂ ▷ l ≫ g₁) := by
          rw [hres]; simp
      _ = _ := by
          simp [whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul, Preadditive.sum_comp,
            Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul, Finset.smul_sum]
  rw [hw, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul, smul_eq_mul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [value_comp_eq_sum (D' n)]
  simp [tetraComp, tetraCompMirror]

/-- The Biedenharn–Elliott identity: two tetrahedra with a common face `(q, s, m)` against three
tetrahedra around the strand `S j`. -/
theorem biedenharnElliott {a b c e m p q s t : C} (hm : A m) (hp : A p) (ht : A t)
    (u₁ : m ⟶ p ⊗ e) (u₂ : p ⟶ q ⊗ c) (u₃ : q ⟶ a ⊗ b) (v₃ : c ⊗ e ⟶ s) (v₂ : b ⊗ s ⟶ t)
    (v₁ : a ⊗ t ⟶ m) (D : h.DualBases hm (q ⊗ s)) {ν : Type*} [Fintype ν] {S : ν → C}
    (hS : ∀ j, A (S j)) (E : ∀ j, h.DualBases (hS j) (b ⊗ c))
    (hres : ∑ j, d (S j) • ∑ r, (E j).out r ≫ (E j).into r = 𝟙 (b ⊗ c))
    (F : ∀ j, h.DualBases hp (a ⊗ S j)) (G : ∀ j, h.DualBases ht (S j ⊗ e)) :
    ∑ r, h.value hm (tetraComp u₁ u₂ v₃ (D.out r)) *
        h.value hm (tetraComp (D.into r) u₃ v₂ v₁) =
      ∑ j, d (S j) * ∑ r, ∑ y, ∑ z,
        h.value hp (tetraComp u₂ u₃ ((E j).out r) ((F j).out y)) *
          h.value hm (tetraComp u₁ ((F j).into y) ((G j).out z) v₁) *
            h.value ht (tetraComp ((G j).into z) ((E j).into r) v₃ v₂) := by
  let W : m ⟶ m := u₁ ≫ (u₂ ≫ u₃ ▷ c ≫ (α_ a b c).hom) ▷ e ≫ (α_ a (b ⊗ c) e).hom ≫
    a ◁ ((α_ b c e).hom ≫ b ◁ v₃ ≫ v₂) ≫ v₁
  have hL : ∑ r, h.value hm (tetraComp u₁ u₂ v₃ (D.out r)) *
      h.value hm (tetraComp (D.into r) u₃ v₂ v₁) = h.value hm W := by
    have hW : W = (u₁ ≫ u₂ ▷ e ≫ (α_ q c e).hom ≫ q ◁ v₃) ≫
        (u₃ ▷ s ≫ (α_ a b s).hom ≫ a ◁ v₂ ≫ v₁) := by
      dsimp only [W]
      symm
      calc
        _ = u₁ ≫ u₂ ▷ e ≫ (α_ q c e).hom ≫ (q ◁ v₃ ≫ u₃ ▷ s) ≫ (α_ a b s).hom ≫ a ◁ v₂ ≫
              v₁ := by simp
        _ = _ := by rw [whisker_exchange]; monoidal
    rw [hW, value_comp_eq_sum D]
    simp [tetraComp]
  rw [hL]
  have hR : W = ∑ j, d (S j) • ∑ r, u₁ ≫
      (u₂ ≫ u₃ ▷ c ≫ (α_ a b c).hom ≫ a ◁ (E j).out r) ▷ e ≫ (α_ a (S j) e).hom ≫
        a ◁ ((E j).into r ▷ e ≫ (α_ b c e).hom ≫ b ◁ v₃ ≫ v₂) ≫ v₁ := by
    calc W = u₁ ≫ (u₂ ≫ u₃ ▷ c ≫ (α_ a b c).hom) ▷ e ≫ (α_ a (b ⊗ c) e).hom ≫
          a ◁ ((∑ j, d (S j) • ∑ r, (E j).out r ≫ (E j).into r) ▷ e) ≫
            a ◁ ((α_ b c e).hom ≫ b ◁ v₃ ≫ v₂) ≫ v₁ := by
          rw [hres]; simp [W]
      _ = _ := by
          simp [whiskerLeft_sum, sum_whiskerRight, MonoidalLinear.whiskerLeft_smul,
            MonoidalLinear.smul_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum,
            Linear.smul_comp, Linear.comp_smul, Finset.smul_sum]
  rw [hR, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  conv_lhs =>
    rw [(F j).expand_into (u₂ ≫ u₃ ▷ c ≫ (α_ a b c).hom ≫ a ◁ (E j).out r),
      (G j).expand_out ((E j).into r ▷ e ≫ (α_ b c e).hom ≫ b ◁ v₃ ≫ v₂)]
  simp only [whiskerLeft_sum, sum_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    MonoidalLinear.smul_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum,
    Linear.smul_comp, Linear.comp_smul, map_sum, map_smul, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [tetraComp]
  ring

end IsTrivalentAmbidextrous

end FurtherTheory
