/-
The degree decomposition of a module over a Galois algebra.
-/
import Canon.Lemmas.TensorCat.Gauging.ActionPoint
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# The grading projectors

Let `A` be a commutative self-centralizing algebra in a preadditive braided monoidal category
and `σ` a finite family of endomorphisms of `A` with orthogonal points `e i` of `A ⊗ A` summing
to the unit, on which `1 ⊗ x` and `σ i x ⊗ 1` agree.  For the functions on a finite group and
the translations, `e g` is the characteristic function of the pairs that differ by `g`.  Through
an action and its monodromy action the points give orthogonal idempotent module endomorphisms
summing to the identity, and the image of the `i`-th is twisted by `σ i`.

## Main definitions

* `TensorCat.Gauging.GaloisSplitting σ`: such a family of points.
* `TensorCat.Gauging.GaloisSplitting.gradeProj`: the idempotents.
-/

open CategoryTheory MonoidalCategory BraidedCategory MonObj

universe w v u

namespace TensorCat.Gauging

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Additive

variable [Preadditive C] [MonoidalPreadditive C] {B M : C} (c : M ⊗ B ⟶ M)

/-- The zero point acts as zero. -/
theorem evalAt_zero : evalAt c 0 = 0 := by
  simp [evalAt]

/-- The endomorphism of a sum of points is the sum of their endomorphisms. -/
theorem evalAt_sum {ι : Type w} (s : Finset ι) (e : ι → (𝟙_ C ⟶ B)) :
    evalAt c (∑ i ∈ s, e i) = ∑ i ∈ s, evalAt c (e i) := by
  simp [evalAt, whiskerLeft_sum, Preadditive.comp_sum, Preadditive.sum_comp]

end Additive

variable [BraidedCategory C] [Preadditive C] {A : C} [MonObj A]
  {ι : Type w} [Fintype ι] [DecidableEq ι]

/-- A splitting of `A ⊗ A` for a family `σ` of endomorphisms of `A`: orthogonal idempotent
points `e i` with sum the unit, such that on `e i` the element `1 ⊗ x` is `σ i x ⊗ 1`. -/
structure GaloisSplitting (σ : ι → (A ⟶ A)) where
  /-- The points. -/
  e : ι → (𝟙_ C ⟶ A ⊗ A)
  /-- The points are orthogonal idempotents. -/
  mul (i j : ι) : mulPoint (e i) (e j) = if i = j then e i else 0
  /-- The points sum to the unit. -/
  sum : ∑ i, e i = η[A ⊗ A]
  /-- On the point of `i` the two copies of `A` differ by `σ i`. -/
  twist (i : ι) :
    mulPoint (e i) ((λ_ A).inv ≫ η[A] ▷ A) =
      mulPoint (e i) (σ i ≫ (ρ_ A).inv ≫ A ◁ η[A])
  /-- Multiplying the two factors after `σ j` on the second gives the unit for `j = i`, else
  zero. -/
  diag (i j : ι) : e i ≫ A ◁ σ j ≫ μ[A] = if i = j then η[A] else 0

namespace GaloisSplitting

variable {σ : ι → (A ⟶ A)} (S : GaloisSplitting σ) {M : C} {a : M ⊗ A ⟶ M}

/-- The idempotent of `i` on a module. -/
def gradeProj (a : M ⊗ A ⟶ M) (i : ι) : M ⟶ M :=
  evalAt (pairAct a (monodromyAct a)) (S.e i)

/-- The idempotents are natural in morphisms of modules. -/
theorem gradeProj_naturality {N : C} {b : N ⊗ A ⟶ N} {f : M ⟶ N}
    (hf : a ≫ f = f ▷ A ≫ b) (i : ι) : S.gradeProj a i ≫ f = f ≫ S.gradeProj b i :=
  evalAt_naturality (pairAct_naturality hf (monodromyAct_naturality hf)) _

variable (hA : Pivotal.monodromy A A = 𝟙 (A ⊗ A)) [IsCommMonObj A]

omit [Preadditive C] in
include hA in
/-- An action and its monodromy action make an action of `A ⊗ A`. -/
theorem isRightAction_pairAct (ha : IsRightAction a) :
    IsRightAction (pairAct a (monodromyAct a)) :=
  ⟨pairAct_one ha (isRightAction_monodromyAct hA ha),
    pairAct_mul ha (isRightAction_monodromyAct hA ha) (monodromyAct_act_comm hA ha)⟩

variable [MonoidalPreadditive C]

include hA in
/-- The idempotents are orthogonal. -/
theorem gradeProj_comp (ha : IsRightAction a) (i j : ι) :
    S.gradeProj a i ≫ S.gradeProj a j = if i = j then S.gradeProj a i else 0 := by
  rw [gradeProj, gradeProj, evalAt_comp_evalAt (isRightAction_pairAct hA ha), S.mul]
  split_ifs
  · rfl
  · exact evalAt_zero _

include hA in
/-- The idempotents sum to the identity. -/
theorem sum_gradeProj (ha : IsRightAction a) : ∑ i, S.gradeProj a i = 𝟙 M := by
  simp only [gradeProj]
  rw [← evalAt_sum, S.sum, evalAt_one (isRightAction_pairAct hA ha)]

omit [MonoidalPreadditive C] in
include hA in
/-- After the idempotent of `i` the monodromy action is the action twisted by `σ i`. -/
theorem gradeProj_monodromyAct (ha : IsRightAction a) (i : ι) :
    S.gradeProj a i ▷ A ≫ monodromyAct a = S.gradeProj a i ▷ A ≫ M ◁ σ i ≫ a := by
  have h := isRightAction_pairAct hA ha
  have hψ := isRightAction_monodromyAct hA ha
  have h1 := evalAt_whiskerRight_act h (S.e i) ((λ_ A).inv ≫ η[A] ▷ A)
  have h2 := evalAt_whiskerRight_act h (S.e i) (σ i ≫ (ρ_ A).inv ≫ A ◁ η[A])
  rw [whiskerLeft_inr_pairAct ha, S.twist i] at h1
  rw [MonoidalCategory.whiskerLeft_comp (M) (σ i), Category.assoc,
    whiskerLeft_inl_pairAct hψ] at h2
  exact h1.trans h2.symm

omit [MonoidalPreadditive C] in
include hA in
/-- The idempotents are endomorphisms of modules. -/
theorem act_gradeProj (ha : IsRightAction a) (i : ι) :
    a ≫ S.gradeProj a i = S.gradeProj a i ▷ A ≫ a := by
  have hψ := isRightAction_monodromyAct hA ha
  have hc := monodromyAct_act_comm hA ha
  have h2 : (β_ A A).hom ≫ (β_ A A).hom = 𝟙 (A ⊗ A) := hA
  -- the point slid past a factor `A`
  have he : (λ_ A).inv ≫ S.e i ▷ A ≫ (α_ A A A).hom ≫ A ◁ (β_ A A).hom ≫ (α_ A A A).inv =
      (ρ_ A).inv ≫ A ◁ S.e i ≫ (α_ A A A).inv ≫ (β_ A A).hom ▷ A := by
    have hn : A ◁ S.e i ≫ (β_ A (A ⊗ A)).hom = (β_ A (𝟙_ C)).hom ≫ S.e i ▷ A :=
      braiding_naturality_right A (S.e i)
    have hm : (α_ A A A).inv ≫ (β_ A A).hom ▷ A ≫ (α_ A A A).hom ≫ A ◁ (β_ A A).hom ≫
        (α_ A A A).inv = (β_ A (A ⊗ A)).hom := by
      rw [braiding_tensor_right_hom]
    rw [braiding_tensorUnit_right] at hn
    calc
      _ = (ρ_ A).inv ≫ (A ◁ S.e i ≫ (β_ A (A ⊗ A)).hom) ≫ (α_ A A A).hom ≫
            A ◁ (β_ A A).hom ≫ (α_ A A A).inv := by rw [hn]; simp
      _ = _ := by
        rw [← hm]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, h2, MonoidalCategory.whiskerLeft_id,
          Category.id_comp, Iso.hom_inv_id, Category.comp_id]
  symm
  calc
    _ = (ρ_ M).inv ▷ A ≫ (M ◁ S.e i) ▷ A ≫ (α_ M A A).inv ▷ A ≫ (a ▷ A) ▷ A ≫
          (monodromyAct a ▷ A ≫ a) := by
      rw [gradeProj, evalAt, pairAct]
      simp only [comp_whiskerRight, Category.assoc]
    _ = (ρ_ M).inv ▷ A ≫ (M ◁ S.e i) ▷ A ≫ (α_ M A A).inv ▷ A ≫
          (α_ (M ⊗ A) A A).hom ≫ ((M ⊗ A) ◁ (β_ A A).hom ≫ (α_ (M ⊗ A) A A).inv) ≫
            (a ▷ A ≫ a) ▷ A ≫ monodromyAct a := by
      rw [hc]
      simp only [Category.assoc, comp_whiskerRight]
      rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
        associator_inv_naturality_left_assoc]
    _ = M ◁ (((λ_ A).inv ≫ S.e i ▷ A ≫ (α_ A A A).hom ≫ A ◁ (β_ A A).hom ≫ (α_ A A A).inv) ≫
          μ[A] ▷ A) ≫ pairAct a (monodromyAct a) := by
      rw [show a ▷ A ≫ a = (α_ M A A).hom ≫ M ◁ μ[A] ≫ a by rw [ha.act_mul, Iso.hom_inv_id_assoc],
        pairAct]
      monoidal
    _ = M ◁ ((ρ_ A).inv ≫ A ◁ S.e i ≫ (α_ A A A).inv ≫ ((β_ A A).hom ≫ μ[A]) ▷ A) ≫
          pairAct a (monodromyAct a) := by
      rw [he]; simp only [comp_whiskerRight, Category.assoc]
    _ = (ρ_ (M ⊗ A)).inv ≫ (M ⊗ A) ◁ S.e i ≫ (α_ (M ⊗ A) A A).inv ≫ (α_ M A A).hom ▷ A ≫
          (M ◁ μ[A] ≫ a) ▷ A ≫ monodromyAct a := by
      rw [IsCommMonObj.mul_comm, pairAct]
      monoidal
    _ = (ρ_ (M ⊗ A)).inv ≫ ((M ⊗ A) ◁ S.e i ≫ a ▷ (A ⊗ A)) ≫ pairAct a (monodromyAct a) := by
      rw [ha.act_mul, pairAct]
      monoidal
    _ = _ := by
      rw [gradeProj, evalAt, whisker_exchange]
      simp only [Category.assoc]
      rw [← rightUnitor_inv_naturality_assoc]

omit [IsCommMonObj A] in
/-- On a module twisted by `σ j` the idempotent of `j` is the identity and the others are zero. -/
theorem gradeProj_of_isTwisted (ha : IsRightAction a) {j : ι} (h : IsTwisted (σ j) a) (i : ι) :
    S.gradeProj a i = if i = j then 𝟙 M else 0 := by
  have h1 : pairAct a (monodromyAct a) = M ◁ (A ◁ σ j ≫ μ[A]) ≫ a := by
    calc
      _ = (α_ M A A).inv ≫ (a ▷ A ≫ M ◁ σ j) ≫ a := by rw [pairAct, h]; simp
      _ = M ◁ A ◁ σ j ≫ (α_ M A A).inv ≫ a ▷ A ≫ a := by
        rw [← whisker_exchange, associator_inv_naturality_right_assoc]; simp
      _ = _ := by rw [← ha.act_mul, MonoidalCategory.whiskerLeft_comp_assoc]
  rw [gradeProj, evalAt, h1, ← MonoidalCategory.whiskerLeft_comp_assoc, S.diag]
  split_ifs
  · rw [ha.act_one, Iso.inv_hom_id]
  · simp

include hA in
/-- A module is twisted by `σ j` exactly when the idempotent of `j` is the identity. -/
theorem isTwisted_iff (ha : IsRightAction a) (j : ι) :
    IsTwisted (σ j) a ↔ S.gradeProj a j = 𝟙 M := by
  refine ⟨fun h => by rw [S.gradeProj_of_isTwisted ha h, if_pos rfl], fun h => ?_⟩
  simpa [IsTwisted, h] using S.gradeProj_monodromyAct hA ha j

end GaloisSplitting

end TensorCat.Gauging
