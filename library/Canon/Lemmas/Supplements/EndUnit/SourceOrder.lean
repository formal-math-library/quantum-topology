import Canon.HigherFusion.FusionTwo.Classification.EndUnit
import Canon.Lemmas.HigherFusion.FusionTwo.ScalarGrayMonoid

/-!
# The endomorphisms of a unit with composition in the order of functions

In a semistrict monoidal 2-category the endomorphisms of the unit are a braided category in which
the tensor product of `f` and `g` is `f` after `g` and the braiding is the interchange 2-isomorphism
from `(f ⊗ 1) ∘ (1 ⊗ g)` to `(1 ⊗ g) ∘ (f ⊗ 1)`.  The library also has these endomorphisms with the
tensor product `f ≫ g`.  The two braided categories are the same up to a braided equivalence, which
is the identity on objects and on morphisms.

With the reverse braiding this is false: over lines graded by the natural numbers no braided functor
goes from the mirror image to the former category.

## Main results

* `Supplements.EndUnit.exists_braided_equivalence`: the braided equivalence.
* `Supplements.EndUnit.not_exists_braided_reverse`: the mirror image is different.
-/

open CategoryTheory MonoidalCategory HigherFusion MonoidalOpposite Functor.LaxMonoidal
  Functor.OplaxMonoidal

namespace Supplements.EndUnit

universe w u

/-- The endomorphisms of the unit with the tensor product `f` after `g`, braided by the interchange
2-isomorphism from `(f ⊗ 1) ∘ (1 ⊗ g)` to `(1 ⊗ g) ∘ (f ⊗ 1)`. -/
local instance sourceBraided {k : Type w} [Field k] {ι : Type}
    (D : LinearGrayCat.{w, u} k ι) (i : ι) :
    BraidedCategory (EndMonoidal (D.grayMonoid i).tensorUnit)ᴹᵒᵖ :=
  (D.grayMonoid i).endUnitBraided

section

variable {k : Type w} [Field k] {ι : Type} (D : LinearGrayCat.{w, u} k ι) (i : ι)

/-- The endomorphisms of the unit of `i` with the tensor product `f ≫ g` are braided equivalent to
those with the tensor product `f` after `g`, whose braiding is the interchange 2-isomorphism from
`(f ⊗ 1) ∘ (1 ⊗ g)` to `(1 ⊗ g) ∘ (f ⊗ 1)`.  The equivalence is the identity on objects and on
morphisms. -/
theorem exists_braided_equivalence :
    ∃ (F : D.EndUnit i ⥤ (EndMonoidal (D.grayMonoid i).tensorUnit)ᴹᵒᵖ) (_ : F.Braided),
      F.IsEquivalence ∧ F ⋙ unmopFunctor _ = 𝟭 (D.EndUnit i) :=
  ⟨mopFunctor (D.EndUnit i), (inferInstance : (mopFunctor (D.EndUnit i)).Braided),
    inferInstanceAs (mopEquiv (D.EndUnit i)).functor.IsEquivalence, rfl⟩

end

/-! ### The mirror image -/

/-- Lines graded by the natural numbers, with the interchange `2 ^ (m * n)` of the degrees `m` and
`n`. -/
noncomputable def lines : LinearGrayCat.{0, 0} ℚ (Fin 1) :=
  ScalarTwoCat.gray ℚ PUnit ℕ (fun m n => Units.mk0 2 two_ne_zero ^ (m * n))
    (fun a a' b => by simp [add_mul, pow_add]) fun a b b' => by simp [mul_add, pow_add]

/-- The degree of a line. -/
def degree (z : lines.EndUnit 0) : ℕ := ScalarTwoCat.Arrow.val (A := ℕ) z

/-- The scalar of a morphism of lines. -/
def scalar {z w : lines.EndUnit 0} (η : z ⟶ w) : ℚ := ScalarTwoCat.Cell.val η

theorem scalar_id (z : lines.EndUnit 0) : scalar (𝟙 z) = 1 := rfl

theorem scalar_comp {z w v : lines.EndUnit 0} (η : z ⟶ w) (θ : w ⟶ v) :
    scalar (η ≫ θ) = scalar η * scalar θ := rfl

theorem scalar_add {z w : lines.EndUnit 0} (η θ : z ⟶ w) :
    scalar (η + θ) = scalar η + scalar θ := rfl

theorem scalar_injective {z w : lines.EndUnit 0} {η θ : z ⟶ w} (h : scalar η = scalar θ) :
    η = θ := ScalarTwoCat.cell_ext h

/-- The braiding of two lines is the inverse power of `2`. -/
theorem scalar_braiding (z w : lines.EndUnit 0) :
    scalar (β_ z w).hom = (2 ^ (degree w * degree z))⁻¹ := by
  have e : ∀ {p q p' q' : (⟨(1 : PUnit)⟩ : ScalarTwoCat ℚ PUnit.{1} ℕ) ⟶ ⟨1⟩}
      {η : p ⟶ q} {θ : p' ⟶ q'}, p = p' → q = q' → HEq η θ → η.val = θ.val := by
    intro p q p' q' η θ hp hq hh
    subst hp hq
    rw [eq_of_heq hh]
  let z₀ : (⟨(1 : PUnit)⟩ : ScalarTwoCat ℚ PUnit.{1} ℕ) ⟶ ⟨1⟩ := z
  let w₀ : (⟨(1 : PUnit)⟩ : ScalarTwoCat ℚ PUnit.{1} ℕ) ⟶ ⟨1⟩ := w
  refine (e (p := z₀ ≫ w₀) (q := w₀ ≫ z₀) rfl rfl
    ((lines.grayMonoid 0).endUnitBraiding_inv w z)).trans ?_
  change (((Units.mk0 (2 : ℚ) two_ne_zero ^ (w₀.val * z₀.val))⁻¹ : ℚˣ) : ℚ) = _
  simp
  rfl

/-- No braided functor that preserves sums of morphisms goes from the mirror image of the lines to
the lines. -/
theorem not_exists_braided_reverse_lines :
    ¬ ∃ (F : lines.EndUnit 0 ⥤ lines.EndUnit 0)
      (_ : @Functor.Braided _ _ _ (reverseBraiding (lines.EndUnit 0)) _ _ _ _ F), F.Additive := by
  rintro ⟨F, hF, hF'⟩
  let z : lines.EndUnit 0 :=
    (⟨1, rfl⟩ : ScalarTwoCat.Arrow (k := ℚ) (A := ℕ) ⟨(1 : PUnit)⟩ ⟨(1 : PUnit)⟩)
  have h := @Functor.map_braiding _ _ _ (reverseBraiding (lines.EndUnit 0)) _ _ _ _ F z z hF
  have h₁ : (@BraidedCategory.braiding _ _ _ (reverseBraiding (lines.EndUnit 0)) z z).hom =
      𝟙 (z ⊗ z) + 𝟙 (z ⊗ z) := by
    have h₂ : scalar (β_ z z).hom * scalar (β_ z z).inv = 1 :=
      congrArg scalar (β_ z z).hom_inv_id
    rw [scalar_braiding] at h₂
    refine scalar_injective ?_
    change scalar (β_ z z).inv = 1 + 1
    have h₃ : degree z = 1 := rfl
    rw [h₃] at h₂
    norm_num at h₂ ⊢
    linarith
  rw [h₁, F.map_add, F.map_id] at h
  have h₄ := congrArg scalar h
  rw [scalar_add, scalar_id, scalar_comp, scalar_comp, scalar_braiding] at h₄
  have h₅ : scalar (δ F z z) * scalar (μ F z z) = 1 :=
    congrArg scalar (Functor.Monoidal.δ_μ F z z)
  have h₆ : ((2 : ℚ) ^ (degree (F.obj z) * degree (F.obj z)))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  rw [mul_left_comm, h₅, mul_one] at h₄
  rw [← h₄] at h₆
  norm_num at h₆

/-- The reverse braiding on the endomorphisms of a unit with the tensor product `f ≫ g` is not that
of the endomorphisms with the tensor product `f` after `g`: for lines graded by the natural numbers
no braided functor that preserves sums of morphisms goes from the former to the latter. -/
theorem not_exists_braided_reverse :
    ¬ ∃ (F : lines.EndUnit 0 ⥤ (EndMonoidal (lines.grayMonoid 0).tensorUnit)ᴹᵒᵖ)
      (_ : @Functor.Braided _ _ _ (reverseBraiding (lines.EndUnit 0)) _ _ _ _ F),
      (F ⋙ unmopFunctor (lines.EndUnit 0)).Additive := by
  rintro ⟨F, hF, hF'⟩
  let hG : (unmopFunctor (lines.EndUnit 0)).Braided := inferInstance
  exact not_exists_braided_reverse_lines ⟨F ⋙ unmopFunctor (lines.EndUnit 0),
    @Functor.Braided.instComp _ _ _ (_) _ _ _ (_) _ _ _ _ F _ hF hG, hF'⟩

end Supplements.EndUnit
