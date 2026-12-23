import Canon.Lemmas.Semisimple.Completeness
import Canon.TensorCat.DualCoend
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The leg of a simple object

In a split semisimple linear monoidal category with duals the leg `X ⊗ X∨ ⟶ F` of a simple object
`X` into the coend `F = ∫ X ⊗ X∨` is a split monomorphism.

## Main results

* `StatementNotions.exists_leg_retraction`
-/

universe w v u

namespace StatementNotions

open CategoryTheory MonoidalCategory TensorCat Semisimple

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] {I : Type*}
  {X : I → C}

/-- A morphism from a member of an orthogonal family in terms of the summands of its type. -/
theorem eq_sum_incl (o : HomOrthogonal X) {Z : C} (D : Decomposition X Z) [DecidableEq I] {i : I}
    (f : X i ⟶ Z) : f = ∑ t, (f ≫ D.proj i t) ≫ D.incl i t := by
  simp only [Category.assoc, D.proj_incl]
  rw [← Finset.sum_subtype (Finset.univ.filter fun j => D.idx j = i) (p := fun j => D.idx j = i)
    (by simp) fun j => f ≫ D.π j ≫ D.ι j, Finset.sum_filter]
  conv_lhs => rw [← D.comp_total f]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · exact Category.assoc _ _ _
  · rw [o.eq_zero (Ne.symm h) (f ≫ D.π j), Limits.zero_comp]

/-- A morphism to a member of an orthogonal family in terms of the summands of its type. -/
theorem eq_sum_proj (o : HomOrthogonal X) {Z : C} (D : Decomposition X Z) [DecidableEq I] {i : I}
    (f : Z ⟶ X i) : f = ∑ t, D.proj i t ≫ D.incl i t ≫ f := by
  simp only [reassoc_of% D.proj_incl]
  rw [← Finset.sum_subtype (Finset.univ.filter fun j => D.idx j = i) (p := fun j => D.idx j = i)
    (by simp) fun j => D.π j ≫ D.ι j ≫ f, Finset.sum_filter]
  conv_lhs => rw [← D.total_comp f]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rfl
  · rw [o.eq_zero h (D.ι j ≫ f), Limits.comp_zero]

variable [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [LeftRigidCategory C]

/-- **The leg of a simple object is a split monomorphism.** -/
theorem exists_leg_retraction (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    (hD : ∀ Z, Nonempty (Decomposition X Z)) {F : C} {l : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F}
    (hF : IsDualCoend (𝟭 C) F l) (i : I) :
    ∃ r : F ⟶ X i ⊗ (ᘁ(X i) : C), l (X i) ≫ r = 𝟙 _ := by
  classical
  have D (Z : C) : Decomposition X Z := (hD Z).some
  let g (L : C) : L ⊗ (ᘁL : C) ⟶ X i ⊗ (ᘁ(X i) : C) :=
    ∑ t, (D L).proj i t ▷ (ᘁL : C) ≫ X i ◁ (ᘁ((D L).incl i t))
  have hg : IsDinaturalDual (𝟭 C) g := fun A B f => by
    choose c hc using fun a b => hs i ((D A).incl i a ≫ f ≫ (D B).proj i b)
    have h1 : ∀ b, f ≫ (D B).proj i b = ∑ a, c a b • (D A).proj i a := fun b => by
      refine (eq_sum_proj o (D A) _).trans (Finset.sum_congr rfl fun a _ => ?_)
      rw [hc, Linear.comp_smul, Category.comp_id]
    have h2 : ∀ a, (D A).incl i a ≫ f = ∑ b, c a b • (D B).incl i b := fun a => by
      refine (eq_sum_incl o (D B) _).trans (Finset.sum_congr rfl fun b _ => ?_)
      rw [Category.assoc _ f, hc, Linear.smul_comp, Category.id_comp]
    have h3 : ∀ a, (ᘁ((D A).incl i a ≫ f)) = ∑ b, c a b • (ᘁ((D B).incl i b)) := fun a => by
      rw [h2]
      simp [leftAdjointMate, whiskerLeft_sum, sum_whiskerRight, Preadditive.comp_sum,
        Preadditive.sum_comp]
    change f ▷ (ᘁB : C) ≫ g B = A ◁ (ᘁf) ≫ g A
    simp only [g, Preadditive.comp_sum]
    calc _ = ∑ b, (f ≫ (D B).proj i b) ▷ (ᘁB : C) ≫ X i ◁ (ᘁ((D B).incl i b)) := by simp
      _ = ∑ b, ∑ a, c a b • (D A).proj i a ▷ (ᘁB : C) ≫ X i ◁ (ᘁ((D B).incl i b)) := by
        simp [h1, sum_whiskerRight, Preadditive.sum_comp]
      _ = ∑ a, (D A).proj i a ▷ (ᘁB : C) ≫ X i ◁ (ᘁ((D A).incl i a ≫ f)) := by
        rw [Finset.sum_comm]
        simp [h3, whiskerLeft_sum, Preadditive.comp_sum]
      _ = _ := by simp [comp_leftAdjointMate, whisker_exchange_assoc]
  obtain ⟨r, hr, -⟩ := hF.2 g hg
  refine ⟨r, (hr (X i)).trans ?_⟩
  choose p hp using fun t => hs i ((D (X i)).proj i t)
  choose q hq using fun t => hs i ((D (X i)).incl i t)
  have h4 : 𝟙 (X i) = (∑ t, p t * q t) • 𝟙 (X i) := by
    refine (eq_sum_proj o (D (X i)) (𝟙 _)).trans ?_
    simp only [Category.comp_id, Finset.sum_smul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hp, hq]
    simp [smul_smul, mul_comm]
  have h5 : g (X i) = (∑ t, p t * q t) • 𝟙 (X i ⊗ (ᘁ(X i) : C)) := by
    simp only [g, Finset.sum_smul]
    refine Finset.sum_congr rfl fun t _ => ?_
    have h6 : (ᘁ(q t • 𝟙 (X i))) = q t • 𝟙 (ᘁ(X i) : C) := by
      rw [← leftAdjointMate_id]
      simp [leftAdjointMate]
    rw [hp, hq, h6]
    simp [smul_smul, mul_comm]
  rw [h5, ← MonoidalCategory.id_whiskerRight]
  conv_rhs => rw [h4, MonoidalLinear.smul_whiskerRight]

end StatementNotions
