import Canon.Lemmas.Semisimple.SplitDual
import Canon.Lemmas.Pivotal.Linear

/-!
# Dimensions of objects with scalar endomorphisms are non-zero

Let `C` be a monoidal linear category over a field `k` (not assumed algebraically closed) and
`S : I → C` a Hom-orthogonal family of nonzero objects with scalar endomorphisms, one of whose
members is isomorphic to the unit object. Let `X` be a nonzero object with scalar endomorphisms
and `X'` a dual of `X` such that `X ⊗ X'` is a finite direct sum of members of the family. Then
the unit object occurs exactly once in `X ⊗ X'`, so that:

* `Semisimple.coevaluation_comp_ne_zero_of_decomposition`: the coevaluation `𝟙 ⟶ X ⊗ X'`
  followed by a non-zero morphism `X ⊗ X' ⟶ 𝟙` is not zero;
* `Pivotal.rightTrace_id_ne_zero`, `Pivotal.leftTrace_id_ne_zero`: the right and the left
  dimension of `X` with respect to a two-sided dual are not zero.

This is the non-vanishing of the dimensions of simple objects of a fusion category whose simple
objects have scalar endomorphisms.
-/

open CategoryTheory MonoidalCategory

namespace CategoryTheory.Semisimple

universe v u w

section

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
variable {I : Type w} {X : I → C} {Z : C}

/-- In a decomposition over a Hom-orthogonal family with scalar endomorphisms, the projections
to the summands of type `i` span the morphisms `Z ⟶ X i`. -/
theorem Decomposition.exists_eq_sum_smul_proj [DecidableEq I] (D : Decomposition X Z)
    (o : HomOrthogonal X) (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) {i : I}
    (g : Z ⟶ X i) : ∃ c : {j : Fin D.n // D.idx j = i} → k, g = ∑ t, c t • D.proj i t := by
  choose c hc using fun t : {j : Fin D.n // D.idx j = i} => hs i (D.incl i t ≫ g)
  refine ⟨c, ?_⟩
  have h1 : ∀ t : {j : Fin D.n // D.idx j = i}, c t • D.proj i t = D.π t.1 ≫ D.ι t.1 ≫ g := by
    intro t
    rw [← Category.comp_id (D.proj i t), ← Linear.comp_smul, ← hc t, ← Category.assoc,
      D.proj_incl, Category.assoc]
  rw [Finset.sum_congr rfl fun t _ => h1 t]
  rw [← Finset.sum_subtype (Finset.univ.filter fun j => D.idx j = i) (p := fun j => D.idx j = i)
    (by simp) fun j => D.π j ≫ D.ι j ≫ g]
  rw [Finset.sum_filter]
  conv_lhs => rw [← D.total_comp g]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rfl
  · rw [o.eq_zero h (D.ι j ≫ g), Limits.comp_zero]

/-- If a member `X i` of the family occurs exactly once in `Z`, the composite of a non-zero
morphism `X i ⟶ Z` and a non-zero morphism `Z ⟶ X i` is not zero. -/
theorem Decomposition.comp_ne_zero_of_finrank_hom_eq_one (D : Decomposition X Z)
    (o : HomOrthogonal X) (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    (h0 : ∀ i, 𝟙 (X i) ≠ 0) {i : I} (h1 : Module.finrank k (X i ⟶ Z) = 1)
    {f : X i ⟶ Z} {g : Z ⟶ X i} (hf : f ≠ 0) (hg : g ≠ 0) : f ≫ g ≠ 0 := by
  classical
  rw [D.finrank_hom o hs h0 i, Fintype.card_eq_one_iff] at h1
  obtain ⟨t₀, ht₀⟩ := h1
  have huniq : Unique {j : Fin D.n // D.idx j = i} := ⟨⟨t₀⟩, ht₀⟩
  obtain ⟨c, hc⟩ := D.exists_eq_sum_smul_incl o hs f
  obtain ⟨c', hc'⟩ := D.exists_eq_sum_smul_proj o hs g
  rw [Fintype.sum_unique] at hc hc'
  have hc0 : c default ≠ 0 := by
    intro h
    apply hf
    rw [hc, h, zero_smul]
  have hc0' : c' default ≠ 0 := by
    intro h
    apply hg
    rw [hc', h, zero_smul]
  rw [hc, hc', Linear.smul_comp, Linear.comp_smul, D.incl_proj, if_pos rfl, smul_smul]
  exact smul_ne_zero (mul_ne_zero hc0 hc0') (h0 i)

end

section

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
variable {I : Type w} {S : I → C}

/-- Let `S` be a Hom-orthogonal family of nonzero objects with scalar endomorphisms containing
the unit object up to isomorphism, and `X` a nonzero object with scalar endomorphisms and a
dual `X'` such that `X ⊗ X'` is a finite direct sum of members of `S`. Then the coevaluation
`𝟙 ⟶ X ⊗ X'` followed by a non-zero morphism `X ⊗ X' ⟶ 𝟙` is not zero. -/
theorem coevaluation_comp_ne_zero_of_decomposition (o : HomOrthogonal S)
    (hs : ∀ i (f : S i ⟶ S i), ∃ c : k, f = c • 𝟙 (S i)) (h0 : ∀ i, 𝟙 (S i) ≠ 0)
    {u : I} (eu : S u ≅ 𝟙_ C) (X X' : C) [ExactPairing X X']
    (hX : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) (hX0 : 𝟙 X ≠ 0) (D : Decomposition S (X ⊗ X'))
    {ε' : X ⊗ X' ⟶ 𝟙_ C} (hε' : ε' ≠ 0) : η_ X X' ≫ ε' ≠ 0 := by
  have h1 : Module.finrank k (S u ⟶ X ⊗ X') = 1 := by
    rw [(Linear.homCongr k eu (Iso.refl (X ⊗ X'))).finrank_eq, finrank_unit_hom_tensor]
    exact _root_.finrank_eq_one (𝟙 X) hX0 fun f => by
      obtain ⟨c, hc⟩ := hX f
      exact ⟨c, hc.symm⟩
  have hf : eu.hom ≫ η_ X X' ≠ 0 := by
    intro h
    apply coevaluation_ne_zero X X' hX0
    rw [← eu.inv_hom_id_assoc (η_ X X'), h, Limits.comp_zero]
  have hg : ε' ≫ eu.inv ≠ 0 := by
    intro h
    apply hε'
    rw [← Category.comp_id ε', ← eu.inv_hom_id, ← Category.assoc, h, Limits.zero_comp]
  have h := D.comp_ne_zero_of_finrank_hom_eq_one o hs h0 h1 hf hg
  intro hz
  apply h
  rw [Category.assoc, ← Category.assoc (η_ X X'), hz, Limits.zero_comp, Limits.comp_zero]

end

end CategoryTheory.Semisimple

namespace Pivotal

open CategoryTheory.Semisimple

universe v u w

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
variable {I : Type w} {S : I → C}

/-- The right dimension of a nonzero object `X` with scalar endomorphisms and two-sided dual
`X'` is not zero, if `X ⊗ X'` is a finite direct sum of members of a Hom-orthogonal family of
nonzero objects with scalar endomorphisms that contains the unit object up to isomorphism. -/
theorem rightTrace_id_ne_zero (o : HomOrthogonal S)
    (hs : ∀ i (f : S i ⟶ S i), ∃ c : k, f = c • 𝟙 (S i)) (h0 : ∀ i, 𝟙 (S i) ≠ 0)
    {u : I} (eu : S u ≅ 𝟙_ C) (X X' : C) [ExactPairing X X'] [ExactPairing X' X]
    (hX : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) (hX0 : 𝟙 X ≠ 0) (D : Decomposition S (X ⊗ X')) :
    rightTrace X X' (𝟙 X) ≠ 0 := by
  have h := coevaluation_comp_ne_zero_of_decomposition o hs h0 eu X X' hX hX0 D
    (evaluation_ne_zero X' X (id_ne_zero_dual X X' hX0))
  simpa [rightTrace] using h

/-- The left dimension of a nonzero object `X` with scalar endomorphisms and two-sided dual
`X'` is not zero, if `X' ⊗ X` is a finite direct sum of members of a Hom-orthogonal family of
nonzero objects with scalar endomorphisms that contains the unit object up to isomorphism. -/
theorem leftTrace_id_ne_zero (o : HomOrthogonal S)
    (hs : ∀ i (f : S i ⟶ S i), ∃ c : k, f = c • 𝟙 (S i)) (h0 : ∀ i, 𝟙 (S i) ≠ 0)
    {u : I} (eu : S u ≅ 𝟙_ C) (X X' : C) [ExactPairing X X'] [ExactPairing X' X]
    (hX : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) (hX0 : 𝟙 X ≠ 0) (D : Decomposition S (X' ⊗ X)) :
    leftTrace X X' (𝟙 X) ≠ 0 := by
  have h := coevaluation_comp_ne_zero_of_decomposition o hs h0 eu X' X
    (scalarEnd_dual X X' hX) (id_ne_zero_dual X X' hX0) D (evaluation_ne_zero X X' hX0)
  simpa [leftTrace] using h

end Pivotal
