import Mathlib.CategoryTheory.Preadditive.HomOrthogonal
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Finite direct sum decompositions and the completeness criterion

Let `C` be a preadditive category and `X : I → C` a family of objects. This file gives an
elementary form of the statement that an object `Z` is a finite direct sum of members of the
family (`CategoryTheory.Semisimple.Decomposition`: inclusions `ι j` and projections `π j` with
`ι j ≫ π j = 𝟙`, `ι j ≫ π j' = 0` for `j ≠ j'` and `∑ j, π j ≫ ι j = 𝟙 Z`), without assuming
that `C` has biproducts, kernels or an algebraically closed ground field.

## Main results

* `Decomposition.sum_comp_eq_id`: the completeness criterion. If `X` is Hom-orthogonal and for
  each `i` we are given finitely many `p i t : X i ⟶ Z`, `q i t : Z ⟶ X i` with
  `p i t ≫ q i t' = δ` that span `X i ⟶ Z`, then `∑ i, ∑ t, q i t ≫ p i t = 𝟙 Z`.
* `Decomposition.incl`, `Decomposition.proj`: the inclusions and projections of the summands of
  a given type `i`, which satisfy the hypotheses of the criterion
  (`incl_proj`, `exists_eq_sum_smul_incl`) and sum to the identity (`sum_proj_incl`).
* `Decomposition.exists_iso_of_scalarEnd`: an object with scalar endomorphisms that is a finite
  direct sum of members of the family is isomorphic to a member.
* `Decomposition.nonempty_of_family`: decompositions pass to a second Hom-orthogonal family of
  objects with scalar endomorphisms, each of which is a finite direct sum of members of the
  first.
-/

namespace CategoryTheory.Semisimple

open Limits

universe v u w

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- An elementary finite direct sum decomposition of `Z` into members of the family `X`:
`n` summands, the `j`-th being `X (idx j)`, with inclusions `ι j`, projections `π j`, and the
biproduct relations. -/
structure Decomposition {I : Type w} (X : I → C) (Z : C) where
  /-- The number of summands. -/
  n : ℕ
  /-- The member of the family in the `j`-th place. -/
  idx : Fin n → I
  /-- The inclusion of the `j`-th summand. -/
  ι : ∀ j, X (idx j) ⟶ Z
  /-- The projection to the `j`-th summand. -/
  π : ∀ j, Z ⟶ X (idx j)
  /-- A summand is a retract of `Z`. -/
  ι_π : ∀ j, ι j ≫ π j = 𝟙 (X (idx j))
  /-- Distinct summands are orthogonal. -/
  ι_π_ne : ∀ j j', j ≠ j' → ι j ≫ π j' = 0
  /-- The summands exhaust `Z`. -/
  total : ∑ j, π j ≫ ι j = 𝟙 Z

namespace Decomposition

variable {I : Type w} {X : I → C} {Z : C}

/-- A morphism into a decomposed object is the sum of its components. -/
theorem comp_total (D : Decomposition X Z) {W : C} (f : W ⟶ Z) :
    ∑ j, (f ≫ D.π j) ≫ D.ι j = f := by
  simp only [Category.assoc]
  rw [← Preadditive.comp_sum, D.total, Category.comp_id]

/-- A morphism out of a decomposed object is the sum of its components. -/
theorem total_comp (D : Decomposition X Z) {W : C} (f : Z ⟶ W) :
    ∑ j, D.π j ≫ D.ι j ≫ f = f := by
  simp only [← Category.assoc]
  rw [← Preadditive.sum_comp, D.total, Category.id_comp]

/-- **Completeness criterion.** Let `Z` be a finite direct sum of members of a Hom-orthogonal
family `X`. Suppose that for every `i` we have finitely many morphisms `p i t : X i ⟶ Z` and
`q i t : Z ⟶ X i` with `p i t ≫ q i t' = 𝟙` for `t = t'` and `0` otherwise, and that the
`p i t` span the morphisms `X i ⟶ Z`. Then `∑ i, ∑ t, q i t ≫ p i t = 𝟙 Z`. -/
theorem sum_comp_eq_id {k : Type*} [Semiring k] [Linear k C] [Fintype I]
    (D : Decomposition X Z) (o : HomOrthogonal X)
    {T : I → Type*} [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    (p : ∀ i, T i → (X i ⟶ Z)) (q : ∀ i, T i → (Z ⟶ X i))
    (hpq : ∀ i t t', p i t ≫ q i t' = if t = t' then 𝟙 (X i) else 0)
    (hspan : ∀ i (f : X i ⟶ Z), ∃ c : T i → k, f = ∑ t, c t • p i t) :
    ∑ i, ∑ t, q i t ≫ p i t = 𝟙 Z := by
  classical
  have key : ∀ i₀ (f : X i₀ ⟶ Z), f ≫ (∑ i, ∑ t, q i t ≫ p i t) = f := by
    intro i₀ f
    rw [Preadditive.comp_sum, Finset.sum_eq_single i₀]
    · obtain ⟨c, rfl⟩ := hspan i₀ f
      rw [Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Category.assoc, Preadditive.sum_comp, Finset.sum_eq_single t]
      · rw [Linear.smul_comp, hpq, if_pos rfl, Linear.smul_comp, Category.id_comp]
      · intro s _ hs
        rw [Linear.smul_comp, hpq, if_neg hs, smul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · intro i _ hi
      rw [Preadditive.comp_sum]
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [← Category.assoc, o.eq_zero (Ne.symm hi) (f ≫ q i t), zero_comp]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [← D.total_comp (∑ i, ∑ t, q i t ≫ p i t)]
  conv_rhs => rw [← D.total]
  exact Finset.sum_congr rfl fun j _ => by rw [key]

/-- The inclusion of a summand of type `i`, as a morphism from `X i`. -/
def incl (D : Decomposition X Z) (i : I) (t : {j : Fin D.n // D.idx j = i}) : X i ⟶ Z :=
  eqToHom (congrArg X t.2.symm) ≫ D.ι t.1

/-- The projection to a summand of type `i`, as a morphism to `X i`. -/
def proj (D : Decomposition X Z) (i : I) (t : {j : Fin D.n // D.idx j = i}) : Z ⟶ X i :=
  D.π t.1 ≫ eqToHom (congrArg X t.2)

/-- The inclusions and projections of the summands of type `i` are orthonormal. -/
theorem incl_proj (D : Decomposition X Z) (i : I) (t t' : {j : Fin D.n // D.idx j = i}) :
    D.incl i t ≫ D.proj i t' = if t = t' then 𝟙 (X i) else 0 := by
  obtain ⟨j, rfl⟩ := t
  obtain ⟨j', hj'⟩ := t'
  by_cases h : j = j'
  · subst h
    simp [incl, proj, D.ι_π]
  · have h' : (⟨j, rfl⟩ : {j₁ : Fin D.n // D.idx j₁ = D.idx j}) ≠ ⟨j', hj'⟩ := by
      simpa using h
    rw [if_neg h']
    simp only [incl, proj, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc, D.ι_π_ne j j' h, zero_comp]

/-- Projecting to a summand and including it again, in terms of `π` and `ι`. -/
theorem proj_incl (D : Decomposition X Z) (i : I) (t : {j : Fin D.n // D.idx j = i}) :
    D.proj i t ≫ D.incl i t = D.π t.1 ≫ D.ι t.1 := by
  obtain ⟨j, rfl⟩ := t
  simp [incl, proj]

/-- The identity of a decomposed object is the sum, over the types `i` and the summands of type
`i`, of the projection followed by the inclusion. -/
theorem sum_proj_incl [Fintype I] [DecidableEq I] (D : Decomposition X Z) :
    ∑ i, ∑ t : {j : Fin D.n // D.idx j = i}, D.proj i t ≫ D.incl i t = 𝟙 Z := by
  rw [← D.total, ← Finset.sum_fiberwise Finset.univ D.idx fun j => D.π j ≫ D.ι j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_subtype (Finset.univ.filter fun j => D.idx j = i) (p := fun j => D.idx j = i)
    (by simp) fun j => D.π j ≫ D.ι j]
  exact Finset.sum_congr rfl fun t _ => D.proj_incl i t

/-- In a decomposition over a Hom-orthogonal family with scalar endomorphisms, the inclusions
of the summands of type `i` span the morphisms `X i ⟶ Z`. -/
theorem exists_eq_sum_smul_incl {k : Type*} [Semiring k] [Linear k C] [DecidableEq I]
    (D : Decomposition X Z) (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) {i : I} (f : X i ⟶ Z) :
    ∃ c : {j : Fin D.n // D.idx j = i} → k, f = ∑ t, c t • D.incl i t := by
  choose c hc using fun t : {j : Fin D.n // D.idx j = i} => hs i (f ≫ D.proj i t)
  refine ⟨c, ?_⟩
  have h1 : ∀ t : {j : Fin D.n // D.idx j = i}, c t • D.incl i t = (f ≫ D.π t.1) ≫ D.ι t.1 := by
    intro t
    rw [← Category.id_comp (D.incl i t), ← Linear.smul_comp, ← hc t, Category.assoc,
      Category.assoc, D.proj_incl]
  rw [Finset.sum_congr rfl fun t _ => h1 t]
  rw [← Finset.sum_subtype (Finset.univ.filter fun j => D.idx j = i) (p := fun j => D.idx j = i)
    (by simp) fun j => (f ≫ D.π j) ≫ D.ι j]
  rw [Finset.sum_filter]
  conv_lhs => rw [← D.comp_total f]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rfl
  · rw [o.eq_zero (Ne.symm h) (f ≫ D.π j), zero_comp]

/-- An object with scalar endomorphisms that is a finite direct sum of nonzero members of the
family `X` is isomorphic to a member of the family. -/
theorem exists_iso_of_scalarEnd {k : Type*} [Field k] [Linear k C] {S : C}
    (D : Decomposition X S) (hS : ∀ f : S ⟶ S, ∃ c : k, f = c • 𝟙 S) (hS0 : 𝟙 S ≠ 0)
    (hX : ∀ i, 𝟙 (X i) ≠ 0) : ∃ i, Nonempty (S ≅ X i) := by
  have hn : D.n ≠ 0 := by
    intro h0
    apply hS0
    rw [← D.total]
    have : IsEmpty (Fin D.n) := by rw [h0]; infer_instance
    exact Finset.sum_of_isEmpty _
  let j : Fin D.n := ⟨0, Nat.pos_of_ne_zero hn⟩
  obtain ⟨c, hc⟩ := hS (D.π j ≫ D.ι j)
  have hidem : (D.π j ≫ D.ι j) ≫ D.π j ≫ D.ι j = D.π j ≫ D.ι j := by
    rw [Category.assoc, ← Category.assoc (D.ι j), D.ι_π, Category.id_comp]
  have hc2 : (c * c - c) • 𝟙 S = 0 := by
    rw [sub_smul, mul_smul]
    rw [hc, Linear.smul_comp, Linear.comp_smul, Category.id_comp] at hidem
    rw [hidem, sub_self]
  have hc01 : c * c - c = 0 := (smul_eq_zero.mp hc2).resolve_right hS0
  have hc' : c = 0 ∨ c = 1 := by
    have : c * (c - 1) = 0 := by rw [mul_sub, mul_one]; exact hc01
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  have hc1 : c = 1 := by
    rcases hc' with h | h
    · exfalso
      apply hX (D.idx j)
      have h0 : D.π j ≫ D.ι j = 0 := by rw [hc, h, zero_smul]
      calc 𝟙 (X (D.idx j)) = D.ι j ≫ (D.π j ≫ D.ι j) ≫ D.π j := by
            rw [Category.assoc, D.ι_π, Category.comp_id, D.ι_π]
        _ = 0 := by rw [h0, zero_comp, comp_zero]
    · exact h
  refine ⟨D.idx j, ⟨⟨D.π j, D.ι j, ?_, D.ι_π j⟩⟩⟩
  rw [hc, hc1, one_smul]

/-- Transport of a decomposition to a family whose members are isomorphic to those of `X`. -/
def mapIso {I' : Type*} {X' : I' → C} (D : Decomposition X Z) (σ : I → I')
    (e : ∀ i, X i ≅ X' (σ i)) : Decomposition X' Z where
  n := D.n
  idx j := σ (D.idx j)
  ι j := (e (D.idx j)).inv ≫ D.ι j
  π j := D.π j ≫ (e (D.idx j)).hom
  ι_π j := by
    rw [Category.assoc, ← Category.assoc (D.ι j), D.ι_π, Category.id_comp, Iso.inv_hom_id]
  ι_π_ne j j' h := by
    rw [Category.assoc, ← Category.assoc (D.ι j), D.ι_π_ne j j' h, zero_comp, comp_zero]
  total := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    exact D.total

/-- Let `X` and `X'` be families over the same finite index type, `X'` being Hom-orthogonal
with nonzero members and scalar endomorphisms, such that every `X' i` is a finite direct sum of
nonzero members of `X`. Then every finite direct sum of members of `X` is one of members
of `X'`. -/
theorem nonempty_of_family {k : Type*} [Field k] [Linear k C] [Finite I] {X' : I → C}
    (D : Decomposition X Z) (hdec : ∀ i, Nonempty (Decomposition X (X' i)))
    (o' : HomOrthogonal X') (hs' : ∀ i (f : X' i ⟶ X' i), ∃ c : k, f = c • 𝟙 (X' i))
    (hX' : ∀ i, 𝟙 (X' i) ≠ 0) (hX : ∀ i, 𝟙 (X i) ≠ 0) : Nonempty (Decomposition X' Z) := by
  choose σ hσ using fun i => (hdec i).some.exists_iso_of_scalarEnd (hs' i) (hX' i) hX
  have hinj : Function.Injective σ := by
    intro i i' h
    by_contra hne
    apply hX' i
    let e : X' i ≅ X' i' := (hσ i).some ≪≫ eqToIso (congrArg X h) ≪≫ (hσ i').some.symm
    rw [← e.hom_inv_id, o'.eq_zero hne e.hom, zero_comp]
  have hsurj : Function.Surjective σ := Finite.injective_iff_surjective.mp hinj
  choose τ hτ using hsurj
  exact ⟨D.mapIso τ fun i => eqToIso (congrArg X (hτ i).symm) ≪≫ (hσ (τ i)).some.symm⟩

end Decomposition

end CategoryTheory.Semisimple
