/-
Schur's lemma and the splitting of idempotents in presemisimple categories.
-/
import Canon.CategoryTheory.Linear.Semisimple

/-!
# Presemisimple categories

In a presemisimple category Schur's lemma holds, and conversely a category of finite direct sums
of simple objects with Schur's lemma is presemisimple. When finite biproducts exist, idempotents
split, so a semisimple category is a presemisimple category with finite biproducts.

## Main results

* `SharedLemmasB.isPresemisimple_iff`: presemisimple categories by Schur's lemma.
* `SharedLemmasB.isIdempotentComplete_of_isPresemisimple`: the splitting of idempotents.
* `SharedLemmasB.isSemisimpleCategory_iff_isPresemisimple`: semisimple categories.
-/

universe v u

open CategoryTheory CategoryTheory.Limits

namespace SharedLemmasB

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A morphism out of a semisimple object is zero when it is zero on every simple object over
that object. -/
theorem eq_zero_of_forall_simple {X Y : C} (hX : IsSemisimpleObject X) (f : X ⟶ Y)
    (h : ∀ (S : C) (_ : Simple S) (g : S ⟶ X), g ≫ f = 0) : f = 0 := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := hX
  rw [← cancel_epi e.hom, comp_zero, ← Category.id_comp (e.hom ≫ f), ← IsBilimit.total hb,
    Preadditive.sum_comp]
  exact Finset.sum_eq_zero fun j _ => by
    rw [Category.assoc, ← Category.assoc (b.ι j), h (S j) (hS j), comp_zero]

/-- **Schur's lemma in a presemisimple category**: a nonzero morphism between simple objects is an
isomorphism. -/
theorem isIso_of_ne_zero [IsPresemisimple C] {S T : C} (hS : Simple S) (hT : Simple T)
    {f : S ⟶ T} (hf : f ≠ 0) : IsIso f := by
  have : Mono f := Preadditive.mono_of_cancel_zero f fun {X} g hg =>
    eq_zero_of_forall_simple (IsPresemisimple.isSemisimpleObject X) g fun R hR a => by
      by_contra ha
      exact IsPresemisimple.comp_ne_zero ha hf (by rw [Category.assoc, hg, comp_zero])
  exact isIso_of_mono_of_nonzero hf

/-- A category is presemisimple exactly when every object is a finite direct sum of simple objects
and every nonzero morphism between simple objects is an isomorphism. -/
theorem isPresemisimple_iff :
    IsPresemisimple C ↔ (∀ X : C, IsSemisimpleObject X) ∧
      ∀ {S T : C}, Simple S → Simple T → ∀ {f : S ⟶ T}, f ≠ 0 → IsIso f :=
  ⟨fun h => ⟨h.isSemisimpleObject, fun {_ _} hS hT {_} hf => isIso_of_ne_zero hS hT hf⟩,
    fun ⟨hC, hiso⟩ =>
      { isSemisimpleObject := hC
        comp_ne_zero := fun {_ _ _} hX hY _ {f g} hf hg hfg => by
          have := hiso hX hY hf
          exact hg (by rw [← cancel_epi f, hfg, comp_zero]) }⟩

/-- In a presemisimple category with finite biproducts every idempotent splits: its image is the
direct sum of a maximal family of simple summands on which the idempotent is a split
monomorphism. -/
theorem isIdempotentComplete_of_isPresemisimple [IsPresemisimple C] [HasFiniteBiproducts C] :
    IsIdempotentComplete C := by
  refine ⟨fun X p hp => ?_⟩
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject X
  let ι (j : Fin n) : S j ⟶ X := b.ι j ≫ e.hom
  let π (j : Fin n) : X ⟶ S j := e.inv ≫ b.π j
  have htotal : ∑ j, π j ≫ ι j = 𝟙 X := by
    have h : ∑ j, π j ≫ ι j = e.inv ≫ (∑ j, b.π j ≫ b.ι j) ≫ e.hom := by
      simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc, ι, π]
    rw [h, IsBilimit.total hb, Category.id_comp, e.inv_hom_id]
  -- the families of summands on which `p` is a split monomorphism
  let Good (J : Finset (Fin n)) (ρ : ∀ j, X ⟶ S j) : Prop := ∀ i ∈ J, ∀ j ∈ J,
    ι i ≫ p ≫ ρ j = if h : i = j then eqToHom (congrArg S h) else 0
  obtain ⟨J, ⟨ρ, hρ⟩, hJ⟩ : ∃ J, Maximal (fun J => ∃ ρ, Good J ρ) J :=
    (Set.toFinite {J | ∃ ρ, Good J ρ}).exists_maximal ⟨∅, fun _ => 0, by simp [Good]⟩
  let q : X ⟶ X := ∑ j ∈ J, ρ j ≫ ι j ≫ p
  have hq : ∀ i ∈ J, ι i ≫ p ≫ q = ι i ≫ p := fun i hi => by
    simp only [q, Preadditive.comp_sum]
    rw [Finset.sum_eq_single_of_mem i hi fun j hj hji => ?_]
    · have := hρ i hi i hi
      simp only [dite_true, eqToHom_refl] at this
      rw [← Category.assoc p, ← Category.assoc (ι i), this, Category.id_comp]
    · rw [← Category.assoc p, ← Category.assoc (ι i), hρ i hi j hj, dif_neg (Ne.symm hji),
        zero_comp]
  have hπ : ∀ {Y : C} {f : Y ⟶ X}, f ≠ 0 → ∃ k, f ≫ π k ≠ 0 := fun {Y f} hf => by
    by_contra! h
    refine hf ?_
    rw [← Category.comp_id f, ← htotal, Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun k _ => by rw [← Category.assoc, h k, zero_comp]
  have hzero : ∀ i, ι i ≫ p ≫ (𝟙 X - q) = 0 := fun i => by
    by_cases hi : i ∈ J
    · rw [Preadditive.comp_sub, Preadditive.comp_sub, hq i hi, Category.comp_id, sub_self]
    by_contra hu
    obtain ⟨k, hk⟩ := hπ hu
    have := isIso_of_ne_zero (hS i) (hS k) hk
    obtain ⟨z, hzi, hzJ⟩ : ∃ z : X ⟶ S i, ι i ≫ p ≫ z = 𝟙 _ ∧ ∀ j ∈ J, ι j ≫ p ≫ z = 0 := by
      refine ⟨(𝟙 X - q) ≫ π k ≫ inv ((ι i ≫ p ≫ (𝟙 X - q)) ≫ π k), ?_, fun j hj => ?_⟩
      · simpa only [Category.assoc] using IsIso.hom_inv_id ((ι i ≫ p ≫ (𝟙 X - q)) ≫ π k)
      · have h : ι j ≫ p ≫ (𝟙 X - q) = 0 := by
          rw [Preadditive.comp_sub, Preadditive.comp_sub, hq j hj, Category.comp_id, sub_self]
        rw [← Category.assoc p, ← Category.assoc (ι j), h, zero_comp]
    -- the family with `i` added is good too
    have hgood : Good (insert i J) (fun j => if h : i = j then z ≫ eqToHom (congrArg S h) else
        ρ j - z ≫ ι i ≫ p ≫ ρ j) := by
      intro l hl j hj
      have hl' : l ≠ i → l ∈ J := (Finset.mem_insert.1 hl).resolve_left
      rcases eq_or_ne i j with rfl | hij
      · simp only [dite_true, eqToHom_refl, Category.comp_id]
        rcases eq_or_ne l i with rfl | hli
        · simp only [dite_true, eqToHom_refl, hzi]
        · rw [dif_neg hli, hzJ l (hl' hli)]
      · simp only [dif_neg hij, Preadditive.comp_sub]
        rcases eq_or_ne l i with rfl | hli
        · rw [dif_neg hij, reassoc_of% hzi, sub_self]
        · rw [reassoc_of% hzJ l (hl' hli), zero_comp, sub_zero]
          exact hρ l (hl' hli) j ((Finset.mem_insert.1 hj).resolve_left (Ne.symm hij))
    exact hi (hJ ⟨_, hgood⟩ (Finset.subset_insert i J) (Finset.mem_insert_self i J))
  have hpq : p ≫ q = p := by
    have h : (∑ j, π j ≫ ι j) ≫ p ≫ (𝟙 X - q) = 0 := by
      rw [Preadditive.sum_comp]
      exact Finset.sum_eq_zero fun i _ => by rw [Category.assoc, hzero i, comp_zero]
    rw [htotal, Category.id_comp] at h
    rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero] at h
    exact h.symm
  refine ⟨⨁ fun j : J => S j, biproduct.desc fun j => ι j ≫ p, biproduct.lift fun j => p ≫ ρ j,
    ?_, ?_⟩
  · refine biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => ?_
    simp only [biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_π, Category.comp_id,
      biproduct.ι_π]
    rw [← Category.assoc p p, hp, hρ i i.2 j j.2]
    simp only [Subtype.ext_iff]
  · rw [biproduct.lift_desc]
    conv_rhs => rw [← hpq]
    simp only [q, Preadditive.comp_sum, Category.assoc]
    exact Finset.sum_coe_sort J fun j => p ≫ ρ j ≫ ι j ≫ p

/-- A category is semisimple exactly when it is presemisimple and has finite biproducts. -/
theorem isSemisimpleCategory_iff_isPresemisimple :
    IsSemisimpleCategory C ↔ IsPresemisimple C ∧ HasFiniteBiproducts C := by
  refine ⟨fun h => ⟨h.toIsPresemisimple, h.toHasFiniteBiproducts⟩, fun ⟨_, _⟩ => ?_⟩
  have := isIdempotentComplete_of_isPresemisimple (C := C)
  exact {}

end SharedLemmasB
