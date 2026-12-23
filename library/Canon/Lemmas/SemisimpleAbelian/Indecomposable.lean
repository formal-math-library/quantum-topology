/-
Linear categories with regular morphisms, split idempotents and finite-dimensional
endomorphism spaces: decomposition into objects whose endomorphisms form a division
ring, and recognition of (multi)fusion categories without a list of simple objects.
-/
import Canon.Lemmas.SemisimpleAbelian.Fusion
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Decomposition into indecomposable objects in regular categories

Throughout, `hreg` says that every morphism `f` of the category is (von Neumann)
regular: `f ≫ g ≫ f = f` for some `g`.

* `isIso_of_regular_of_division`: the objects each of whose endomorphisms is zero or
  invertible form a Schur class; `isIso_of_regular_of_scalar` is the case of objects whose
  endomorphisms are the scalars.
* `exists_decomposition_of_finrank_le`, `exists_bicone_of_regular`: if idempotents split
  and the endomorphisms of `X` form a finite-dimensional space over a field, `X` is a
  finite direct sum of non-zero objects without non-trivial idempotents; with `hreg` each
  endomorphism of a summand is zero or invertible.
* `exists_smul_id_of_division`, `exists_split_bicone_of_regular`,
  `exists_split_decomposition_of_regular`: over an algebraically closed field the
  summands have only scalar endomorphisms.
* `exists_list_of_generators`: finitely many objects that map non-trivially to every
  non-zero object of a Schur class bound its isomorphism classes.
* `isSemisimple_of_regular`, `isLocallyFinite_of_regular`, `isFiniteAbelian_of_regular`,
  `isMultifusion_of_regular`, `isFusion_of_regular`: the classes of
  `Canon.TensorCat.Basic`, for a category given by such properties of its morphisms
  rather than by a list of its simple objects. The field need not be algebraically
  closed.
-/

namespace SemisimpleAbelian

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w v u

section Division

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- In a category whose morphisms are all regular, a non-zero morphism between two objects
each of whose endomorphisms is zero or invertible is an isomorphism: these objects form a
Schur class. -/
theorem isIso_of_regular_of_division
    (hreg : ∀ {X Y : C} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f)
    {S T : C} (hS : ∀ f : S ⟶ S, f = 0 ∨ IsIso f) (hT : ∀ f : T ⟶ T, f = 0 ∨ IsIso f)
    (t : S ⟶ T) (ht : t ≠ 0) : IsIso t := by
  obtain ⟨g, hg⟩ := hreg t
  have h1 : t ≫ g ≠ 0 := fun h => ht (by rw [← hg, ← Category.assoc, h, zero_comp])
  have h2 : g ≫ t ≠ 0 := fun h => ht (by rw [← hg, h, comp_zero])
  have i1 : IsIso (t ≫ g) := (hS _).resolve_left h1
  have i2 : IsIso (g ≫ t) := (hT _).resolve_left h2
  have e1 : t ≫ g = 𝟙 S := by
    rw [← cancel_epi (t ≫ g), Category.comp_id, Category.assoc, ← Category.assoc g,
      ← Category.assoc, hg]
  have e2 : g ≫ t = 𝟙 T := by
    rw [← cancel_epi (g ≫ t), Category.comp_id, Category.assoc, hg]
  exact ⟨g, e1, e2⟩

/-- In a category whose morphisms are all regular, every endomorphism of an object
without idempotents other than zero and the identity is zero or invertible. -/
theorem eq_zero_or_isIso_of_idempotents
    (hreg : ∀ {X Y : C} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f)
    {X : C} (hX : ∀ e : X ⟶ X, e ≫ e = e → e = 0 ∨ e = 𝟙 X) (f : X ⟶ X) :
    f = 0 ∨ IsIso f := by
  by_cases hf : f = 0
  · exact Or.inl hf
  · right
    obtain ⟨g, hg⟩ := hreg f
    have e1 : f ≫ g = 𝟙 X := by
      refine (hX (f ≫ g) ?_).resolve_left fun h => hf ?_
      · rw [Category.assoc, ← Category.assoc g, ← Category.assoc, hg]
      · rw [← hg, ← Category.assoc, h, zero_comp]
    have e2 : g ≫ f = 𝟙 X := by
      refine (hX (g ≫ f) ?_).resolve_left fun h => hf ?_
      · rw [Category.assoc, hg]
      · rw [← hg, h, comp_zero]
    exact ⟨g, e1, e2⟩

end Division

section Decomposition

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- If an object `Z` is a retract of `X`, not through an isomorphism, and the endomorphisms
of `X` form a finite-dimensional space, then those of `Z` form a space of smaller
dimension. -/
theorem finrank_end_lt_of_retract {X Z : C} (hX : Module.Finite k (X ⟶ X)) (i : Z ⟶ X)
    (p : X ⟶ Z) (hip : i ≫ p = 𝟙 Z) (hne : p ≫ i ≠ 𝟙 X) :
    Module.Finite k (Z ⟶ Z) ∧ Module.finrank k (Z ⟶ Z) < Module.finrank k (X ⟶ X) := by
  let φ : (Z ⟶ Z) →ₗ[k] (X ⟶ X) := (Linear.leftComp k X p).comp (Linear.rightComp k Z i)
  have hφ : ∀ f, φ f = p ≫ f ≫ i := fun f => rfl
  have hinj : Function.Injective φ := by
    intro f g hfg
    have h : i ≫ (p ≫ f ≫ i) ≫ p = i ≫ (p ≫ g ≫ i) ≫ p := by rw [← hφ, ← hφ, hfg]
    simpa only [Category.assoc, hip, Category.comp_id, reassoc_of% hip] using h
  have hfin : Module.Finite k (Z ⟶ Z) := Module.Finite.of_injective φ hinj
  refine ⟨hfin, lt_of_le_of_ne (LinearMap.finrank_le_finrank_of_injective hinj) fun heq =>
    hne ?_⟩
  have hsurj : Function.Surjective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).1 hinj
  obtain ⟨f, hf⟩ := hsurj (𝟙 X - p ≫ i)
  have hidem : (𝟙 X - p ≫ i) ≫ (𝟙 X - p ≫ i) = 𝟙 X - p ≫ i :=
    Idempotents.idem_of_id_sub_idem _
      (by rw [Category.assoc, ← Category.assoc i, hip, Category.id_comp])
  have h0 : (𝟙 X - p ≫ i) ≫ (𝟙 X - p ≫ i) = 0 := by
    nth_rewrite 2 [← hf]
    rw [hφ, ← Category.assoc, Preadditive.sub_comp, Category.id_comp, Category.assoc, hip,
      Category.comp_id, sub_self, zero_comp]
  rw [hidem, sub_eq_zero] at h0
  exact h0.symm

/-- In a linear category with split idempotents, an object whose endomorphisms form a
space of dimension at most `n` is a direct sum, indexed by a finite type, of non-zero
objects without idempotents other than zero and the identity. -/
theorem exists_decomposition_of_finrank_le [IsIdempotentComplete C] (n : ℕ) :
    ∀ X : C, Module.Finite k (X ⟶ X) → Module.finrank k (X ⟶ X) ≤ n →
      ∃ (α : Type) (_ : Fintype α) (S : α → C) (ι : ∀ a, S a ⟶ X) (π : ∀ a, X ⟶ S a),
        (∀ a, 𝟙 (S a) ≠ 0 ∧ ∀ e : S a ⟶ S a, e ≫ e = e → e = 0 ∨ e = 𝟙 (S a)) ∧
        (∀ a, ι a ≫ π a = 𝟙 (S a)) ∧ (∀ a a', a ≠ a' → ι a ≫ π a' = 0) ∧
        ∑ a, π a ≫ ι a = 𝟙 X := by
  have hzero : ∀ X : C, 𝟙 X = 0 →
      ∃ (α : Type) (_ : Fintype α) (S : α → C) (ι : ∀ a, S a ⟶ X) (π : ∀ a, X ⟶ S a),
        (∀ a, 𝟙 (S a) ≠ 0 ∧ ∀ e : S a ⟶ S a, e ≫ e = e → e = 0 ∨ e = 𝟙 (S a)) ∧
        (∀ a, ι a ≫ π a = 𝟙 (S a)) ∧ (∀ a a', a ≠ a' → ι a ≫ π a' = 0) ∧
        ∑ a, π a ≫ ι a = 𝟙 X := fun X h0 =>
    ⟨PEmpty, inferInstance, fun a => a.elim, fun a => a.elim, fun a => a.elim,
      fun a => a.elim, fun a => a.elim, fun a => a.elim, by
        rw [h0, Finset.univ_eq_empty, Finset.sum_empty]⟩
  induction n with
  | zero =>
    intro X hX hn
    have : Subsingleton (X ⟶ X) := Module.finrank_zero_iff.1 (Nat.le_zero.1 hn)
    exact hzero X (Subsingleton.elim _ _)
  | succ n ih =>
    intro X hX hn
    by_cases h0 : 𝟙 X = 0
    · exact hzero X h0
    by_cases hidem : ∀ e : X ⟶ X, e ≫ e = e → e = 0 ∨ e = 𝟙 X
    · exact ⟨PUnit, inferInstance, fun _ => X, fun _ => 𝟙 X, fun _ => 𝟙 X,
        fun _ => ⟨h0, hidem⟩, fun _ => Category.id_comp _,
        fun a a' h => (h (Subsingleton.elim _ _)).elim, by
          rw [Fintype.sum_unique, Category.id_comp]⟩
    · obtain ⟨e, he, he0, he1⟩ : ∃ e : X ⟶ X, e ≫ e = e ∧ e ≠ 0 ∧ e ≠ 𝟙 X := by
        by_contra hcon
        refine hidem fun e he => ?_
        by_contra h
        exact hcon ⟨e, he, fun h0 => h (Or.inl h0), fun h1 => h (Or.inr h1)⟩
      obtain ⟨X₁, i₁, p₁, hip₁, hpi₁⟩ := IsIdempotentComplete.idempotents_split X e he
      have he' : (𝟙 X - e) ≫ (𝟙 X - e) = 𝟙 X - e := Idempotents.idem_of_id_sub_idem e he
      obtain ⟨X₂, i₂, p₂, hip₂, hpi₂⟩ := IsIdempotentComplete.idempotents_split X _ he'
      obtain ⟨hf₁, hlt₁⟩ := finrank_end_lt_of_retract k hX i₁ p₁ hip₁ (by rw [hpi₁]; exact he1)
      obtain ⟨hf₂, hlt₂⟩ := finrank_end_lt_of_retract k hX i₂ p₂ hip₂ (by
        rw [hpi₂]
        intro h
        exact he0 (by rwa [sub_eq_self] at h))
      obtain ⟨α, _, S, ι, π, hS, h1, h2, h3⟩ := ih X₁ hf₁ (by omega)
      obtain ⟨β, _, T, ι', π', hT, h1', h2', h3'⟩ := ih X₂ hf₂ (by omega)
      have h12 : i₁ ≫ p₂ = 0 := by
        have : i₁ ≫ p₂ = (i₁ ≫ p₁ ≫ i₁) ≫ (p₂ ≫ i₂) ≫ p₂ := by
          rw [← Category.assoc i₁ p₁, hip₁, Category.id_comp, Category.assoc, hip₂,
            Category.comp_id]
        rw [this, hpi₁, hpi₂, Category.assoc, ← Category.assoc e, Preadditive.comp_sub,
          Category.comp_id, he, sub_self, zero_comp, comp_zero]
      have h21 : i₂ ≫ p₁ = 0 := by
        have : i₂ ≫ p₁ = (i₂ ≫ p₂ ≫ i₂) ≫ (p₁ ≫ i₁) ≫ p₁ := by
          rw [← Category.assoc i₂ p₂, hip₂, Category.id_comp, Category.assoc, hip₁,
            Category.comp_id]
        rw [this, hpi₁, hpi₂, Category.assoc, ← Category.assoc (𝟙 X - e), Preadditive.sub_comp,
          Category.id_comp, he, sub_self, zero_comp, comp_zero]
      refine ⟨α ⊕ β, inferInstance, Sum.elim S T,
        fun a => match a with
          | Sum.inl a => ι a ≫ i₁
          | Sum.inr b => ι' b ≫ i₂,
        fun a => match a with
          | Sum.inl a => p₁ ≫ π a
          | Sum.inr b => p₂ ≫ π' b, ?_, ?_, ?_, ?_⟩
      · rintro (a | b)
        · exact hS a
        · exact hT b
      · rintro (a | b)
        · change (ι a ≫ i₁) ≫ p₁ ≫ π a = 𝟙 (S a)
          rw [Category.assoc, ← Category.assoc i₁, hip₁, Category.id_comp, h1]
        · change (ι' b ≫ i₂) ≫ p₂ ≫ π' b = 𝟙 (T b)
          rw [Category.assoc, ← Category.assoc i₂, hip₂, Category.id_comp, h1']
      · rintro (a | b) (a' | b') hne
        · change (ι a ≫ i₁) ≫ p₁ ≫ π a' = 0
          rw [Category.assoc, ← Category.assoc i₁, hip₁, Category.id_comp,
            h2 a a' fun h => hne (congrArg Sum.inl h)]
        · change (ι a ≫ i₁) ≫ p₂ ≫ π' b' = 0
          rw [Category.assoc, ← Category.assoc i₁, h12, zero_comp, comp_zero]
        · change (ι' b ≫ i₂) ≫ p₁ ≫ π a' = 0
          rw [Category.assoc, ← Category.assoc i₂, h21, zero_comp, comp_zero]
        · change (ι' b ≫ i₂) ≫ p₂ ≫ π' b' = 0
          rw [Category.assoc, ← Category.assoc i₂, hip₂, Category.id_comp,
            h2' b b' fun h => hne (congrArg Sum.inr h)]
      · rw [Fintype.sum_sum_type]
        have e1 : ∑ a, (p₁ ≫ π a) ≫ ι a ≫ i₁ = e := by
          have : ∑ a, (p₁ ≫ π a) ≫ ι a ≫ i₁ = p₁ ≫ (∑ a, π a ≫ ι a) ≫ i₁ := by
            rw [Preadditive.sum_comp, Preadditive.comp_sum]
            exact Finset.sum_congr rfl fun a _ => by simp only [Category.assoc]
          rw [this, h3, Category.id_comp, hpi₁]
        have e2 : ∑ b, (p₂ ≫ π' b) ≫ ι' b ≫ i₂ = 𝟙 X - e := by
          have : ∑ b, (p₂ ≫ π' b) ≫ ι' b ≫ i₂ = p₂ ≫ (∑ b, π' b ≫ ι' b) ≫ i₂ := by
            rw [Preadditive.sum_comp, Preadditive.comp_sum]
            exact Finset.sum_congr rfl fun a _ => by simp only [Category.assoc]
          rw [this, h3', Category.id_comp, hpi₂]
        exact (congrArg₂ (· + ·) e1 e2).trans (add_sub_cancel e (𝟙 X))

omit [Linear k C] in
/-- Inclusions and projections of a direct sum indexed by a finite type, relabelled by
`Fin n`, form a bilimit bicone. -/
theorem exists_bicone_of_decomposition {X : C} {α : Type*} [Fintype α] (S : α → C)
    (ι : ∀ a, S a ⟶ X) (π : ∀ a, X ⟶ S a) (h1 : ∀ a, ι a ≫ π a = 𝟙 (S a))
    (h2 : ∀ a a', a ≠ a' → ι a ≫ π a' = 0) (h3 : ∑ a, π a ≫ ι a = 𝟙 X) :
    ∃ (n : ℕ) (c : Fin n → α) (b : Bicone fun j => S (c j)),
      Nonempty b.IsBilimit ∧ b.pt = X := by
  classical
  obtain ⟨n, ⟨e⟩⟩ : ∃ n, Nonempty (α ≃ Fin n) := ⟨_, ⟨Fintype.equivFin α⟩⟩
  let b : Bicone fun j => S (e.symm j) :=
    { pt := X
      π := fun j => π (e.symm j)
      ι := fun j => ι (e.symm j)
      ι_π := fun j j' => by
        by_cases h : j = j'
        · subst h
          rw [dif_pos rfl, eqToHom_refl]
          exact h1 _
        · rw [dif_neg h]
          exact h2 _ _ fun h' => h (e.symm.injective h') }
  refine ⟨n, e.symm, b, ⟨isBilimitOfTotal b ?_⟩, rfl⟩
  exact (Equiv.sum_comp e.symm fun a => π a ≫ ι a).trans h3

/-- The endomorphisms of a retract of an object with a finite-dimensional space of
endomorphisms form a finite-dimensional space. -/
theorem finite_end_of_retract {X Z : C} (hX : Module.Finite k (X ⟶ X)) (i : Z ⟶ X)
    (p : X ⟶ Z) (hip : i ≫ p = 𝟙 Z) : Module.Finite k (Z ⟶ Z) := by
  refine Module.Finite.of_injective
    ((Linear.leftComp k X p).comp (Linear.rightComp k Z i)) fun f g hfg => ?_
  have h : i ≫ (p ≫ f ≫ i) ≫ p = i ≫ (p ≫ g ≫ i) ≫ p := congrArg (fun t => i ≫ t ≫ p) hfg
  simpa only [Category.assoc, hip, Category.comp_id, reassoc_of% hip] using h

/-- In a linear category with split idempotents whose morphisms are all regular, an
object with a finite-dimensional space of endomorphisms is a finite direct sum of non-zero
objects each of whose endomorphisms is zero or invertible. -/
theorem exists_bicone_of_regular [IsIdempotentComplete C]
    (hreg : ∀ {X Y : C} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f)
    (X : C) (hX : Module.Finite k (X ⟶ X)) :
    ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ a, 𝟙 (S a) ≠ 0 ∧ ∀ f : S a ⟶ S a, f = 0 ∨ IsIso f) ∧
        Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) := by
  obtain ⟨α, _, S, ι, π, hS, h1, h2, h3⟩ :=
    exists_decomposition_of_finrank_le k _ X hX le_rfl
  obtain ⟨n, c, b, hb, hpt⟩ := exists_bicone_of_decomposition S ι π h1 h2 h3
  exact ⟨n, fun j => S (c j), b,
    fun j => ⟨(hS (c j)).1, eq_zero_or_isIso_of_idempotents hreg (hS (c j)).2⟩, hb,
    ⟨eqToIso hpt.symm⟩⟩

/-- Over an algebraically closed field, an object whose endomorphisms are zero or
invertible and form a finite-dimensional space has only scalar endomorphisms. -/
theorem exists_smul_id_of_division [IsAlgClosed k] {S : C}
    (hS : ∀ f : S ⟶ S, f = 0 ∨ IsIso f) (hfin : Module.Finite k (S ⟶ S)) (f : S ⟶ S) :
    ∃ c : k, f = c • 𝟙 S := by
  by_cases h0 : 𝟙 S = 0
  · exact ⟨0, by rw [zero_smul, ← Category.comp_id f, h0, comp_zero]⟩
  · have hiff : ∀ g : S ⟶ S, IsIso g ↔ g ≠ 0 := fun g =>
      ⟨fun hg hg0 => h0 (by
          have h := IsIso.inv_hom_id g
          nth_rewrite 2 [hg0] at h
          rw [comp_zero] at h
          exact h.symm),
        fun hg => (hS g).resolve_left hg⟩
    have h1 : Module.finrank k (S ⟶ S) = 1 := finrank_endomorphism_eq_one k hiff
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (𝟙 S) h0).mp h1 f
    exact ⟨c, hc.symm⟩

/-- Over an algebraically closed field, in a linear category with split idempotents whose
morphisms are all regular, an object with a finite-dimensional space of endomorphisms is a
finite direct sum of non-zero objects whose endomorphisms are the scalars. -/
theorem exists_split_bicone_of_regular [IsAlgClosed k] [IsIdempotentComplete C]
    (hreg : ∀ {X Y : C} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f)
    (X : C) (hX : Module.Finite k (X ⟶ X)) :
    ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ a, 𝟙 (S a) ≠ 0 ∧ ∀ f : S a ⟶ S a, ∃ c : k, f = c • 𝟙 (S a)) ∧
        Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) := by
  obtain ⟨n, S, b, hS, hb, ⟨φ⟩⟩ := exists_bicone_of_regular k hreg X hX
  refine ⟨n, S, b, fun a => ⟨(hS a).1, exists_smul_id_of_division k (hS a).2 ?_⟩, hb, ⟨φ⟩⟩
  refine finite_end_of_retract k hX (b.ι a ≫ φ.inv) (φ.hom ≫ b.π a) ?_
  rw [Category.assoc, ← Category.assoc φ.inv, Iso.inv_hom_id, Category.id_comp,
    bicone_ι_π_self]

/-- An object whose endomorphisms are scalar multiples of the identity has only zero
and invertible endomorphisms. -/
theorem eq_zero_or_isIso_of_scalar {S : C} (hS : ∀ f : S ⟶ S, ∃ c : k, f = c • 𝟙 S)
    (f : S ⟶ S) : f = 0 ∨ IsIso f := by
  obtain ⟨c, rfl⟩ := hS f
  by_cases hc : c = 0
  · left
    rw [hc, zero_smul]
  · right
    refine ⟨c⁻¹ • 𝟙 S, ?_, ?_⟩ <;>
      rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul]
    · rw [mul_inv_cancel₀ hc, one_smul]
    · rw [inv_mul_cancel₀ hc, one_smul]

/-- In a linear category whose morphisms are all regular, a non-zero morphism between two
objects whose endomorphisms are scalar multiples of the identity is an isomorphism. -/
theorem isIso_of_regular_of_scalar
    (hreg : ∀ {X Y : C} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f)
    {S T : C} (hS : ∀ f : S ⟶ S, ∃ c : k, f = c • 𝟙 S)
    (hT : ∀ f : T ⟶ T, ∃ c : k, f = c • 𝟙 T) (t : S ⟶ T) (ht : t ≠ 0) : IsIso t :=
  isIso_of_regular_of_division hreg (eq_zero_or_isIso_of_scalar k hS)
    (eq_zero_or_isIso_of_scalar k hT) t ht

/-- The conclusion of `exists_split_bicone_of_regular` in terms of inclusions and
projections of the object itself: they are orthogonal and their composites add up to
the identity. -/
theorem exists_split_decomposition_of_regular [IsAlgClosed k] [IsIdempotentComplete C]
    (hreg : ∀ {X Y : C} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f)
    (X : C) (hX : Module.Finite k (X ⟶ X)) :
    ∃ (n : ℕ) (S : Fin n → C) (ι : ∀ a, S a ⟶ X) (π : ∀ a, X ⟶ S a),
      (∀ a, ∀ f : S a ⟶ S a, ∃ c : k, f = c • 𝟙 (S a)) ∧ (∀ a, 𝟙 (S a) ≠ 0) ∧
        (∀ a, ι a ≫ π a = 𝟙 (S a)) ∧ (∀ a a', a ≠ a' → ι a ≫ π a' = 0) ∧
        ∑ a, π a ≫ ι a = 𝟙 X := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨φ⟩⟩ := exists_split_bicone_of_regular k hreg X hX
  refine ⟨n, S, fun a => b.ι a ≫ φ.inv, fun a => φ.hom ≫ b.π a, fun a => (hS a).2,
    fun a => (hS a).1, fun a => ?_, fun a a' h => ?_, ?_⟩
  · rw [Category.assoc, ← Category.assoc φ.inv, Iso.inv_hom_id, Category.id_comp,
      bicone_ι_π_self]
  · rw [Category.assoc, ← Category.assoc φ.inv, Iso.inv_hom_id, Category.id_comp,
      bicone_ι_π_ne b h]
  · have : ∑ a, (φ.hom ≫ b.π a) ≫ b.ι a ≫ φ.inv = φ.hom ≫ (∑ a, b.π a ≫ b.ι a) ≫ φ.inv := by
      rw [Preadditive.sum_comp, Preadditive.comp_sum]
      exact Finset.sum_congr rfl fun a _ => by simp only [Category.assoc]
    rw [this, IsBilimit.total hb, Category.id_comp, Iso.hom_inv_id]

end Decomposition

section Generators

variable {C : Type u} [Category.{v} C] [Preadditive C] (P : C → Prop)

/-- If every object is covered by finitely many objects of a Schur class `P`, and every
non-zero object of `P` receives a non-zero morphism from one of finitely many objects
`G j`, then the objects of `P` covering the `G j` list the non-zero objects of `P` up to
isomorphism. -/
theorem exists_list_of_generators
    (schur : ∀ {S T : C}, P S → P T → ∀ t : S ⟶ T, t ≠ 0 → IsIso t)
    (hdec : ∀ X : C, ∃ (n : ℕ) (S : Fin n → C) (ι : ∀ a, S a ⟶ X) (π : ∀ a, X ⟶ S a),
      (∀ a, P (S a)) ∧ ∑ a, π a ≫ ι a = 𝟙 X)
    {J : Type*} [Finite J] (G : J → C)
    (hG : ∀ A : C, P A → 𝟙 A ≠ 0 → ∃ (j : J) (f : G j ⟶ A), f ≠ 0) :
    ∃ (m : ℕ) (R : Fin m → C), ∀ A : C, P A → IsZero A ∨ ∃ j, Nonempty (A ≅ R j) := by
  classical
  have := Fintype.ofFinite J
  choose n S ι π hS hcov using fun j => hdec (G j)
  obtain ⟨m, ⟨e⟩⟩ : ∃ m, Nonempty ((Σ j, Fin (n j)) ≃ Fin m) := ⟨_, ⟨Fintype.equivFin _⟩⟩
  refine ⟨m, fun t => S (e.symm t).1 (e.symm t).2, fun A hA => ?_⟩
  by_cases h0 : 𝟙 A = 0
  · exact Or.inl ((IsZero.iff_id_eq_zero A).2 h0)
  · right
    obtain ⟨j, f, hf⟩ := hG A hA h0
    obtain ⟨a, ha⟩ : ∃ a, ι j a ≫ f ≠ 0 := by
      by_contra hcon
      exact hf (eq_zero_of_forall_ι_comp (ι j) (π j) (hcov j) f fun a => by
        by_contra h
        exact hcon ⟨a, h⟩)
    have := schur (hS j a) hA (ι j a ≫ f) ha
    refine ⟨e ⟨j, a⟩, ⟨(asIso (ι j a ≫ f)).symm ≪≫ eqToIso ?_⟩⟩
    change S j a = S (e.symm (e ⟨j, a⟩)).1 (e.symm (e ⟨j, a⟩)).2
    rw [Equiv.symm_apply_apply]

end Generators

section Recognition

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [IsIdempotentComplete C]

/-- In a linear category with split idempotents, regular morphisms and finite-dimensional
spaces of endomorphisms, every object is a finite biproduct of objects each of whose
endomorphisms is zero or invertible. -/
theorem forall_bicone_of_regular
    (hreg : ∀ {X Y : C} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f)
    (hend : ∀ X : C, Module.Finite k (X ⟶ X)) (X : C) :
    ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ a, ∀ f : S a ⟶ S a, f = 0 ∨ IsIso f) ∧ Nonempty b.IsBilimit ∧
        Nonempty (X ≅ b.pt) := by
  obtain ⟨n, S, b, hS, hb, hφ⟩ := exists_bicone_of_regular k hreg X (hend X)
  exact ⟨n, S, b, fun a => (hS a).2, hb, hφ⟩

/-- A linear category with split idempotents, regular morphisms and finite-dimensional
spaces of endomorphisms is semisimple. -/
theorem isSemisimple_of_regular
    (hreg : ∀ {X Y : C} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f)
    (hend : ∀ X : C, Module.Finite k (X ⟶ X)) : IsSemisimple C :=
  isSemisimple_of_schur C (fun S => ∀ f : S ⟶ S, f = 0 ∨ IsIso f)
    (isIso_of_regular_of_division hreg) (forall_bicone_of_regular k hreg hend)

variable [HasFiniteBiproducts C]

/-- A linear category with finite biproducts, split idempotents, regular morphisms and
finite-dimensional morphism spaces is locally finite. -/
theorem isLocallyFinite_of_regular
    (hreg : ∀ {X Y : C} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f)
    (hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y)) : IsLocallyFinite k C :=
  isLocallyFinite_of_schur k (fun S => ∀ f : S ⟶ S, f = 0 ∨ IsIso f)
    (isIso_of_regular_of_division hreg) (fun S T _ _ => hfin S T)
    (forall_bicone_of_regular k hreg fun X => hfin X X)

/-- A linear category with finite biproducts, split idempotents, regular morphisms and
finite-dimensional morphism spaces, in which every non-zero object receives a non-zero
morphism from one of finitely many objects, is a finite abelian category. -/
theorem isFiniteAbelian_of_regular
    (hreg : ∀ {X Y : C} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f)
    (hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y)) {J : Type*} [Finite J] (G : J → C)
    (hG : ∀ A : C, 𝟙 A ≠ 0 → ∃ (j : J) (f : G j ⟶ A), f ≠ 0) : IsFiniteAbelian k C := by
  have hdec := forall_bicone_of_regular k hreg fun X : C => hfin X X
  obtain ⟨m, R, hR⟩ := exists_list_of_generators (fun S : C => ∀ f : S ⟶ S, f = 0 ∨ IsIso f)
    (isIso_of_regular_of_division hreg)
    (exists_cover_of_forall_bicone (fun S : C => ∀ f : S ⟶ S, f = 0 ∨ IsIso f) hdec) G
    fun A _ hA => hG A hA
  exact isFiniteAbelian_of_schur k (fun S => ∀ f : S ⟶ S, f = 0 ∨ IsIso f)
    (isIso_of_regular_of_division hreg) (fun S T _ _ => hfin S T) hdec R hR

variable [MonoidalCategory C]

/-- Recognition of multifusion categories without a list of simple objects: a rigid
monoidal linear category with bilinear tensor product, finite biproducts, split
idempotents, regular morphisms and finite-dimensional morphism spaces, in which every
non-zero object receives a non-zero morphism from one of finitely many objects. -/
theorem isMultifusion_of_regular
    (hreg : ∀ {X Y : C} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f)
    (hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y)) {J : Type*} [Finite J] (G : J → C)
    (hG : ∀ A : C, 𝟙 A ≠ 0 → ∃ (j : J) (f : G j ⟶ A), f ≠ 0)
    (hrigid : Nonempty (RigidCategory C)) (hadd : MonoidalPreadditive C)
    (hlin : MonoidalLinear k C) : IsMultifusion k C := by
  have h1 := isFiniteAbelian_of_regular k hreg hfin G hG
  have h2 := isSemisimple_of_regular k hreg fun X : C => hfin X X
  exact
    { toIsLocallyFinite := h1.toIsLocallyFinite
      rigid := hrigid
      monoidalPreadditiveB := hadd
      monoidalLinear := hlin
      enoughProjectives := h1.enoughProjectives
      finite_simples := h1.finite_simples
      isSemisimpleObject := h2.isSemisimpleObject }

/-- Recognition of fusion categories without a list of simple objects: as
`isMultifusion_of_regular`, with the endomorphisms of the unit object the scalars. -/
theorem isFusion_of_regular
    (hreg : ∀ {X Y : C} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f)
    (hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y)) {J : Type*} [Finite J] (G : J → C)
    (hG : ∀ A : C, 𝟙 A ≠ 0 → ∃ (j : J) (f : G j ⟶ A), f ≠ 0)
    (hrigid : Nonempty (RigidCategory C)) (hadd : MonoidalPreadditive C)
    (hlin : MonoidalLinear k C)
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) : IsFusion k C :=
  { toIsMultifusion := isMultifusion_of_regular k hreg hfin G hG hrigid hadd hlin
    unit_end := hunit }

end Recognition

end SemisimpleAbelian
