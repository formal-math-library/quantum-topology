/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.TwoThree
import Mathlib.LinearAlgebra.Trace

/-!
# Resolutions of objects by families of morphisms

A family of morphisms `φ x : Z x ⟶ Y`, `x ∈ s`, resolves `Y` when it consists of the inclusions
of a direct sum decomposition of `Y`.  Trees of triangles are built from such families: they are
closed under composition, tensor products and change of the index.  A resolution by simple
objects gives bases of the morphisms from a simple object, so the trace of a composition.

## Main definitions

* `StateSum.IsResolution`: a family of inclusions of a direct sum decomposition.

## Main results

* `StateSum.IsResolution.tensor`, `StateSum.IsResolution.bind`: products and composition.
* `StateSum.isResolution_of_isDualPair`: dual bases of the morphisms from simple objects resolve.
* `StateSum.IsResolution.exists_basis`, `StateSum.IsResolution.trace_rightComp`: the morphisms
  from a simple object.
-/

open CategoryTheory MonoidalCategory TensorNetwork

universe u v₁ u₁

namespace StateSum

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C]

/-- The morphisms `φ x` with `x ∈ s` are the inclusions of a direct sum decomposition of `Y`. -/
def IsResolution {ι : Type*} {Z : ι → C} {Y : C} (s : Finset ι) (φ : ∀ x, Z x ⟶ Y) : Prop :=
  ∃ φ' : ∀ x, Y ⟶ Z x, (∀ x ∈ s, φ x ≫ φ' x = 𝟙 (Z x)) ∧
    (∀ x ∈ s, ∀ y ∈ s, x ≠ y → φ x ≫ φ' y = 0) ∧ ∑ x ∈ s, φ' x ≫ φ x = 𝟙 Y

namespace IsResolution

variable {ι : Type*} {Z : ι → C} {Y : C} {s : Finset ι} {φ : ∀ x, Z x ⟶ Y}

theorem congr (h : IsResolution s φ) {ψ : ∀ x, Z x ⟶ Y} (he : ∀ x ∈ s, ψ x = φ x) :
    IsResolution s ψ := by
  obtain ⟨φ', h₁, h₂, h₃⟩ := h
  exact ⟨φ', fun x hx => by rw [he x hx, h₁ x hx], fun x hx y hy hne => by
    rw [he x hx, h₂ x hx y hy hne], by
    rw [← h₃]; exact Finset.sum_congr rfl fun x hx => by rw [he x hx]⟩

theorem compIso (h : IsResolution s φ) {Y' : C} (e : Y ≅ Y') :
    IsResolution s fun x => φ x ≫ e.hom := by
  obtain ⟨φ', h₁, h₂, h₃⟩ := h
  refine ⟨fun x => e.inv ≫ φ' x, fun x hx => by simp [h₁ x hx],
    fun x hx y hy hne => by simp [h₂ x hx y hy hne], ?_⟩
  calc ∑ x ∈ s, (e.inv ≫ φ' x) ≫ φ x ≫ e.hom = e.inv ≫ (∑ x ∈ s, φ' x ≫ φ x) ≫ e.hom := by
        simp [Preadditive.comp_sum, Preadditive.sum_comp]
    _ = 𝟙 Y' := by simp [h₃]

/-- Members may be indexed anew and replaced by isomorphic objects. -/
theorem transport (h : IsResolution s φ) {κ : Type*} {W : κ → C} {t : Finset κ}
    (ψ : ∀ y, W y ⟶ Y) (f : κ → ι) (hf : Set.BijOn f t s)
    (he : ∀ y ∈ t, ∃ e : W y ≅ Z (f y), ψ y = e.hom ≫ φ (f y)) : IsResolution t ψ := by
  classical
  obtain ⟨φ', h₁, h₂, h₃⟩ := h
  have : ∀ y, ∃ ψ' : Y ⟶ W y, y ∈ t → ∃ e : W y ≅ Z (f y), ψ y = e.hom ≫ φ (f y) ∧
      ψ' = φ' (f y) ≫ e.inv := by
    intro y
    by_cases hy : y ∈ t
    · obtain ⟨e, he⟩ := he y hy
      exact ⟨φ' (f y) ≫ e.inv, fun _ => ⟨e, he, rfl⟩⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose ψ' hψ' using this
  refine ⟨ψ', fun x hx => ?_, fun x hx y hy hne => ?_, ?_⟩
  · obtain ⟨e, e₁, e₂⟩ := hψ' x hx
    simp [e₁, e₂, reassoc_of% (h₁ _ (hf.mapsTo hx))]
  · obtain ⟨e, e₁, -⟩ := hψ' x hx
    obtain ⟨e', -, e₂⟩ := hψ' y hy
    simp [e₁, e₂, reassoc_of% (h₂ _ (hf.mapsTo hx) _ (hf.mapsTo hy)
      fun he => hne (hf.injOn hx hy he))]
  · rw [← h₃]
    refine Finset.sum_nbij f (fun y hy => hf.mapsTo hy) hf.injOn hf.surjOn fun y hy => ?_
    obtain ⟨e, e₁, e₂⟩ := hψ' y hy
    simp [e₁, e₂]

theorem comap (h : IsResolution s φ) {κ : Type*} {t : Finset κ} (f : κ → ι)
    (hf : Set.BijOn f t s) : IsResolution t fun y => φ (f y) :=
  h.transport _ f hf fun _ _ => ⟨Iso.refl _, (Category.id_comp _).symm⟩

/-- The composite of a resolution with resolutions of its members. -/
theorem bind (h : IsResolution s φ) {κ : ι → Type*} (t : ∀ x, Finset (κ x))
    {W : ∀ x, κ x → C} {χ : ∀ x u, W x u ⟶ Z x} (hχ : ∀ x ∈ s, IsResolution (t x) (χ x)) :
    IsResolution (s.sigma t) fun p : Σ x, κ x => χ p.1 p.2 ≫ φ p.1 := by
  classical
  obtain ⟨φ', h₁, h₂, h₃⟩ := h
  have : ∀ x, ∃ χ' : ∀ u, Z x ⟶ W x u, x ∈ s → (∀ u ∈ t x, χ x u ≫ χ' u = 𝟙 (W x u)) ∧
      (∀ u ∈ t x, ∀ v ∈ t x, u ≠ v → χ x u ≫ χ' v = 0) ∧
        ∑ u ∈ t x, χ' u ≫ χ x u = 𝟙 (Z x) := by
    intro x
    by_cases hx : x ∈ s
    · obtain ⟨χ', hχ'⟩ := hχ x hx
      exact ⟨χ', fun _ => hχ'⟩
    · exact ⟨fun _ => 0, fun h => absurd h hx⟩
  choose χ' hχ' using this
  refine ⟨fun p => φ' p.1 ≫ χ' p.1 p.2, ?_, ?_, ?_⟩
  · rintro ⟨x, u⟩ hp
    obtain ⟨hx, hu⟩ := Finset.mem_sigma.1 hp
    simp [reassoc_of% (h₁ x hx), (hχ' x hx).1 u hu]
  · rintro ⟨x, u⟩ hp ⟨y, v⟩ hq hne
    obtain ⟨hx, hu⟩ := Finset.mem_sigma.1 hp
    obtain ⟨hy, hv⟩ := Finset.mem_sigma.1 hq
    by_cases hxy : x = y
    · subst hxy
      simp [reassoc_of% (h₁ x hx), (hχ' x hx).2.1 u hu v hv fun he => hne (by rw [he])]
    · simp [reassoc_of% (h₂ x hx y hy hxy)]
  · rw [Finset.sum_sigma, ← h₃]
    refine Finset.sum_congr rfl fun x hx => ?_
    calc ∑ u ∈ t x, (φ' x ≫ χ' x u) ≫ χ x u ≫ φ x =
          φ' x ≫ (∑ u ∈ t x, χ' x u ≫ χ x u) ≫ φ x := by
          simp [Preadditive.comp_sum, Preadditive.sum_comp]
      _ = φ' x ≫ φ x := by rw [(hχ' x hx).2.2, Category.id_comp]

end IsResolution

theorem isResolution_id {ι : Type*} [Unique ι] (X : C) :
    IsResolution (Z := fun _ : ι => X) Finset.univ fun _ => 𝟙 X :=
  ⟨fun _ => 𝟙 X, fun _ _ => Category.id_comp _,
    fun x _ y _ hne => absurd (Subsingleton.elim x y) hne, by simp⟩

theorem isResolution_singleton {J : Type*} [DecidableEq J] (S : J → C) (b : J) :
    IsResolution {b} fun j => if h : j = b then eqToHom (congrArg S h) else 0 := by
  refine ⟨fun j => if h : j = b then eqToHom (congrArg S h.symm) else 0, ?_, ?_, ?_⟩
  · intro x hx
    obtain rfl := Finset.mem_singleton.1 hx
    simp
  · intro x hx y hy hne
    exact absurd ((Finset.mem_singleton.1 hx).trans (Finset.mem_singleton.1 hy).symm) hne
  · simp

section Tensor

variable [MonoidalCategory C] [MonoidalPreadditive C]

/-- The products of two resolutions resolve the product. -/
theorem IsResolution.tensor {ι κ : Type*} {Z : ι → C} {W : κ → C} {Y V : C} {s : Finset ι}
    {t : Finset κ} {φ : ∀ x, Z x ⟶ Y} {ψ : ∀ u, W u ⟶ V} (h : IsResolution s φ)
    (h' : IsResolution t ψ) :
    IsResolution (s ×ˢ t) fun p : ι × κ => φ p.1 ⊗ₘ ψ p.2 := by
  obtain ⟨φ', h₁, h₂, h₃⟩ := h
  obtain ⟨ψ', h₁', h₂', h₃'⟩ := h'
  refine ⟨fun p => φ' p.1 ⊗ₘ ψ' p.2, ?_, ?_, ?_⟩
  · rintro ⟨x, u⟩ hp
    obtain ⟨hx, hu⟩ := Finset.mem_product.1 hp
    rw [tensorHom_comp_tensorHom, h₁ x hx, h₁' u hu, id_tensorHom_id]
  · rintro ⟨x, u⟩ hp ⟨y, v⟩ hq hne
    obtain ⟨hx, hu⟩ := Finset.mem_product.1 hp
    obtain ⟨hy, hv⟩ := Finset.mem_product.1 hq
    rw [tensorHom_comp_tensorHom]
    by_cases hxy : x = y
    · simp [h₂' u hu v hv fun he => hne (by rw [hxy, he])]
    · simp [h₂ x hx y hy hxy]
  · rw [Finset.sum_product, ← id_tensorHom_id, ← h₃, ← h₃', sum_tensor]
    exact Finset.sum_congr rfl fun x _ => by simp only [tensor_sum, tensorHom_comp_tensorHom]

end Tensor

section Linear

variable {k : Type u} [Field k] [Linear k C]

/-- Dual bases of the morphisms from simple objects into an object that they cover resolve it. -/
theorem isResolution_of_isDualPair (tr : ∀ X : C, (X ⟶ X) →ₗ[k] k) {J : Type*} {S : J → C}
    (A : Finset J) (hend : ∀ j ∈ A, ∀ g : S j ⟶ S j, ∃ a : k, a • 𝟙 (S j) = g)
    (horth : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∀ g : S i ⟶ S j, g = 0) {X : C}
    (hX : ∃ (n : ℕ) (a : Fin n → Σ j : A, (X ⟶ S j) × (S j ⟶ X)),
      ∑ m, (a m).2.1 ≫ (a m).2.2 = 𝟙 X) {I₀ : Type*} [DecidableEq I₀]
    (b : ∀ j, I₀ → (S j ⟶ X)) (b' : ∀ j, I₀ → (X ⟶ S j)) (st : J → Finset I₀)
    (hb : ∀ j ∈ A, IsDualPair (tracePairing tr (S j) X) (fun i : st j => b j i)
      fun i : st j => b' j i)
    (hδ : ∀ j ∈ A, ∀ i ∈ st j, ∀ i' ∈ st j, tr (S j) (b j i ≫ b' j i') = if i = i' then 1 else 0)
    (s : Finset (J × I₀)) (hs : ∀ x, x ∈ s ↔ x.1 ∈ A ∧ x.2 ∈ st x.1) :
    IsResolution s fun x => b x.1 x.2 := by
  have hsc : ∀ j ∈ A, ∀ i ∈ st j, ∀ i' ∈ st j,
      b j i ≫ (tr (S j) (𝟙 (S j)) • b' j i') = if i = i' then 𝟙 (S j) else 0 := by
    intro j hj i hi i' hi'
    obtain ⟨a, ha⟩ := hend j hj (b j i ≫ b' j i')
    have h1 := hδ j hj i hi i' hi'
    rw [← ha, map_smul, smul_eq_mul] at h1
    rw [Linear.comp_smul, ← ha, smul_smul, mul_comm, h1]
    split_ifs <;> simp
  refine ⟨fun x => tr (S x.1) (𝟙 (S x.1)) • b' x.1 x.2, ?_, ?_, ?_⟩
  · rintro ⟨j, i⟩ hx
    obtain ⟨hj, hi⟩ := (hs _).1 hx
    simpa using hsc j hj i hi i hi
  · rintro ⟨j, i⟩ hx ⟨j', i'⟩ hy hne
    obtain ⟨hj, hi⟩ := (hs _).1 hx
    obtain ⟨hj', hi'⟩ := (hs _).1 hy
    by_cases hjj : j = j'
    · subst hjj
      simpa [show i ≠ i' from fun he => hne (by rw [he])] using hsc j hj i hi i' hi'
    · exact horth j hj j' hj' hjj _
  · rw [← sum_tr_id_smul_sum_comp_of_cover tr A hend horth X hX
      (fun j (i : st j) => b j i) (fun j (i : st j) => b' j i) hb,
      Finset.sum_finset_product s A st hs]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.smul_sum, ← Finset.sum_coe_sort (st j)]
    simp

namespace IsResolution

variable {J κ : Type*} {S : J → C} {Y : C} {s : Finset (J × κ)} {φ : ∀ x : J × κ, S x.1 ⟶ Y}

/-- **A resolution by simple objects gives bases of the morphisms from each of them.** -/
theorem exists_basis (h : IsResolution s φ) (p : J) (hne : 𝟙 (S p) ≠ 0)
    (hend : ∀ g : S p ⟶ S p, ∃ a : k, a • 𝟙 (S p) = g)
    (horth : ∀ q, p ≠ q → ∀ g : S p ⟶ S q, g = 0) (t : Finset κ)
    (ht : ∀ y, y ∈ t ↔ (p, y) ∈ s) :
    ∃ b : Module.Basis t k (S p ⟶ Y), ∀ y : t, b y = φ (p, (y : κ)) := by
  classical
  obtain ⟨φ', h₁, h₂, h₃⟩ := h
  have hli : LinearIndependent k (M := S p ⟶ Y) fun y : t => φ (p, (y : κ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc z
    have h4 := congrArg (fun g => g ≫ φ' (p, (z : κ))) hc
    simp only [Preadditive.sum_comp, Linear.smul_comp, Limits.zero_comp] at h4
    rw [Finset.sum_eq_single z (fun y _ hy => by
      rw [h₂ _ ((ht _).1 y.2) _ ((ht _).1 z.2) fun he => hy (Subtype.ext (congrArg Prod.snd he)),
        smul_zero]) (by simp), h₁ _ ((ht _).1 z.2)] at h4
    exact (smul_eq_zero.1 h4).resolve_right hne
  have hsp : ⊤ ≤ Submodule.span k (Set.range (α := S p ⟶ Y) fun y : t => φ (p, (y : κ))) := by
    intro g _
    rw [← Category.comp_id g, ← h₃, Preadditive.comp_sum]
    refine Submodule.sum_mem _ ?_
    rintro ⟨q, y⟩ hx
    rw [← Category.assoc]
    by_cases hq : p = q
    · subst hq
      obtain ⟨a, ha⟩ := hend (g ≫ φ' (p, y))
      rw [← ha, Linear.smul_comp, Category.id_comp]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨y, (ht y).2 hx⟩, rfl⟩)
    · simp [horth q hq (g ≫ φ' (q, y))]
  exact ⟨Module.Basis.mk hli hsp, fun y => Module.Basis.mk_apply hli hsp y⟩

/-- **The trace of a composition on the morphisms from a simple object**: the diagonal sum of
its coefficients in a resolution. -/
theorem trace_rightComp (h : IsResolution s φ) (p : J) (hne : 𝟙 (S p) ≠ 0)
    (hend : ∀ g : S p ⟶ S p, ∃ a : k, a • 𝟙 (S p) = g)
    (horth : ∀ q, p ≠ q → ∀ g : S p ⟶ S q, g = 0) (t : Finset κ)
    (ht : ∀ y, y ∈ t ↔ (p, y) ∈ s) (f : Y ⟶ Y) (K : κ → κ → k)
    (hK : ∀ y ∈ t, φ (p, y) ≫ f = ∑ z ∈ t, K y z • φ (p, z)) :
    LinearMap.trace k (S p ⟶ Y) (Linear.rightComp k (S p) f) = ∑ y ∈ t, K y y := by
  classical
  obtain ⟨b, hb⟩ := h.exists_basis p hne hend horth t ht
  rw [LinearMap.trace_eq_matrix_trace k b, Matrix.trace, ← Finset.sum_coe_sort t]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hy : Linear.rightComp k (S p) f (b y) = ∑ z : t, K y z • b z := by
    simp only [hb]
    rw [Linear.rightComp_apply, hK _ y.2]
    exact (Finset.sum_coe_sort t fun z => HSMul.hSMul (β := S p ⟶ Y) (K y z) (φ (p, z))).symm
  simp [Matrix.diag, LinearMap.toMatrix_apply, hy, Finsupp.single_apply]

end IsResolution

end Linear

end StateSum
