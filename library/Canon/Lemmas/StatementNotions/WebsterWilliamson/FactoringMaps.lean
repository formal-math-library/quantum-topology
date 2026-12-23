import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.CategoryTheory.Conj
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Maps that vanish between endomorphisms

Let `X`, `X'` and `X''` be objects of a preadditive category, and `Y` and `Y'` as well. An
endomorphism of `X` may factor through `X'` and then through `X''`. For a number `m` we look at the
maps from `X` to `Y` that are composed with `m` endomorphisms of `X` that factor in this way, and
with `m` endomorphisms of `Y` that factor through `Y'`.

## Main definitions

* `WebsterWilliamson.factoring X X' X''`: the endomorphisms of `X` that factor through `X'` and
  `X''`.
* `WebsterWilliamson.IsTorsionBetween ℓ m X X' X'' Y Y'`: powers of `ℓ` kill the maps composed in
  this way.
-/

open CategoryTheory Pointwise

namespace WebsterWilliamson

variable {C : Type*} [Category* C]

/-- The endomorphisms of `X` that factor through `X'`, and then through `X''`. -/
def factoring (X X' X'' : C) : Set (End X) :=
  {p | ∃ (u : X ⟶ X') (v : X' ⟶ X'') (w : X'' ⟶ X), u ≫ v ≫ w = p}

section

variable {X X' X'' : C} {m : ℕ} {p : X ⟶ X} (hp : p ∈ factoring X X' X'' ^ m)

include hp

theorem map_mem_factoring_pow {D : Type*} [Category* D] (G : C ⥤ D) :
    G.map p ∈ factoring (G.obj X) (G.obj X') (G.obj X'') ^ m := by
  have h : G.mapEnd X '' factoring X X' X'' ⊆ factoring (G.obj X) (G.obj X') (G.obj X'') := by
    rintro _ ⟨_, ⟨u, v, w, rfl⟩, rfl⟩
    exact ⟨G.map u, G.map v, G.map w,
      ((G.map_comp u (v ≫ w)).trans (congrArg _ (G.map_comp v w))).symm⟩
  exact Set.pow_subset_pow_left h (Set.image_pow (G.mapEnd X) _ m ▸ ⟨p, hp, rfl⟩)

theorem conj_mem_factoring_pow {Z Z' Z'' : C} (e : X ≅ Z) (e' : X' ≅ Z') (e'' : X'' ≅ Z'') :
    e.inv ≫ p ≫ e.hom ∈ factoring Z Z' Z'' ^ m := by
  have h : e.conj '' factoring X X' X'' ⊆ factoring Z Z' Z'' := by
    rintro _ ⟨_, ⟨u, v, w, rfl⟩, rfl⟩
    exact ⟨e.inv ≫ u ≫ e'.hom, e'.inv ≫ v ≫ e''.hom, e''.inv ≫ w ≫ e.hom, by
      simp [Iso.conj_apply]⟩
  exact Set.pow_subset_pow_left h (Set.image_pow e.conj _ m ▸ ⟨p, hp, rfl⟩)

omit hp in
theorem exists_comp_of_mem_factoring_pow {a b : ℕ} (hp : p ∈ factoring X X' X'' ^ (a + b)) :
    ∃ x ∈ factoring X X' X'' ^ a, ∃ y ∈ factoring X X' X'' ^ b, y ≫ x = p := by
  rwa [pow_add] at hp

end

variable [Preadditive C]

/-- Powers of `ℓ` kill the maps from `X` to `Y` that are composed with `m` endomorphisms of `X` that
factor through `X'` and `X''`, and with `m` endomorphisms of `Y` that factor through `Y'`. -/
def IsTorsionBetween (ℓ m : ℕ) (X X' X'' Y Y' : C) : Prop :=
  ∀ p ∈ factoring X X' X'' ^ m, ∀ q ∈ factoring Y Y' Y' ^ m, ∀ f : X ⟶ Y,
    ∃ n : ℕ, ℓ ^ n • (p ≫ f ≫ q) = 0

variable {ℓ m : ℕ} {X X' X'' Y Y' : C}

/-- Powers of `ℓ` kill all maps, if the factorisations are no condition. -/
theorem IsTorsionBetween.exists_smul_eq_zero (h : IsTorsionBetween ℓ m X X X Y Y) (f : X ⟶ Y) :
    ∃ n : ℕ, ℓ ^ n • f = 0 := by
  have key (X : C) : (1 : End X) ∈ factoring X X X ^ m := by
    have h : (1 : End X) ∈ factoring X X X :=
      ⟨𝟙 X, 𝟙 X, 𝟙 X, (Category.id_comp _).trans (Category.id_comp _)⟩
    have h' := Set.pow_mem_pow (n := m) h
    rwa [one_pow] at h'
  obtain ⟨n, hn⟩ := h _ (key X) _ (key Y) f
  exact ⟨n, (congrArg (ℓ ^ n • ·) ((Category.id_comp _).trans (Category.comp_id f))).symm.trans hn⟩

theorem isTorsionBetween_one (h : ∀ (a : X ⟶ X') (f : X' ⟶ X'') (g : X'' ⟶ Y') (b : Y' ⟶ Y),
    ∃ n : ℕ, ℓ ^ n • (a ≫ f ≫ g ≫ b) = 0) : IsTorsionBetween ℓ 1 X X' X'' Y Y' :=
  fun p hp q hq f ↦ by
  rw [pow_one] at hp hq
  obtain ⟨a, b, c, rfl⟩ := hp
  obtain ⟨r, s, t, rfl⟩ := hq
  simpa using h a b (c ≫ f ≫ r ≫ s) t

theorem IsTorsionBetween.of_iso (h : IsTorsionBetween ℓ m X X' X'' Y Y') {Z Z' Z'' : C} (e : X ≅ Z)
    (e' : X' ≅ Z') (e'' : X'' ≅ Z'') : IsTorsionBetween ℓ m Z Z' Z'' Y Y' := fun p hp q hq f ↦ by
  obtain ⟨n, hn⟩ := h _ (conj_mem_factoring_pow hp e.symm e'.symm e''.symm) q hq (e.hom ≫ f)
  refine ⟨n, (cancel_epi e.hom).1 ?_⟩
  rw [Preadditive.comp_nsmul, Limits.comp_zero]
  simpa using hn

/-- A faithful functor reflects the property. -/
theorem IsTorsionBetween.of_map {D : Type*} [Category* D] [Preadditive D] (G : C ⥤ D) [G.Additive]
    [G.Faithful]
    (h : IsTorsionBetween ℓ m (G.obj X) (G.obj X') (G.obj X'') (G.obj Y) (G.obj Y')) :
    IsTorsionBetween ℓ m X X' X'' Y Y' := fun p hp q hq f ↦ by
  obtain ⟨n, hn⟩ := h _ (map_mem_factoring_pow hp G) _ (map_mem_factoring_pow hq G) (G.map f)
  refine ⟨n, G.map_injective ?_⟩
  rwa [G.map_zero, G.map_nsmul, G.map_comp, G.map_comp]

end WebsterWilliamson
