import Mathlib.CategoryTheory.Triangulated.Pretriangulated

/-!
# Divisible torsion from first-order deformations

Let `T` be an endomorphism of `U`, with cones `Q a` of its powers.  The deformation of `Q a` that
adds an infinitesimal constant to `T` is an extension of `Q a` by itself.  If the classes of these
extensions act by zero on the maps from an object, then each map to `U` that is killed by a power of
`T` is divisible by `T`.

## Main results

* `SatakeTheory.MainEquivalence.connecting_eq_of_deformation`: the class of the extension.
* `SatakeTheory.MainEquivalence.exists_eq_comp_of_comp_pow_eq_zero`: divisible torsion.
-/

universe v u

open CategoryTheory Limits Pretriangulated

namespace SatakeTheory.MainEquivalence

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {U : C}

/-- The connecting map of an extension `P` of `Q` by itself: if the map `q` to the cone of `t` lifts
to `P`, and the lift carries `t` to `v`, then it is the connecting map of the cone, followed by
`v`. -/
theorem connecting_eq_of_deformation {Q P : C} {t : U ⟶ U} {q : U ⟶ Q} {d : Q ⟶ U⟦(1 : ℤ)⟧}
    (hq : Triangle.mk t q d ∈ distTriang C) {i : Q ⟶ P} {p : P ⟶ Q} {D : Q ⟶ Q⟦(1 : ℤ)⟧}
    (hP : Triangle.mk i p D ∈ distTriang C) {m : U ⟶ P} (hm : m ≫ p = q) {v : U ⟶ Q}
    (hv : t ≫ m = v ≫ i) (h : ∀ f : U⟦(1 : ℤ)⟧ ⟶ Q, f = 0) : D = d ≫ v⟦(1 : ℤ)⟧' := by
  obtain ⟨w, h₁, h₂⟩ : ∃ w : Q ⟶ Q, q ≫ w = m ≫ p ∧ d ≫ v⟦(1 : ℤ)⟧' = w ≫ D :=
    complete_distinguished_triangle_morphism _ _ hq hP v m hv
  obtain ⟨f, hf⟩ : ∃ f : U⟦(1 : ℤ)⟧ ⟶ Q, w - 𝟙 Q = d ≫ f :=
    Triangle.yoneda_exact₃ _ hq (w - 𝟙 Q) (by
      change q ≫ (w - 𝟙 Q) = 0
      rw [Preadditive.comp_sub, h₁, hm, Category.comp_id, sub_self])
  rw [h f, comp_zero, sub_eq_zero] at hf
  rw [h₂, hf, Category.id_comp]

/-- **Divisible torsion.**  If the connecting maps of the cones of the powers of `T`, followed by
the next smaller power, act by zero on the maps from `Y`, then each map to `U` that is killed by a
power of `T` is divisible by `T`. -/
theorem exists_eq_comp_of_comp_pow_eq_zero (T : End U) {Q : ℕ → C} {q : ∀ a, U ⟶ Q a}
    {d : ∀ a, Q a ⟶ U⟦(1 : ℤ)⟧} (hq : ∀ a, Triangle.mk (T ^ (a + 1) : End U) (q a) (d a) ∈
      distTriang C) {Y : C}
    (h : ∀ (a : ℕ) (g : Y⟦(1 : ℤ)⟧ ⟶ Q a), g ≫ d a ≫ ((T ^ a : End U) ≫ q a)⟦(1 : ℤ)⟧' = 0) :
    ∀ (a : ℕ) (x : Y ⟶ U), x ≫ (T ^ a : End U) = 0 → ∃ z : Y ⟶ U, x = z ≫ (T : U ⟶ U)
  | 0, x, hx => ⟨0, by rwa [pow_zero, End.one_def, Category.comp_id, ← zero_comp (f := T)] at hx⟩
  | a + 1, x, hx => by
    obtain ⟨g, hg⟩ : ∃ g : Y⟦(1 : ℤ)⟧ ⟶ Q a, x⟦(1 : ℤ)⟧' = g ≫ d a :=
      Triangle.coyoneda_exact₁ _ (hq a) _ (by
        change x⟦(1 : ℤ)⟧' ≫ (T ^ (a + 1) : End U)⟦(1 : ℤ)⟧' = 0
        rw [← Functor.map_comp, hx, Functor.map_zero])
    have h₁ : x ≫ (T ^ a : End U) ≫ q a = 0 := (shiftFunctor C (1 : ℤ)).map_injective (by
      rw [Functor.map_comp, hg, Category.assoc, h, Functor.map_zero])
    obtain ⟨z, hz⟩ : ∃ z : Y ⟶ U, x ≫ (T ^ a : End U) = z ≫ (T ^ (a + 1) : End U) :=
      Triangle.coyoneda_exact₂ _ (hq a) _ ((Category.assoc _ _ _).trans h₁)
    obtain ⟨w, hw⟩ := exists_eq_comp_of_comp_pow_eq_zero T hq h a (x - z ≫ (T : U ⟶ U)) (by
      rw [Preadditive.sub_comp, hz, pow_succ, End.mul_def, Category.assoc, sub_self])
    exact ⟨w + z, by rw [Preadditive.add_comp, ← hw, sub_add_cancel]⟩

end SatakeTheory.MainEquivalence
