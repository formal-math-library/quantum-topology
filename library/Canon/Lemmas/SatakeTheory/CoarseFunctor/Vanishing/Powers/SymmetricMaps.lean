import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Powers.AlternatingMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Powers.Leibniz

/-!
# Symmetric maps that die

In a closed symmetric monoidal triangulated category over the rational numbers let `q : A ⟶ B` be
the cofibre of a map from the unit, with the triangles of symmetric powers, and let `σ : B ⟶ C` be
any map.  If the maps from a symmetric power of `C` to a class of objects die on `A`, then those
from the symmetric power of twice the order die on `B`, provided certain maps of negative degree
vanish.

## Main results

* `SatakeTheory.CoarseFunctor.comp_eq_zero_of_triangles`: maps of triangles that die.
* `SatakeTheory.CoarseFunctor.DiesOnPower.of_fibre`: twice the order.
-/

universe v u

open CategoryTheory Limits MonoidalCategory BraidRep Pretriangulated

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {D : Type u} [Category.{v} D] [HasShift D ℤ] [HasZeroObject D] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- In a map of distinguished triangles let the first map die on the maps to a shift of `N`. Then so
does the third one on the maps to `N` that come from the third morphism, if there are no maps of
degree `-1` that could change the first map. -/
theorem comp_eq_zero_of_triangles {X₁ X₂ X₃ Y₁ Y₂ Y₃ : D} {f₁ : X₁ ⟶ X₂} {f₂ : X₂ ⟶ X₃}
    {f₃ : X₃ ⟶ X₁⟦(1 : ℤ)⟧} (hX : Triangle.mk f₁ f₂ f₃ ∈ distTriang D) {g₁ : Y₁ ⟶ Y₂}
    {g₂ : Y₂ ⟶ Y₃} {g₃ : Y₃ ⟶ Y₁⟦(1 : ℤ)⟧} (hY : Triangle.mk g₁ g₂ g₃ ∈ distTriang D)
    {a : X₁ ⟶ Y₁} {b : X₂ ⟶ Y₂} {c : X₃ ⟶ Y₃} (h₁ : f₁ ≫ b = a ≫ g₁) (h₂ : f₂ ≫ c = b ≫ g₂)
    (h : ∀ f : X₁⟦(1 : ℤ)⟧ ⟶ Y₃, f = 0) {N : D} (ha : ∀ g : Y₁ ⟶ N⟦(-1 : ℤ)⟧, a ≫ g = 0)
    {g : Y₃ ⟶ N} (hg : g₂ ≫ g = 0) : c ≫ g = 0 := by
  obtain ⟨a', h₁', h₃⟩ : ∃ a' : X₁ ⟶ Y₁, f₁ ≫ b = a' ≫ g₁ ∧ f₃ ≫ a'⟦(1 : ℤ)⟧' = c ≫ g₃ :=
    complete_distinguished_triangle_morphism₁ _ _ hX hY b c h₂
  obtain ⟨k, hk⟩ : ∃ k : X₁⟦(1 : ℤ)⟧ ⟶ Y₃, (a' - a)⟦(1 : ℤ)⟧' = k ≫ g₃ :=
    Triangle.coyoneda_exact₁ _ hY _ (by
      change (a' - a)⟦(1 : ℤ)⟧' ≫ g₁⟦(1 : ℤ)⟧' = 0
      rw [← Functor.map_comp, Preadditive.sub_comp, ← h₁, ← h₁', sub_self, Functor.map_zero])
  rw [h k, zero_comp, Functor.map_sub, sub_eq_zero] at hk
  obtain ⟨u, rfl⟩ : ∃ u : Y₁⟦(1 : ℤ)⟧ ⟶ N, g = g₃ ≫ u := Triangle.yoneda_exact₃ _ hY g hg
  obtain ⟨u', hu⟩ := (shiftFunctor D (1 : ℤ)).map_surjective (u ≫ (shiftNegShift N (1 : ℤ)).inv)
  have h₄ : a⟦(1 : ℤ)⟧' ≫ u'⟦(1 : ℤ)⟧' = 0 := by
    rw [← Functor.map_comp, ha u', Functor.map_zero]
  rw [← Category.comp_id u, ← (shiftNegShift N (1 : ℤ)).inv_hom_id, ← Category.assoc u, ← hu,
    ← Category.assoc, ← h₃, hk, Category.assoc, reassoc_of% h₄, zero_comp, comp_zero]

variable [MonoidalCategory D] [SymmetricCategory D] [Linear ℚ D] [IsIdempotentComplete D]

omit [HasShift D ℤ] [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] in
theorem charPowMap_comp (χ : ℤˣ →* ℤˣ) {X Y Z : D} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    charPowMap χ (f ≫ g) n = charPowMap χ f n ≫ charPowMap χ g n := by
  rw [charPowMap, tensorPowMap_comp, Category.assoc, ← π_charPowMap, charPowMap, charPowMap]
  simp only [Category.assoc]

variable [MonoidalClosed D]

omit [HasShift D ℤ] [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] in
/-- If maps from a power to internal homomorphisms die, so do maps with parameters. -/
theorem DiesOnPower.charPowMap_whiskerRight_comp {P : ObjectProperty D} {χ : ℤˣ →* ℤˣ} {T B K N : D}
    {τ : T ⟶ B} {n : ℕ} (h : DiesOnPower P χ τ n) (hN : P ((ihom K).obj N))
    (f : charPow χ B n ⊗ K ⟶ N) : charPowMap χ τ n ▷ K ≫ f = 0 := by
  rw [← cancel_epi (charPow.π χ T n ▷ K), ← comp_whiskerRight_assoc, π_charPowMap,
    h.whiskerRight_comp hN, comp_zero]

variable [MonoidalPreadditive D] [∀ M : D, (tensorRight M).CommShift ℤ]
  [∀ M : D, (tensorRight M).IsTriangulated]

/-- **Symmetric maps** that die on `A` die for twice as many factors on the cofibre `B`. -/
theorem DiesOnPower.of_fibre {P P' : ObjectProperty D} {A B C : D} {φ : 𝟙_ D ⟶ A} {q : A ⟶ B}
    {σ : B ⟶ C} (hφ : φ ≫ q = 0) (hq : IsSymExact φ q) {n : ℕ}
    (hneg : ∀ f : (symPow A (n + 1 + n))⟦(1 : ℤ)⟧ ⟶ symPow B (n + 1) ⊗ symPow C (n + 1), f = 0)
    (hA : ∀ N, P N → P' ((ihom (symPow A n)).obj (N⟦(-1 : ℤ)⟧)))
    (hC : ∀ N, P N → P' ((ihom (symPow C (n + 1))).obj N))
    (h : DiesOnPower P' 1 (q ≫ σ) (n + 1)) : DiesOnPower P 1 σ (n + 1 + (n + 1)) := by
  intro N hN f
  obtain ⟨δ, hT⟩ := hq (n + 1 + n)
  obtain ⟨δ', hT'⟩ := hq n
  let u := charPowMap 1 (q ≫ σ) (n + 1)
  have hu : powInsert 1 φ n ≫ u = 0 := by
    rw [← symInsert_eq_powInsert]
    exact symInsert_comp_symPowMap (by rw [← Category.assoc, hφ, zero_comp]) n
  have key := comp_eq_zero_of_triangles hT (g₁ := symInsert φ n ▷ symPow C (n + 1))
    (g₂ := symPowMap q (n + 1) ▷ symPow C (n + 1))
    ((tensorRight (symPow C (n + 1))).map_distinguished _ hT')
    (a := ((n + n + 2 : ℚ)⁻¹ * (n + 1)) • (charPow.comul 1 A n (n + 1) ≫ _ ◁ u))
    (b := charPow.comul 1 A (n + 1) (n + 1) ≫ _ ◁ u)
    (c := charPow.comul 1 B (n + 1) (n + 1) ≫ _ ◁ charPowMap 1 σ (n + 1)) ?_ ?_ hneg (N := N) ?_
    (g := charPowMap 1 σ (n + 1) ▷ _ ≫ charPow.mul 1 C (n + 1) (n + 1) ≫ f) ?_
  · rw [Category.assoc, ← tensorHom_def'_assoc, ← charPow.comul_naturality_assoc,
      charPow.comul_mul_assoc] at key
    rw [← Category.assoc, ← π_charPowMap, Category.assoc]
    exact (congrArg _ key).trans comp_zero
  · rw [symInsert_eq_powInsert, symInsert_eq_powInsert, Linear.smul_comp, mul_smul,
      ← powInsert_comul φ hu n, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  · have h₂ : symPowMap q (n + 1 + n + 1) ≫ charPow.comul 1 B (n + 1) (n + 1) =
        charPow.comul 1 A (n + 1) (n + 1) ≫ (charPowMap 1 q (n + 1) ⊗ₘ charPowMap 1 q (n + 1)) :=
      charPow.comul_naturality 1 (n + 1) (n + 1) q
    rw [← Category.assoc, h₂, Category.assoc, Category.assoc, tensorHom_def, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp, ← charPowMap_comp, whisker_exchange]
  · intro g
    have h₃ : symPow A n ◁ u ≫ g = 0 := by
      rw [← cancel_epi (β_ _ _).hom, ← BraidedCategory.braiding_naturality_left_assoc,
        h.charPowMap_whiskerRight_comp (hA N hN), comp_zero]
    rw [Linear.smul_comp, Category.assoc, h₃, comp_zero, smul_zero]
  · rw [← comp_whiskerRight_assoc, ← charPowMap_comp]
    exact h.charPowMap_whiskerRight_comp (hC N hN) _

end SatakeTheory.CoarseFunctor

end
