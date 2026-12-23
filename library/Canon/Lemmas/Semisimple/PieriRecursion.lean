import Canon.Lemmas.Semisimple.SchurMultiplicity
import Canon.Lemmas.Semisimple.Split
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The fusion rules of SU(2) at level `k` from the rule for one generator

Let `X 0, …, X k` be a Hom-orthogonal family of nonzero objects with scalar endomorphisms in a
category that is linear over a field, such that every object is a finite direct sum of members of
the family. Let `F` and `G` be additive endofunctors that commute on the members of the family up
to isomorphism, with `F (X d) = X (d + 1) ⊕ X (d - 1)` (terms with index outside `0, …, k`
omitted, stated by dimensions of morphism spaces), `G (X 0) = X a` and `G (X 1) = F (X a)`. Then
`G (X b)` contains `X c` once when `|a - b| ≤ c ≤ min (a + b, 2 k - a - b)` and `c ≡ a + b`
modulo `2`, and not at all otherwise (`finrank_hom_of_pieri`).
-/

namespace CategoryTheory.Semisimple

/-- The condition of the fusion rules of SU(2) at level `k` on three natural numbers, in linear
form. -/
theorem fusion_cond_iff (k a b c : ℕ) :
    (|(a : ℤ) - (b : ℤ)| ≤ (c : ℤ) ∧
      (c : ℤ) ≤ min ((a : ℤ) + (b : ℤ)) (2 * (k : ℤ) - (a : ℤ) - (b : ℤ)) ∧
      (c : ℤ) ≡ (a : ℤ) + (b : ℤ) [ZMOD 2]) ↔
    (a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b ∧ a + b + c ≤ 2 * k ∧ (a + b + c) % 2 = 0) := by
  rw [abs_le, le_min_iff, Int.ModEq]
  omega

/-- The recursion of the fusion rules of SU(2) at level `k`: the number of admissible `c` next
to a given one for `(a, b)` is the number for `(a, b + 1)` plus the number for `(a, b - 1)`. -/
theorem fusion_cond_recursion (k a b c : ℕ) (hb1 : 1 ≤ b) (hb : b + 1 ≤ k)
    (hc : c ≤ k) :
    (∑ i : Fin (k + 1),
      (if (a ≤ b + i ∧ b ≤ a + i ∧ (i : ℕ) ≤ a + b ∧ a + b + i ≤ 2 * k ∧ (a + b + i) % 2 = 0)
        then 1 else 0) * (if c = i + 1 ∨ c + 1 = i then 1 else 0)) =
    (if (a ≤ b + 1 + c ∧ b + 1 ≤ a + c ∧ c ≤ a + (b + 1) ∧ a + (b + 1) + c ≤ 2 * k ∧
        (a + (b + 1) + c) % 2 = 0) then 1 else 0) +
    (if (a ≤ b - 1 + c ∧ b - 1 ≤ a + c ∧ c ≤ a + (b - 1) ∧ a + (b - 1) + c ≤ 2 * k ∧
        (a + (b - 1) + c) % 2 = 0) then 1 else 0) := by
  classical
  have hsplit : ∀ i : Fin (k + 1), (if c = (i : ℕ) + 1 ∨ c + 1 = i then (1 : ℕ) else 0) =
      (if c = (i : ℕ) + 1 then 1 else 0) + (if c + 1 = (i : ℕ) then 1 else 0) := by
    intro i
    split_ifs <;> omega
  simp only [hsplit, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero]
  have h1 : (∑ i : Fin (k + 1), if c = (i : ℕ) + 1 then
      (if (a ≤ b + i ∧ b ≤ a + i ∧ (i : ℕ) ≤ a + b ∧ a + b + i ≤ 2 * k ∧ (a + b + i) % 2 = 0)
        then 1 else 0) else 0) =
      if 1 ≤ c ∧ (a ≤ b + (c - 1) ∧ b ≤ a + (c - 1) ∧ c - 1 ≤ a + b ∧ a + b + (c - 1) ≤ 2 * k ∧
        (a + b + (c - 1)) % 2 = 0) then 1 else 0 := by
    by_cases h : 1 ≤ c
    · rw [Finset.sum_eq_single (⟨c - 1, by omega⟩ : Fin (k + 1))]
      · simp only [h, true_and]
        rw [if_pos (by omega)]
      · intro i _ hi
        rw [if_neg]
        intro hci
        apply hi
        ext
        simp only
        omega
      · intro h'
        exact absurd (Finset.mem_univ _) h'
    · rw [if_neg (fun h' => h h'.1)]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [if_neg (by omega)]
  have h2 : (∑ i : Fin (k + 1), if c + 1 = (i : ℕ) then
      (if (a ≤ b + i ∧ b ≤ a + i ∧ (i : ℕ) ≤ a + b ∧ a + b + i ≤ 2 * k ∧ (a + b + i) % 2 = 0)
        then 1 else 0) else 0) =
      if c + 1 ≤ k ∧ (a ≤ b + (c + 1) ∧ b ≤ a + (c + 1) ∧ c + 1 ≤ a + b ∧
        a + b + (c + 1) ≤ 2 * k ∧ (a + b + (c + 1)) % 2 = 0) then 1 else 0 := by
    by_cases h : c + 1 ≤ k
    · rw [Finset.sum_eq_single (⟨c + 1, by omega⟩ : Fin (k + 1))]
      · simp only [h, true_and]
        exact if_pos trivial
      · intro i _ hi
        rw [if_neg]
        intro hci
        apply hi
        ext
        simp only
        omega
      · intro h'
        exact absurd (Finset.mem_univ _) h'
    · rw [if_neg (fun h' => h h'.1)]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [if_neg (by have := i.2; omega)]
  rw [h1, h2]
  split_ifs <;> omega

universe v u

variable {K : Type*} [Field K] {C : Type u} [Category.{v} C] [Preadditive C] [Linear K C]

/-- Morphisms into a direct sum of two objects: if `Y` is the direct sum of `W₁` and `W₂`, with
inclusions `i₁`, `i₂` and projections `p₁`, `p₂`, then the dimension of `V ⟶ Y` is the sum of the
dimensions of `V ⟶ W₁` and `V ⟶ W₂`. -/
theorem finrank_hom_of_binary {Y W₁ W₂ : C} (i₁ : W₁ ⟶ Y) (p₁ : Y ⟶ W₁) (i₂ : W₂ ⟶ Y)
    (p₂ : Y ⟶ W₂) (h₁ : i₁ ≫ p₁ = 𝟙 W₁) (h₂ : i₂ ≫ p₂ = 𝟙 W₂) (h₁₂ : i₁ ≫ p₂ = 0)
    (h₂₁ : i₂ ≫ p₁ = 0) (hsum : p₁ ≫ i₁ + p₂ ≫ i₂ = 𝟙 Y) (V : C)
    [Module.Finite K (V ⟶ W₁)] [Module.Finite K (V ⟶ W₂)] :
    Module.finrank K (V ⟶ Y) = Module.finrank K (V ⟶ W₁) + Module.finrank K (V ⟶ W₂) := by
  let e : (V ⟶ Y) ≃ₗ[K] (V ⟶ W₁) × (V ⟶ W₂) :=
    { toFun := fun f => (f ≫ p₁, f ≫ p₂)
      map_add' := fun f g => by rw [Preadditive.add_comp, Preadditive.add_comp, Prod.mk_add_mk]
      map_smul' := fun c f => by
        rw [Linear.smul_comp, Linear.smul_comp, RingHom.id_apply, Prod.smul_mk]
      invFun := fun g => g.1 ≫ i₁ + g.2 ≫ i₂
      left_inv := fun f => by
        change (f ≫ p₁) ≫ i₁ + (f ≫ p₂) ≫ i₂ = f
        rw [Category.assoc, Category.assoc, ← Preadditive.comp_add, hsum, Category.comp_id]
      right_inv := fun g => by
        change ((g.1 ≫ i₁ + g.2 ≫ i₂) ≫ p₁, (g.1 ≫ i₁ + g.2 ≫ i₂) ≫ p₂) = g
        rw [Preadditive.add_comp, Preadditive.add_comp, Category.assoc, Category.assoc,
          Category.assoc, Category.assoc, h₁, h₂, h₁₂, h₂₁, Category.comp_id, Category.comp_id,
          Limits.comp_zero, Limits.comp_zero, add_zero, zero_add] }
  rw [e.finrank_eq, Module.finrank_prod]

/-- **The fusion rules of SU(2) at level `k` from the rule for one generator.** Let
`X 0, …, X k` be a Hom-orthogonal family of nonzero objects with scalar endomorphisms such that
every object is a finite direct sum of members of the family, let `F` and `G` be additive
endofunctors with `G (F (X b))` isomorphic to `F (G (X b))`, let the dimension of
`X c ⟶ F (X d)` be `1` when `c` and `d` differ by one and `0` otherwise, and let `G (X 0)` be
isomorphic to `X a` and `G (X 1)` to `F (X a)`. Then the dimension of `X c ⟶ G (X b)` is `1` when
`a ≤ b + c`, `b ≤ a + c`, `c ≤ a + b`, `a + b + c ≤ 2 k` and `a + b + c` is even, and `0`
otherwise. -/
theorem finrank_hom_of_pieri (k : ℕ) (X : ℕ → C)
    (o : HomOrthogonal fun i : Fin (k + 1) => X i)
    (hs : ∀ (i : Fin (k + 1)) (f : X i ⟶ X i), ∃ c : K, f = c • 𝟙 (X i))
    (h0 : ∀ i : Fin (k + 1), 𝟙 (X i) ≠ 0)
    (hdec : ∀ Z : C, Nonempty (Decomposition (fun i : Fin (k + 1) => X i) Z))
    (F G : C ⥤ C) [F.Additive] [G.Additive] (a : ℕ) (ha : a ≤ k)
    (hG0 : Nonempty (G.obj (X 0) ≅ X a)) (hG1 : Nonempty (G.obj (X 1) ≅ F.obj (X a)))
    (hGF : ∀ b, b ≤ k → Nonempty (G.obj (F.obj (X b)) ≅ F.obj (G.obj (X b))))
    (hF : ∀ c d : ℕ, c ≤ k → d ≤ k →
      Module.finrank K (X c ⟶ F.obj (X d)) = if c = d + 1 ∨ c + 1 = d then 1 else 0)
    (b c : ℕ) (hb : b ≤ k) (hc : c ≤ k) :
    Module.finrank K (X c ⟶ G.obj (X b)) =
      if a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b ∧ a + b + c ≤ 2 * k ∧ (a + b + c) % 2 = 0
        then 1 else 0 := by
  classical
  -- transport of dimensions along isomorphisms of the target
  have hiso : ∀ {A B : C} (V : C), Nonempty (A ≅ B) →
      Module.finrank K (V ⟶ A) = Module.finrank K (V ⟶ B) := by
    rintro A B V ⟨e⟩
    exact (Linear.homCongr K (Iso.refl V) e).finrank_eq
  have hfin : ∀ (c : Fin (k + 1)) (Z : C), Module.Finite K (X c ⟶ Z) := fun c Z =>
    (hdec Z).some.finite_hom o hs h0 c
  have key : ∀ b, (b ≤ k → ∀ c, c ≤ k → Module.finrank K (X c ⟶ G.obj (X b)) =
        if a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b ∧ a + b + c ≤ 2 * k ∧ (a + b + c) % 2 = 0
          then 1 else 0) ∧
      (b + 1 ≤ k → ∀ c, c ≤ k → Module.finrank K (X c ⟶ G.obj (X (b + 1))) =
        if a ≤ b + 1 + c ∧ b + 1 ≤ a + c ∧ c ≤ a + (b + 1) ∧ a + (b + 1) + c ≤ 2 * k ∧
          (a + (b + 1) + c) % 2 = 0 then 1 else 0) := by
    intro b
    induction b with
    | zero =>
      refine ⟨fun _ c hc => ?_, fun _ c hc => ?_⟩
      · rw [hiso (X c) hG0]
        have h : Module.finrank K (X c ⟶ X a) = if c = a then 1 else 0 :=
          (finrank_hom_family (k := K) o hs h0 ⟨c, by omega⟩ ⟨a, by omega⟩).trans
            (if_congr Fin.mk_eq_mk rfl rfl)
        rw [h]
        split_ifs <;> omega
      · rw [hiso (X c) hG1, hF c a hc ha]
        split_ifs <;> omega
    | succ b ih =>
      refine ⟨ih.2, fun hb c hc => ?_⟩
      have ihb := ih.1 (by omega)
      have ihb1 := ih.2 (by omega)
      -- the two ways of computing the dimension of `X c ⟶ G (F (X (b + 1)))`
      obtain ⟨D₁⟩ := hdec (F.obj (X (b + 1)))
      obtain ⟨D₂⟩ := hdec (G.obj (X (b + 1)))
      have : ∀ i : Fin (k + 1), Module.Finite K (X c ⟶ G.obj (X i)) := fun i =>
        hfin ⟨c, by omega⟩ _
      have : ∀ i : Fin (k + 1), Module.Finite K (X c ⟶ F.obj (X i)) := fun i =>
        hfin ⟨c, by omega⟩ _
      have e₁ := D₁.finrank_hom_map G o hs h0 (X c)
      have e₂ := D₂.finrank_hom_map F o hs h0 (X c)
      rw [hiso (X c) (hGF (b + 1) (by omega)), e₂] at e₁
      have e₃ : (∑ i : Fin (k + 1), Module.finrank K (X i ⟶ G.obj (X (b + 1))) *
          Module.finrank K (X c ⟶ F.obj (X i))) =
          ∑ i : Fin (k + 1),
            (if (a ≤ b + 1 + i ∧ b + 1 ≤ a + i ∧ (i : ℕ) ≤ a + (b + 1) ∧
              a + (b + 1) + i ≤ 2 * k ∧ (a + (b + 1) + i) % 2 = 0)
              then 1 else 0) * (if c = i + 1 ∨ c + 1 = i then 1 else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ihb1 i (by have := i.2; omega), hF c i hc (by have := i.2; omega)]
      have e₄ : (∑ i : Fin (k + 1), Module.finrank K (X i ⟶ F.obj (X (b + 1))) *
          Module.finrank K (X c ⟶ G.obj (X i))) =
          Module.finrank K (X c ⟶ G.obj (X (b + 1 + 1))) +
            Module.finrank K (X c ⟶ G.obj (X b)) := by
        rw [Finset.sum_eq_add (⟨b + 1 + 1, by omega⟩ : Fin (k + 1)) (⟨b, by omega⟩ : Fin (k + 1))]
        · rw [hF (b + 1 + 1) (b + 1) (by omega) (by omega), hF b (b + 1) (by omega) (by omega),
            if_pos (Or.inl rfl), if_pos (Or.inr rfl), one_mul, one_mul]
        · intro h
          rw [Fin.mk.injEq] at h
          omega
        · intro i _ hi
          rw [hF i (b + 1) (by have := i.2; omega) (by omega), if_neg, zero_mul]
          rintro (h | h)
          · exact hi.1 (Fin.ext h)
          · exact hi.2 (Fin.ext (by simp only; omega))
        · intro h
          exact absurd (Finset.mem_univ _) h
        · intro h
          exact absurd (Finset.mem_univ _) h
      rw [e₃, e₄, fusion_cond_recursion k a (b + 1) c (by omega) (by omega) hc,
        ihb c hc] at e₁
      have e₅ : b + 1 - 1 = b := rfl
      rw [e₅] at e₁
      exact (Nat.add_right_cancel e₁).symm
  exact (key b).1 hb c hc

end CategoryTheory.Semisimple
