/-
Tensor powers of a generator with the fusion rule of level K.
-/
import Canon.Lemmas.Ostrik.Uniqueness.Extension
import Canon.Lemmas.Semisimple.MorphismFormula
import Canon.Lemmas.Semisimple.SchurMultiplicity

/-!
# Powers of the generator at level `K`

Let `W : Fin (K + 1) → C` be a Hom-orthogonal family of objects with scalar endomorphisms of
which every object is a finite direct sum, with `W 0` the unit object and with the rule of
`SU(2)` at level `K` for an object `X`.

* `TensorCat.Ostrik.nonempty_powerSplitting`: every object is a retract of a finite sum of
  powers of `X`, as `W c` is a retract of `X^c`.
* `TensorCat.Ostrik.hom_tensorPow_eq_zero`: there are no nonzero morphisms between powers of
  different parity.
-/

universe w v u

open CategoryTheory CategoryTheory.Semisimple MonoidalCategory BraidRep

namespace TensorCat.Ostrik

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  {K : ℕ} {W : Fin (K + 1) → C} {X : C}
  (oW : HomOrthogonal W) (sW : ∀ c (f : W c ⟶ W c), ∃ r : k, f = r • 𝟙 (W c))
  (nW : ∀ c, 𝟙 (W c) ≠ 0) (dW : ∀ Z : C, Nonempty (Decomposition W Z))
  (h₀ : Nonempty (W 0 ≅ 𝟙_ C))
  (hX : ∀ c d : Fin (K + 1), Module.finrank k (W c ⟶ X ⊗ W d) =
    if (c : ℕ) = d + 1 ∨ (c : ℕ) + 1 = d then 1 else 0)

include oW sW nW dW h₀ hX

omit [MonoidalPreadditive C] in
/-- The object `W c` is a retract of `X^c`. -/
theorem exists_retract_tensorPow : ∀ (n : ℕ) (c : Fin (K + 1)), (c : ℕ) = n →
    ∃ (i : W c ⟶ tensorPow X n) (p : tensorPow X n ⟶ W c), i ≫ p = 𝟙 (W c) := by
  intro n
  induction n with
  | zero =>
    intro c hc
    obtain rfl : c = 0 := Fin.ext hc
    obtain ⟨e⟩ := h₀
    exact ⟨e.hom, e.inv, e.hom_inv_id⟩
  | succ n ih =>
    intro c hc
    obtain ⟨i, p, hip⟩ := ih ⟨n, by omega⟩ rfl
    obtain ⟨a, b, hab⟩ := (dW (X ⊗ W ⟨n, by omega⟩)).some.exists_retract_of_finrank_ne_zero
      oW sW nW (i := c) (by rw [hX c, if_pos (Or.inl hc)]; exact one_ne_zero)
    refine ⟨a ≫ X ◁ i, X ◁ p ≫ b, ?_⟩
    change (a ≫ X ◁ i : W c ⟶ X ⊗ tensorPow X n) ≫ (X ◁ p ≫ b) = 𝟙 (W c)
    rw [Category.assoc, ← Category.assoc (X ◁ i), ← MonoidalCategory.whiskerLeft_comp, hip,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, hab]

omit [MonoidalPreadditive C] in
/-- Every object is a retract of a finite sum of powers of `X`. -/
theorem nonempty_powerSplitting (Z : C) : Nonempty (PowerSplitting X Z) := by
  obtain ⟨D⟩ := dW Z
  choose i p hip using fun c : Fin (K + 1) => exists_retract_tensorPow oW sW nW dW h₀ hX _ c rfl
  exact ⟨{ card := D.n
           deg := fun j => (D.idx j : ℕ)
           incl := fun j => D.π j ≫ i (D.idx j)
           proj := fun j => p (D.idx j) ≫ D.ι j
           total := by
            rw [← D.total]
            exact Finset.sum_congr rfl fun j _ => by
              rw [Category.assoc, ← Category.assoc (i _), hip, Category.id_comp] }⟩

/-- A nonzero morphism from `W c` to `X^n` has `c` of the parity of `n`. -/
theorem mod_two_eq_of_hom_ne_zero : ∀ (n : ℕ) (c : Fin (K + 1)) (f : W c ⟶ tensorPow X n),
    f ≠ 0 → (c : ℕ) % 2 = n % 2 := by
  intro n
  induction n with
  | zero =>
    intro c f hf
    obtain ⟨e⟩ := h₀
    by_contra h
    refine hf ((cancel_mono e.inv).1 ?_)
    refine Eq.trans ?_ Limits.zero_comp.symm
    exact oW.eq_zero (fun h' => h (by rw [h']; rfl)) _
  | succ n ih =>
    intro c f hf
    obtain ⟨D⟩ := dW (tensorPow X n)
    let f' : W c ⟶ X ⊗ tensorPow X n := f
    by_contra h
    refine hf (show f' = 0 from ?_)
    rw [← Category.comp_id f', ← MonoidalCategory.whiskerLeft_id, ← D.total,
      whiskerLeft_sum, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hidx := ih (D.idx j) (D.ι j) fun h' => nW (D.idx j) (by
      rw [← D.ι_π j, h', Limits.zero_comp])
    have hfin := (dW (X ⊗ W (D.idx j))).some.finite_hom oW sW nW c
    have := (Module.finrank_zero_iff (R := k) (M := (W c ⟶ X ⊗ W (D.idx j)))).1
      (by rw [hX, if_neg (by omega)])
    rw [MonoidalCategory.whiskerLeft_comp, ← Category.assoc,
      Subsingleton.elim (f' ≫ X ◁ D.π j) 0, Limits.zero_comp]

/-- There are no nonzero morphisms between powers of different parity. -/
theorem hom_tensorPow_eq_zero (m n : ℕ) (h : Odd (m + n))
    (f : tensorPow X m ⟶ tensorPow X n) : f = 0 := by
  obtain ⟨D⟩ := dW (tensorPow X m)
  rw [← D.total_comp f]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h1 := mod_two_eq_of_hom_ne_zero oW sW nW dW h₀ hX m (D.idx j) (D.ι j) fun h' =>
    nW (D.idx j) (by rw [← D.ι_π j, h', Limits.zero_comp])
  by_contra hne
  have h2 := mod_two_eq_of_hom_ne_zero oW sW nW dW h₀ hX n (D.idx j) (D.ι j ≫ f)
    fun h' => hne (by rw [h', Limits.comp_zero])
  obtain ⟨t, ht⟩ := h
  omega

end TensorCat.Ostrik
