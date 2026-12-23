import Canon.Lemmas.StatementNotions.WebsterWilliamson.Torus.ExtGroups

/-!
# Values of extensions and restriction

Let the extensions of the members of a family be given by their values at the cocharacters of a
torus. If the extensions that come from the next member of the family are the multiples of a class
that multiplies the values with a character, then the extensions of the next member are given by
their values, too.

## Main results

* `StatementNotions.WebsterWilliamson.Edge.hasValues_insert`: the next member of the family.
-/

universe w v u

open CategoryTheory Abelian Limits MvPolynomial

noncomputable section

namespace StatementNotions.WebsterWilliamson

section

variable {R : Type*} [CommRing R] {κ : Type*} {M : Type*} [AddCommGroup M] [Module R M]

theorem HasValues.of_subsingleton [Subsingleton M] (v : (κ → ℤ) → M →ₗ[R] R) (f : MvPolynomial κ R)
    {V : Submodule R (MvPolynomial κ R)} (hV : V = ⊥) : HasValues v f V where
  eq_zero y _ := Subsingleton.elim y 0
  exists_eval y := ⟨0, zero_mem V, fun ψ ↦ by rw [Subsingleton.elim y 0]; simp⟩
  exists_eq p hp := ⟨0, fun ψ ↦ by simp [(Submodule.mem_bot R).1 (hV ▸ hp)]⟩

end

namespace Edge

variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A] {R : Type} [CommRing R]
  [Linear R A] [IsDomain R] [CharZero R] {κ ι : Type} [Fintype κ] [DecidableEq ι]
  {P : Finset ι ⥤ A} {Y₀ Y₁ : A} {u : Ext Y₀ Y₁ 2} {n : ℕ}
  {v₀ : (κ → ℤ) → Ext (P.obj ∅) Y₀ (2 * n) →ₗ[R] R}
  {v₁ : (κ → ℤ) → Ext (P.obj ∅) Y₁ (2 * (n + 1)) →ₗ[R] R} {e : κ → ℤ} (he : e ≠ 0)
  (hv : ∀ ψ y, v₁ ψ (y.comp u rfl) = (∑ s, e s * ψ s : ℤ) * v₀ ψ y)
  {J : Finset ι} {j : ι} (hj : j ∉ J) {f : MvPolynomial κ R}
  (h₀ : HasValues (fun ψ ↦ v₀ ψ ∘ₗ extRestriction R P Y₀ _ J.empty_subset) f
    (evenPolynomials κ R ((2 * n : ℕ) - 2 * J.card)))
  (h₁ : HasValues (fun ψ ↦ v₁ ψ ∘ₗ extRestriction R P Y₁ _ J.empty_subset) f
    (evenPolynomials κ R ((2 * (n + 1) : ℕ) - 2 * J.card)))

include he hv hj h₀ h₁ in
/-- If the extensions that come from the next member of the family are the multiples of a class that
multiplies the values with a character, then the extensions of the next member are given by their
values. -/
theorem hasValues_insert
    (hi : (∀ y : Ext (P.obj J) Y₀ (2 * n), y.comp u rfl = 0 → y = 0) → Function.Injective
      ((Ext.mk₀ (P.map (homOfLE (J.subset_insert j)))).precomp Y₁ (zero_add (2 * n + 2))))
    (hi' : ∀ x : Ext (P.obj J) Y₁ (2 * n + 2),
      (∃ z, (Ext.mk₀ (P.map (homOfLE (J.subset_insert j)))).comp z (zero_add (2 * n + 2)) = x) ↔
        ∃ y : Ext (P.obj J) Y₀ (2 * n), y.comp u rfl = x) :
    HasValues (fun ψ ↦ v₁ ψ ∘ₗ extRestriction R P Y₁ _ (insert j J).empty_subset)
      (f * linearForm R e) (evenPolynomials κ R ((2 * (n + 1) : ℕ) - 2 * (insert j J).card)) := by
  have hv' (ψ) (y : Ext (P.obj J) Y₀ (2 * n)) :
      v₁ ψ (extRestriction R P Y₁ (2 * (n + 1)) J.empty_subset (y.comp u rfl)) =
        eval (fun t ↦ (ψ t : R)) (linearForm R e) *
          v₀ ψ (extRestriction R P Y₀ (2 * n) J.empty_subset y) := by
    have h : (Ext.mk₀ (P.map (homOfLE J.empty_subset))).comp (y.comp u rfl) (zero_add _) =
        ((Ext.mk₀ (P.map (homOfLE J.empty_subset))).comp y (zero_add _)).comp u rfl :=
      (Ext.comp_assoc _ _ _ (zero_add _) rfl (by lia)).symm
    refine (congrArg (v₁ ψ) h).trans ((hv ψ _).trans ?_)
    rw [eval_linearForm, Int.cast_sum]
    simp_rw [Int.cast_mul]
    rfl
  have hd : ((2 * n : ℕ) - 2 * J.card : ℤ) = (2 * (n + 1) : ℕ) - 2 * (insert j J).card := by
    rw [Finset.card_insert_of_notMem hj]
    lia
  rw [hd] at h₀
  have hu (y : Ext (P.obj J) Y₀ (2 * n)) (hy : y.comp u rfl = 0) : y = 0 := by
    obtain ⟨p, -, hp⟩ := h₀.exists_eval y
    have h : linearForm R e * (f * p) = 0 := eq_of_eval_eq fun ψ ↦ by
      rw [map_mul, ← hp, map_zero]
      refine (hv' ψ y).symm.trans ?_
      rw [hy, map_zero, map_zero]
    refine h₀.eq_zero y fun ψ ↦ ?_
    rw [hp, (mul_eq_zero.1 h).resolve_left (linearForm_ne_zero he), map_zero]
  have h := h₁.of_injective (g := linearForm R e)
    (extRestriction R P Y₁ (2 * (n + 1)) (J.subset_insert j)) (hi hu)
    (W := evenPolynomials κ R ((2 * (n + 1) : ℕ) - 2 * (insert j J).card))
    (fun y ↦ (hi' y).trans ⟨?_, fun ⟨p, hp, hp'⟩ ↦ ?_⟩) fun p hp ↦ linearForm_mul_mem ?_ e hp
  · have he (ψ) : v₁ ψ ∘ₗ extRestriction R P Y₁ _ (insert j J).empty_subset =
        (v₁ ψ ∘ₗ extRestriction R P Y₁ _ J.empty_subset) ∘ₗ
          extRestriction R P Y₁ (2 * (n + 1)) (J.subset_insert j) :=
      LinearMap.ext fun x ↦ congrArg (v₁ ψ) (extRestriction_extRestriction _ _ _ _ x).symm
    exact (funext he).symm ▸ h
  · rintro ⟨y, rfl⟩
    obtain ⟨p, hp, hp'⟩ := h₀.exists_eval y
    refine ⟨p, hp, fun ψ ↦ (hv' ψ y).trans ?_⟩
    rw [mul_left_comm, map_mul]
    exact congrArg _ (hp' ψ)
  · obtain ⟨y', hy'⟩ := h₀.exists_eq p hp
    refine ⟨y', sub_eq_zero.1 (h₁.eq_zero _ fun ψ ↦ ?_)⟩
    rw [map_sub, hp', mul_left_comm, map_mul, ← hy', sub_eq_zero]
    exact hv' ψ y'
  · rw [← hd]
    lia

end Edge

end StatementNotions.WebsterWilliamson
