import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.Transfer
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Torus.Polynomials
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear

/-!
# Extensions that are polynomials

The groups of extensions of the members of a family by a fixed object may be modules of polynomials,
compatibly with restriction.

## Main results

* `StatementNotions.WebsterWilliamson.Edge.exists_equiv_of_class`: multiplication with a class that
  multiplies the values with a coordinate.
* `StatementNotions.WebsterWilliamson.Edge.exists_shiftedHom_equiv`: the maps in the derived category.
-/

universe w w' v v' u u'

open CategoryTheory Abelian Limits MvPolynomial DerivedCategory

noncomputable section

namespace StatementNotions.WebsterWilliamson.Edge

variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A] {R : Type} [CommRing R]
  [Linear R A]

section Class

variable {κ ι : Type} [Fintype κ] [DecidableEq ι] {χ : ι → κ → ℤ} {P : Finset ι ⥤ A}

variable (R P) in
/-- Restriction of extensions to a larger member of a family. -/
abbrev extRestriction (Y : A) (n : ℕ) {J J' : Finset ι} (h : J ≤ J') :
    Ext (P.obj J') Y n →ₗ[R] Ext (P.obj J) Y n :=
  (Ext.mk₀ (P.map (homOfLE h))).precompOfLinear R Y (zero_add n)

omit [DecidableEq ι] in
theorem extRestriction_extRestriction (Y : A) (n : ℕ) {J J' J'' : Finset ι} (h : J ≤ J')
    (h' : J' ≤ J'') (x : Ext (P.obj J'') Y n) :
    extRestriction R P Y n h (extRestriction R P Y n h' x) =
      extRestriction R P Y n (h.trans h') x := by
  simp [← Functor.map_comp]

variable [IsDomain R] [CharZero R] (hχ : ∀ i, χ i ≠ 0) {Y₀ Y₁ : A} {u : Ext Y₀ Y₁ 2} {n : ℕ}
  {v₀ : (κ → ℤ) → Ext (P.obj ∅) Y₀ (2 * n) →ₗ[R] R}
  {v₁ : (κ → ℤ) → Ext (P.obj ∅) Y₁ (2 * (n + 1)) →ₗ[R] R} {s : κ}
  (hv : ∀ ψ y, v₁ ψ (y.comp u rfl) = ψ s * v₀ ψ y)
  (h₀ : ∀ J : Finset ι, HasValues (fun ψ ↦ v₀ ψ ∘ₗ extRestriction R P Y₀ _ J.empty_subset)
    (∏ j ∈ J, linearForm R (χ j)) (evenPolynomials κ R ((2 * n : ℕ) - 2 * J.card)))
  (h₁ : ∀ J : Finset ι, HasValues (fun ψ ↦ v₁ ψ ∘ₗ extRestriction R P Y₁ _ J.empty_subset)
    (∏ j ∈ J, linearForm R (χ j)) (evenPolynomials κ R ((2 * (n + 1) : ℕ) - 2 * J.card)))

include hχ hv h₀ h₁ in
theorem exists_equiv_of_class : (∀ J (y : Ext (P.obj J) Y₀ (2 * n)), y.comp u rfl = 0 → y = 0) ∧
    ∃ e : ∀ J : Finset ι, Ext (P.obj J) Y₁ (2 * (n + 1)) ≃ₗ[R]
        evenPolynomials κ R ((2 * (n + 1) : ℕ) - 2 * J.card),
      (∀ J x, (∃ y : Ext (P.obj J) Y₀ (2 * n), y.comp u rfl = x) ↔ X s ∣ (e J x).1) ∧
      ∀ {J J' : Finset ι} (h : J ≤ J') x, (e J (extRestriction R P Y₁ _ h x)).1 =
        (∏ j ∈ J' \ J, linearForm R (χ j)) * (e J' x).1 := by
  obtain ⟨e₀, he₀, -⟩ := exists_equiv_of_hasValues hχ
    (fun h x ↦ extRestriction_extRestriction Y₀ (2 * n) _ h x) h₀
  obtain ⟨e₁, he₁, he⟩ := exists_equiv_of_hasValues hχ
    (fun h x ↦ extRestriction_extRestriction Y₁ (2 * (n + 1)) _ h x) h₁
  have key (J) (y : Ext (P.obj J) Y₀ (2 * n)) : (e₁ J (y.comp u rfl)).1 = X s * (e₀ J y).1 := by
    refine mul_left_cancel₀ (Finset.prod_ne_zero_iff.2 fun j (_ : j ∈ J) ↦
      linearForm_ne_zero (R := R) (hχ j)) (eq_of_eval_eq fun ψ ↦ ?_)
    rw [he₁, mul_left_comm, map_mul, eval_X, he₀, ← hv]
    exact congrArg (v₁ ψ) (Ext.comp_assoc _ _ _ (zero_add _) rfl (by lia)).symm
  refine ⟨fun J y h ↦ ?_, e₁, fun J x ↦ ⟨?_, fun ⟨q, hq⟩ ↦ ?_⟩, he⟩
  · have := key J y
    rw [h, map_zero, ZeroMemClass.coe_zero, eq_comm, mul_eq_zero] at this
    exact (e₀ J).map_eq_zero_iff.1 (Subtype.ext (this.resolve_left (X_ne_zero s)))
  · rintro ⟨y, rfl⟩
    exact ⟨_, key J y⟩
  · have hq' : q ∈ evenPolynomials κ R ((2 * n : ℕ) - 2 * J.card) := by
      have h : ((2 * (n + 1) : ℕ) - 2 * J.card - 2 : ℤ) = (2 * n : ℕ) - 2 * J.card := by lia
      exact h ▸ mem_of_X_mul_mem (hq ▸ (e₁ J x).2)
    refine ⟨(e₀ J).symm ⟨q, hq'⟩, (e₁ J).injective (Subtype.ext ?_)⟩
    rw [key, LinearEquiv.apply_symm_apply, hq]

end Class

section Degree

variable {κ ι : Type} [Fintype κ] [DecidableEq ι] {χ : ι → κ → ℤ} {P : Finset ι ⥤ A} {Y : A}

variable [HasDerivedCategory.{w'} A]

/-- If the groups of extensions are modules of polynomials, so are the groups of maps in the derived
category. -/
theorem exists_shiftedHom_equiv (h : ∀ n : ℕ, ∃ e : ∀ J : Finset ι,
      Ext (P.obj J) Y n ≃ₗ[R] evenPolynomials κ R (n - 2 * J.card),
    ∀ {J J' : Finset ι} (h : J ≤ J') x,
      (e J ((Ext.mk₀ (P.map (homOfLE h))).comp x (zero_add n))).1 =
        (∏ j ∈ J' \ J, linearForm R (χ j)) * (e J' x).1) (a : ℤ) :
    ∃ e : ∀ J : Finset ι, ShiftedHom ((singleFunctor A 0).obj (P.obj J)) ((singleFunctor A 0).obj Y)
        a ≃ₗ[R] evenPolynomials κ R (a - 2 * J.card),
      ∀ {J J' : Finset ι} (h : J ≤ J') x,
        (e J ((singleFunctor A 0).map (P.map (homOfLE h)) ≫ x)).1 =
          (∏ j ∈ J' \ J, linearForm R (χ j)) * (e J' x).1 := by
  obtain ha | ha := lt_or_ge a 0
  · have h₁ (J : Finset ι) := subsingleton_shiftedHom (P.obj J) Y ha
    have h₂ (J : Finset ι) : Subsingleton (evenPolynomials κ R (a - 2 * J.card)) := by
      rw [evenPolynomials_eq_bot (by lia)]
      infer_instance
    refine ⟨fun J ↦ 0, fun {J J'} h x ↦ ?_⟩
    simp
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le ha
    obtain ⟨e, he⟩ := h n
    refine ⟨fun J ↦ Ext.homLinearEquiv.symm.trans (e J), fun {J J'} h x ↦ ?_⟩
    obtain ⟨x, rfl⟩ := (Ext.homLinearEquiv (R := R)).surjective x
    have : (singleFunctor A 0).map (P.map (homOfLE h)) ≫ Ext.homLinearEquiv (R := R) x =
        Ext.homLinearEquiv (R := R) ((Ext.mk₀ (P.map (homOfLE h))).comp x (zero_add n)) :=
      ((Ext.comp_hom _ x _).trans (by rw [Ext.mk₀_hom, ShiftedHom.mk₀_comp]; rfl)).symm
    rw [this, LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply]
    exact he h x

end Degree

end StatementNotions.WebsterWilliamson.Edge
