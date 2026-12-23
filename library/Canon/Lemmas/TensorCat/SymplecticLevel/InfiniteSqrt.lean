/-
Infinitely many square roots in the Witt group.
-/
import Canon.Lemmas.TensorCat.SymplecticLevel.WittClasses

/-!
# Infinitely many square roots in the Witt group

An element of the Witt group with a square root has infinitely many, as infinitely many classes
have square one.  The signatures that tell these classes apart belong to squares of automorphisms
of `ℂ`, which fix the square roots of the positive rational numbers; so they are `1` on pointed
categories, whose dimension is a natural number.

* `TensorCat.SymplecticLevel.exists_hom_wittGroup_sqrtSign`: the signature character of the Witt
  group that a square of an automorphism gives, trivial on pointed categories;
* `TensorCat.SymplecticLevel.infinite_sqrt_of_exists`: an element of the Witt group with a square
  root has infinitely many that stay different modulo the classes of pointed categories.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace TensorCat.SymplecticLevel

attribute [local instance] NondegenerateBraidedFusionCat.category
  NondegenerateBraidedFusionCat.preadditive NondegenerateBraidedFusionCat.linear
  NondegenerateBraidedFusionCat.monoidalCategory NondegenerateBraidedFusionCat.braidedCategory
  NondegenerateBraidedFusionCat.isFusion_obj

/-- **The signature character of the Witt group** that the square of an automorphism of `ℂ`
gives; it is `1` on pointed categories. -/
theorem exists_hom_wittGroup_sqrtSign (τ : ℂ ≃+* ℂ) :
    ∃ χ : WittGroup.{0, 0} ℂ →* ℤˣ,
      (∀ C : NondegenerateBraidedFusionCat.{0, 0} ℂ,
        χ (WittGroup.mk C) = signUnit (sqrtSign (τ.trans τ) (FPdimCat ℂ C.Obj))) ∧
      ∀ C : NondegenerateBraidedFusionCat.{0, 0} ℂ, IsPointed C.Obj → χ (WittGroup.mk C) = 1 := by
  let f : NondegenerateBraidedFusionCat.{0, 0} ℂ → ℤˣ := fun C =>
    signUnit (sqrtSign (τ.trans τ) (FPdimCat ℂ C.Obj))
  have hW : ∀ C D : NondegenerateBraidedFusionCat.{0, 0} ℂ,
      IsWittEquivalent ℂ C.Obj D.Obj → f C = f D := fun C D h =>
    congrArg signUnit (sqrtSign_FPdimCat_eq_of_isWittEquivalent h (τ.trans τ))
  have hP : ∀ C D P : NondegenerateBraidedFusionCat.{0, 0} ℂ,
      NondegenerateBraidedFusionCat.IsProduct C D P → f P = f C * f D := fun C D P h => by
    obtain ⟨T, _, hT, -⟩ := h
    let _ : RigidCategory C.Obj := IsMultitensor.rigidCategory ℂ C.Obj
    let _ : RigidCategory D.Obj := IsMultitensor.rigidCategory ℂ D.Obj
    let _ : RigidCategory P.Obj := IsMultitensor.rigidCategory ℂ P.Obj
    have e := hT.FPdimCat_eq_mul
    show signUnit _ = signUnit _ * signUnit _
    rw [e, sqrtSign_mul' _ (FrobeniusPerron.FPdimCat_nonneg ℂ) (isTotallyPositiveB_FPdimCat ℂ D.Obj),
      signUnit_mul (sqrtSign_ne_zero _ (isTotallyPositiveB_FPdimCat ℂ C.Obj))
        (sqrtSign_ne_zero _ (isTotallyPositiveB_FPdimCat ℂ D.Obj))]
  refine ⟨WittGroup.lift f hW hP, fun C => rfl, fun C hC => ?_⟩
  show signUnit (sqrtSign (τ.trans τ) (FPdimCat ℂ C.Obj)) = 1
  have hpos := zero_lt_one.trans_le (one_le_FPdimCat_of_isFusion ℂ C.Obj)
  have hrank := (FrobeniusPerron.isPointed_iff_FPdimCat_eq_rank ℂ).1 hC
  rw [hrank] at hpos
  have hq : (0 : ℚ) < (rank C.Obj : ℕ) := by exact_mod_cast hpos
  have hone := sqrtSign_ratCast τ hq
  rw [Rat.cast_natCast] at hone
  rw [hrank, hone]
  rfl

/-- An element of the Witt group of `ℂ` with a square root has infinitely many square roots no two of
which differ by the class of a pointed category. -/
theorem infinite_sqrt_of_exists (c : WittGroup.{0, 0} ℂ)
    (h : ∃ y : WittGroup.{0, 0} ℂ, y ^ 2 = c) :
    ∃ R ⊆ {x : WittGroup.{0, 0} ℂ | x ^ 2 = c}, R.Infinite ∧ ∀ x ∈ R, ∀ y ∈ R,
      ∀ P : NondegenerateBraidedFusionCat.{0, 0} ℂ, IsPointed P.Obj →
        x = y * WittGroup.mk P → x = y := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨C, hrev, hsep⟩ := exists_selfReverse_family
  have key : ∀ i j, ∀ z : WittGroup.{0, 0} ℂ,
      (z = 1 ∨ ∃ P : NondegenerateBraidedFusionCat.{0, 0} ℂ, IsPointed P.Obj ∧ WittGroup.mk P = z) →
        y * WittGroup.mk (C i) = y * WittGroup.mk (C j) * z → i = j := by
    intro i j z hz hij
    by_contra hne
    obtain ⟨τ, h₁, h₂⟩ := hsep {i, j} i (by simp)
    obtain ⟨χ, hχ, hp⟩ := exists_hom_wittGroup_sqrtSign τ
    have h1 : χ z = 1 := by
      obtain rfl | ⟨P, hP, rfl⟩ := hz
      exacts [map_one χ, hp P hP]
    have hk := congrArg χ (mul_left_cancel (hij.trans (mul_assoc y _ _)))
    rw [map_mul, h1, hχ, hχ, h₁, h₂ j (by simp) (Ne.symm hne)] at hk
    exact absurd hk (by decide)
  refine ⟨Set.range fun i => y * WittGroup.mk (C i), ?_, Set.infinite_range_of_injective
    fun i j hij => key i j 1 (.inl rfl) (hij.trans (mul_one _).symm), ?_⟩
  · rintro _ ⟨i, rfl⟩
    show (y * WittGroup.mk (C i)) ^ 2 = c
    rw [mul_pow, hy, wittGroup_of_mul_self (hrev i), mul_one]
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ P hP hij
    rw [key i j _ (.inr ⟨P, hP, rfl⟩) hij]

end TensorCat.SymplecticLevel
