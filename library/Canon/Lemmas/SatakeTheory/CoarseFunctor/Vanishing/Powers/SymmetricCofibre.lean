import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Powers.InternalHom
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Powers.SymExact

/-!
# Symmetric powers of a cofibre

In a closed symmetric monoidal triangulated category over the rational numbers let `C'` be the
cofibre of a map from the unit to `C`, and let the symmetric powers of `C'` be the cofibres of those
of `C`.  If the symmetric power of order `n + 1` of `C'` has no internal homomorphisms to `Y`, then
the coordinate given by the map has a section on the internal homomorphisms from the symmetric power
of order `n` of `C` to `Y`, and these surject onto `Y` up to objects killed by this power.

## Main results

* `SatakeTheory.CoarseFunctor.IsSymExact.hasSection`: the coordinate has a section.
* `SatakeTheory.CoarseFunctor.IsSymExact.exists_isSplitEpi`: the map to `Y`.
* `SatakeTheory.CoarseFunctor.IsSymExact.isZero_ihom_ihom`: bounds for `C'` from bounds for `C`.
-/

universe v u

open CategoryTheory Limits MonoidalCategory BraidRep Pretriangulated

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Closed

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D]
  [MonoidalClosed D]

/-- A coordinate has a section on `[S, Y]` if the evaluation extends along the multiplication. -/
theorem hasSection_ihom_of_extension {C S S' Y : D} {φ : 𝟙_ D ⟶ C} (μ : C ⊗ S ⟶ S')
    (e : S' ⊗ (ihom S).obj Y ⟶ Y)
    (he : (insertFirst φ S ≫ μ) ▷ (ihom S).obj Y ≫ e = MonoidalClosed.uncurry (𝟙 _)) :
    HasSection φ ((ihom S).obj Y) := by
  refine .of_insertFirst (s := MonoidalClosed.curry
    ((α_ _ _ _).inv ≫ (β_ S C).hom ▷ _ ≫ μ ▷ _ ≫ e)) ?_
  rw [← MonoidalClosed.curry_natural_left, MonoidalClosed.curry_eq_iff, ← he]
  have h := whiskerLeft_insertFirst_assoc φ S ((ihom S).obj Y) ((α_ _ _ _).inv ≫ μ ▷ _ ≫ e)
  simp only [Iso.hom_inv_id_assoc] at h
  rw [h]
  simp [insertFirst]

/-- If the coordinate given by `ψ` has a section on `[S, Y]`, then `[S, Y]` has a map to `Y` that
becomes a split epimorphism after `[S, -]`. -/
theorem HasSection.exists_isSplitEpi {S Y : D} {ψ : 𝟙_ D ⟶ S}
    (h : HasSection ψ ((ihom S).obj Y)) :
    ∃ c : (ihom S).obj Y ⟶ Y, IsSplitEpi ((ihom S).map c) := by
  obtain ⟨s, hs⟩ := h.exists_section
  let X := (ihom S).obj Y
  let t : S ⊗ S ⊗ X ⟶ Y := (braidFirst S X).hom ≫ S ◁ s ≫ MonoidalClosed.uncurry (𝟙 X)
  refine ⟨insertFirst ψ X ≫ MonoidalClosed.uncurry (𝟙 X),
    ⟨⟨MonoidalClosed.curry (MonoidalClosed.curry t), ?_⟩⟩⟩
  refine MonoidalClosed.uncurry_injective ((MonoidalClosed.uncurry_natural_right _ _).trans ?_)
  rw [MonoidalClosed.uncurry_curry, ← insertFirst_naturality_assoc,
    ← MonoidalClosed.uncurry_natural_left, Category.comp_id, MonoidalClosed.uncurry_curry,
    ← Category.assoc, ← whiskerLeft_insertFirst_eq, ← MonoidalCategory.whiskerLeft_comp_assoc, hs,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]

variable [Preadditive D] [MonoidalPreadditive D] [Linear ℚ D] [IsIdempotentComplete D]

/-- The symmetric powers of a coordinate with a section have a section. -/
theorem HasSection.exists_symPow {C Y : D} {φ : 𝟙_ D ⟶ C} (h : HasSection φ Y) (n : ℕ) :
    ∃ ψ : 𝟙_ D ⟶ symPow C n, HasSection ψ Y := by
  induction n with
  | zero =>
    let e : symPow C 0 ≅ 𝟙_ D := charPowIso 1 C 0
    exact ⟨e.inv, e.hom ▷ Y ≫ (λ_ Y).hom, by simp⟩
  | succ n ih =>
    obtain ⟨ψ, s, hs⟩ := ih
    obtain ⟨g, hg⟩ := (h.ihom_obj Y).exists_symInsert_comp_eq n
      (MonoidalClosed.curry ((β_ Y _).hom ≫ s))
    refine ⟨ψ ≫ symInsert φ n, (β_ _ Y).hom ≫ MonoidalClosed.uncurry g, ?_⟩
    rw [comp_whiskerRight, Category.assoc, BraidedCategory.braiding_naturality_left_assoc,
      ← MonoidalClosed.uncurry_natural_left, hg, MonoidalClosed.uncurry_curry,
      SymmetricCategory.symmetry_assoc, hs]

end Closed

variable {D : Type u} [Category.{v} D] [HasShift D ℤ] [HasZeroObject D] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [MonoidalCategory D]
  [SymmetricCategory D] [MonoidalClosed D] [∀ M : D, (tensorRight M).CommShift ℤ]

omit [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] in
/-- Without internal homomorphisms from `A` to `Y` there are no maps from shifts of `A ⊗ Z`. -/
theorem eq_zero_of_isZero_ihom {A Y Z : D} (h : IsZero ((ihom A).obj Y)) (n : ℤ)
    (f : (A ⊗ Z)⟦n⟧ ⟶ Y) : f = 0 := by
  let e : A ⊗ Z⟦n⟧ ≅ (A ⊗ Z)⟦n⟧ :=
    β_ A _ ≪≫ ((tensorRight A).commShiftIso n).app Z ≪≫ (shiftFunctor D n).mapIso (β_ Z A)
  exact (cancel_epi e.hom).1 (isZero_ihom_iff.1 h _ _ _)

variable [∀ M : D, (tensorRight M).IsTriangulated] [Linear ℚ D] [IsIdempotentComplete D]
  {C C' Y : D} {φ : 𝟙_ D ⟶ C} {q : C ⟶ C'} {n : ℕ}

namespace IsSymExact

variable (h : IsSymExact φ q)

include h

/-- **The coordinate has a section** on internal homomorphisms from a symmetric power. -/
theorem hasSection (hY : IsZero ((ihom (symPow C' (n + 1))).obj Y)) :
    HasSection φ ((ihom (symPow C n)).obj Y) := by
  obtain ⟨δ, hT⟩ := h n
  obtain ⟨e, he⟩ := Triangle.yoneda_exact₂ _
    (inv_rot_of_distTriang _ ((tensorRight ((ihom (symPow C n)).obj Y)).map_distinguished _ hT))
    (MonoidalClosed.uncurry (𝟙 _)) (eq_zero_of_isZero_ihom hY (-1) _)
  refine hasSection_ihom_of_extension (C ◁ charPow.ι 1 C n ≫ charPow.π 1 C (n + 1)) e ?_
  rw [insertFirst, Category.assoc]
  exact he.symm

/-- **The map to `Y`.** -/
theorem exists_isSplitEpi [MonoidalPreadditive D]
    (hY : IsZero ((ihom (symPow C' (n + 1))).obj Y)) :
    ∃ c : (ihom (symPow C n)).obj Y ⟶ Y, IsSplitEpi ((ihom (symPow C n)).map c) :=
  ((h.hasSection hY).exists_symPow n).choose_spec.exists_isSplitEpi

/-- **Symmetric powers of the cofibre.** -/
theorem isZero_ihom_ihom (hY : IsZero ((ihom (symPow C (n + 1))).obj Y)) {A : D}
    (hA : IsZero ((ihom A).obj ((ihom (symPow C n)).obj Y))) :
    IsZero ((ihom A).obj ((ihom (symPow C' (n + 1))).obj Y)) := by
  obtain ⟨δ, hT⟩ := h n
  replace hA := hA.of_iso ((ihomTensor (symPow C n) A).app Y)
  refine IsZero.of_iso (isZero_ihom_iff.2 fun Z f g => ?_)
    ((ihomTensor (symPow C' (n + 1)) A).app Y).symm
  refine (cancel_epi (α_ _ A Z).inv).1 (eq_of_sub_eq_zero ?_)
  obtain ⟨e, he⟩ := Triangle.yoneda_exact₃ _ ((tensorRight (A ⊗ Z)).map_distinguished _ hT)
    ((α_ _ A Z).inv ≫ f - (α_ _ A Z).inv ≫ g) (isZero_ihom_iff.1 hY _ _ _)
  refine he.trans ((congrArg _ ?_).trans comp_zero)
  exact (cancel_epi ((shiftFunctor D (1 : ℤ)).map (α_ (symPow C n) A Z).hom)).1
    ((eq_zero_of_isZero_ihom hA 1 _).trans comp_zero.symm)

end IsSymExact

end SatakeTheory.CoarseFunctor

end
