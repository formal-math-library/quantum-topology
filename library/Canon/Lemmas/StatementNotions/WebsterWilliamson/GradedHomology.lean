import Canon.StatementNotions.WebsterWilliamson.GradedComplex
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor

/-!
# Homological functors on filtrations

Let an object of a triangulated category have a finite filtration, and let a homological functor
take every graded piece to one degree, such that these degrees grow along the filtration. Then the
values of the functor on the object are its values on the pieces.

## Main results

* `WebsterWilliamson.IsGradedComplex.nonempty_shift_iso`
-/

open CategoryTheory Limits Pretriangulated

namespace WebsterWilliamson

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {A : Type*} [Category* A] [Abelian A]
  (H : C ⥤ A) [H.IsHomological] [H.ShiftSequence ℤ]

/-- The values of a homological functor on an object with a filtration whose pieces live in
different degrees. -/
theorem IsGradedComplex.nonempty_shift_iso {F : C} {K : CochainComplex C ℤ}
    (h : IsGradedComplex F K) {c : ℤ}
    (h₀ : ∀ p j, j ≠ c - p → IsZero ((H.shift j).obj ((K.X p)⟦-p⟧))) {j p : ℤ} (hp : j = c - p) :
    Nonempty ((H.shift j).obj F ≅ (H.shift j).obj ((K.X p)⟦-p⟧)) := by
  obtain ⟨T, i, g, δ, hT, -, a, b, ha, hb, ⟨e⟩⟩ := h
  have h₁ (n : ℕ) : ∀ p j, b - n ≤ p → c - p < j → IsZero ((H.shift j).obj (T p)) := by
    induction n with
    | zero => exact fun p j hp _ ↦ (H.shift j).map_isZero (hb p (by simpa using hp))
    | succ n ih =>
      intro p j hp hj
      exact (H.homologySequence_exact₂ _ (hT p) j).isZero_of_both_zeros
        ((ih (p + 1) j (by lia) (by lia)).eq_of_src _ _) ((h₀ p j hj.ne').eq_of_tgt _ _)
  replace h₁ (p j) (hj : c - p < j) : IsZero ((H.shift j).obj (T p)) :=
    h₁ (b - p).toNat p j (by lia) hj
  have h₂ (n : ℕ) : Nonempty ((H.shift j).obj (T (p - n)) ≅ (H.shift j).obj ((K.X p)⟦-p⟧)) := by
    induction n with
    | zero =>
      have : Mono ((H.shift j).map (g p)) :=
        (H.homologySequence_mono_shift_map_mor₂_iff _ (hT p) j).2
          ((h₁ (p + 1) j (by lia)).eq_of_src _ _)
      have : Epi ((H.shift j).map (g p)) :=
        (H.homologySequence_epi_shift_map_mor₂_iff _ (hT p) j _ rfl).2
          ((h₁ (p + 1) (j + 1) (by lia)).eq_of_tgt _ _)
      have := isIso_of_mono_of_epi ((H.shift j).map (g p))
      rw [Nat.cast_zero, sub_zero]
      exact ⟨asIso ((H.shift j).map (g p))⟩
    | succ n ih =>
      obtain ⟨e'⟩ := ih
      let q := p - (n + 1 : ℕ)
      have hq : p - n = q + 1 := by lia
      rw [hq] at e'
      have : Mono ((H.shift j).map (i q)) :=
        (H.homologySequence_mono_shift_map_mor₁_iff _ (hT q) (j - 1) j (by lia)).2
          ((h₀ q (j - 1) (by lia)).eq_of_src _ _)
      have : Epi ((H.shift j).map (i q)) :=
        (H.homologySequence_epi_shift_map_mor₁_iff _ (hT q) j).2
          ((h₀ q j (by lia)).eq_of_tgt _ _)
      have := isIso_of_mono_of_epi ((H.shift j).map (i q))
      exact ⟨(asIso ((H.shift j).map (i q))).symm ≪≫ e'⟩
  obtain h | h := le_or_gt a p
  · obtain ⟨e'⟩ := h₂ (p - a).toNat
    have : p - (p - a).toNat = a := by lia
    rw [this] at e'
    exact ⟨(H.shift j).mapIso e.symm ≪≫ e'⟩
  · exact ⟨(H.shift j).mapIso e.symm ≪≫ (h₁ a j (by lia)).iso
      ((H.shift j).map_isZero ((shiftFunctor C (-p)).map_isZero (ha p h)))⟩

end WebsterWilliamson
