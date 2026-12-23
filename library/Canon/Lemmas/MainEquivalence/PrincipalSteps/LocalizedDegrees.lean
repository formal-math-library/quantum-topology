import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

/-!
# Degrees of objects that finitely many localisations see

Let `T i` be finitely many localisations of a triangulated category that commute enough, and let an
object `Q` have no maps from the objects that all `T i` kill.  If all `T i Q` lie in small degrees,
so does `Q`, up to the number of the localisations.

## Main results

* `CategoryTheory.Triangulated.le_of_localizations`
-/

open CategoryTheory Limits Pretriangulated

namespace CategoryTheory.Triangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (t : TStructure C)
  {ι : Type*} [Fintype ι]
  {T : ι → C ⥤ C} [∀ i, (T i).CommShift ℤ] [∀ i, (T i).IsTriangulated] (τ : ∀ i, 𝟭 C ⟶ T i)

/-- **Degrees of objects that finitely many localisations see.** -/
theorem le_of_localizations (hτ : ∀ i K, IsIso ((T i).map ((τ i).app K)))
    (hT : ∀ i j K, IsZero ((T j).obj K) → IsZero ((T j).obj ((T i).obj K)))
    (hl : ∀ i j b K, t.le b ((T j).obj K) → t.le b ((T j).obj ((T i).obj K))) {Q : C} {a : ℤ}
    (hQ : ∀ i, t.le a ((T i).obj Q))
    (hQ' : ∀ K, (∀ i, IsZero ((T i).obj K)) → ∀ φ : K ⟶ Q, φ = 0) :
    t.le (a + Fintype.card ι) Q := by
  classical
  have key (s : Finset ι) : ∃ (K : C) (f : K ⟶ Q), (∀ i ∈ s, IsZero ((T i).obj K)) ∧
      (∀ j, t.le (a + s.card) ((T j).obj K)) ∧
      ∀ Y, t.IsGE Y (a + s.card + 1) → ∀ φ : Q ⟶ Y, f ≫ φ = 0 → φ = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨Q, 𝟙 Q, by simp, by simpa using hQ, fun Y _ φ h => by simpa using h⟩
    | insert i s hi ih =>
      obtain ⟨K, f, h₁, h₂, h₃⟩ := ih
      obtain ⟨K', g, w, hK'⟩ := distinguished_cocone_triangle₁ ((τ i).app K)
      have hs : a + ((insert i s).card : ℤ) = a + s.card + 1 := by
        rw [Finset.card_insert_of_notMem hi]
        lia
      refine ⟨K', g ≫ f, fun j hj => ?_, fun j => ?_, fun Y hY φ h => ?_⟩
      · have h := (T j).map_distinguished _ hK'
        obtain rfl | hji := eq_or_ne j i
        · exact Triangle.isZero₁_of_isIso₂ _ h (hτ j K)
        · have hj' := h₁ j ((Finset.mem_insert.1 hj).resolve_left hji)
          exact Triangle.isZero₁_of_isZero₂₃ _ h hj' (hT i j K hj')
      · have h₄ : t.IsLE ((T j).obj K) (a + s.card) := ⟨h₂ j⟩
        have h₅ : t.IsLE ((T j).obj ((T i).obj K)) (a + s.card) := ⟨hl i j _ K (h₂ j)⟩
        have h₆ : t.IsLE (((T j).obj ((T i).obj K))⟦(-1 : ℤ)⟧) (a + s.card + 1) :=
          t.isLE_shift _ (a + s.card) (-1) _
        rw [hs]
        exact (t.isLE₂ _ (inv_rot_of_distTriang _ ((T j).map_distinguished _ hK'))
          (a + s.card + 1) h₆ (t.isLE_of_le ((T j).obj K) (a + s.card) _)).le
      · obtain ⟨ψ, hψ⟩ := Triangle.yoneda_exact₂ _ hK' (f ≫ φ) ((Category.assoc _ _ _).symm.trans h)
        have h₄ : t.IsLE ((T i).obj K) (a + s.card) := ⟨h₂ i⟩
        have h₅ : ψ = 0 := t.zero (X := (T i).obj K) ψ (a + s.card) (a + (insert i s).card + 1)
        exact h₃ Y (t.isGE_of_ge Y _ (a + (insert i s).card + 1)) φ
          (hψ.trans ((congrArg (_ ≫ ·) h₅).trans comp_zero))
  obtain ⟨K, f, h₁, -, h₃⟩ := key Finset.univ
  refine ((t.isLE_iff_orthogonal _ _ rfl _).2 fun Y φ hY => h₃ Y hY φ ?_).le
  rw [hQ' K (fun i => h₁ i (Finset.mem_univ i)) f, zero_comp]

end CategoryTheory.Triangulated
