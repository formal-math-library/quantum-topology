/-
Fusion subcategories of index two of a non-degenerate braided fusion category.
-/
import Canon.Lemmas.TensorCat.CentralizerRank
import Canon.Lemmas.TensorCat.NilpotentSubcategory
import Canon.Lemmas.TensorCat.UniversalGrading.Centralizer
import Canon.Lemmas.TensorCat.UniversalGrading.CharacterDual
import Canon.Lemmas.TensorCat.UniversalGrading.PointedSimple

/-!
# Fusion subcategories of index two

Let `P` be a fusion subcategory of a non-degenerate braided fusion category that contains the
product of any two simple objects outside `P`.  A simple object `w` that centralizes `P` is then
invertible, and if it is not the unit, its square is, and `P` is the centralizer of `w`.

* `TensorCat.isInvertible_of_centralizer_of_tensor_mem`: such an object is invertible.
* `TensorCat.centralizer_of_tensor_mem`: its square, and its centralizer.
-/

open CategoryTheory Limits MonoidalCategory

universe w v u

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C]
  (P : ObjectProperty C) [IsThickMonoidal P] (hC : HasTrivialMugerCenter C)
  (hP : ∀ X Y : C, Simple X → Simple Y → ¬ P X → ¬ P Y → P (X ⊗ Y)) {w : C} [Simple w]
  (hw : centralizer P w)

include k hC hP hw

/-- **A simple object that centralizes a fusion subcategory of index two is invertible.** -/
theorem isInvertible_of_centralizer_of_tensor_mem : IsInvertible w := by
  have hsplit := IsLocallyFinite.exists_eq_smul_id_of_simple k (C := C)
  have hdual := (IsThickMonoidal.isFusionClosed_out (k := k) hsplit P).dual_mem
  have hle : adjointPart k C ≤ P := (adjointPart_le_iff k P).2 fun x => by
    by_cases hx : P x.out
    · exact P.prop_tensor hx (hdual x hx)
    · refine hP _ _ inferInstance inferInstance hx fun h => hx ?_
      have := hdual _ h
      rwa [SimpleClass.dual_dual_of_split k hsplit] at this
  rw [← maximalPointedSubcategory_iff_isInvertible k w, ← centralizer_adjointPart k hC]
  exact fun Y hY => hw Y (hle Y hY)

/-- **A fusion subcategory of index two is the centralizer** of every simple object other than the
unit that centralizes it, and the square of this object is the unit. -/
theorem centralizer_of_tensor_mem (hw1 : IsEmpty (w ≅ 𝟙_ C)) :
    Nonempty (w ⊗ w ≅ 𝟙_ C) ∧ ∀ X : C, Simple X → (P X ↔ Centralize X w) := by
  have hinv := isInvertible_of_centralizer_of_tensor_mem k P hC hP hw
  have hsplit := IsLocallyFinite.exists_eq_smul_id_of_simple k (C := C)
  have h1 (X : C) [Simple X] (hX : P X) : monodromyScalar k w X = 1 :=
    (monodromyScalar_eq_one_iff hinv X).2 (hw X hX)
  -- the scalars of two simple objects outside `P` are inverse to each other
  have hmul (X Y : C) [hX : Simple X] [hY : Simple Y] (hXP : ¬ P X) (hYP : ¬ P Y) :
      monodromyScalar k w X * monodromyScalar k w Y = 1 := by
    obtain ⟨Z, hZ⟩ := exists_finrank_out_ne_zero k
      (not_isZero_tensor_of_isFusion k (Simple.not_isZero X) (Simple.not_isZero Y))
    obtain ⟨f, hf⟩ := (exists_hom_ne_zero_iff k Z _).2 hZ
    rw [← monodromyScalar_eq_mul_of_hom hinv f hf]
    exact h1 _ (prop_out_of_finrank_ne_zero k P hsplit (hP X Y hX hY hXP hYP) Z hZ)
  have hsq (X : C) [Simple X] : monodromyScalar k w X * monodromyScalar k w X = 1 := by
    by_cases hX : P X
    · rw [h1 X hX, one_mul]
    · exact hmul X X hX hX
  constructor
  · have := hinv.simple_tensor_left k w
    exact eq_unit_of_forall_centralize_simple k hC (w ⊗ w) fun Z => by
      rw [← monodromyScalar_eq_one_iff (k := k) (hinv.tensor hinv),
        monodromyScalar_tensor_left hinv hinv, hsq]
  · refine fun X hX => ⟨fun h => (hw X h).symm, fun h => by_contra fun hXP => ?_⟩
    refine hw1.elim (eq_unit_of_forall_centralize_simple k hC w fun Z => ?_).some
    rw [← monodromyScalar_eq_one_iff (k := k) hinv]
    by_cases hZ : P Z.out
    · exact h1 _ hZ
    · rw [← hmul X Z.out hXP hZ, (monodromyScalar_eq_one_iff (k := k) hinv X).2 h.symm, one_mul]

end TensorCat
