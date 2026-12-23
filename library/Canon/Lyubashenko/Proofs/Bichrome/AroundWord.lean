import Canon.Lyubashenko.Proofs.Bichrome.CutWord

/-!
# The surroundings of a part of a closed word

A part of a closed word begins at a single strand.  Then the rest of the closed word is one word
above it, which does not depend on the part.

## Main results

* `Lyubashenko.Bichrome.exists_closeUp_equivalent_around`: the closed word is the closure of the
  part and the word above it.
-/

open CategoryTheory MonoidalCategory
open Canon Canon.SlicedTangle

noncomputable section

namespace Lyubashenko.Bichrome

universe w v

variable {κ : Type w} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- **The surroundings of a part of a closed word are a word above it.**  The part begins at one
upward strand; the word above it does not depend on the part. -/
theorem exists_closeUp_equivalent_around {c : κ} {l r t : List (TangleEnd κ)}
    {b a : List (Slice κ Coupon)}
    (hb : IsPath [] b (l ++ ([(c, true)] ++ r))) (ha : IsPath (l ++ (t ++ r)) a []) :
    ∃ (N : List (Slice κ Coupon)) (hN : IsPath t N [(c, true)]),
      ∀ {E : List (Slice κ Coupon)} (hE : IsPath [(c, true)] E t),
        Equivalent (SlicedTangle.closeUp ⟨E ++ N, hE.append hN⟩)
          ⟨b ++ (E.map (Slice.whisker · l r) ++ a), hb.append ((hE.whisker l r).append ha)⟩ := by
  let A : DiagramCategory κ Coupon := ⟨[(c, true)]⟩
  let L : DiagramCategory κ Coupon := ⟨l⟩
  let R : DiagramCategory κ Coupon := ⟨r⟩
  let T : DiagramCategory κ Coupon := ⟨t⟩
  let f : 𝟙_ (DiagramCategory κ Coupon) ⟶ L ⊗ (A ⊗ R) := DiagramCategory.homMk ⟨b, hb⟩
  let g : L ⊗ (T ⊗ R) ⟶ 𝟙_ (DiagramCategory κ Coupon) := DiagramCategory.homMk ⟨a, ha⟩
  obtain ⟨N, hN⟩ : ∃ N : SlicedTangle κ Coupon t [(c, true)],
      (DiagramCategory.homMk (X := T) (Y := A) N) =
        rightPartialTrace R (leftPartialTrace L (g ≫ f)) := by
    generalize rightPartialTrace R (leftPartialTrace L (g ≫ f)) = h
    induction h using DiagramCategory.hom_ind with | h N => exact ⟨N, rfl⟩
  refine ⟨N.slices, N.isPath, fun {E} hE => ?_⟩
  let e : A ⟶ T := DiagramCategory.homMk ⟨E, hE⟩
  have htr : DiagramCategory.homMk (X := 𝟙_ _) (Y := 𝟙_ _)
        (⟨b ++ (E.map (Slice.whisker · l r) ++ a), hb.append ((hE.whisker l r).append ha)⟩ :
          SlicedTangle κ Coupon [] []) = catTrace (e ≫ DiagramCategory.homMk N) := by
    have h₁ := rightPartialTrace_naturality e (leftPartialTrace L (g ≫ f)) (𝟙 A)
    have h₂ := leftPartialTrace_naturality (e ▷ R) (g ≫ f) (𝟙 (A ⊗ R))
    simp only [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.comp_id] at h₁ h₂
    rw [hN, ← h₁, ← h₂, ← catTrace_tensor_eq, IsSpherical.trace_eq, ← rightCatTrace_tensor_eq,
      ← IsSpherical.trace_eq, ← Category.assoc, catTrace_comp_comm]
    refine Eq.trans ?_ (catTrace_unit (f ≫ L ◁ e ▷ R ≫ g)).symm
    exact DiagramCategory.homMk_eq_of_slices (by
      simp [SlicedTangle.comp, SlicedTangle.whiskerLeft, SlicedTangle.whiskerRight,
        Slice.whisker_whisker, L, R])
  refine Quotient.exact (Eq.trans ?_ htr.symm)
  have hη := DiagramCategory.generatorHom_cup_up (Coupon := Coupon) c
  have hε := DiagramCategory.generatorHom_cap_up (Coupon := Coupon) c
  rw [catTrace, leftQuantumTrace, comp_whiskerRight, Category.assoc]
  change _ = η_ A Aᘁ ≫ _ ▷ Aᘁ ≫ pivotalEvaluation A
  rw [pivotalEvaluation_eq_leftEvaluation]
  erw [← hη, ← hε]
  rfl

end Lyubashenko.Bichrome
